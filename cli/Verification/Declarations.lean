import cli.Verification.Terms

/-! The proofs that the kernel decodes the declarations of a request
(`source_decode.py`). Each package has an equation between its encoded fields
and bodies and the decoded package. The kernel checks it by one evaluation of
the decoder (`VastitasOracle.KernelDecode`, #1039). -/
namespace Vastitas.Host.Verification

/-- Packages whose identities replay directly. In a larger program each
package's owner and dependency targets are checked in its own module. -/
def inlinePackages := 3

/-- The kernel decodes consecutive function rows of at most this many bytes
of Lean text in one declaration and module (#1061). -/
def functionChunkBytes := 49152

private def packagesLemma (name : String) := "VastitasOracle.CertificatePackages." ++ name
private def oracle := "import VastitasOracle.CertificatePackages"

private def declarationModule (imports : Array String) (body : String) : String :=
  s!"{lines imports}
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof.Source
open Lean VastitasKernel VastitasKernel.ResourceSource
{body}
end VastitasProof.Source
"

/-- The fields of a module without a declaration, an import or a method. -/
private def envelopeFields :=
  ["functions", "generics", "imports", "methods", "path", "public", "span"]

/-- The envelope of a module without declarations as a typed value, and the
decoder equation of a package with this module alone. -/
private def emptyModule (m : Json) : Gen (Option (String × Option String)) := do
  let entries ← m.objFields "a module"
  if entries.any fun (key,value) =>
      !["path", "public", "span"].contains key && value != .arr #[] then return none
  let span ← m.field "span"
  let positions ← ["start", "end", "line", "column"].mapM span.field
  let .bool isPublic ← m.field "public" | return none
  let some numbers := positions.mapM Json.nat? | return none
  let position := s!"⟨{commas (numbers.map toString).toArray}⟩"
  let some path := (← m.arrField "path").mapM Json.str?
    | throw "expected a module path of strings"
  let equation ← if isPublic && path.isEmpty && m.hasFields envelopeFields then do
      let decided := "(by with_unfolding_all rfl)"
      pure (some (s!"VastitasOracle.CertificateEmptyModule.package (location := {← jsonLiteral span}) " ++
        s!"(position := {position}) {decided} {decided} {decided}"))
    else pure none
  return some (s!"\{path := [{commas (path.map leanString)}], isPublic := {isPublic}, " ++
    s!"span := {position}, imports := [], functions := [], generics := [], methods := []}", equation)

/-- A typed value and its decoder equation for a package whose modules
declare nothing. Another package needs the general witness. -/
private def emptyPackage (package : Json) : Gen (Option (String × String)) := do
  if (← package.objFields "a package").any (·.1 == "geometry_compat") then return none
  let rows ← package.arrField "modules"
  let mut modules := #[]
  let mut equation := "by with_unfolding_all rfl"
  for m in rows do
    let some (envelope,single) ← emptyModule m | return none
    if rows.size == 1 then equation := single.getD equation
    modules := modules.push
      s!"\{pureModule := \{module := {envelope}, declarations := []}, functions := []}"
  let identity ← #["source", "name", "version"].mapM fun key =>
    return leanString (← package.strField key)
  let deps ← (← package.arrField "dependencies").mapM fun d =>
    return s!"⟨{leanString (← d.strField "alias")}, {leanString (← d.strField "target")}⟩"
  return some (s!"\{id := ⟨{commas identity}⟩, dependencies := [{commas deps}], " ++
    s!"modules := [{commas modules}]}", equation)

/-- Whether each module of the package has an array of function rows to split.
Another package is decoded whole, so that the kernel rejects it. -/
private def splittable (package : Json) : Bool :=
  match package.get "modules" with
  | .arr modules => modules.all fun m => (m.get "functions" matches .arr _)
  | _ => false

/-- The function rows of one module: their names in order, and each chunk
declaration with the rows that it decodes. -/
private structure ModuleRows where
  unobserved : Bool
  names : Array String
  chunks : Array (String × String)

/-- Split the function rows of each module into chunk modules. -/
private def functionChunks (index : Nat) (package : Json) :
    Gen (Array Module × Array ModuleRows) := do
  let mut chunks : Array Module := #[]
  let mut modules := #[]
  for (m,k) in (← package.arrField "modules").zipIdx do
    let functions ← m.arrField "functions"
    let unobserved := functions.all fun f => (f.get? "observations").isNone
    let rows ← functions.zipIdx.mapM fun (f,i) => do
      let row := s!"fnRow{index}_{k}_{i}"
      let text := s!"def {row} : Json := {← jsonLiteral f}"
      if (f.get? "observations").isNone then return (row,text)
      -- The pure decoder reads the row without its observations.
      let bare := s!"fnBare{index}_{k}_{i}"
      return (bare, s!"{text}\ndef {bare} : Json := " ++
        s!"((Wire.observedFunction {row}).map Prod.fst).toOption.getD .null")
    let mut decoded := #[]
    for (start,stop) in runs (rows.map (·.2.utf8ByteSize)) functionChunkBytes do
      let part := rows.extract start stop
      let chunk := s!"fnChunk{index}_{chunks.size}"
      let list := s!"[{commas (part.map (·.1))}]"
      let mut body := (part.map (·.2)).push <|
        s!"def {chunk} : \{fs : List Indexed.FunctionSource.Function // " ++
        s!"{list}.mapM Indexed.Wire.function = .ok fs} :=\n  " ++
        s!"kernel_decode% ({list}.mapM Indexed.Wire.function)"
      if unobserved && part.size < functions.size then
        -- Prove each scan for observations locally. The residual of the module
        -- is then independent of all the bodies (#1069).
        let plain := packagesLemma "Unobserved"
        body := body.push (s!"theorem {chunk}Plain : {plain} {list} := by\n  " ++
          s!"unfold {plain}\n  exact kernel_rfl%")
      chunks := chunks.push
        (s!"SourceChunk{index}_{chunks.size}", declarationModule #[oracle] (lines body))
      decoded := decoded.push (chunk,list)
    modules := modules.push
      { unobserved, names := numbered s!"fnRow{index}_{k}_" functions.size, chunks := decoded }
  return (chunks,modules)

/-- The row of each module and its decoder equation from the decoded chunks. -/
private def moduleDefinitions (index : Nat) (package : Json) (modules : Array ModuleRows) :
    Gen (Array String) := do
  let mut body := #[]
  for ((m,rows),k) in ((← package.arrField "modules").zip modules).zipIdx do
    let row := s!"moduleRow{index}_{k}"
    let functions := s!".arr #[{commas rows.names}]"
    body := body.push s!"def {row} : Json := {← jsonLiteral m [("functions",functions)]}"
    let names := rows.chunks.map (·.1)
    let (list,values,decoded) := if names.isEmpty then ("[]", "[]", "(by rfl)") else
      (appended (rows.chunks.map (·.2)), appended (names.map (· ++ ".val")),
        nested (names.map (· ++ ".property")) s!"({packagesLemma "append_rows"} " " " ")")
    let result := s!"moduleResult{index}_{k}"
    let (rest,assemble) := if rows.unobserved && names.size > 1 then
        let plain := nested (names.map (· ++ "Plain")) s!"({packagesLemma "unobserved_append"} " " " ")"
        (s!"{packagesLemma "residual"} {row}",
          s!"{packagesLemma "module_unobserved"} (rows := {list}) kernel_rfl% {plain} " ++
            "kernel_rfl% kernel_rfl%")
      else (s!"Wire.moduleWith (fun _ => .ok []) {row}",
        s!"{packagesLemma "module_of_rows"} (rows := {list}) kernel_rfl%")
    body := body.push (s!"def {result} : \{m : ResourceSource.Module // {rest} = .ok m} :=\n  " ++
      s!"kernel_decode% ({rest})")
    body := body.push (s!"theorem moduleDecoded{index}_{k} : Wire.module {row} = .ok " ++
      s!"({packagesLemma "fillFunctions"} {result}.val ({values})) :=\n  {assemble}\n    " ++
      s!"{decoded} {result}.property")
  return body

/-- The proof that a package source or a dependency target is not reserved.
A label `name@version/Vastitas.toml` holds no `:`, so evaluation decides it
(#1046). -/
private def identityProof := "(by cbv)"

/-- The kernel decodes the declarations of one module, without its functions,
as one row. Its compiled literal takes memory that grows with its Lean text.
On an Apple-silicon Mac a finite table of 25 × 25 rows is a row of 491,130
bytes and took 6.0 GiB, and the one of a table of 26 × 26 rows, with 531,278
bytes, exceeded the heap limit of the worker. The bound lies between them, so
it refuses early only what no worker compiles. A host that needs more memory
for each worker can reach the heap limit below the bound. -/
def declarationRowBytes := 524288

/-- Check that the row of each module is within the certified fragment. -/
def checkDeclarations (wire : Json) : Gen Unit := do
  for package in ← wire.arrField "packages" do
    if splittable package then
      for m in ← package.arrField "modules" do
        let bytes := (← jsonLiteral m [("functions",".arr #[]")]).utf8ByteSize
        require (bytes ≤ declarationRowBytes) <| "the program is outside the certified fragment: the " ++
          s!"kernel decodes the declarations of one module from at most {declarationRowBytes} bytes " ++
          s!"of Lean text, and one module has {bytes}"

/-- The chunk modules of the function rows of a package, and then the package
module. It decodes the rest of the package by kernel evaluation and assembles
the decoder equation of the package. -/
private def packageModules (index : Nat) (package : Json) (identities : Bool) :
    Gen (Array Module) := do
  let row := s!"packageRow{index}"
  let result := s!"packageResult{index}"
  let value := s!"packageValue{index}"
  let type := s!"\{p : Package // Wire.package {row} = .ok p}"
  -- With identities, the later proofs name the value of the package.
  let named := if identities then s!"\nabbrev {value} := {result}.val" else ""
  let mut chunks := #[]
  let mut body := #[]
  if let some (term,equation) ← if identities then emptyPackage package else pure none then
    body := #[s!"def {row} : Json := {← jsonLiteral package}",
      s!"def {value} : Package := {term}\ndef {result} : {type} := ⟨{value}, {equation}⟩"]
  else if !splittable package then
    body := #[s!"def {row} : Json := {← jsonLiteral package}",
      s!"def {result} : {type} :=\n  kernel_decode% (Wire.package {row}){named}"]
  else
    let (parts,modules) ← functionChunks index package
    chunks := parts
    body ← moduleDefinitions index package modules
    let rows := commas (numbered s!"moduleRow{index}_" modules.size)
    body := body.push s!"def {row} : Json := {← jsonLiteral package [("modules",s!".arr #[{rows}]")]}"
    let header := s!"packageHeader{index}"
    let metadata := s!"Indexed.Wire.packageMetadata {row}"
    body := body.push (s!"def {header} : \{h : Indexed.Wire.PackageMetadata // {metadata} = .ok h} :=\n  " ++
      s!"kernel_decode% ({metadata})")
    let mapped := nested ((numbered s!"moduleDecoded{index}_" modules.size).push "(by rfl)")
      s!"({packagesLemma "map_row"} " " " ")"
    body := body.push (s!"def {result} : {type} :=\n  " ++
      s!"⟨_, {packagesLemma "package_of_modules"} (rows := [{rows}]) kernel_rfl%\n    " ++
      s!"{mapped} {header}.property⟩{named}")
  if identities then
    let deps ← package.arrField "dependencies"
    for d in deps do discard (d.strField "target")
    discard (package.strField "source")
    let targets := nested ((Array.replicate deps.size identityProof).push "rfl")
      "(dependencyIdentity " " " ")"
    body := body.push ("open VastitasOracle.CertificatePackages in\n" ++
      s!"theorem identity{index} : usesReservedIdentity {value} = false :=\n  " ++
      s!"ownerIdentity _ {identityProof} {targets}")
  let imports := #[oracle] ++ chunks.map (s!"import {·.1}")
  return chunks.push (s!"SourcePackage{index}", declarationModule imports (lines body))

/-- The owner of a program without a package. -/
def flatOwner := "vastitas:compat:flat"

/-- Decode each package once, and then check the identities and the operator
names of the recovered program. The modules are in the order of their
dependencies. -/
def declarationModules (wire : Json) : Gen (Array Module) := do
  discard (wire.objFields "the wire")
  let packages ← wire.arrField "packages"
  let identities := packages.size > inlinePackages
  let mut out := #[]
  for (package,i) in packages.zipIdx do
    out := out ++ (← packageModules i package identities)
  let rows := commas (numbered "packageRow" packages.size)
  let values := commas <| if identities then numbered "packageValue" packages.size
    else (numbered "packageResult" packages.size).map (· ++ ".val")
  let header ← jsonLiteral wire [("packages",s!".arr #[{rows}]"), ("root_source",".null"),
    ("expected_function_revision",".null")]
  let owner ← wire.strField "root"
  let root := leanString owner
  let file := leanString (← wire.strField "file")
  let legacy := wire.get "legacy_geometry" == .bool true
  let mapped := applied ((numbered "packageResult" packages.size).map fun result =>
    s!"{packagesLemma "map_row"} {result}.property") "by rfl"
  out := out.push ("SourceFields",
    declarationModule (#[oracle] ++ numbered "import SourcePackage" packages.size)
      s!"def headerWire : Json := {header}
def raw : Program := \{file := {file}, root := {root}, legacyGeometry := {legacy}, packages := [{values}]}
theorem fields : Wire.decodeFields headerWire = .ok raw :=
  VastitasOracle.CertificatePackages.fields_of_packages (rows := [{rows}])
    (by with_unfolding_all rfl) ({mapped})")
  let ids := if identities then
      s!"\n  apply {packagesLemma "manifestIdentities"}\n  " ++
      s!"· change VastitasKernel.reservedSource {root} = false; cbv\n  " ++
      s!"· change List.any [{values}] _ = false\n    " ++
      "simp only [List.any_cons, List.any_nil, Bool.false_or, " ++
      s!"{commas (numbered "identity" packages.size)}]"
    else if owner == flatOwner then s!"exact {packagesLemma "flat_identities"} (by rfl)"
    else "cbv"
  out := out.push ("SourceIdentities", declarationModule #["import SourceFields"] <|
    "theorem identities : (Wire.reservedIdentities raw.root raw.packages).isOk = true := by " ++ ids)
  return out.push ("SourceOperators", declarationModule #["import SourceIdentities"]
    "theorem operators : (Wire.operatorNames raw).isOk = true := by
  first
  | exact VastitasOracle.CertificateOperators.plain_operators (by rfl)
  | cbv
theorem decoded : (Wire.sourceCandidate headerWire).isOk = true :=
  VastitasOracle.CertificatePackages.candidate_of_stages fields identities operators")

end Vastitas.Host.Verification
