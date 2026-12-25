import cli.Verification.Models
import cli.Verification.Physical

/-! The modules of the certificate (`verify.py`): the physical inputs, the
model of the LLVM module, its printed lines and the obligation. Only closed
data enters the text. All identifiers and all proof syntax are fixed here. -/
namespace Vastitas.Host.Verification

/-! ## The certificate of a kind of model -/

/-- The theorem of `Certificate.lean` and its goal. -/
def goal := "VastitasProof.sourceObligation"
def theorem_ := "VastitasProof.checked"

/-- The module that ends the proof of the stage model. -/
def Kind.last : Kind → String
  | .boxed => "Authority"
  | .flow => "FlowEvaluation"
  | .finite => "FinitePrinting"
  | .storage => "StorageGraph"
  | .entry => "EntryPrinting"
  | .dispatch => "DispatchPrinting"
  | .library => "LibraryPrinting"
  | .forward => "ForwardPrinting"
  | .lookup => "LookupPrinting"
  | .binary => "BinaryPrinting"

/-- The proof of the obligation of the stage model. -/
def Kind.proof (k : Kind) : String :=
  let inputs := "rfl, physicalInputs, packageOwners, sourceDecoded, rfl"
  let printed := s!"VastitasOracle.{k.namespace}.printedLines code headerBytes lines rfl linesChecked"
  "by\n  " ++ match k with
  | .boxed | .flow => s!"refine ⟨{inputs}, typed, evaluated, ?_⟩\n  exact {printed}"
  | .finite => s!"exact ⟨{inputs}, typed, evaluated, printed⟩"
  | .storage => s!"exact ⟨{inputs}, graphChecked, statusChecked,\n    {printed}⟩"
  | .entry | .dispatch => s!"exact ⟨{inputs}, evaluated, printed⟩"
  | .library => s!"exact ⟨{inputs},\n    {printed}⟩"
  | .forward | .lookup | .binary => s!"exact ⟨{inputs}, printed⟩"

/-- The roots of the export of the authority. -/
def Kind.roots (k : Kind) : Array String :=
  let evidence := match k with
    | .boxed | .flow => #["linesChecked", "typed", "evaluated"]
    | .entry | .dispatch => #["evaluated", "printed"]
    | .finite => #["typed", "evaluated", "printed"]
    | .storage => #["linesChecked", "graphChecked", "statusChecked"]
    | .library => #["linesChecked"]
    | .forward | .lookup | .binary => #["printed"]
  let oracle := (s!"VastitasOracle.{k.namespace}.{·}")
  -- The kernel compares the octets of these modules, without a line lemma.
  let octets := k == .finite || k == .entry || k == .dispatch || k.table
  #["propext", "Classical.choice", "Quot.sound", "Eq.refl", "id", oracle "Valid.mk"] ++
    (if octets then #[] else #[oracle "printedLines"]) ++
    (#["packageOwners", "physicalInputs", "sourceDecoded", "obligation"] ++ evidence).map
      ("VastitasProof." ++ ·) ++
    #["And.intro", "VastitasProof.publicSource", goal]

/-- The kernel prints a module in time and memory that grow with its bytes. A
larger module of these kinds is outside the certified fragment until printing
in the kernel is cheaper (#1050, #1077). The lines of a library of 15 KB took
3.2 GB on an Apple-silicon Mac. -/
def Kind.checkSize (k : Kind) (bytes : Nat) : Gen Unit := do
  let (limit,work) := match k with
    | .storage => (10240, "prints storage LLVM modules")
    | .library | .forward | .lookup | .binary => (16384, "prints library LLVM modules")
    | .dispatch => (8192, "prints Bool dispatch modules")
    | .finite => (8192, "evaluates finite LLVM modules")
    | .boxed | .flow | .entry => (bytes, "")
  require (bytes ≤ limit) <| "the program is outside the certified fragment: the kernel " ++
    s!"{work} of at most {limit} bytes, and this one has {bytes}"

/-! ## Modules -/

private structure Chain where
  kind : Kind
  modules : Array Module := #[]
  /-- The module that the next one imports. -/
  last : String

private def Chain.of (kind : Kind) : Chain :=
  let subject := if kind == .boxed then "" else ".Subject"
  { kind, last := s!"VastitasOracle.{kind.namespace}{subject}" }

private def Chain.push (c : Chain) (name body : String) (imports : Array String := #[]) : Chain :=
  let text := s!"{lines ((#[c.last] ++ imports).map ("import " ++ ·))}
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
open Lean VastitasKernel VastitasKernel.LLVM VastitasOracle.{c.kind.namespace}
{body}
end VastitasProof
"
  { c with last := name, modules := c.modules.push (name,text) }

/-- Put `items` into modules of `count` items, each named by its first one, or
leave them with the pending definitions when one module holds them all. -/
private def Chain.split (c : Chain) (pending items : Array String) (count : Nat)
    (name : String) (imports : Array String) : Chain × Array String := Id.run do
  if items.size ≤ count then return (c, pending ++ items)
  let mut c := c
  let mut pending := pending
  for (start,stop) in blocks items.size count do
    c := c.push s!"{name}{start}" (lines (pending ++ items.extract start stop)) imports
    pending := #[]
  return (c,#[])

private def bytesTerm (b : ByteArray) : String := s!"[{commas (b.data.map toString)}]"

/-- The printed lines of a module: the header as bytes, and the body. -/
private structure Printed where
  header : String
  body : Array String

private def Printed.of (ir : String) : Gen Printed := do
  let all := (ir.splitOn "\n").toArray
  require (all.size ≥ 3) "incomplete printed header"
  require (all.size ≥ 5 && all[2]! == "" && all.back! == "") "noncanonical body delimiters"
  return ⟨bytesTerm s!"{all[0]!}\n{all[1]!}\n".toUTF8, all.extract 3 (all.size - 1)⟩

/-- The body lines as a prelude, sections and an end. -/
private structure Sections where
  prelude_ : Array String
  sections : Array (Array String)
  closing : Array String

private def Sections.of (body : Array String) (bounds : Array Nat) : Sections := {
  prelude_ := body.extract 0 bounds[0]!
  sections := (bounds.zip (bounds.extract 1 bounds.size)).map fun (a,b) => body.extract a b
  closing := body.extract bounds.back! body.size }

/-- One section for each function, and `main`, where the reader of the kernel
splits them. A function starts with the comment `heading`. -/
private def functionSections (body : Array String) (count : Nat) (heading : String) : Gen Sections := do
  let positions := fun (p : String → Bool) => (Array.range body.size).filter (p body[·]!)
  let starts := positions (·.startsWith heading)
  let mains := positions (· == "define i32 @main() {")
  require (starts.size == count && mains.size == 1 && starts.back?.all (· < mains[0]!))
    "unexpected boxed function lines"
  return Sections.of body (starts ++ mains)

/-- One section for each finite table after the prelude, and no end. -/
private def tableSections (prelude_ : Array String) (count : Nat) : Gen Sections := do
  let starts := (Array.range prelude_.size).filter (prelude_[·]!.startsWith "; table ")
  require (starts.size == count) "unexpected finite table lines"
  return Sections.of prelude_ (starts.push prelude_.size)

/-- One section for each step of a storage module, and the exits. -/
private def stepSections (body : Array String) (count : Nat) : Gen Sections := do
  let labels := (numbered "next" (count + 1)).map (· ++ ":")
  let set := labels.foldl (·.insert ·) ({} : Std.HashSet String)
  let bounds := (Array.range body.size).filter (set.contains body[·]!)
  require (bounds.map (body[·]!) == labels) "unexpected storage step lines"
  return Sections.of body bounds

/-- Consecutive sections of at most `budget` bytes. A larger one is alone. -/
private def Sections.chunks (s : Sections) (budget : Nat) : Array (Nat × Nat) :=
  runs (s.sections.map fun rows => rows.foldl (fun n row => n + row.utf8ByteSize + 1) 0) budget

private def Sections.term (s : Sections) (start stop : Nat) : String :=
  stringsLiteral ((s.sections.extract start stop).foldl (· ++ ·) #[])

/-- The kernel compares the printed lines of consecutive functions of at most
this many bytes of LLVM text in one declaration and module (#1061). -/
def lineChunkBytes := 16384
/-- The same for consecutive storage steps. -/
def storageChunkBytes := 4096
/-- The instructions of a long function that one module checks. -/
def opsPerPiece := 96

/-- One function can exceed the limit on its own. Check its instructions in
consecutive pieces, and then compare the assembled lines with the section of
the LLVM module. The oracle proves the order of the global values, the calls
and the releases (#1068). -/
def printedFunction (chunk id : Nat) (f : Json) (printed : String) : Gen (Array Module) := do
  let params ← (← f.arrField "params").mapM valueKind
  let result ← valueKind (← f.field "result")
  let slot ← natural (← f.field "slot")
  let ops ← (← f.arrField "ops").mapM instruction
  let bounds := blocks ops.size opsPerPiece
  require (!bounds.isEmpty) "empty split function"
  let names := numbered s!"{chunk}_" bounds.size
  let pieces := (bounds.zip names).map fun ((start,stop),name) => (s!"LLVMOps{name}",
    s!"def ops{name} : List ExactProgram.Instruction := [{commas (ops.extract start stop)}]\n" ++
    s!"def piece{name} := kernel_decode% (VastitasOracle.BoxedLines.spell {id} {slot} " ++
    s!"{params.size + start} ops{name})")
  let proof := nested (names.map (s!"(VastitasOracle.BoxedLines.checked piece{·})"))
    "(VastitasOracle.BoxedLines.append " " kernel_rfl% " ")"
  return pieces.push (s!"LLVMLines{chunk}",
    s!"def llvmFn{chunk} : ExactProgram.Function := " ++
    s!"⟨[{commas params}], {result}, {appended (names.map ("ops" ++ ·))}, {slot}⟩\n" ++
    s!"def llvmFns{chunk} : List ExactProgram.Function := [llvmFn{chunk}]\n" ++
    s!"def linesChunk{chunk} : List String := boxed_lines% {printed}\n" ++
    s!"theorem printedChunk{chunk} : ExactProgram.functionsLines llvmFns{chunk} {id} = " ++
    s!"linesChunk{chunk} :=\n  VastitasOracle.BoxedLines.single (f := llvmFn{chunk}) {proof} kernel_rfl%")

private def octets := "headerBytes ++ (\"\\n\" ++ String.intercalate \"\\n\" lines ++ \"\\n\").toUTF8.data.toList"

/-- The proof that joins the comparisons of all chunks. -/
private def chained (kind : Kind) (count : Nat) : String :=
  nested (numbered "printedChunk" count)
    s!"(VastitasOracle.{kind.namespace}.lines_append " " kernel_rfl% " ")"

/-- The definition of `code` with its lines, and the term of its bytes. A
model with chunks of lines first checks them in modules of their own. -/
private def codeOf (c : Chain) (model : Json) (ir : String) (printed : Printed) :
    Gen (Chain × String × String) := do
  let header := s!"\ndef headerBytes : List UInt8 := {printed.header}"
  let all := s!"\ndef lines : List String := {stringsLiteral printed.body}"
  let parts := fun (s : Sections) (last count : _) =>
    s!"\ndef linesPrelude : List String := {stringsLiteral s.prelude_}\n" ++
    s!"def {last} : List String := {stringsLiteral s.closing}\n" ++
    s!"def lines : List String := linesPrelude ++ ({appended (numbered "linesChunk" count)}) ++ {last}\n" ++
    "theorem linesChecked : code.bodyLines = lines :=\n  " ++
    s!"VastitasOracle.{c.kind.namespace}.bodyLines_of_parts"
  -- The kernel compares the printed module with these octets.
  let whole := fun type fields =>
    (c, s!"def code : {type} := ⟨{fields}⟩\ndef bytes : List UInt8 := {bytesTerm ir.toUTF8}", "bytes")
  match c.kind with
  | .library =>
    -- The kernel compares the printed body with these lines.
    return (c, s!"def code : VastitasKernel.LLVM.ExactLibrary.Code := ⟨header, {← libraryFields model}⟩" ++
      header ++ all, octets)
  | .forward => return whole "VastitasKernel.LLVM.ForwardCall.Module" s!"⟨{← tableFields model}⟩"
  | .lookup => return whole "VastitasKernel.LLVM.TableSwitch.Module" (← tableFields model)
  | .binary => return whole "VastitasKernel.LLVM.BinaryTable.Module" (← binaryFields model)
  | .entry => return whole "ExitMain.Module" s!"header, {← statusByte (← model.field "status")}"
  | .dispatch => return whole "DispatchBool.Module" s!"header, {← dispatchFields model}"
  | .finite =>
    let functions ← (← model.arrField "functions").mapM finiteFunction
    return whole "FiniteModule.Code" s!"header, [{commas functions}]"
  | .flow =>
    let models ← model.arrField "functions"
    let functions ← models.mapM flowFunction
    let tables ← flowTables model
    let s ← functionSections printed.body functions.size "; flow -> "
    let t ← tableSections s.prelude_ tables.size
    let entry ← natural (← model.field "entry")
    -- The other functions enter the checks of a function through these rows.
    let mut c := c.push "LLVMSignatures" <|
      s!"def signatures : Array ExactFlow.Signature := #[{commas (← models.mapM flowSignature)}]\n" ++
      s!"def outputs : Array (Nat × Option String) := {← outputSites model}"
    let groups := t.chunks lineChunkBytes
    for ((start,stop),i) in groups.zipIdx do
      let term := s!"ExactFlow.tablesLines llvmTables{i} {start}"
      c := c.push s!"LLVMTables{i}" <| s!"def llvmTables{i} : List ExactFlow.FiniteTable := " ++
        s!"[{commas (tables.extract start stop)}]\n" ++
        s!"def tablesChunk{i} : List ExactFlow.Line := flow_lines% ({term}) {t.term start stop}\n" ++
        s!"theorem printedTables{i} : {term} = tablesChunk{i} := kernel_rfl%"
    let rows := if groups.isEmpty then "([] : List ExactFlow.FiniteTable)" else
      appended (numbered "llvmTables" groups.size)
    -- The checks of a lookup read the sizes of all tables.
    c := c.push "LLVMTables" s!"def tables : Array ExactFlow.FiniteTable := ⟨{rows}⟩"
    let chunks := s.chunks lineChunkBytes
    for ((start,stop),i) in chunks.zipIdx do
      let term := s!"ExactFlow.functionsLines signatures {entry} outputs llvmFns{i} {start}"
      c := c.push s!"LLVMLines{i}" <| s!"def llvmFns{i} : List ExactFlow.Func := " ++
        s!"[{commas (functions.extract start stop)}]\n" ++
        s!"def linesChunk{i} : List ExactFlow.Line := flow_lines% ({term}) {s.term start stop}\n" ++
        s!"theorem printedChunk{i} : {term} = linesChunk{i} := kernel_rfl%\n" ++
        s!"theorem validChunk{i} : ExactFlow.validFunctions signatures 0 tables llvmFns{i} = true := kernel_rfl%"
    let fns := appended (numbered "llvmFns" chunks.size)
    let body := appended (numbered "linesChunk" chunks.size)
    let printedRows := if groups.isEmpty then "rfl" else
      nested (numbered "printedTables" groups.size) "(VastitasOracle.FlowLines.tables_append " " kernel_rfl% " ")"
    let lineRows := if groups.isEmpty then "([] : List ExactFlow.Line)" else
      appended (numbered "tablesChunk" groups.size)
    return (c, s!"def code : ExactFlow.Code := ⟨header, ⟨{fns}⟩, {entry}, outputs, #[], tables⟩" ++ header ++
      s!"\ndef linesPrelude : List ExactFlow.Line := flow_lines% (code.preludeLines) {stringsLiteral t.prelude_}\n" ++
      s!"def linesMain : List ExactFlow.Line := flow_lines% (code.mainLines) {stringsLiteral s.closing}\n" ++
      s!"def lines : List ExactFlow.Line := linesPrelude ++ {lineRows} ++ ({body}) ++ linesMain\n" ++
      "theorem signed : code.signatures = signatures := kernel_rfl%\n" ++
      "theorem linesChecked : code.bodyLines = lines :=\n  VastitasOracle.FlowLines.bodyLines_of_parts " ++
      s!"(ts := {rows}) (fs := {fns}) (tables := {lineRows})\n    (body := {body}) (closing := linesMain) " ++
      s!"signed rfl rfl kernel_rfl%\n    {printedRows}\n    " ++
      nested (numbered "printedChunk" chunks.size) "(VastitasOracle.FlowLines.lines_append " " kernel_rfl% " ")" ++
      " kernel_rfl%\n" ++
      s!"theorem typed : code.valid = true :=\n  VastitasOracle.FlowLines.valid_of_parts (fs := {fns}) signed rfl " ++
      "kernel_rfl%\n    " ++
      nested (numbered "validChunk" chunks.size) "(VastitasOracle.FlowLines.valid_append " " " ")",
      "LLVM.ExactFlow.assemble headerBytes lines")
  | .storage =>
    let ops ← (← model.arrField "steps").mapM storageOp
    let status ← natural (← model.field "status")
    let checks := "\ntheorem statusChecked : code.status = ExitMain.statusOf " ++
      s!"({← decimal (← model.field "value")} : Int) := by decide"
    if ops.isEmpty then
      return (c, s!"def code : StorageModule.Code := ⟨header, [], {status}⟩" ++ header ++ all ++
        "\ntheorem linesChecked : code.bodyLines = lines := kernel_rfl%" ++ checks, octets)
    let s ← stepSections printed.body ops.size
    let chunks := s.chunks storageChunkBytes
    let steps := appended (numbered "storageOps" chunks.size)
    let mut c := c.push "StorageSteps" <| lines <| (chunks.mapIdx fun i (start,stop) =>
        s!"def storageOps{i} : List MidIR.StorageEffects.Op := [{commas (ops.extract start stop)}]").push
      s!"def storagePool : DiagonalConstant.Pool := StorageModule.constantsOf ({steps})"
    for ((start,stop),i) in chunks.zipIdx do
      c := c.push s!"StorageLines{i}" <| s!"def linesChunk{i} : List String := {s.term start stop}\n" ++
        s!"theorem printedChunk{i} : StorageModule.stepLines storagePool {start} storageOps{i} = " ++
        s!"linesChunk{i} := kernel_rfl%"
    return (c, s!"def code : StorageModule.Code := ⟨header, {steps}, {status}⟩" ++ header ++
      parts s "linesClosing" chunks.size ++ s!" (ops := {steps}) (pool := storagePool)\n    " ++
      s!"rfl rfl rfl kernel_rfl%\n    {chained c.kind chunks.size} kernel_rfl%" ++ checks, octets)
  | .boxed =>
    let models ← model.arrField "functions"
    let functions ← models.mapM boxedFunction
    let s ← functionSections printed.body functions.size "; boxed ("
    let chunks := s.chunks lineChunkBytes
    let mut c := c
    for ((start,stop),i) in chunks.zipIdx do
      let printed := s.term start stop
      if stop == start + 1 && (← models[start]!.arrField "ops").size > opsPerPiece then
        for (name,body) in ← printedFunction i start models[start]! printed do c := c.push name body
      else
        c := c.push s!"LLVMLines{i}" <| s!"def llvmFns{i} : List ExactProgram.Function := " ++
          s!"[{commas (functions.extract start stop)}]\n" ++
          s!"def linesChunk{i} : List String := boxed_lines% {printed}\n" ++
          s!"theorem printedChunk{i} : ExactProgram.functionsLines llvmFns{i} {start} = " ++
          s!"linesChunk{i} := kernel_rfl%"
    let fns := appended (numbered "llvmFns" chunks.size)
    return (c, s!"def code : VastitasKernel.LLVM.ExactProgram.Code := ⟨header, ⟨{fns}⟩, " ++
      s!"{← natural (← model.field "entry")}⟩" ++ header ++ parts s "linesMain" chunks.size ++
      s!" (fs := {fns}) (prelude := linesPrelude)\n    " ++
      s!"(body := {appended (numbered "linesChunk" chunks.size)}) (closing := linesMain) rfl " ++
      s!"kernel_rfl%\n    {chained c.kind chunks.size} kernel_rfl%", octets)

/-- The proofs that relate the header of the request and its packages to the
rows of the declaration modules, when these rows have names of their own. -/
private structure Header where
  theorem_ : String := ""
  same : String := s!"(by with_unfolding_all rfl : ResourceSource.Wire.requestFields wire = _)"
  graph : String := "by with_unfolding_all rfl"

private def Header.of (inputs : PhysicalInputs) : Quote Header := do
  let count := inputs.packages.size
  if count ≤ inlinePackages then return {}
  let captured := commas (numbered "capturedPackage" count)
  return {
    theorem_ := "theorem sameHeader : ResourceSource.Wire.requestFields wire = " ++
      "ResourceSource.Wire.requestFields Source.headerWire := by\n  " ++
      "refine Eq.trans (b := Except.ok (α := ResourceSource.Wire.RequestFields) " ++
      s!"⟨{← quoted inputs.file}, {← quoted inputs.root}, {inputs.legacyGeometry}, [{captured}]⟩) ?_ ?_\n  " ++
      "· with_unfolding_all rfl\n  " ++
      s!"· rw [{commas (numbered "samePackage" count)}] <;> with_unfolding_all rfl"
    same := "sameHeader"
    graph := "by\n  rw [VastitasOracle.CertificatePackages.graph_of_header sameHeader Source.fields]\n  " ++
      "unfold VastitasOracle.CertificatePackages.ofProgram Source.raw packages\n  " ++
      s!"simp only [List.map_cons, List.map_nil, {commas (numbered "sameOwner" count)}] <;> " ++
      "with_unfolding_all rfl" }

/-- Compare each captured row of a package with its decoded package, and each
physical owner with its metadata. -/
private def projection (i : Nat) (owner : String) : String :=
  s!"def capturedPackage{i} : Json := Source.packageRow{i}\n" ++
  s!"theorem samePackage{i} : capturedPackage{i} = Source.packageRow{i} := by with_unfolding_all rfl\n" ++
  s!"def physicalOwner{i} : Namespace.PackageId × List (String × String) := {owner}\n" ++
  s!"theorem sameOwner{i} : (Source.packageValue{i}.id, VastitasOracle.CertificatePackages.edges " ++
  s!"Source.packageValue{i}.dependencies) = physicalOwner{i} := by with_unfolding_all rfl"

private def ownerTerm (owner : PackageOwner) : Quote String := do
  let path ← quoted owner.path
  let name ← quoted owner.name
  let version ← quoted owner.version
  let edges ← owner.dependencies.mapM fun (alias,target) =>
    return s!"({← quoted alias}, {← quoted target})"
  return s!"(⟨{path}, {name}, {version}⟩, [{commas edges}])"

private def fileTerm (file : PhysicalFile) : Quote String := do
  let label ← match file.label with
    | some name => pure s!"{← quoted name}.toUTF8"
    | none => pure s!"ByteArray.mk #{bytesTerm file.name}"
  return s!"⟨{label}, {file.offset}, {← quoted file.text}⟩"

/-- The definitions of the bound strings. The request, the set of manifests
and the decoded packages all refer to the paths of a program with many
packages. Such a path has the literal spelling of the decoder, so comparing a
long list of dependencies reduces no joined path. -/
private def bindings (q : Quoter) (sized : Bindings) (inputs : PhysicalInputs) : String :=
  let owners := if inputs.packages.size ≤ inlinePackages then {} else
    inputs.packages.foldl (fun s p => s.insert p.path) ({} : Std.HashSet String)
  lines <| q.strings.mapIdx fun i text =>
    let term := match sized.names[text]? with
      | some name => name ++ ".val"
      | none => if owners.contains text then leanString text else stringLiteral text
    s!"def text{i} : String := {term}"

/-- The modules that state the obligation of the certificate, in the order of
their dependencies: the texts, the packages, the keys of the manifests, the
physical rows, the printed lines and `Authority`. `texts` are the source texts
whose scans the public source program needs. -/
def authorityModules (revision model : Json) (triple layout ir : String)
    (inputs : PhysicalInputs) (texts : Array String) : Gen (Array Module) :=
  (·.1) <$> StateT.run (s := ({} : Quoter)) do
  let kind := Kind.of model
  let printed ← Printed.of ir
  let wire ← revision.field "input"
  let fields ← ((← revision.objFields "the revision").qsort (·.1 < ·.1)).mapM fun (key,value) => do
    let name ← quoted key
    return s!"({name}, {← if key == "input" then pure "wire" else jsonTerm value})"
  let owners ← inputs.packages.mapM ownerTerm
  require ((← wire.arrField "packages").size == owners.size) "package rows differ from physical owners"
  let many := owners.size > inlinePackages
  let rows := if many then numbered "physicalOwner" owners.size else owners
  let graph := s!"⟨{← quoted inputs.file}, {← quoted inputs.root}, {inputs.legacyGeometry}, [{commas rows}]⟩"
  let files ← inputs.files.mapM fileTerm
  let request ← requestTerm wire <|
    numbered (if many then "capturedPackage" else "Source.packageRow") owners.size
  let target := s!"⟨⟨{← quoted triple}.toUTF8.data.toList, by decide⟩,\n  " ++
    s!"⟨{← quoted layout}.toUTF8.data.toList, by decide⟩⟩"
  let mut sized : Bindings := {}
  for file in inputs.files do
    if longer file.text inlineTextChars then
      sized := sized.insert file.text s!"{← quoted file.text}Sized"
  let (keys,labels) ← if many then
      manifestKeys inputs (← (← wire.field "root_source").arrField "files")
    else pure (#[], {})
  let proof ← Layout.prove { wire, inputs, terms := files, sized, labels }
  let strings := bindings (← get) sized inputs
  let header ← Header.of inputs
  -- Only the texts without a trigger carry the scan proof of their pieces.
  let mut scans : Std.HashMap String Nat := {}
  for (text,i) in texts.zipIdx do
    require (!scans.contains text) "repeated source text"
    scans := scans.insert text i
  scans := scans.filter fun text _ => quiet text
  -- One module holds the proofs of a small program. In a larger one each
  -- module imports the one before it, so the export keeps every checked row.
  let mut c := Chain.of kind
  for (body,i) in (textModules sized scans).zipIdx do
    let scanned := i == 0 && sized.order.any fun (text,_) => scans.contains text
    c := c.push s!"PhysicalText{i}" body (if scanned then #[scanner] else #[])
  let projections := if many then owners.mapIdx projection else #[]
  let fieldsOf := if many then #["SourceFields"] else #[]
  let mut pending := #[strings]
  for (items,count,name) in [(projections,packageRowsPerModule,"PackageProjection"),
      (keys,packageRowsPerModule,"ManifestKeys"), (proof.batches,1,"PhysicalBatch")] do
    (c,pending) := c.split pending items count name fieldsOf
  let (chain,definition,bytes) ← codeOf c model ir printed
  -- A library has no integer result, and its subject has no field for one.
  let value ← model.field "value"
  let result ← if kind.noMain then do
      require (value == .null) "a library has no integer result"
      pure ""
    else pure s!", {← decimal value}"
  pending := pending.push s!"{proof.rows}
def wire : Json := {request}
def revision : Json := Json.mkObj [{commas fields}]
def sources : PhysicalSources.Layout := ⟨{proof.files}, {inputs.entry}⟩
def packages : VastitasOracle.CertificatePackages.Graph := {graph}
def header : TargetHeader := {target}
{definition}
def subject : Subject := ⟨wire, revision, sources, packages, header, code,
  {bytes}{result}⟩
{proof.evidence}
{header.theorem_}
theorem sourceDecoded : (ResourceSource.Wire.sourceCandidate wire).isOk = true := by
  rw [VastitasOracle.CertificatePackages.candidate_of_header (b := Source.headerWire) {header.same}]
  exact Source.decoded
theorem packageOwners : VastitasOracle.CertificatePackages.read wire = .ok packages := {header.graph}
def obligation : Prop := Valid subject
"
  if kind == .boxed then
    -- Keep type checking and evaluation in distinct kernel declarations.
    pending := pending.push "theorem typed : code.valid = true := kernel_rfl%
theorem evaluated : code.entryValue = some subject.value := kernel_rfl%
"
  return (chain.push "Authority" (lines pending) #["SourceOperators"]).modules

/-- The modules after `Authority` that check, run or print a model that has a
certificate of its own. Each proof is a kernel computation that enters the
export, so both checkers repeat it. -/
def helperModules (model : Json) : Gen (Array Module) := do
  let kind := Kind.of model
  let decided := "by decide +kernel"
  let status := do
    return s!"VastitasKernel.LLVM.ExitMain.statusOf ({← decimal (← model.field "value")} : Int)"
  let print := fun name => s!"theorem printed : VastitasKernel.LLVM.{name}.print code = subject.bytes := {decided}"
  let theorems ← match kind with
    | .boxed => pure #[]
    | .flow =>
      -- The kernel evaluates the calls. It also computes with represented
      -- scalars, whose rounding uses divisions that the elaborator does not
      -- unfold.
      let value ← decimal (← model.field "value")
      pure #[("FlowEvaluation", s!"theorem evaluated : code.entryValue = some ({value} : Int) := {decided}")]
    | .finite => pure #[
        ("FiniteTyping", s!"theorem typed : code.valid = true := {decided}"),
        ("FiniteEvaluation",
          s!"theorem evaluated : code.entryStatus = some ({← status}).toUInt32 := {decided}"),
        ("FinitePrinting", s!"theorem printed : code.print = subject.bytes := {decided}")]
    | .storage => pure #[("StorageGraph",
        s!"theorem graphChecked : VastitasKernel.MidIR.StorageEffects.validGraph code.steps = true := {decided}")]
    | .entry => pure #[("EntryPrinting",
        s!"theorem evaluated : code.status = {← status} := {decided}\n{print "ExitMain"}")]
    | .dispatch => pure #[("DispatchPrinting",
        s!"theorem evaluated : VastitasKernel.LLVM.DispatchBool.evaluate code = ({← status}).toUInt32 := " ++
          s!"{decided}\n{print "DispatchBool"}")]
    | .library => pure #[("LibraryPrinting",
        s!"theorem linesChecked : VastitasOracle.LibraryCertificate.libraryLines code = lines := {decided}")]
    | .forward => pure #[("ForwardPrinting", print "ForwardCall")]
    | .lookup => pure #[("LookupPrinting", print "TableSwitch")]
    | .binary => pure #[("BinaryPrinting", print "BinaryTable")]
  let mut last := "Authority"
  let mut out := #[]
  for (name,theorem_) in theorems do
    out := out.push (name, s!"import {last}
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
{theorem_}
end VastitasProof
")
    last := name
  return out

/-- The certificate: `checked : goal` in the environment of `module`, with its
axioms printed. -/
def certificate (proof module goal : String) : String := s!"import {module}
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
theorem checked : {goal} := {proof}
#print axioms checked
end VastitasProof
"

end Vastitas.Host.Verification
