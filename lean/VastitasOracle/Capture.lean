import VastitasOracle.VDTS
import VastitasOracle.FlowDependencies
import VastitasOracle.CertificatePublicSource
import VastitasOracle.ManifestCursor
import VastitasOracle.SourceIdentity
import VastitasKernel.ManifestMetadata
import VastitasKernel.AssemblyText
import VastitasKernel.ExactModelSource
import Std.Data.HashSet

/-! The capture worker of the verification modes: capture the checked program
of a proof input, and trace package manifests and scanned source texts, in one
Lean process. Its results are proposals, which each generated proof checks. This
module imports every module that such a proof imports, so its build is that of
the oracle for the modes. -/
namespace VastitasOracle.Capture

/-- Shared by the capture worker and the VDTS library checker. -/
def buildSources : String := oracle_source_digest%

section ManifestTrace
open VastitasKernel.ManifestMetadata

private def tableName : TableForm → String
  | .implicitParent => "implicitParent"
  | .header => "header"
  | .dotted => "dotted"
  | .inlineTable => "inlineTable"

private def written (v : Written) : Lean.Json :=
  .arr #[Lean.toJson v.text, Lean.toJson v.start, Lean.toJson v.stop]

private def fieldJson : Field → Lean.Json
  | .root => "root" | .package => "package" | .name => "name" | .version => "version"
  | .edition => "edition" | .sourceRoot => "sourceRoot" | .dependencies => "dependencies"
  | .geometry => "geometry"
  | .dependency alias => .arr #["dependency", written alias]
  | .dependencyPath alias => .arr #["dependencyPath", written alias]
  | .setting name => .arr #["setting", Lean.toJson name]
  | .role key => .arr #["role", Lean.toJson key]

-- A single path can introduce parent tables followed by its own table.
private def tableKeys : Field → List (List String)
  | .package | .name | .version | .edition | .sourceRoot => [["package"]]
  | .dependencies => [["dependencies"]]
  | .dependency alias | .dependencyPath alias => [["dependencies"], ["dependencies", alias.text]]
  | .geometry => [["geometry_compat"]]
  | .setting name | .role (name :: _) => [["geometry_compat"], ["geometry_compat", name]]
  | .root | .role [] => []

private def dependency (v : Option Dependency) : Lean.Json :=
  Lean.toJson (v.map fun d => Lean.Json.arr #[written d.alias, written d.path])

private def cursorRow (before s : Cursor) (field : Option Field) : Lean.Json := Id.run do
  let mut fields := [("tableField", fieldJson s.tableField), ("inlineTables", Lean.toJson (s.inlineTables.map fieldJson)),
    ("hasSourceRoot", Lean.toJson s.hasSourceRoot), ("endValue", Lean.toJson s.endValue)]
  if let some key := field then
    let mut changes := #[]
    for path in tableKeys key do
      if let some form := s.tables.get? path then
        if (before.tables.get? path).map tableName != some (tableName form) then
          changes := changes.push (Lean.Json.arr #[Lean.toJson path, Lean.toJson (tableName form)])
    if !changes.isEmpty then fields := ("tables", .arr changes) :: fields
    match key with
    | .dependency alias | .dependencyPath alias =>
      if let some value := s.decls.deps.get? alias.text then
        if (before.decls.deps.get? alias.text).map dependency != some (dependency value) then
          fields := ("dependency", .arr #[Lean.toJson alias.text, dependency value]) :: fields
    | _ => pure ()
    let geom := fun (rows : List (List String × Written)) =>
      Lean.toJson (rows.map fun (path, value) => Lean.Json.arr #[Lean.toJson path, written value])
    if let some rows := s.decls.geometry then
      if before.decls.geometry.map geom != some (geom rows) then fields := ("geometry", geom rows) :: fields
  for (key, old, updated) in [("name", before.name, s.name), ("version", before.version, s.version),
      ("edition", before.edition, s.edition)] do
    if old.isNone then
      if let some value := updated then fields := (key, Lean.toJson value) :: fields
  return Lean.Json.mkObj fields

/-- Write the untrusted cursor proposals of the manifest `file` to `trace`,
one JSON line each. The certificate checks every transition against the
physical input with the public reader. -/
private def traceManifest (file trace : String) : IO Unit := do
  let text ← IO.FS.readFile file
  IO.FS.withFile trace .write fun out => do
    let some initial := Cursor.start? text | throw (IO.userError "invalid initial byte position")
    out.putStrLn (Lean.toJson initial.byteIdx).compress
    let mut state : Cursor := {}
    let mut pos := initial
    for _ in [:text.utf8ByteSize + 2] do
      let some ((result, field), stop) := Cursor.stepWithField text state pos | throw (IO.userError "invalid manifest transition")
      match result with
      | .done final =>
        let some doc := Cursor.document? text final stop | throw (IO.userError "incomplete manifest")
        out.putStrLn (Lean.Json.mkObj [("stop", Lean.toJson stop.byteIdx), ("name", Lean.toJson doc.metadata.name),
          ("version", Lean.toJson doc.metadata.version), ("edition", Lean.toJson doc.metadata.edition)]).compress
        return
      | .yield updated =>
        let row := cursorRow state updated field
        out.putStrLn (Lean.Json.mkObj [("stop", Lean.toJson stop.byteIdx), ("cursor", row)]).compress
        pos := stop
        state := updated
    throw (IO.userError "manifest cursor budget exhausted")

end ManifestTrace

section ScanTrace
open Lean VastitasKernel.SourceText VastitasKernel.AssemblyText

/-- A scan segment ends before the first step that would end more than this
many bytes past its start, so a longer segment is a single step. -/
private def segmentBytes : Nat := 1024

private def placeName : Place → String
  | .declaration => "declaration" | .afterPub => "afterPub" | .modKeyword => "modKeyword"
  | .modName => "modName" | .other => "other"

private def boundaryFields (steps : Nat) (s : ScanState) : List (String × Json) :=
  let scope := s.scope
  [("steps", toJson steps), ("pos", toJson s.cursor.pos.byteIdx), ("line", toJson s.cursor.line),
    ("column", toJson s.cursor.column),
    ("scope", Json.arr #[toJson scope.modules, toJson scope.braces, toJson scope.parens, toJson scope.brackets,
      toJson (placeName scope.place), toJson scope.editDepth, toJson scope.events]),
    ("path", toJson s.reversedPath)]

private def boundary (steps : Nat) (s : ScanState) : Json := Json.mkObj (boundaryFields steps s)

/-- Write the untrusted segment boundaries of the empty-request scan of the
source text `file`, at layout offset `offset`, to `trace`, one JSON line
each: the steps of each segment and the state after it without its request,
then the steps of the last segment. The certificate checks every segment in
the kernel with the public reader. -/
private def traceScan (file : String) (offset : Nat) (trace : String) : IO Unit := do
  let text ← IO.FS.readFile file
  let f : File := .ofText text offset
  IO.FS.withFile trace .write fun out => do
    let mut state : ScanState := ⟨{}, {}, [], {}⟩
    let mut steps := 0
    let mut mark := 0
    for _ in [:text.utf8ByteSize + 1] do
      let step := scanStep f "" state
      let stop := match step with
        | .ok (.inl (next, _)) => next.cursor.pos.byteIdx
        | _ => text.utf8ByteSize
      if steps > 0 && stop > mark + segmentBytes then
        out.putStrLn (boundary steps state).compress
        steps := 0
        mark := state.cursor.pos.byteIdx
      match step with
      | .error e => throw (IO.userError s!"scan of a source text failed: {e}")
      | .ok (.inr _) =>
        out.putStrLn (Json.mkObj [("steps", toJson (steps + 1)), ("done", toJson true)]).compress
        return
      | .ok (.inl (next, _)) =>
        steps := steps + 1
        state := next
    throw (IO.userError "source scan budget exhausted")

/-- The keys of an offset table, through the bits that `OffsetTable.get?` reads. -/
private def offsetKeys {α : Type} : OffsetTable α → List Nat
  | .empty => []
  | .node here zero one =>
    (if here.isSome then [0] else []) ++ ((offsetKeys zero).filter (· != 0)).map (2 * ·) ++
      (offsetKeys one).map (2 * · + 1)

/-- The keys of the program request, in increasing order, that a table no
longer holds. -/
private def erased (request : List Nat) (table : List Nat) : List Nat :=
  let held : Std.HashSet Nat := .ofList table
  request.filter (!held.contains ·)

/-- The tables of a scan state as the keys erased from the program request. -/
private def requestTables (keys : List Nat × List Nat) (c : SourceChecks) : List (String × Json) :=
  [("headers", toJson (erased keys.1 (offsetKeys c.headers))), ("calls", toJson (erased keys.2 (offsetKeys c.calls)))]

/-- The untrusted segments of the scan of one file of a request, as for
`traceScan`: each boundary also carries the request tables there and the
external modules pushed in the segment. Returns the segments, the external
modules and the final request. -/
private def traceRequestFile (f : File) (size : Nat) (pkg : String) (path : List String)
    (input : SourceChecks) (keys : List Nat × List Nat) :
    Except String (Json × Array (List String) × SourceChecks) := do
  let mut state : ScanState := ⟨{}, {}, path.reverse, input⟩
  let mut steps := 0
  let mut mark := 0
  let mut pushed : Array (List String) := #[]
  let mut external : Array (List String) := #[]
  let mut segments : Array Json := #[]
  for _ in [:size + 1] do
    let step := scanStep f pkg state
    let stop := match step with
      | .ok (.inl (next, _)) => next.cursor.pos.byteIdx
      | _ => size
    if steps > 0 && stop > mark + segmentBytes then
      segments := segments.push
        (Json.mkObj (boundaryFields steps state ++ requestTables keys state.checks ++ [("pushed", toJson pushed)]))
      steps := 0
      mark := state.cursor.pos.byteIdx
      pushed := #[]
    match step with
    | .error e => throw s!"scan of a source text failed: {e}"
    | .ok (.inr done) =>
      let last := Json.mkObj [("steps", toJson (steps + 1)), ("pushed", toJson pushed)]
      return (Json.mkObj [("segments", Json.arr segments), ("last", last)], external, done)
    | .ok (.inl (next, module)) =>
      steps := steps + 1
      state := next
      if let some module := module then
        pushed := pushed.push module
        external := external.push module
  throw "source scan budget exhausted"

/-- Write the untrusted scans of a program whose request holds exact
declarations or realizations to `trace`, one JSON line per physical file in
the order of `ExactModelSource.scanPackages`: a manifest, or a source file
with its package, module path, entry flag, external modules, request tables
before and after it, and segments. The certificate checks every segment in the
kernel and replays the package walk over these scans. -/
private def traceRequests (file trace : String) : IO Unit := do
  let publication ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let rev ← IO.ofExcept (publication.getObjVal? "revision")
  let wire ← IO.ofExcept (rev.getObjVal? "input")
  -- Trace the very same physical texts as the public source decoder.
  -- The model capture below checks the redundant token table as well.
  let wire ← if (wire.getObjVal? "effects").isOk then
      IO.ofExcept (VastitasKernel.ResourceSource.Wire.without wire "effects")
    else pure wire
  let raw ← IO.ofExcept (VastitasKernel.ResourceSource.Wire.decodeFields wire)
  let layout ← IO.ofExcept (VastitasKernel.PhysicalSources.layout wire)
  let r ← IO.ofExcept (VastitasKernel.ExactModelSource.request raw)
  if r.headers.isEmpty && r.calls.isEmpty then
    throw (IO.userError "the program has no exact declaration or realization")
  if raw.root == VastitasKernel.flatPackageId.source then
    throw (IO.userError "a flat program has exact declarations or realizations")
  let sorted (keys : List Nat) := (keys.toArray.qsort (· < ·)).toList
  let keys := (sorted (offsetKeys r.headers), sorted (offsetKeys r.calls))
  let manifests : Std.TreeSet String := .ofList (raw.packages.map (·.id.source))
  IO.FS.withFile trace .write fun out => do
    let mut pending : List (String × List (List String)) := []
    let mut checks := r.checks
    let mut index := 0
    for physical in layout.files do
      if let some name := (String.fromUTF8? physical.path).filter manifests.contains then
        out.putStrLn (Json.mkObj [("manifest", toJson true)]).compress
        pending := (name, [[]]) :: pending
      else
        let (pkg, path :: rest) :: ancestors := pending
          | throw (IO.userError (if raw.root == VastitasKernel.appManifest then
              "a flat program with library files has exact declarations or realizations"
            else "source file lacks a declaring module"))
        let entry := pkg == raw.root && path.isEmpty
        let input := {checks with allowAssembly := entry, fileIndex := index}
        let (scan, external, left) ← IO.ofExcept
          (traceRequestFile (.ofText physical.text physical.offset) physical.text.utf8ByteSize pkg path input keys)
        out.putStrLn (Json.mkObj [("pkg", toJson pkg), ("path", toJson path), ("entry", toJson entry),
          ("external", toJson external), ("before", Json.mkObj (requestTables keys input)),
          ("after", Json.mkObj (requestTables keys left)), ("scan", scan)]).compress
        checks := left
        let next := external.toList ++ rest
        pending := if next.isEmpty then ancestors else (pkg, next) :: ancestors
      index := index + 1
    unless pending.isEmpty do throw (IO.userError "missing declared external module in physical inputs")
    unless checks.headers.isEmpty && checks.calls.isEmpty do
      throw (IO.userError "an exact declaration or realization has no matching physical source")

end ScanTrace

open Lean VastitasKernel VastitasKernel.LLVM

private def step : ExactLibrary.Step → Json
  | .nat n => toJson ["nat", toString n]
  | .int n => toJson ["int", toString n]
  | .apply op refs => Json.arr #[toJson "apply", toJson op.name, toJson refs]
  | .compare sort op left right =>
    Json.arr #[toJson "compare", toJson sort.label, toJson op.tag, toJson left, toJson right]

private def flowOp : ExactFlow.Op → Json
  | .exact s => step s
  | .invoke callee refs => Json.arr #[toJson "invoke", toJson callee, toJson refs]
  | .unit => Json.arr #[toJson "unit"]
  | .transfer s slot src => Json.arr #[toJson "transfer", toJson (ExactFlow.cellName s), toJson slot, toJson src]
  | .boolean b => Json.arr #[toJson "bool",toJson b]
  | .boolNot a => Json.arr #[toJson "not",toJson a]
  | .boolAnd a b => Json.arr #[toJson "and",toJson a,toJson b]
  | .boolOr a b => Json.arr #[toJson "or",toJson a,toJson b]
  | .boolEq a b => Json.arr #[toJson "eq",toJson a,toJson b]
  | .boolNe a b => Json.arr #[toJson "ne",toJson a,toJson b]
  | .real f bits => Json.arr #[toJson "real",toJson (ExactLibrary.Kind.real f).name,toJson (toString bits)]
  | .realOp f op args => Json.arr #[toJson "real_op",toJson (op.name f),toJson args]
  | .realCompare f op a b =>
    Json.arr #[toJson "real_compare",toJson (ExactLibrary.Kind.real f).name,toJson op.tag,toJson a,toJson b]
  -- No certificate covers these calls: the driver refuses the module first, and
  -- the generator has no term for this row.
  | .primitive .. => Json.arr #[toJson "primitive"]
  | .finite n => Json.arr #[toJson "finite",toJson n]
  | .finiteEq a b => Json.arr #[toJson "finite_eq",toJson a,toJson b]
  | .status n => Json.arr #[toJson "status",toJson (toString n)]
  | .finiteNe a b => Json.arr #[toJson "finite_ne",toJson a,toJson b]
  | .lookup table args => Json.arr #[toJson "lookup",toJson table,toJson args]
  | .view a => Json.arr #[toJson "view",toJson a]
  | .option payload step a => Json.arr #[toJson "option",toJson payload.name,toJson step.name,toJson a]
  | .vec element step args => Json.arr #[toJson "vec",toJson element.label,toJson (step.name element),toJson args]
  | .outcome value error step a =>
    Json.arr #[toJson "result",toJson value.name,toJson error.name,toJson step.name,toJson a]
  | .string value => Json.arr #[toJson "string",toJson value]
  | .text step args => Json.arr #[toJson "text",toJson step.name,toJson args]

/-- A word of a storage call: a constant, or the slot of an extent of the run. -/
private def argument : MidIR.StorageEffects.Argument Nat → Json
  | .constant n => toJson n
  | .extent slot => Json.arr #[toJson "extent",toJson slot]

private def edge (e : ExactFlow.Edge) := Json.arr #[toJson e.dest,toJson e.args]

private def flowBlock (b : ExactFlow.Block) := Json.mkObj [
  ("params",toJson (b.params.map ExactLibrary.Kind.name)), ("ops",toJson (b.ops.map flowOp)),
  ("exit",match b.exit with
    | .ret r => Json.arr #[toJson "ret",toJson r]
    | .jump e => Json.arr #[toJson "jump",edge e]
    | .branch r y n => Json.arr #[toJson "branch",toJson r,edge y,edge n]
    | .invoke call y n => Json.arr #[toJson "invoke",toJson call.target.name,
        Json.arr (call.arguments.map argument).toArray,
        toJson call.diagonals,
        toJson (call.places.map fun p => Json.arr #[toJson p.line,toJson p.column,toJson p.function]),edge y,edge n]
    | .fail none => Json.arr #[toJson "fail"]
    | .fail (some .extent) => Json.arr #[toJson "fail",toJson "extent"]
    | .fail (some .guard) => Json.arr #[toJson "fail",toJson "guard"])]

/-- An exported function also has the name of its source function. -/
private def flowFunction (f : ExactFlow.Func) := Json.mkObj ([
  ("result",toJson f.result.name), ("blocks",toJson (f.blocks.map flowBlock))] ++
    (f.exported.map fun name => ("exported",toJson name)).toList)

private def cellObservation (entry : Nat × Storage.Literal) : Json :=
  let slot := toJson entry.1
  match entry.2 with
  | .f32 x => Json.arr #[slot, toJson "f32", toJson x.toNat]
  | .f64 x => Json.arr #[slot, toJson "f64", toJson x.toNat]
  | .complexF32 r i => Json.arr #[slot, toJson "z32", toJson r.toNat, toJson i.toNat]
  | .complexF64 r i => Json.arr #[slot, toJson "z64", toJson r.toNat, toJson i.toNat]

/-- Print independent witness data from the actual linked program. The
driver compares its entire revision and bytes with the public CLI capture. -/
private def captureModel (file triple layout kind : String) : IO Unit := do
  let publication ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let rev ← IO.ofExcept (publication.getObjVal? "revision")
  let wire ← IO.ofExcept (rev.getObjVal? "input")
  let some t := checkTargetText .triple triple.toUTF8.data.toList | throw (IO.userError "invalid target")
  let some l := checkTargetText .dataLayout layout.toUTF8.data.toList | throw (IO.userError "invalid layout")
  let flow := fun requireMain => do
    let (s, revision) ← if (wire.getObjVal? "effects").isOk then do
        let some d := VastitasOracle.FlowCertificate.DependencyCapture.capture wire ⟨t,l⟩ requireMain
          | throw (IO.userError "expected an indexed entry and checked dependency tokens")
        pure (d.subject, d.revision)
      else do
        let some ⟨s,_⟩ := VastitasOracle.FlowCertificate.capture wire ⟨t,l⟩ requireMain
          | throw (IO.userError s!"expected a checked {kind}")
        pure (s, s.revision)
    -- A program returns an integer, and a library has no entry.
    unless s.value.isSome == requireMain do throw (IO.userError s!"expected a checked {kind}")
    return (revision,s.bytes,toJson s.code.entry,s.value,s.code.functions.map flowFunction,
      some (Json.mkObj [("outputs", toJson s.code.outputs),
        ("transfers", toJson (s.transfers.map (List.map cellObservation))),
        ("tables", toJson (s.code.tables.map fun t => [t.dims, t.rows])),
        ("diagonals", toJson (s.code.diagonals.map (·.map UInt64.toNat)))]))
  let (revision,bytes,entry,value,functions,extra) ← match kind with
    | "program" => flow true
    | "library" => flow false
    | _ => throw (IO.userError "unknown graph kind")
  unless revision.compress == rev.compress do throw (IO.userError "different complete function revision")
  let some text := String.fromUTF8? ⟨bytes.toArray⟩ | throw (IO.userError "invalid LLVM bytes")
  let fields := [("oracle",toJson buildSources), ("kind",toJson kind), ("ir",toJson text), ("entry",entry),
    ("value",match value with | some v => toJson (toString v) | none => Json.null),
    ("functions",toJson functions)]
  IO.println (Json.mkObj (fields ++ match extra with
    | some (.obj more) => more.toList
    | _ => [])).compress

/-- Trace each manifest of `manifest trace` pairs, each source text of
`scan text offset trace` quadruples, and the request scans of the proof input
`input` of a `requests trace` pair, into its trace file. -/
private def traceAll (input : Option String) : List String → IO Unit
  | "scan" :: file :: offset :: trace :: rest => do
    let some offset := offset.toNat? | throw (IO.userError "expected a scan offset")
    traceScan file offset trace
    traceAll input rest
  | "requests" :: trace :: rest => do
    let some file := input | throw (IO.userError "request scans need the proof input")
    traceRequests file trace
    traceAll input rest
  | file :: trace :: rest => do traceManifest file trace; traceAll input rest
  | [] => pure ()
  | [_] => throw (IO.userError "expected manifest and trace pairs")

/-- `capture PROOF-INPUT TRIPLE LAYOUT KIND [MANIFEST TRACE | scan TEXT OFFSET TRACE | requests TRACE]...`
prints the captured program with the digest of the oracle's sources, then traces the manifests, scanned texts and
request scans; `trace [MANIFEST TRACE | scan TEXT OFFSET TRACE]...` only
traces manifests and texts. -/
def run : List String → IO Unit
  | "capture" :: file :: triple :: layout :: kind :: manifests => do
    captureModel file triple layout kind
    traceAll (some file) manifests
  | "trace" :: manifests => traceAll none manifests
  | _ => throw (IO.userError "expected capture with a proof input, triple, data layout and graph kind, or trace")

end VastitasOracle.Capture
