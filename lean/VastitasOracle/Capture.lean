import VastitasOracle.BoxedCertificate
import VastitasOracle.FlowCertificate
import VastitasOracle.FiniteCertificate
import VastitasOracle.StorageCertificate
import VastitasOracle.EntryCertificate
import VastitasOracle.DispatchCertificate
import VastitasOracle.LibraryCertificate
import VastitasOracle.ForwardCertificate
import VastitasOracle.LookupCertificate
import VastitasOracle.BinaryCertificate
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
          | throw (IO.userError "source file lacks a declaring module")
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
open VastitasOracle.BoxedCertificate

private def instruction : ExactProgram.Instruction → Json
  | .primitive (.nat n) => toJson ["nat", toString n]
  | .primitive (.int n) => toJson ["int", toString n]
  | .primitive (.apply op refs) => Json.arr #[toJson "apply", toJson op.name, toJson refs]
  | .primitive (.compare sort op left right) =>
    Json.arr #[toJson "compare", toJson sort.label, toJson op.tag, toJson left, toJson right]
  | .invoke callee refs => Json.arr #[toJson "invoke", toJson callee, toJson refs]

private def body (f : ExactProgram.Function) := Json.mkObj [
  ("params", toJson (f.params.map ExactLibrary.Kind.name)), ("result", toJson f.output.name),
  ("ops", toJson (f.ops.map instruction)), ("slot", toJson f.result)]

private def flowOp : ExactFlow.Op → Json
  | .exact s => instruction (.primitive s)
  | .invoke i args => instruction (.invoke i args)
  | .unit => Json.arr #[toJson "unit"]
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

private def edge (e : ExactFlow.Edge) := Json.arr #[toJson e.dest,toJson e.args]

private def flowBlock (b : ExactFlow.Block) := Json.mkObj [
  ("params",toJson (b.params.map ExactLibrary.Kind.name)), ("ops",toJson (b.ops.map flowOp)),
  ("exit",match b.exit with
    | .ret r => Json.arr #[toJson "ret",toJson r]
    | .jump e => Json.arr #[toJson "jump",edge e]
    | .branch r y n => Json.arr #[toJson "branch",toJson r,edge y,edge n])]

private def flowFunction (f : ExactFlow.Func) := Json.mkObj [
  ("result",toJson f.result.name), ("blocks",toJson (f.blocks.map flowBlock))]

section FiniteModel
open VastitasKernel.LLVM.FiniteModule

private def width : Width → Json | .bit => toJson "bit" | .word => toJson "word"

private def operand : Operand → Json
  | .reg n => Json.arr #[toJson "reg", toJson n]
  | .literal n => Json.arr #[toJson "lit", toJson n.toNat]

private def finiteInstr : Instr → Json
  | .binary d k t a b =>
    let op := match k with | .band => "and" | .bor => "or" | .add => "add" | .mul => "mul"
    Json.arr #[toJson "binary", toJson d, toJson op, width t, operand a, operand b]
  | .compare d k t a b =>
    let p := match k with | .eq => "eq" | .ne => "ne" | .ult => "ult"
    Json.arr #[toJson "compare", toJson d, toJson p, width t, operand a, operand b]
  | .call d t callee args =>
    Json.arr #[toJson "call", toJson d, width t, toJson callee,
      Json.arr (args.map fun a => Json.arr #[width a.ty, operand a.value]).toArray]
  | .phi d t xs =>
    Json.arr #[toJson "phi", toJson d, width t,
      Json.arr (xs.map fun (v, l) => Json.arr #[operand v, toJson l]).toArray]

private def finiteExit : Exit → Json
  | .ret a => Json.arr #[toJson "ret", width a.ty, operand a.value]
  | .jump l => Json.arr #[toJson "jump", toJson l]
  | .branch c y n => Json.arr #[toJson "branch", operand c, toJson y, toJson n]
  | .switch v miss cases =>
    Json.arr #[toJson "switch", operand v, toJson miss,
      Json.arr (cases.map fun (k, l) => Json.arr #[toJson k.toNat, toJson l]).toArray]

private def finiteFunction (f : Func) := Json.mkObj [
  ("name", toJson f.name), ("internal", toJson f.internal), ("result", width f.result),
  ("params", Json.arr (f.params.map fun (t, n) => Json.arr #[width t, toJson n]).toArray),
  ("blocks", Json.arr (f.blocks.map fun b => Json.mkObj [("label", toJson b.label),
    ("ops", Json.arr (b.ops.map finiteInstr).toArray), ("exit", finiteExit b.exit)]).toArray)]

end FiniteModel

section StorageModel
open VastitasKernel.MidIR.StorageEffects

/-- One step of a storage module: a call with its words and coefficient
tables, a constant branch, or a jump. -/
private def storageStep : Op → Json
  | .call c => Json.arr #[toJson "call", toJson c.target.name, toJson c.arguments,
    Json.arr (c.diagonals.map fun d => Json.arr #[toJson d.uniform, toJson (d.entries.map UInt64.toNat)]).toArray]
  | .branch condition target => Json.arr #[toJson "branch", toJson condition, toJson target]
  | .jump target => Json.arr #[toJson "jump", toJson target]

end StorageModel

/-- The body of a selected or sibling Bool method. -/
private def dispatchBody : VastitasKernel.LLVM.DispatchBool.Body → Json
  | .argument => toJson "argument"
  | .constant b => toJson b

/-- Print independent witness data from the actual linked program. The
driver compares its entire revision and bytes with the public CLI capture. -/
private def captureModel (file triple layout kind : String) : IO Unit := do
  let publication ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let rev ← IO.ofExcept (publication.getObjVal? "revision")
  let wire ← IO.ofExcept (rev.getObjVal? "input")
  let some t := checkTargetText .triple triple.toUTF8.data.toList | throw (IO.userError "invalid target")
  let some l := checkTargetText .dataLayout layout.toUTF8.data.toList | throw (IO.userError "invalid layout")
  let (revision,bytes,entry,value,functions,extra) ← match kind with
    | "flow" => do
      let some ⟨s,_⟩ := VastitasOracle.FlowCertificate.capture wire ⟨t,l⟩ true
        | throw (IO.userError "expected a checked control-flow program")
      pure (s.revision,s.bytes,s.code.entry,some s.value,s.code.functions.map flowFunction,
        some (Json.mkObj [("outputs", toJson s.code.outputs),
          ("tables", toJson (s.code.tables.map fun t => [t.dims, t.rows]))]))
    | "finite" => do
      let some ⟨s,_⟩ := VastitasOracle.FiniteCertificate.capture wire ⟨t,l⟩ true
        | throw (IO.userError "expected a checked finite program")
      let entry := (s.code.functions.findIdx? (·.name == "main")).getD s.code.functions.length
      pure (s.revision,s.bytes,entry,some s.value,s.code.functions.toArray.map finiteFunction,none)
    | "storage" => do
      let some ⟨s,_⟩ := VastitasOracle.StorageCertificate.capture wire ⟨t,l⟩ true
        | throw (IO.userError "expected a checked storage program")
      pure (s.revision,s.bytes,0,some s.value,#[],
        some (Json.mkObj [("steps", Json.arr (s.code.steps.map storageStep).toArray),
          ("status", toJson s.code.status.toNat)]))
    | "entry" => do
      let some ⟨s,_⟩ := VastitasOracle.EntryCertificate.capture wire ⟨t,l⟩ true
        | throw (IO.userError "expected a checked exit-status entry")
      pure (s.revision,s.bytes,0,some s.value,#[toJson "main"],
        some (Json.mkObj [("status", toJson s.code.status.toNat)]))
    | "dispatch" => do
      let some ⟨s,_⟩ := VastitasOracle.DispatchCertificate.capture wire ⟨t,l⟩ true
        | throw (IO.userError "expected a checked Bool dispatch")
      let c := s.code
      pure (s.revision,s.bytes,0,some s.value,
        #[toJson "main", toJson "vq_selected"] ++ (List.range c.siblings.length).toArray.map
          (fun i => toJson ("vq_method" ++ String.ofList ([i / 4096, (i / 256) % 16, (i / 16) % 16, i % 16].map
            fun d => Char.ofNat (VastitasKernel.LLVM.Bytes.hexDigit d).toNat))),
        some (Json.mkObj [("public", toJson c.selectedPublic), ("selected", dispatchBody c.selected),
          ("siblings", Json.arr (c.siblings.map dispatchBody).toArray), ("argument", toJson c.argument),
          ("yes", toJson c.yes.toNat), ("no", toJson c.no.toNat)]))
    | "library" => do
      -- A library has no entry and no integer result.
      let some ⟨s,_⟩ := VastitasOracle.LibraryCertificate.capture wire ⟨t,l⟩
        | throw (IO.userError "expected a checked boxed exact library")
      let c := s.code
      pure (s.revision,s.bytes,0,none,#[toJson "vq_exact"],
        some (Json.mkObj [("params", toJson (c.params.map ExactLibrary.Kind.name)),
          ("result", toJson c.resultType.name), ("steps", toJson (c.steps.map (instruction ∘ .primitive))),
          ("slot", toJson c.result)]))
    | "forward" => do
      let some ⟨s,_⟩ := VastitasOracle.ForwardCertificate.capture wire ⟨t,l⟩
        | throw (IO.userError "expected a checked static forwarding call")
      pure (s.revision,s.bytes,0,none,#[toJson "vq_lookup", toJson "vq_forward"],
        some (Json.mkObj [("outputs", toJson (s.code.lookup.outputs.map (·.val)))]))
    | "lookup" => do
      let some ⟨s,_⟩ := VastitasOracle.LookupCertificate.capture wire ⟨t,l⟩
        | throw (IO.userError "expected a checked unary table lookup")
      pure (s.revision,s.bytes,0,none,#[toJson "vq_lookup"],
        some (Json.mkObj [("outputs", toJson (s.code.outputs.map (·.val)))]))
    | "binary" => do
      let some ⟨s,_⟩ := VastitasOracle.BinaryCertificate.capture wire ⟨t,l⟩
        | throw (IO.userError "expected a checked binary table lookup")
      let c := s.code
      pure (s.revision,s.bytes,0,none,#[toJson "vq_lookup2"],
        some (Json.mkObj [("height", toJson c.height.val), ("width", toJson c.width.val),
          ("outputs", toJson (c.outputs.map (·.val))), ("swapped", toJson c.swapped)]))
    | "program" => do
      let some ⟨s,_⟩ := capture wire ⟨t,l⟩ true | throw (IO.userError "expected a checked boxed program")
      pure (s.revision,s.bytes,s.code.entry,some s.value,s.code.functions.map body,none)
    | _ => throw (IO.userError "unknown graph kind")
  unless revision.compress == rev.compress do throw (IO.userError "different complete function revision")
  let some text := String.fromUTF8? ⟨bytes.toArray⟩ | throw (IO.userError "invalid LLVM bytes")
  let fields := [("oracle",toJson oracle_source_digest%), ("kind",toJson kind), ("ir",toJson text), ("entry",toJson entry),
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
