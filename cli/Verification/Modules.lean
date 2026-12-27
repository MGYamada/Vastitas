import cli.Verification.Program

/-! The files of a verification in its private directory: the copies that the
capture worker traces, and the generated modules in batches, one Lean process
for each. -/
namespace Vastitas.Host.Verification

/-- Consecutive modules that one Lean process elaborates. The generators bound
the size of a module, so a batch stays bounded. The process imports the oracle
once for the whole batch. -/
def modulesPerWorker := 4

/-- One Lean module with the text of `modules` in order. Its header has their
imports from outside the batch once each. `merged` maps a module of an earlier
batch to this batch. Each text follows in a section of its own, which ends its
options, `open`s and local attributes. -/
def batchSource (modules : Array Module) (merged : Std.HashMap String String) : String := Id.run do
  let word := "import ".toUTF8
  let mut imports := #[]
  let mut bodies := ""
  for (_,text) in modules do
    let b := text.toUTF8
    let mut start := 0
    while b.extract start (start + word.size) == word do
      let stop := Json.lineFeed b start
      let target := String.fromUTF8! (b.extract (start + word.size) stop)
      start := min (stop + 1) b.size
      if modules.any (·.1 == target) then continue
      let target := merged.getD target target
      unless imports.contains target do imports := imports.push target
    let body := String.fromUTF8! (b.extract start b.size)
    bodies := bodies ++ "section\n" ++ body ++
      (if body.isEmpty || body.back == '\n' then "" else "\n") ++ "end\n"
  return String.join (imports.toList.map (s!"import {·}\n")) ++ bodies

/-- The batches of the modules so far. A batch has the name of its last
module. -/
structure Batches where
  pending : Array Module := #[]
  merged : Std.HashMap String String := {}
  names : Array String := #[]

/-- Complete the pending batch, if it has a module. -/
def Batches.flush (b : Batches) : Batches × Option Module :=
  match b.pending.back? with
  | none => (b, none)
  | some (name,_) => ({
      merged := b.pending.foldl (fun m (member,_) => m.insert member name) b.merged
      names := b.names.push name }, some (name, batchSource b.pending b.merged))

def Batches.push (b : Batches) (module : Module) : Batches × Option Module :=
  let b := { b with pending := b.pending.push module }
  if b.pending.size < modulesPerWorker then (b, none) else b.flush

/-- The publication whose proof the directory `work` holds. -/
def publication (work : Path) : IO Json := do
  let path := join work "proof-input.json"
  let reading := fun _ : Unit => "cannot read the proof input"
  let fd ← context (Files.openInput path) reading
  let size := (← context (stat path) reading).size.toNat
  let bytes ← try context (Files.readUpTo fd size) reading finally Process.close fd
  IO.ofExcept (Json.parseRange bytes 0 bytes.size)

private def sourcesOf (publication : Json) (package : Bool) : Gen Sources := do
  let wire ← (← publication.field "revision").field "input"
  Sources.of (← PhysicalInputs.of wire) package (hasRequest wire)

/-- A file that the capture worker traces: its number from 1, its size and its
arguments for the worker. -/
structure Traced where
  number : Nat
  size : Nat
  arguments : Array String
  deriving Inhabited

/-- What a proof covers: the number of physical inputs, whether the program has
a request, and the files with a trace. -/
structure ProofInputs where
  physical : Nat
  request : Bool
  traced : Array Traced

/-- Check that the certified fragment covers the program, and copy each
package manifest and each scanned text to `work`. -/
def proofInputs (work : Path) (publication : Json) (package : Bool) : IO ProofInputs := do
  let sources ← IO.ofExcept do
    let sources ← sourcesOf publication package
    checkDeclarations (← (← publication.field "revision").field "input")
    return sources
  let mut traced := #[]
  for (file,i) in sources.files.zipIdx do
    let row := i + 1
    let arguments ← if sources.manifests[i]!.isSome then
        pure #[s!"manifest{row}.toml", s!"manifest{row}.jsonl"]
      else if sources.scanned i then
        pure #["scan", s!"scan{row}.txt", toString file.offset, s!"scan{row}.jsonl"]
      else continue
    let copy := if sources.manifests[i]!.isSome then arguments[0]! else arguments[1]!
    context (Files.writeNew (join work copy) file.text.toUTF8) fun _ => s!"cannot write {copy}"
    traced := traced.push ⟨row, file.text.utf8ByteSize, arguments⟩
  return ⟨sources.files.size, sources.request, traced⟩

/-- A generated proof: the batches in their order, and the module and the roots
of the authority. The last batch holds the module, and `Certificate.lean` has
the theorem. -/
structure Proof where
  batches : Array String
  module : String
  roots : Array String

/-- DependencyCapture.subject binds the original physical source table.
The public revision and the capture worker also retain the redundant
token rows. No projected or substitute source text enters the proof. -/
def sourceRevision (revision : Json) : Gen Json := do
  let wire ← revision.field "input"
  unless (wire.get? "effects").isSome do return revision
  let .obj fields := wire | throw "invalid source input"
  let decoded := Json.obj (fields.filter (·.1 != "effects"))
  let .obj rows := revision | throw "invalid revision"
  return .obj (rows.map fun (k,v) => (k, if k == "input" then decoded else v))

/-- Write the modules of the certificate for the captured `model` to `work`. -/
def proofModules (work : Path) (publication model : Json) (triple layout : String)
    (package : Bool) : IO Proof := do
  let batches ← IO.mkRef ({} : Batches)
  let save := fun ((name,text) : Module) => do
    checkInterrupt
    context (Files.writeNew (join work s!"{name}.lean") text.toUTF8) fun _ =>
      s!"cannot write {name}.lean"
  let write := fun module => do
    if let some batch ← batches.modifyGet fun b => let (b,batch) := b.push module; (batch,b) then
      save batch
  let sources ← IO.ofExcept (sourcesOf publication package)
  let stage ← IO.ofExcept do
    let revision ← sourceRevision (← publication.field "revision")
    let ir ← (← publication.field "llvm").strField "ir"
    return (← declarationModules (← revision.field "input")) ++
      (← authorityModules revision model triple layout ir sources.toPhysicalInputs sources.texts) ++
      (← helperModules model)
  for module in stage do write module
  let trace := fun name what => Trace.ofFile what (join work s!"{name}.jsonl")
  discard <| ((programModules sources).run { model := lastModule, trace, write }).run lastModule
  if let some batch ← batches.modifyGet fun b => let (b,batch) := b.flush; (batch,b) then save batch
  let names := (← batches.get).names
  let last := names.back!
  save ("Certificate", certificate s!"⟨publicSource, {stageProof}⟩" last "sourceObligation")
  return ⟨names, last, authorityRoots⟩

end Vastitas.Host.Verification
