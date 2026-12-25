import VastitasKernel.LLVM.ExactFlowProgram
import VastitasKernel.LLVM.StorageProgram
import VastitasKernel.LLVM.ExactFunction
import VastitasKernel.LLVM.CallFunction
import VastitasKernel.LLVM.BinaryFunction
import VastitasKernel.LLVM.BitLimit

set_option autoImplicit false

/-! The protocol checker selects a complete module from the actual checked
Core. Every result retains its source-bound specialization and the equality
for the canonical parser on the exact UTF-8 bytes returned to the driver. -/
namespace VastitasKernel.LLVM.Emission
open Lean ResourceSource

inductive Output (json : Json) (header : TargetHeader) where
  | storage {main : Bool} {req : Wire.CheckedInput json main}
      (a : StorageProgram.Artifact req header) (text : String)
      (parsed : StorageModule.parse text.toUTF8.data.toList = some a.model)
  | program {main : Bool} {req : Wire.CheckedInput json main}
      (a : ExactFlow.Program req header) (text : String)
      (parsed : ExactFlow.parse text.toUTF8.data.toList = some a.model)
  | exactLibrary {req : Wire.CheckedInput json false}
      (a : ExactFunction.Artifact req header) (text : String)
      (parsed : ExactLibrary.parse text.toUTF8.data.toList = some a.model)
  | lookup {req : Wire.CheckedInput json false} {owner}
      (a : UnaryFunction.Artifact req owner header) (text : String)
      (parsed : TableSwitch.parse text.toUTF8.data.toList = some a.image.toModule)
  | binary {req : Wire.CheckedInput json false} {owner}
      (a : BinaryFunction.Artifact req owner header) (text : String)
      (parsed : BinaryTable.parse text.toUTF8.data.toList = some a.image.code)
  | forwarding {req : Wire.CheckedInput json false} {leaf caller}
      (a : CallFunction.Artifact req leaf caller header) (text : String)
      (parsed : ForwardCall.parse text.toUTF8.data.toList = some ⟨a.image.toModule⟩)

def Output.text {json header} : Output json header → String
  | .storage _ s _ | .program _ s _ | .exactLibrary _ s _ | .lookup _ s _ | .binary _ s _ | .forwarding _ s _ => s

/-- Revision carried by the same artifact whose canonical text is published. -/
def Output.revision {json header} : Output json header → Json
  | .storage a .. => a.revision
  | .program a .. => a.linked.exe.revision
  | .exactLibrary a .. => a.linked.exe.revision
  | .lookup a .. => a.linked.exe.revision
  | .binary a .. => a.linked.exe.revision
  | .forwarding a .. => a.linked.exe.revision

def Output.kind {json header} : Output json header → String
  | .storage a .. => if a.model.calls.any (fun c => c.target == .gemm || c.target == .diagonalPair) then "storage-gemm-program" else "storage-program"
  | .program .. => "program"
  | .exactLibrary .. => "boxed-exact-library"
  | .lookup .. => "unary-lookup"
  | .binary .. => "binary-lookup"
  | .forwarding .. => "static-call"

/-- The runtime sources whose symbols the module calls. A program that returns
literals calls none. -/
def Output.runtime {json header} : Output json header → List String
  | .storage a .. => if a.model.calls.any (fun c => c.target == .gemm || c.target == .diagonalPair) then ["storage", "gemm"] else ["storage"]
  | .program a .. => (if a.model.boxed || !a.model.outputs.isEmpty then ["exact"] else []) ++
      (if a.model.outputs.isEmpty then [] else ["output"]) ++ if a.model.primitives.isEmpty then [] else ["primitive"]
  | .exactLibrary .. => ["exact"]
  | .lookup .. | .binary .. | .forwarding .. => []

/-- Whether a function of the module has a backward edge. -/
def Output.loops {json header} : Output json header → Bool
  | .program a .. => a.model.looping
  | _ => false

/-- Reparse a candidate buffer as the specific model in the public output. -/
def Output.Decodes {json header} (o : Output json header) (bytes : List UInt8) : Prop :=
  match o with
  | .storage a .. => StorageModule.parse bytes = some a.model
  | .program a .. => ExactFlow.parse bytes = some a.model
  | .exactLibrary a .. => ExactLibrary.parse bytes = some a.model
  | .lookup a .. => TableSwitch.parse bytes = some a.image.toModule
  | .binary a .. => BinaryTable.parse bytes = some a.image.code
  | .forwarding a .. => ForwardCall.parse bytes = some ⟨a.image.toModule⟩

private theorem sameReadback {α : Type} {parse : List UInt8 → Option α} {m : α}
    {printed published candidate : List UInt8}
    (canonical : ∀ b, parse b = some m → b = printed) (accepted : parse published = some m) :
    parse candidate = some m ↔ candidate = published := by
  constructor
  · exact fun h => (canonical _ h).trans (canonical _ accepted).symm
  · rintro rfl
    exact accepted

/-- Equality with the exact UTF-8 payload handed to the driver is necessary and
sufficient for the candidate to decode to the published model, for every emitter. -/
theorem Output.decodes_iff {json header} (o : Output json header) (bytes : List UInt8) :
    o.Decodes bytes ↔ bytes = o.text.toUTF8.data.toList := by
  match o with
  | .storage _ _ h => exact sameReadback (fun _ p => StorageModule.parse_sound p) h
  | .program _ _ h => exact sameReadback (fun _ p => (ExactFlow.parse_sound p).2) h
  | .exactLibrary _ _ h => exact sameReadback (fun _ p => (ExactLibrary.parse_sound p).2) h
  | .lookup _ _ h => exact sameReadback (fun b => (TableSwitch.parse_iff b _).mp) h
  | .binary _ _ h => exact sameReadback (fun b => (BinaryTable.parse_iff b _).mp) h
  | .forwarding _ _ h => exact sameReadback (fun b => (ForwardCall.parse_iff b _).mp) h

private def checkedText {α : Type} [DecidableEq α] (m : α) (print : α → List UInt8)
    (parse : List UInt8 → Option α) : Option { s : String // parse s.toUTF8.data.toList = some m } := do
  let s ← String.fromUTF8? ⟨(print m).toArray⟩
  if h : parse s.toUTF8.data.toList = some m then return ⟨s,h⟩ else none

private def app {json main} (req : Wire.CheckedInput json main) (header : TargetHeader) :
    Option (Output json header) :=
  if req.input.entry.isSome then do
    let a ← StorageProgram.compile req header
    let s ← a.model.render
    if parsed : StorageModule.parse s.toUTF8.data.toList = some a.model then
      return .storage a s parsed
    else none
  else do
    let a ← ExactFlow.compile req header
    let ⟨s, parsed⟩ ← checkedText a.model ExactFlow.Code.print ExactFlow.parse
    return .program a s parsed

private def library {json} (req : Wire.CheckedInput json false) (header : TargetHeader) :
    Option (Output json header) := do
  -- The emitters of a library publish every callable of the root package, and
  -- a resource function is one of them.
  guard req.checked.lowered.functions.isEmpty
  match (UnaryFunction.checkedCore req).functions with
  | [f] =>
    if f.returnType matches .pure .int | .pure .nat | .pure .bool | .pure (.pair _) then
      let a ← ExactFunction.compile req header
      let ⟨s,parsed⟩ ← checkedText a.model ExactLibrary.Code.print ExactLibrary.parse
      return .exactLibrary a s parsed
    if f.parameters.length == 2 then
      let a ← BinaryFunction.compile req ⟨f.definition⟩ header
      let ⟨s, parsed⟩ ← checkedText a.image.code BinaryTable.print BinaryTable.parse
      return .binary a s parsed
    let a ← UnaryFunction.compile req ⟨f.definition⟩ header
    let ⟨s, parsed⟩ ← checkedText a.image.toModule TableSwitch.print TableSwitch.parse
    return .lookup a s parsed
  | [leaf, caller] =>
    let a ← CallFunction.compile req ⟨leaf.definition⟩ ⟨caller.definition⟩ header
    let ⟨s, parsed⟩ ← checkedText ⟨a.image.toModule⟩ ForwardCall.print ForwardCall.parse
    return .forwarding a s parsed
  | _ => none

/-- Both MidIR phases of the checked module behind a preview output: the
optimization module from the checked lowering and the execution module that
the emitter translated. -/
def Output.midir {json : Json} {header : TargetHeader} :
    Output json header → MidIR.Module .optimization × MidIR.Module .execution
  | .storage a .. => (a.optimized, a.executed)
  | .program a .. => (a.linked.opt, a.linked.exe)
  | .exactLibrary a .. => (a.linked.opt, a.linked.exe)
  | .lookup a .. => (a.linked.opt, a.linked.exe)
  | .binary a .. => (a.linked.opt, a.linked.exe)
  | .forwarding a .. => (a.linked.opt, a.linked.exe)

private def unsupported (detail : String) : Diagnostic :=
  {code := "E_UNSUPPORTED", message := "checked module is outside the supported LLVM subset: " ++ detail}

private def limit (detail : String) : Diagnostic :=
  {code := "E_LIMIT", message := "LLVM build limit exceeded: " ++ detail}

/-- Diagnose a request without a program. This path never publishes an artifact or substitutes for a checked stage. -/
private def refusal {json} (req : Wire.CheckedInput json true) (header : TargetHeader) :
    Diagnostic := Id.run do
  if req.input.entry.isSome then
    if let some bits := StorageProgram.terminalLimit? req then
      return limit s!"at most {bits} bits for this folded storage result"
    if let some a := StorageProgram.compile req header then
      if a.model.render.isNone then return limit s!"at most {StorageModule.byteLimit} bytes of static storage LLVM"
    return unsupported "resource entry has no static storage translation"
  let some linked := MidIR.PackageLink.executable req true
    | return unsupported "cannot lower the checked entry and its retained definitions to pure LLVM functions"
  let m := linked.exe
  let core := MidIR.PackageLink.core req
  let source := req.input.pureProgram.source
  let costLimit := BitLimit.locateExpansion source core true
    (limit s!"at most {Limits.elaborationWork} expanded Core work units (including repeated calls)")
  if let some model := ExactFlow.translate m header linked.outputs then
    let size := limit s!"at most {ExactLibrary.maxBytes} bytes of boxed LLVM"
    if model.looping && model.primitives.isEmpty && model.exhausted then
      return if model.print.length > ExactLibrary.maxBytes then size else unsupported "the loop failed validation"
    if (FiniteCost.entryWith true core).isNone then return costLimit
    match model.evaluate with
    | .error .work =>
      return BitLimit.locateWork source core model (m.functions.map (·.coreId))
        (limit s!"at most {ExactFlow.maxWork} execution work units (blocks, arguments, instructions and the work of primitive calls)")
    | .error .bits =>
      return BitLimit.locate source core
        (limit s!"at most {ExactFlow.maxBits} bits per executed integer or pair component")
    | .ok _ =>
      if model.print.length > ExactLibrary.maxBytes then return size
    | .error .invalid => pure ()
    return unsupported "the exact entry failed validation"
  if let some why := ExactFlow.sizeFailure? m linked.outputs then return limit why
  if (ExactFlow.usedPrimitives m).any (·.binding.erasedCall?.isNone) then
    return unsupported "an indexed primitive has no runtime call"
  let table := ExactFlow.Table.of m
  for f in m.functions do
    for b in f.blocks do
      for op in b.ops do
        if (ExactFlow.translateOp op.code (op.args.map (·.slot)) table).isNone then
          return unsupported s!"operation {op.code.tag} in function {f.coreId}"
  return unsupported "the checked functions have no boxed translation"

private def supported {α : Type} (o : Option α) (reason : Unit → Diagnostic) : Except Diagnostic α :=
  match o with
  | some result => .ok result
  | none => .error (reason ())

/-- Look only in the root module of the root package. A dependency or a
nested module may publish a function named main without making the root an executable. -/
def declaresEntry (p : ResourceSource.Program) : Bool :=
  p.packages.any fun pkg => pkg.id.source == p.root && pkg.modules.any fun m =>
    m.pureModule.module.path.isEmpty && (m.pureModule.functions.any (·.name == "main") ||
      m.functions.any (·.name == "main"))

private def checkInput {json : Json} {p : ResourceSource.Program} (decoded : Wire.program json = .ok p)
    (header : TargetHeader) (requireExecutable : Bool) : Except Diagnostic (Output json header) := do
  if declaresEntry p then
    let req ← Wire.checkDecoded decoded true
    return ← supported (app req header) (fun _ => refusal req header)
  let req ← Wire.checkDecoded decoded false
  if requireExecutable then throw {code := "E_MAIN", message := "entry point must have signature fn main() -> Int"}
  supported (library req header) (fun _ => unsupported "expected an exact function, a finite table lookup or a static forwarder")

def check (json : Json) (header : TargetHeader) (requireExecutable : Bool) : Except Diagnostic (Output json header) :=
  match decoded : Wire.program json with
  | .error message => .error {code := "E_PROTOCOL", message}
  | .ok _ => checkInput decoded header requireExecutable

private theorem check_of_decoded {json : Json} {p : ResourceSource.Program} (decoded : Wire.program json = .ok p)
    (header : TargetHeader) (requireExecutable : Bool) :
    check json header requireExecutable = checkInput decoded header requireExecutable := by
  unfold check
  split
  · rename_i _ h
    simp [decoded] at h
  · rename_i _ h
    cases Except.ok.inj (h.symm.trans decoded)
    rfl

/-- The program of an accepted pure executable request is the public result,
with the UTF-8 string accepted by its parser. This proof applies to the current
wire result without reducing a concrete program's manifest, Core or revision. -/
theorem check_program {json : Json} {header : TargetHeader} {req : Wire.CheckedInput json true}
    {requireExecutable : Bool} (accepted : Wire.check json true = .ok req) (declared : declaresEntry req.input = true)
    (pureEntry : req.input.entry.isSome = false)
    (a : ExactFlow.Program req header) (compiled : ExactFlow.compile req header = some a)
    (text : String) (parsed : ExactFlow.parse text.toUTF8.data.toList = some a.model) :
    check json header requireExecutable = .ok (.program a text parsed) := by
  have rendered : String.fromUTF8? ⟨a.model.print.toArray⟩ = some text := by
    rw [← (ExactFlow.parse_sound parsed).2]
    change String.fromUTF8? text.toByteArray = some text
    simp [String.fromUTF8?, text.isValidUTF8]
    rfl
  have parseBytes : ExactFlow.parse text.toByteArray.data.toList = some a.model := parsed
  rw [Wire.check_of_decoded req.decoded] at accepted
  rw [check_of_decoded req.decoded]
  simp [checkInput, declared, accepted, app, pureEntry, compiled, checkedText, rendered, parseBytes, supported,
    bind, Except.bind, Option.bind]

/-- Both commands apply the executable entry rule before considering any LLVM
profile. This covers diagnostics as well as a successful source-bound output. -/
theorem check_build_entry {json : Json} {p : ResourceSource.Program} (decoded : Wire.program json = .ok p)
    (entry : declaresEntry p = true) (header : TargetHeader) :
    check json header false = check json header true := by
  rw [check_of_decoded decoded, check_of_decoded decoded]
  simp [checkInput, entry]

/-- A successful executable build can be replayed by the public check action. -/
theorem check_of_build {json : Json} {header : TargetHeader} {o : Output json header}
    (built : check json header true = .ok o) : check json header false = .ok o := by
  unfold check at built
  split at built
  · contradiction
  · rename_i input decoded
    cases entry : declaresEntry input with
    | true => exact (check_build_entry decoded entry header).trans (by rwa [check_of_decoded decoded])
    | false =>
      simp [checkInput, entry, bind, Except.bind] at built
      split at built <;> contradiction

end VastitasKernel.LLVM.Emission
