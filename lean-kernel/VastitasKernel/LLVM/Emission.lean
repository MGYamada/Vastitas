import VastitasKernel.LLVM.ExactFlowProgram
import VastitasKernel.LLVM.BitLimit

set_option autoImplicit false

/-! The protocol checker selects a complete module from the actual checked
Core. Every result retains its source-bound specialization and the equality
for the canonical parser on the exact UTF-8 bytes returned to the driver. -/
namespace VastitasKernel.LLVM.Emission
open Lean ResourceSource

inductive Output (json : Json) (header : TargetHeader) where
  | program {main : Bool} {req : Wire.CheckedInput json main}
      (a : ExactFlow.Program req header) (text : String)
      (parsed : ExactFlow.parse text.toUTF8.data.toList = some a.model)
  | library {req : Wire.CheckedInput json false}
      (a : ExactFlow.Library req header) (text : String)
      (parsed : ExactFlow.parse text.toUTF8.data.toList = some a.model)

def Output.text {json header} : Output json header → String
  | .program _ s _ | .library _ s _ => s

/-- Revision carried by the same artifact whose canonical text is published. -/
def Output.revision {json header} : Output json header → Json
  | .program a .. => a.exe.revision
  | .library a .. => a.exe.revision

def Output.kind {json header} : Output json header → String
  | .program .. => "program"
  | .library .. => "library"

/-- The runtime sources whose symbols a module calls. A module of finite values
and registers calls none. -/
private def runtimeOf (c : ExactFlow.Code) : List String :=
  let calls := c.storageCalls.map (·.target)
  (if c.boxed || !c.outputs.isEmpty then ["exact"] else []) ++
    (if c.outputs.isEmpty then [] else ["output"]) ++ (if c.primitives.isEmpty then [] else ["primitive"]) ++
    (if c.effects then ["storage"] else []) ++
    if calls.any (fun callee => callee == .gemm || callee == .diagonalPair) then ["gemm"] else []

/-- The runtime sources whose symbols the module calls. -/
def Output.runtime {json header} : Output json header → List String
  | .program a .. => runtimeOf a.model
  | .library a .. => runtimeOf a.model

/-- A program without a storage effect links neither the storage runtime nor
the runtime of the matrix products. -/
theorem runtime_without_storage {json header} {main : Bool} {req : Wire.CheckedInput json main}
    (a : ExactFlow.Program req header) (text : String) (parsed : ExactFlow.parse text.toUTF8.data.toList = some a.model)
    (effects : a.model.effects = false) (calls : a.model.storageCalls = []) :
    "storage" ∉ (Output.program a text parsed).runtime ∧ "gemm" ∉ (Output.program a text parsed).runtime := by
  simp only [Output.runtime, runtimeOf, effects, calls]
  constructor <;> (repeat' split) <;> simp_all

/-- The public functions of a library without a symbol. -/
def Output.omitted {json header} : Output json header → List String
  | .program .. => []
  | .library (req := req) a .. => ExactFlow.unexported req (ExactFlow.exportNames req a.exe)

/-- Concrete families outside the closure of the entry. Report source
paths, never the path to a package on the build host. -/
def Output.unreachable {json header} : Output json header → List String
  | .program a .. => a.linked.omitted.filterMap fun
    | .unreachable owner => some owner.qualified
    | _ => none
  | .library .. => []

/-- Original Core symbol at each local address of the pure link. -/
def Output.originals {json header} : Output json header → Array Nat
  | .program a .. => a.linked.originals
  | .library a .. => a.linked.originals

/-- Whether a function of the module has a backward edge. -/
def Output.loops {json header} : Output json header → Bool
  | .program a .. => a.model.looping
  | .library a .. => a.model.looping

/-- Whether the entry of the module stops at a guard of storage with run-time
extents. Such a program has no value. -/
def Output.stops {json header} : Output json header → Bool
  | .program a .. => match a.run with
    | .stopped _ => true
    | .evaluated _ | .exhausted _ => false
    | .exchanged r => r.stages.log.inputs.isEmpty && r.value.isNone
  | .library .. => false

/-- A run with host-supplied numerical cells is checked relative to
those values. It does not have a closed integer certificate. -/
def Output.externalCells {json header} : Output json header → Bool
  | .program a .. => match a.run with
    | .exchanged r => !r.stages.log.inputs.isEmpty
    | _ => false
  | .library .. => false

/-- Reparse a candidate buffer as the specific model in the public output. -/
def Output.Decodes {json header} (o : Output json header) (bytes : List UInt8) : Prop :=
  match o with
  | .program a .. => ExactFlow.parse bytes = some a.model
  | .library a .. => ExactFlow.parse bytes = some a.model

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
  | .program _ _ h => exact sameReadback (fun _ p => (ExactFlow.parse_sound p).2) h
  | .library _ _ h => exact sameReadback (fun _ p => (ExactFlow.parse_sound p).2) h

private def checkedText {α : Type} [DecidableEq α] (m : α) (print : α → List UInt8)
    (parse : List UInt8 → Option α) : Option { s : String // parse s.toUTF8.data.toList = some m } := do
  let s ← String.fromUTF8? ⟨(print m).toArray⟩
  if h : parse s.toUTF8.data.toList = some m then return ⟨s,h⟩ else none

private def app {json main} (req : Wire.CheckedInput json main) (header : TargetHeader) :
    Option (Output json header) := do
  let a ← ExactFlow.compile req header
  let ⟨s, parsed⟩ ← checkedText a.model ExactFlow.Code.print ExactFlow.parse
  return .program a s parsed

private def library {json} (req : Wire.CheckedInput json false) (header : TargetHeader) :
    Option (Output json header) := do
  let a ← ExactFlow.library req header
  let ⟨s, parsed⟩ ← checkedText a.model ExactFlow.Code.print ExactFlow.parse
  return .library a s parsed

/-- Both MidIR phases of the checked module behind a preview output: the
optimization module from the checked lowering and the execution module that
the emitter translated. -/
def Output.midir {json : Json} {header : TargetHeader} :
    Output json header → MidIR.Module .optimization × MidIR.Module .execution
  | .program a .. => (a.opt, a.exe)
  | .library a .. => (a.opt, a.exe)

private def unsupported (detail : String) : Diagnostic :=
  {code := "E_UNSUPPORTED", message := "checked module is outside the supported LLVM subset: " ++ detail}

private def limit (detail : String) : Diagnostic :=
  {code := "E_LIMIT", message := "LLVM build limit exceeded: " ++ detail}

/-- Why the functions of a linked request have no module. -/
private def untranslated (m : MidIR.Module .execution) (outputs : Array (Nat × Option String)) : Diagnostic := Id.run do
  if let some why := ExactFlow.sizeFailure? m outputs then return limit why
  if (ExactFlow.usedPrimitives m).any (·.binding.erasedCall?.isNone) then
    return unsupported "an indexed primitive has no runtime call"
  let table := ExactFlow.Table.of m
  for f in m.functions do
    for b in f.blocks do
      for op in b.ops do
        if (ExactFlow.translateOp op.code (op.args.map (·.slot)) table).isNone then
          return unsupported s!"operation {op.code.tag} in function {f.coreId}"
  return unsupported "the checked functions have no boxed translation"

private def sizeLimit : Diagnostic := limit s!"at most {ExactLibrary.maxBytes} bytes of boxed LLVM"

/-- Diagnose a request without a program. This path never publishes an artifact or substitutes for a checked stage. -/
private def refusal {json} (req : Wire.CheckedInput json true) (header : TargetHeader) :
    Diagnostic := Id.run do
  if req.checked.observations.length > 4096 then return limit "at most 4096 output descriptors"
  let some linked := MidIR.PackageLink.link req true
    | return unsupported "cannot lower the checked entry and its retained definitions to LLVM functions"
  let some assembled := ExactFlow.withResources linked
    | return unsupported "the schedule of the resource entry has no translation"
  let m := assembled.exe
  let core := MidIR.PackageLink.core req
  let source := req.input.pureProgram.source
  let costLimit := BitLimit.locateExpansion source core true
    (limit s!"at most {Limits.elaborationWork} expanded Core work units (including repeated calls)")
  let some model := ExactFlow.translate m header linked.outputs | return untranslated m linked.outputs
  if assembled.cost.isNone then return costLimit
  if model.looping && model.exhausted && WorkLimit.canDefer model then
    return if model.print.length > ExactLibrary.maxBytes then sizeLimit else unsupported "the loop failed validation"
  match model.evaluate with
  | .error .work =>
    return BitLimit.locateWork source core model linked.originals
      (limit s!"at most {ExactFlow.maxWork} execution work units (blocks, arguments, instructions and the work of primitive calls)")
  | .error .bits =>
    return BitLimit.locate source core
      (limit s!"at most {ExactFlow.maxBits} bits per executed integer or pair component")
  | .ok _ =>
    if model.print.length > ExactLibrary.maxBytes then return sizeLimit
  | .error .invalid | .error .stopped => pure ()
  return unsupported "the exact entry failed validation"

/-- Diagnose a request without a library. -/
private def libraryRefusal {json} (req : Wire.CheckedInput json false) (header : TargetHeader) : Diagnostic := Id.run do
  let some linked := MidIR.PackageLink.link req true
    | return unsupported "cannot lower the checked functions of the library to pure LLVM functions"
  let some model := ExactFlow.translate linked.exe header linked.outputs (ExactFlow.exportNames req linked.exe)
    | return untranslated linked.exe linked.outputs
  if model.print.length > ExactLibrary.maxBytes then return sizeLimit
  return unsupported "the functions of the library failed validation"

private def supported {α : Type} (o : Option α) (reason : Unit → Diagnostic) : Except Diagnostic α :=
  match o with
  | some result => .ok result
  | none => .error (reason ())

abbrev declaresEntry := ResourceSource.Program.declaresEntry

/-- The backend takes the checked program, including its entry rule.
No consumer decodes the wire or performs another source audit here. -/
def emit {json : Json} {main : Bool} (req : Wire.CheckedInput json main)
    (header : TargetHeader) (requireExecutable : Bool) : Except Diagnostic (Output json header) :=
  match main with
  | true => supported (app req header) (fun _ => refusal req header)
  | false => do
    if requireExecutable then throw {code := "E_MAIN", message := "entry point must have signature fn main() -> Int"}
    supported (library req header) (fun _ => libraryRefusal req header)

private def checkInput {json : Json} {p : ResourceSource.Program} (decoded : Wire.program json = .ok p)
    (header : TargetHeader) (requireExecutable : Bool) : Except Diagnostic (Output json header) := do
  if declaresEntry p then
    return ← emit (← Wire.checkDecoded decoded true) header requireExecutable
  emit (← Wire.checkDecoded decoded false) header requireExecutable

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

/-- A consumer reusing the type check gets precisely the result of the
public emitter, including its diagnostics and its library entry rule. -/
theorem emit_eq_check {json : Json} {main : Bool} {req : Wire.CheckedInput json main}
    (accepted : Wire.check json main = .ok req) (entry : main = declaresEntry req.input)
    (header : TargetHeader) (requireExecutable : Bool) :
    emit req header requireExecutable = check json header requireExecutable := by
  rw [check_of_decoded req.decoded]
  rw [Wire.check_of_decoded req.decoded] at accepted
  cases main <;> simp [checkInput, ← entry, accepted, bind, Except.bind]

/-- The program of an accepted executable request is the public result,
with the UTF-8 string accepted by its parser. This proof applies to the current
wire result without reducing a concrete program's manifest, Core or revision. -/
theorem check_program {json : Json} {header : TargetHeader} {req : Wire.CheckedInput json true}
    {requireExecutable : Bool} (accepted : Wire.check json true = .ok req) (declared : declaresEntry req.input = true)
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
  simp [checkInput, emit, declared, accepted, app, compiled, checkedText, rendered, parseBytes, supported,
    bind, Except.bind, Option.bind]

/-- A checked request without an entry publishes the compiled library
when the original UTF-8 check returns its model. -/
theorem check_library {json : Json} {header : TargetHeader} {req : Wire.CheckedInput json false}
    (accepted : Wire.check json false = .ok req) (declared : declaresEntry req.input = false)
    (a : ExactFlow.Library req header) (compiled : ExactFlow.library req header = some a)
    (text : String) (parsed : ExactFlow.parse text.toUTF8.data.toList = some a.model) :
    check json header false = .ok (.library a text parsed) := by
  have rendered : String.fromUTF8? ⟨a.model.print.toArray⟩ = some text := by
    rw [← (ExactFlow.parse_sound parsed).2]
    change String.fromUTF8? text.toByteArray = some text
    simp [String.fromUTF8?, text.isValidUTF8]
    rfl
  have parseBytes : ExactFlow.parse text.toByteArray.data.toList = some a.model := parsed
  rw [Wire.check_of_decoded req.decoded] at accepted
  rw [check_of_decoded req.decoded]
  simp [checkInput, emit, declared, accepted, library, compiled, checkedText, rendered, parseBytes, supported,
    bind, Except.bind, Option.bind]

/-- A build returns the program of its accepted executable request, and that
program is the result of `compile`. -/
theorem check_executable {json : Json} {header : TargetHeader} {o : Output json header}
    (built : check json header true = .ok o) :
    ∃ (req : Wire.CheckedInput json true) (a : ExactFlow.Program req header) (text : String)
      (parsed : ExactFlow.parse text.toUTF8.data.toList = some a.model),
      o = .program a text parsed ∧ Wire.check json true = .ok req ∧ ExactFlow.compile req header = some a := by
  unfold check at built
  split at built
  · contradiction
  · rename_i input decoded
    simp only [checkInput, emit, bind, Except.bind] at built
    split at built
    · split at built
      · contradiction
      · rename_i req accepted
        cases compiled : ExactFlow.compile req header with
        | none => simp [app, compiled, supported, bind, Option.bind] at built
        | some a =>
          cases text : checkedText a.model ExactFlow.Code.print ExactFlow.parse with
          | none => simp [app, compiled, text, supported, bind, Option.bind] at built
          | some s =>
            simp only [app, compiled, text, supported, bind, Option.bind, pure, Except.ok.injEq] at built
            exact ⟨req, a, s.val, s.property, built.symm, (Wire.check_of_decoded decoded true).trans accepted, compiled⟩
    · split at built <;> contradiction

/-- Both commands apply the executable entry rule before considering any LLVM
profile. This covers diagnostics as well as a successful source-bound output. -/
theorem check_build_entry {json : Json} {p : ResourceSource.Program} (decoded : Wire.program json = .ok p)
    (entry : declaresEntry p = true) (header : TargetHeader) :
    check json header false = check json header true := by
  rw [check_of_decoded decoded, check_of_decoded decoded]
  simp [checkInput, emit, entry]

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
      simp [checkInput, emit, entry, bind, Except.bind] at built
      split at built <;> contradiction

end VastitasKernel.LLVM.Emission
