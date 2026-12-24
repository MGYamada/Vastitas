import VastitasKernel.LLVM.ExactProgram
import VastitasKernel.LLVM.ExactFlowProgram
import VastitasKernel.LLVM.StorageProgram
import VastitasKernel.LLVM.ExactFunction
import VastitasKernel.LLVM.CallFunction
import VastitasKernel.LLVM.BinaryFunction
import VastitasKernel.LLVM.DispatchFunction
import VastitasKernel.LLVM.FiniteProgram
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
  | exactProgram {main : Bool} {req : Wire.CheckedInput json main}
      (a : ExactProgram.Artifact req header) (text : String)
      (parsed : ExactProgram.parse text.toUTF8.data.toList = some a.model)
  | exactFlow {main : Bool} {req : Wire.CheckedInput json main}
      (a : ExactFlow.Artifact req header) (text : String)
      (parsed : ExactFlow.parse text.toUTF8.data.toList = some a.model)
  | exactLoop {main : Bool} {req : Wire.CheckedInput json main}
      (a : ExactFlow.LoopArtifact req header) (text : String)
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
  | executable {main : Bool} {req : Wire.CheckedInput json main}
      (a : ExitFunction.Artifact req header) (text : String)
      (parsed : ExitMain.parse text.toUTF8.data.toList = some a.toModule)
  | folded {main : Bool} {req : Wire.CheckedInput json main}
      (a : ExitFunction.FoldArtifact req header) (text : String)
      (parsed : ExitMain.parse text.toUTF8.data.toList = some a.toModule)
  | dispatch {main : Bool} {req : Wire.CheckedInput json main}
      (a : DispatchFunction.Artifact req) (text : String)
      (parsed : DispatchBool.parse text.toUTF8.data.toList = some (a.toModule header))
  | finite {main : Bool} {req : Wire.CheckedInput json main}
      (a : FiniteProgram.Artifact req header) (text : String)
      (parsed : FiniteModule.parse text.toUTF8.data.toList = some a.model)

def Output.text {json header} : Output json header → String
  | .exactFlow _ s _ | .exactLoop _ s _ | .storage _ s _ | .exactProgram _ s _ | .exactLibrary _ s _ | .lookup _ s _ | .binary _ s _ | .forwarding _ s _ | .executable _ s _ | .folded _ s _ | .dispatch _ s _ | .finite _ s _ => s

/-- Revision carried by the same artifact whose canonical text is published. -/
def Output.revision {json header} : Output json header → Json
  | .storage a .. => a.revision
  | .exactProgram a .. => a.linked.exe.revision
  | .exactFlow a .. => a.linked.exe.revision
  | .exactLoop a .. => a.linked.exe.revision
  | .finite a .. => a.linked.exe.revision
  | .exactLibrary a .. => a.linked.exe.revision
  | .lookup a .. => a.linked.exe.revision
  | .binary a .. => a.linked.exe.revision
  | .forwarding a .. => a.linked.exe.revision
  | .executable a .. => a.linked.exe.revision
  | .folded a .. => a.linked.exe.revision
  | .dispatch a .. => a.linked.exe.revision

def Output.kind {json header} : Output json header → String
  | .storage a .. => if a.model.calls.any (fun c => c.target == .gemm || c.target == .diagonalPair) then "storage-gemm-program" else "storage-program"
  -- A proof mode certifies `boxed-control-flow` only.
  | .exactFlow a .. => if a.model.looping then "boxed-loop-flow" else "boxed-control-flow"
  | .exactLoop .. => "boxed-loop-flow"
  | .exactProgram .. => "boxed-exact-program"
  | .exactLibrary .. => "boxed-exact-library"
  | .lookup .. => "unary-lookup"
  | .binary .. => "binary-lookup"
  | .forwarding .. => "static-call"
  | .executable .. | .folded .. => "entry-status"
  | .dispatch .. => "assembled-bool"
  | .finite .. => "finite-program"

/-- Reparse a candidate buffer as the specific model in the public output. -/
def Output.Decodes {json header} (o : Output json header) (bytes : List UInt8) : Prop :=
  match o with
  | .storage a .. => StorageModule.parse bytes = some a.model
  | .exactProgram a .. => ExactProgram.parse bytes = some a.model
  | .exactFlow a .. => ExactFlow.parse bytes = some a.model
  | .exactLoop a .. => ExactFlow.parse bytes = some a.model
  | .exactLibrary a .. => ExactLibrary.parse bytes = some a.model
  | .lookup a .. => TableSwitch.parse bytes = some a.image.toModule
  | .binary a .. => BinaryTable.parse bytes = some a.image.code
  | .forwarding a .. => ForwardCall.parse bytes = some ⟨a.image.toModule⟩
  | .executable a .. => ExitMain.parse bytes = some a.toModule
  | .folded a .. => ExitMain.parse bytes = some a.toModule
  | .dispatch a .. => DispatchBool.parse bytes = some (a.toModule header)
  | .finite a .. => FiniteModule.parse bytes = some a.model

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
  | .exactProgram _ _ h => exact sameReadback (fun _ p => (ExactProgram.parse_sound p).2) h
  | .exactFlow _ _ h => exact sameReadback (fun _ p => (ExactFlow.parse_sound p).2) h
  | .exactLoop _ _ h => exact sameReadback (fun _ p => (ExactFlow.parse_sound p).2) h
  | .exactLibrary _ _ h => exact sameReadback (fun _ p => (ExactLibrary.parse_sound p).2) h
  | .lookup _ _ h => exact sameReadback (fun b => (TableSwitch.parse_iff b _).mp) h
  | .binary _ _ h => exact sameReadback (fun b => (BinaryTable.parse_iff b _).mp) h
  | .forwarding _ _ h => exact sameReadback (fun b => (ForwardCall.parse_iff b _).mp) h
  | .executable _ _ h => exact sameReadback (fun b => (ExitMain.parse_iff b _).mp) h
  | .folded _ _ h => exact sameReadback (fun b => (ExitMain.parse_iff b _).mp) h
  | .dispatch _ _ h => exact sameReadback (fun b => (DispatchBool.parse_iff b _).mp) h
  | .finite _ _ h => exact sameReadback (fun b => (FiniteModule.parse_iff b _).mp) h

private def checkedText {α : Type} [DecidableEq α] (m : α) (print : α → List UInt8)
    (parse : List UInt8 → Option α) : Option { s : String // parse s.toUTF8.data.toList = some m } := do
  let s ← String.fromUTF8? ⟨(print m).toArray⟩
  if h : parse s.toUTF8.data.toList = some m then return ⟨s,h⟩ else none

private def scalarApp {json main} (req : Wire.CheckedInput json main) (header : TargetHeader) :
    Option (Output json header) := do
  unless req.checked.pureProgram.dispatcher.families.isEmpty do
    let a ← DispatchFunction.compile req
    let ⟨s, parsed⟩ ← checkedText (a.toModule header) DispatchBool.print DispatchBool.parse
    return .dispatch a s parsed
  let [entry] := (ExitFunction.core req).functions | none
  if (ExitFunction.literalBody entry.body).isSome then
    let a ← ExitFunction.compile req header
    let ⟨s, parsed⟩ ← checkedText a.toModule ExitMain.print ExitMain.parse
    return .executable a s parsed
  let a ← ExitFunction.compileFold req header
  let ⟨s, parsed⟩ ← checkedText a.toModule ExitMain.print ExitMain.parse
  return .folded a s parsed

private def app {json main} (req : Wire.CheckedInput json main) (header : TargetHeader) :
    Option (Output json header) :=
  if req.input.entry.isSome then do
    let a ← StorageProgram.compile req header
    let s ← a.model.render
    if parsed : StorageModule.parse s.toUTF8.data.toList = some a.model then
      return .storage a s parsed
    else none
  else scalarApp req header <|> (do
    let a ← FiniteProgram.compile req header
    let ⟨s, parsed⟩ ← checkedText a.model FiniteModule.print FiniteModule.parse
    return .finite a s parsed) <|> (do
    let a ← ExactProgram.compile req header
    let ⟨s, parsed⟩ ← checkedText a.model ExactProgram.Code.print ExactProgram.parse
    return .exactProgram a s parsed) <|> (do
    let a ← ExactFlow.compile req header
    let ⟨s, parsed⟩ ← checkedText a.model ExactFlow.Code.print ExactFlow.parse
    return .exactFlow a s parsed) <|> do
    let a ← ExactFlow.compileLoop req header
    let ⟨s, parsed⟩ ← checkedText a.model ExactFlow.Code.print ExactFlow.parse
    return .exactLoop a s parsed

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
  | .exactProgram a .. => (a.linked.opt, a.linked.exe)
  | .exactFlow a .. => (a.linked.opt, a.linked.exe)
  | .exactLoop a .. => (a.linked.opt, a.linked.exe)
  | .exactLibrary a .. => (a.linked.opt, a.linked.exe)
  | .lookup a .. => (a.linked.opt, a.linked.exe)
  | .binary a .. => (a.linked.opt, a.linked.exe)
  | .forwarding a .. => (a.linked.opt, a.linked.exe)
  | .executable a .. => (a.linked.opt, a.linked.exe)
  | .folded a .. => (a.linked.opt, a.linked.exe)
  | .dispatch a .. => (a.linked.opt, a.linked.exe)
  | .finite a .. => (a.linked.opt, a.linked.exe)

private def unsupported (detail : String) : Diagnostic :=
  {code := "E_UNSUPPORTED", message := "checked module is outside the supported LLVM subset: " ++ detail}

private def limit (detail : String) : Diagnostic :=
  {code := "E_LIMIT", message := "LLVM build limit exceeded: " ++ detail}

/-- A finite block parameter covers the parameters of a function and the
operands of its comparisons. -/
private def usesFinite (f : MidIR.Function .execution) : Bool :=
  f.blocks.any fun b => b.params.any (· matches .finite _) || b.ops.any (fun op => op.code.result matches .finite _)

/-- A retained finite value needs a backend that cannot emit output calls. Locate
the first checked output statement using the same entry and statement index
as `ResourceSource.checkObservations`, and name the function that has the value:
the build keeps the functions of the root package that no call reaches. -/
private def finiteOutput? {json} (req : Wire.CheckedInput json true) (core : Indexed.Core.Module)
    (user : MidIR.Function .execution) : Option Diagnostic := do
  let observation ← req.checked.observations.head?
  let source := req.input.pureProgram.source
  let i ← Indexed.FunctionSource.Compiler.entryDefinition source
  let (_, entry) ← source.functions[i]?
  let .mk statements _ _ := entry.body
  let .letE _ _ _ span ← statements[observation.statement]? | none
  let name := if observation.label.isSome then "show!" else "println!"
  let message := s!"`{name}` cannot be built with finite values. " ++
    "The finite LLVM backend requires a program without output statements."
  let f ← core.functions.find? (·.id == user.coreId)
  let note := s!"`{f.definition.name}` has a finite value; the build includes every function of the root package, called or not"
  return { code := "E_UNSUPPORTED", span, message, notes := [{ span := f.span, message := note }] }

/-- Only diagnose after *all* candidate emitters have declined. A failed
constant fold or finite translation can still have an exact translation.
This path never publishes an artifact or substitutes for a checked stage. -/
private def refusal {json} (req : Wire.CheckedInput json true) (header : TargetHeader) :
    Diagnostic := Id.run do
  if req.input.entry.isSome then
    if let some bits := StorageProgram.terminalLimit? req then
      return limit s!"at most {bits} bits for this folded storage result"
    if let some a := StorageProgram.compile req header then
      if a.model.render.isNone then return limit s!"at most {StorageModule.byteLimit} bytes of static storage LLVM"
    return unsupported "resource entry has no static storage translation"
  unless req.checked.pureProgram.compiled.entries.isEmpty do
    return unsupported "a generated reverse function has no lowering"
  let some linked := MidIR.PackageLink.compile req true
    | return unsupported "cannot lower the checked entry and its retained definitions to pure LLVM functions"
  let m := linked.exe
  let core := MidIR.PackageLink.core req
  let source := req.input.pureProgram.source
  let costLimit exact := BitLimit.locateExpansion source core exact
    (limit s!"at most {Limits.elaborationWork} expanded Core work units (including repeated calls)")
  if let some model := ExactFlow.translate m header linked.outputs then
    let size := limit s!"at most {ExactLibrary.maxBytes} bytes of boxed LLVM"
    if model.looping && model.primitives.isEmpty && model.exhausted then
      return if model.print.length > ExactLibrary.maxBytes then size else unsupported "the loop failed validation"
    if (FiniteCost.entryWith true core).isNone then return costLimit true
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
  if m.functions.any (·.looping) && m.functions.any usesFinite then
    return unsupported "a program with a loop and finite values has no translation"
  if linked.outputs.isEmpty then
    if let some model := FiniteModule.translate m header then
      if model.print.length > FiniteModule.maxBytes then return limit s!"at most {FiniteModule.maxBytes} bytes of finite LLVM"
      if (FiniteCost.entry core).isNone then return costLimit false
    else if m.functions.any (fun f => f.blocks.any (fun b => b.ops.any (fun op => op.code matches .lookupOrdinal _))) then
      if let some why := FiniteModule.sizeFailure? m then return limit why
  else if let some user := m.functions.find? usesFinite then
    -- A function parameter or comparison can precede the first table lookup.
    if let some diagnostic := finiteOutput? req core user then return diagnostic
  let primitives := ExactFlow.usedPrimitives m
  if primitives.any (·.binding.erasedCall?.isNone) then
    return unsupported "an indexed primitive has no runtime call"
  let table := ExactFlow.primitiveTable primitives
  for f in m.functions do
    for b in f.blocks do
      for op in b.ops do
        if (ExactFlow.translateOp op.code (op.args.map (·.slot)) table).isNone then
          return unsupported s!"operation {op.code.tag} in function {f.coreId}"
  if let some why := ExactFlow.sizeFailure? m linked.outputs then return limit why
  return unsupported "the checked functions have no exact or finite translation"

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

/-- A checked singleton literal uses the executable branch and returns exactly
the UTF-8 string accepted by its parser. This proof applies to the current wire
result without reducing a concrete program's manifest, Core or revision. -/
theorem check_literal {json : Json} {header : TargetHeader} {req : Wire.CheckedInput json true} {requireExecutable : Bool}
    (accepted : Wire.check json true = .ok req) (declared : declaresEntry req.input = true)
    (a : ExitFunction.Artifact req header) (compiled : ExitFunction.compile req header = some a)
    (pureEntry : req.input.entry.isSome = false)
    (noFamilies : req.checked.pureProgram.dispatcher.families.isEmpty = true)
    (literal : (ExitFunction.literalBody a.source.body).isSome = true)
    (text : String) (parsed : ExitMain.parse text.toUTF8.data.toList = some a.toModule) :
    check json header requireExecutable = .ok (.executable a text parsed) := by
  have rendered : String.fromUTF8? ⟨(ExitMain.print a.toModule).toArray⟩ = some text := by
    rw [← (ExitMain.parse_iff _ _).mp parsed]
    change String.fromUTF8? text.toByteArray = some text
    simp [String.fromUTF8?, text.isValidUTF8]
    rfl
  have parseBytes : ExitMain.parse text.toByteArray.data.toList = some a.toModule := parsed
  rw [Wire.check_of_decoded req.decoded] at accepted
  rw [check_of_decoded req.decoded]
  simp [checkInput, declared, accepted, app, pureEntry, scalarApp, noFamilies, a.onlyCore, literal,
    compiled, checkedText, rendered, parseBytes, supported, bind, Except.bind, Option.bind]

/-- Publish a checked boxed executable after the scalar and finite emitters
decline the same checked input. -/
theorem check_exactProgram {json : Json} {header : TargetHeader}
    {req : Wire.CheckedInput json true} {requireExecutable : Bool}
    (accepted : Wire.check json true = .ok req) (declared : declaresEntry req.input = true)
    (pureEntry : req.input.entry.isSome = false)
    (skipScalar :
      if req.checked.pureProgram.dispatcher.families.isEmpty then
        2 ≤ (ExitFunction.core req).functions.length
      else DispatchFunction.compile req = none)
    (noFinite : FiniteProgram.compile req header = none)
    (a : ExactProgram.Artifact req header) (compiled : ExactProgram.compile req header = some a)
    (text : String) (parsed : ExactProgram.parse text.toUTF8.data.toList = some a.model) :
    check json header requireExecutable = .ok (.exactProgram a text parsed) := by
  have noScalar : scalarApp req header = none := by
    cases families : req.checked.pureProgram.dispatcher.families.isEmpty with
    | false =>
      have noDispatch : DispatchFunction.compile req = none := by simpa [families] using skipScalar
      simp [scalarApp, families, noDispatch, bind, Option.bind]
    | true =>
      have multiple : 2 ≤ (ExitFunction.core req).functions.length := by simpa [families] using skipScalar
      unfold scalarApp
      simp only [families, pure, Pure.pure]
      cases functions : (ExitFunction.core req).functions with
      | nil => simp [functions] at multiple
      | cons f rest =>
        cases rest with
        | nil => simp [functions] at multiple
        | cons g remaining => rfl
  have rendered : String.fromUTF8? ⟨(a.model.print).toArray⟩ = some text := by
    rw [← (ExactProgram.parse_sound parsed).2]
    change String.fromUTF8? text.toByteArray = some text
    simp [String.fromUTF8?, text.isValidUTF8]
    rfl
  have parseBytes : ExactProgram.parse text.toByteArray.data.toList = some a.model := parsed
  rw [Wire.check_of_decoded req.decoded] at accepted
  rw [check_of_decoded req.decoded]
  simp [checkInput, declared, accepted, app, pureEntry, noScalar, noFinite, compiled,
    checkedText, rendered, parseBytes, supported, bind, Except.bind, Option.bind, Option.orElse]

end VastitasKernel.LLVM.Emission
