import VastitasKernel.LLVM.StorageModule
import VastitasKernel.LLVM.UnaryFunction
import VastitasKernel.MidIR.OperatorSites
import VastitasKernel.MidIR.PackageLink
import VastitasKernel.MidIR.StorageFunction
import VastitasKernel.MidIR.StorageOrigins

set_option autoImplicit false

/-! The source-bound entry of a static resource program. The public
checker supplies all body audits, the exact mixed schedule, and the Core
function selected for its terminal value. -/
namespace VastitasKernel.LLVM.StorageProgram
open ResourceSource Indexed MidIR Storage
open UnaryFunction (confirm getChecked)

/-- Reconstruct the mixed schedule from the exact storage plan. A scalar slot
condition has no literal here, even when its ownership projection is false. -/
def sourceFlow : List Storage.Statement → List ValueFlow.Statement
  | [] => []
  | .action a :: rest => .action a :: sourceFlow rest
  | .branch c yes no :: rest => .branch (.literal c) (sourceFlow yes) (sourceFlow no) :: sourceFlow rest

/-- A reached resource callee with no scalar result demand still has a checked
Core return body. Only a closed literal Unit can be erased by this backend. -/
structure UnitReturn {json main} (req : Wire.CheckedInput json main) (callee : Nat) where
  function : Functions.Function
  functionAt : req.checked.lowered.functions[callee]? = some function
  fragment : Nat
  returned : function.valueResult = some (fragment, [], .unit)
  target : ResourcePure.Target
  atFragment : req.checked.targets.entries[fragment]? = some target
  signature : target.signature = ⟨[], .unit⟩
  core : Core.Function
  atSymbol : req.checked.values.compiled.core.module.functions[target.function]? = some core
  typed : core.id = target.function ∧ core.parameters.isEmpty = true ∧ core.returnType = .pure .unit
  literal : core.body = .scope .unit

private def unitTerm : (t : Core.Term) → Option (PLift (t = .scope .unit))
  | .scope .unit => some ⟨rfl⟩
  | _ => none

def unitReturn? {json main} (req : Wire.CheckedInput json main) (callee : Nat) : Option (UnitReturn req callee) := do
  let ⟨function, functionAt⟩ ← getChecked req.checked.lowered.functions[callee]?
  let some (fragment, [], .unit) := function.valueResult | none
  let ⟨returned⟩ ← confirm (function.valueResult = some (fragment, [], .unit))
  let ⟨target, atFragment⟩ ← getChecked req.checked.targets.entries[fragment]?
  let ⟨signature⟩ ← confirm (target.signature = ⟨[], .unit⟩)
  let ⟨core, atSymbol⟩ ← getChecked req.checked.values.compiled.core.module.functions[target.function]?
  let ⟨typed⟩ ← confirm (core.id = target.function ∧ core.parameters.isEmpty = true ∧ core.returnType = .pure .unit)
  let ⟨literal⟩ ← unitTerm core.body
  return ⟨function, functionAt, fragment, returned, target, atFragment, signature, core, atSymbol, typed, literal⟩

/-- The executable inlines resource calls and evaluates one terminal Core
fragment. Every root resource function must be the entry or have an actual
call receipt. A root pure export or an assembled method needs its own lowering. -/
def covers {json main} (req : Wire.CheckedInput json main) (entry : Nat) (selected : req.input.entry = some entry)
    (terminal : Nat) : Bool :=
  let calls := (req.checked.execution entry selected).checked.context.calls
  let reached := Std.HashSet.ofList (entry :: calls.toList.map (·.callee))
  let units := reached.toList.filterMap fun id => (unitReturn? req id).map (·.target.function)
  let declarations := req.input.pureProgram.source.headers.indexed.declarations
  req.checked.lowered.owners.zipIdx.all (fun (owner,id) =>
    owner.scope.package.source != req.input.root || reached.contains id) &&
    MidIR.PackageLink.rootCovered req.checked.values.compiled.core.module req.input.root (#[terminal] ++ units.toArray) &&
    req.checked.pureProgram.authority.headers.assembled.state.sealed.isEmpty &&
    MidIR.PackageLink.rootMethodsCovered req #[] &&
    declarations.all (fun d => d.owner.scope.package.source != req.input.root ||
      !(d.kind == .function || d.kind == .generic))

/-- Resource fragments have a separate namespace in the function revision.
Folding binds its operator choices to that pass and to the returned Core. -/
inductive Terminal {json main} (req : Wire.CheckedInput json main) (body : Core.Term) : Int → Type where
  | literal (l : IntLiteral) (term : body = .scope l.term) : Terminal req body l.value
  | folded {n : Int} (derivation : ExactFold.Folded [] body (.int n))
      (fragments : req.input.pureFragments.isEmpty = false)
      (operators : OperatorSites.ModuleSites req.checked.values.compiled.core.module
        req.checked.values.executable.core.module) : Terminal req body n

private def terminal? {json main} (req : Wire.CheckedInput json main) (body : Core.Term) :
    Option ((n : Int) × Terminal req body n) := do
  if let some ⟨l, term⟩ := IntLiteral.body body then
    return ⟨l.value, .literal l term⟩
  let ⟨n, derivation⟩ ← ExactFold.integer body
  let ⟨fragments⟩ ← confirm (req.input.pureFragments.isEmpty = false)
  let operators ← OperatorSites.ModuleSites.check req.checked.values.compiled.core.module
    req.checked.values.executable.core.module
  return ⟨n, .folded derivation fragments operators⟩

structure Artifact {json : Lean.Json} {main : Bool} (req : Wire.CheckedInput json main)
    (header : TargetHeader) where
  entry : Nat
  selected : req.input.entry = some entry
  owner : Namespace.Owner
  ownerAt : req.checked.lowered.owners[entry]? = some owner
  namedMain : owner.scope.package.source = req.input.root ∧ owner.scope.path = [] ∧ owner.name = "main"
  resultSlot : Nat
  fragment : Nat
  flow : (req.checked.execution entry selected).checked.context.flow.toList =
    sourceFlow (req.checked.execution entry selected).checked.statements ++ [.value resultSlot fragment []]
  returned : (req.checked.execution entry selected).checked.context.returnedValue = some (resultSlot, .int)
  function : Functions.Function
  functionAt : req.checked.lowered.functions[entry]? = some function
  entryResult : function.valueResult = some (fragment, [], .int)
  target : ResourcePure.Target
  checkedTarget : req.checked.targets.entries[fragment]? = some target
  signature : target.signature = ⟨[], .int⟩
  coverage : covers req entry selected target.function = true
  observations : req.checked.observations.isEmpty = true
  core : Core.Function
  exactCore : req.checked.values.compiled.core.module.functions[target.function]? = some core
  coreSignature : core.id = target.function ∧ core.parameters.isEmpty = true ∧ core.returnType = .pure .int
  result : Int
  terminal : Terminal req core.body result
  effects : StorageEffects.Lowered (req.checked.execution entry selected).checked.statements
  revision : Lean.Json
  revisionFrom : revision = FunctionRevision.artifact (Wire.revisionInput json) req.checked
  /-- The MidIR function keeps the entry's owner, the selected Core symbol of
  its terminal value and that symbol's specialization. -/
  identity : StorageFunction.Identity
  identityFrom : identity.id = ⟨owner⟩ ∧ identity.coreId = target.function ∧
    req.checked.values.executable.lowered.origins[target.function]? = some identity.specialization
  /-- The checked plan grouped into MidIR effects, with the nominal operations
  of the checker's receipts placed at their instruction slices. -/
  effectsOf : List (List Storage.Statement × List StorageNominal.Placed)
  grouped : StorageNominal.group (req.checked.execution entry selected).checked.statements
    (StorageNominal.ofContext (req.checked.execution entry selected).checked.context) = some effectsOf
  optimized : MidIR.Module .optimization
  optimizedFrom : optimized = ⟨revision, req.checked.values.compiled.core.module.declarations.indexed,
    #[StorageFunction.optimization identity effectsOf result], some 0,
    req.checked.values.compiled.core.module.declarations.primitives,
    req.checked.values.compiled.core.module.declarations.packages⟩
  executed : MidIR.Module .execution
  phase : StorageFunction.Module.execute optimized = some executed
  readBack : StorageFunction.mainSteps executed = some (StorageEffects.operations effects.exe, result)

/-- The LLVM module emits the physical steps read back from the execution
MidIR function. -/
def Artifact.model {json main} {req : Wire.CheckedInput json main} {header}
    (a : Artifact req header) : StorageModule.Code :=
  ⟨header, ((StorageFunction.mainSteps a.executed).map Prod.fst).getD [], exitStatus a.result⟩

theorem Artifact.model_steps {json main} {req : Wire.CheckedInput json main} {header}
    (a : Artifact req header) : a.model.steps = StorageEffects.operations a.effects.exe := by
  simp [Artifact.model, a.readBack]

def compile {json : Lean.Json} {main : Bool} (req : Wire.CheckedInput json main) (header : TargetHeader) :
    Option (Artifact req header) := do
  let ⟨observations⟩ ← confirm (req.checked.observations.isEmpty = true)
  let ⟨entry, selected⟩ ← getChecked req.input.entry
  let ⟨owner, ownerAt⟩ ← getChecked req.checked.lowered.owners[entry]?
  let ⟨namedMain⟩ ← confirm (owner.scope.package.source = req.input.root ∧ owner.scope.path = [] ∧ owner.name = "main")
  let exec := (req.checked.execution entry selected).checked
  let flow := exec.context.flow.toList
  let some (.value resultSlot fragment []) := flow.getLast? | none
  let ⟨whole⟩ ← confirm (flow = sourceFlow exec.statements ++ [.value resultSlot fragment []])
  let ⟨returned⟩ ← confirm (exec.context.returnedValue = some (resultSlot, .int))
  let ⟨function, functionAt⟩ ← getChecked req.checked.lowered.functions[entry]?
  let ⟨entryResult⟩ ← confirm (function.valueResult = some (fragment, [], .int))
  let ⟨target, checkedTarget⟩ ← getChecked req.checked.targets.entries[fragment]?
  let ⟨signature⟩ ← confirm (target.signature = ⟨[], .int⟩)
  let ⟨coverage⟩ ← confirm (covers req entry selected target.function = true)
  let ⟨core, exactCore⟩ ← getChecked req.checked.values.compiled.core.module.functions[target.function]?
  let ⟨coreSignature⟩ ← confirm (core.id = target.function ∧ core.parameters.isEmpty = true ∧ core.returnType = .pure .int)
  let ⟨result, terminal⟩ ← terminal? req core.body
  let effects ← StorageEffects.lower exec.statements
  let revision := FunctionRevision.artifact (Wire.revisionInput json) req.checked
  guard (FunctionRevision.boundedDerived revision)
  let ⟨specialization, keyAt⟩ ← getChecked req.checked.values.executable.lowered.origins[target.function]?
  let identity : StorageFunction.Identity := ⟨⟨owner⟩, target.function, specialization⟩
  let ⟨effectsOf, grouped⟩ ← getChecked
    (StorageNominal.group exec.statements (StorageNominal.ofContext exec.context))
  let optimized : MidIR.Module .optimization := ⟨revision, req.checked.values.compiled.core.module.declarations.indexed,
    #[StorageFunction.optimization identity effectsOf result], some 0,
    req.checked.values.compiled.core.module.declarations.primitives,
    req.checked.values.compiled.core.module.declarations.packages⟩
  let ⟨executed, phase⟩ ← getChecked (StorageFunction.Module.execute optimized)
  let ⟨readBack⟩ ← confirm (StorageFunction.mainSteps executed = some (StorageEffects.operations effects.exe, result))
  return ⟨entry, selected, owner, ownerAt, namedMain, resultSlot, fragment, whole, returned,
    function, functionAt, entryResult, target, checkedTarget, signature, coverage, observations, core, exactCore, coreSignature,
    result, terminal, effects, revision, rfl, identity, ⟨rfl, rfl, keyAt⟩, effectsOf, grouped, optimized, rfl,
    executed, phase, readBack⟩

/-- A resource entry needs a closed integer terminal. Preserve the actual
fold failure only when the selected target is that entry's terminal. -/
def terminalLimit? {json main} (req : Wire.CheckedInput json main) : Option Nat := do
  let ⟨entry, selected⟩ ← getChecked req.input.entry
  let function ← req.checked.lowered.functions[entry]?
  let (fragment, [], .int) ← function.valueResult | none
  let target ← req.checked.targets.entries[fragment]?
  guard (covers req entry selected target.function)
  let core ← req.checked.values.compiled.core.module.functions[target.function]?
  let .error (.bits budget) := ExactFold.integerResult core.body | none
  return budget

end VastitasKernel.LLVM.StorageProgram
