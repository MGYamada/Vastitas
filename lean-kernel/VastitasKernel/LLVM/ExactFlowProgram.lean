import VastitasKernel.MidIR.OperatorSites
import VastitasKernel.MidIR.PackageObservation
import VastitasKernel.MidIR.CellReplay
import VastitasKernel.MidIR.StraightLine
import VastitasKernel.LLVM.ExactFlowExecution
import VastitasKernel.LLVM.ExactFlowParse
import VastitasKernel.LLVM.FiniteCost
import VastitasKernel.LLVM.WorkLimit

set_option autoImplicit false

/-! The LLVM module of a checked request: a program with an entry, or a library
of functions for a foreign caller. The entry is a function of the source or the
schedule of a resource function. -/
namespace VastitasKernel.LLVM.ExactFlow
open MidIR PackageLink

/-- The entry of a request that observes bindings. Its lowering keeps each of
them, so the straight-line validator does not follow it. -/
def observedEntry {json : Lean.Json} {main : Bool} (req : Request json main) : Option Nat :=
  if req.checked.observations.isEmpty then none else (core req).main

/-- The public top-level functions and generic functions of the root package. -/
def publicOwners {json : Lean.Json} {main : Bool} (req : Request json main) : List Indexed.DeclId :=
  let source := req.input.pureProgram.source
  -- A foreign caller cannot acquire the host's authority through the
  -- erased data signature of a stream callback or a StdIO function.
  let hidden := Std.HashSet.ofList (source.functions.filterMap fun (owner, f) =>
    if f.stdio then some owner else none)
  source.headers.indexed.declarations.filterMap fun d =>
    if !hidden.contains d.owner && d.owner.scope.path.isEmpty && d.owner.scope.package.source == req.input.root &&
      (d.kind == .function || d.kind == .generic) && d.isPublic then some d.owner else none

/-- A library exports each public top-level function of the root package under
its index in the module. An instance for static arguments is not the function
of the source, so it has no public name. A program exports none. -/
def exportNames {json : Lean.Json} {main : Bool} (req : Request json main) (m : Module .execution) :
    Array (Option String) :=
  if m.entry.isSome then #[] else
    let owners := Std.HashSet.ofList (publicOwners req)
    m.functions.map fun f =>
      if f.specialization.targets.isEmpty && owners.contains f.id.owner then some f.id.owner.name else none

/-- The public functions that a library does not export. Each of them takes
static arguments, such as a function or a type, and has only instances. -/
def unexported {json : Lean.Json} {main : Bool} (req : Request json main) (names : Array (Option String)) :
    List String :=
  let exported := Std.HashSet.ofList (names.toList.filterMap id)
  (publicOwners req).filterMap fun owner => if exported.contains owner.name then none else some owner.name

/-- The MidIR modules of a request: its linked functions, with the resource
entry as one more function when the request has one. -/
inductive Assembled {json : Lean.Json} {main : Bool} {req : Request json main} (linked : Linked req) where
  | functions (pure : req.input.entry = none)
  | entry (checked : StorageEntry.Checked linked)

namespace Assembled
variable {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req}

def opt : Assembled linked → Module .optimization
  | .functions _ => linked.opt
  | .entry s => s.opt

def exe : Assembled linked → Module .execution
  | .functions _ => linked.exe
  | .entry s => s.exe

/-- The Core evaluation steps that one run of the source entry can need. -/
def cost : Assembled linked → Option Nat
  | .functions _ => FiniteCost.entryWith true (core req)
  | .entry s => do
    let flow := (StorageEntry.context req s.entry s.selected).flow.toList
    FiniteCost.functionsWith true (core req)
      (← (Storage.ValueFlow.fragments flow).mapM fun i => (req.checked.targets.entries[i]?).map (·.function))

end Assembled

/-- Add the resource entry of a request to its linked functions. -/
def withResources {json : Lean.Json} {main : Bool} {req : Request json main} (linked : Linked req) :
    Option (Assembled linked) :=
  if pure : req.input.entry = none then some (.functions pure) else (StorageEntry.check linked).map .entry

/-- The module of one request: the MidIR modules and their translation.
`straight` has a level for each function whose Core body is straight, and the
validator accepts each of them. -/
structure Artifact {json : Lean.Json} {main : Bool} (req : Request json main) (header : TargetHeader)
    extends OperatorSites.CheckedSites req where
  linked : Linked req
  straight : StraightLine.Levels (functions req) (observedEntry req) linked.originals linked.opt
  assembled : Assembled linked
  model : Code
  lowered : translate assembled.exe header linked.outputs (exportNames req assembled.exe) = some model
  target : model.header = header

/-- The execution phase of the module of an artifact. -/
abbrev Artifact.exe {json : Lean.Json} {main : Bool} {req : Request json main} {header : TargetHeader}
    (a : Artifact req header) : Module .execution := a.assembled.exe

/-- The optimization phase of the module of an artifact. -/
abbrev Artifact.opt {json : Lean.Json} {main : Bool} {req : Request json main} {header : TargetHeader}
    (a : Artifact req header) : Module .optimization := a.assembled.opt

/-- The returned Core and both MidIR phases give one integer for the entry. -/
structure Returned {json : Lean.Json} {main : Bool} {req : Request json main} (linked : Linked req)
    (fuel : Nat) (value : Int) : Prop where
  core : FiniteCost.coreEntry (core req) fuel = some (.integer value)
  opt : runEntry linked.opt fuel = some (.integer value)
  exe : runEntry linked.exe fuel = some (.integer value)

/-- What the stages before the model agree on in one run: the value, and for a
resource entry also its storage calls. -/
def Assembled.Stages {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req} :
    Assembled linked → Nat → Int → Type
  | .functions _, fuel, value => PLift (Returned linked fuel value)
  | .entry s, fuel, value => StorageEntry.Performed s fuel (some value)

/-- What the stages before the model agree on in one run that stops at a guard
of storage with run-time extents. Only a resource entry has such a guard. -/
def Assembled.Refused {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req} :
    Assembled linked → Nat → Type
  | .functions _, _ => Empty
  | .entry s, fuel => StorageEntry.Performed s fuel none

/-- The value of the entry within the limits of one compilation. The source,
both MidIR phases and the model give the same integer. -/
structure Evaluated {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req}
    (assembled : Assembled linked) (model : Code) where
  fuel : Nat
  cost : assembled.cost = some fuel
  value : Int
  modeled : model.entryValue = some value
  stages : assembled.Stages fuel value

/-- The entry stops at a guard within the limits of one compilation. The source,
both MidIR phases and the model stop there, after the same storage calls. The
process reports the refusal and exits with status 1. -/
structure Stopped {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req}
    (assembled : Assembled linked) (model : Code) where
  fuel : Nat
  cost : assembled.cost = some fuel
  modeled : model.stopped = true
  stages : assembled.Refused fuel

/-- A program whose loop runs past the limits of one compilation. Structural
checks connect its stages: the lowering of the checked Core, the translation of
the exact MidIR module and the validity of each. No check compares a value of
the entry, and no theorem states that the stages agree on it. A program
with primitives must discharge the bounded prefix check. The limit on
expanded Core work counts the body of a loop once and holds for every program. -/
structure Exhausted {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req}
    (assembled : Assembled linked) (model : Code) : Prop where
  bounded : assembled.cost.isSome = true
  looping : model.looping = true
  prefixChecked : WorkLimit.canDefer model = true
  exhausted : model.exhausted = true

def cellResult (model : Code) (cells : Evaluation.Cells) : Option (Option Int) :=
  match model.evaluateCells cells with
  | .ok n => some (some n)
  | .error .stopped => some none
  | _ => none

/-- A run that exchanges computed scalars with memory. Foreign numerical
writes determine explicit host inputs to this reference run. No witness is
embedded in the emitted text or substituted for a native load. -/
structure Exchanged {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req}
    (assembled : Assembled linked) (model : Code) where
  schedule : StorageEntry.Checked linked
  same : assembled = .entry schedule
  fuel : Nat
  cost : assembled.cost = some fuel
  value : Option Int
  stages : StorageEntry.CellReplay.Performed schedule fuel StorageEntry.CellReplay.zeroInput value
  modeled : cellResult model stages.log.cells = some value

inductive Run {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req}
    (assembled : Assembled linked) (model : Code) where
  | evaluated (run : Evaluated assembled model)
  | stopped (run : Stopped assembled model)
  | exhausted (run : Exhausted assembled model)
  | exchanged (run : Exchanged assembled model)

/-- The module of an executable request and what one compilation knows of its run. -/
structure Program {json : Lean.Json} {main : Bool} (req : Request json main) (header : TargetHeader)
    extends Artifact req header where
  run : Run assembled model

/-- The module of a request without an entry. A foreign caller borrows its
arguments to an exported function and owns the result. -/
structure Library {json : Lean.Json} (req : Request json false) (header : TargetHeader)
    extends Artifact req header where
  closed : model.entry = none

private def stages {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req} :
    (assembled : Assembled linked) → (fuel : Nat) → (value : Int) → Option (assembled.Stages fuel value)
  | .functions _, fuel, value => do
    let ⟨core⟩ ← certify (FiniteCost.coreEntry (core req) fuel = some (.integer value))
    let ⟨opt⟩ ← certify (runEntry linked.opt fuel = some (.integer value))
    let ⟨exe⟩ ← certify (runEntry linked.exe fuel = some (.integer value))
    return ⟨⟨core, opt, exe⟩⟩
  | .entry s, fuel, value => StorageEntry.Performed.check s fuel (some value)

private def evaluate {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req}
    (assembled : Assembled linked) (model : Code) : Option (Evaluated assembled model) := do
  let ⟨fuel,cost⟩ ← takeChecked assembled.cost
  let ⟨value,modeled⟩ ← takeChecked model.entryValue
  return ⟨fuel, cost, value, modeled, ← stages assembled fuel value⟩

private def refused {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req} :
    (assembled : Assembled linked) → (fuel : Nat) → Option (assembled.Refused fuel)
  | .functions _, _ => none
  | .entry s, fuel => StorageEntry.Performed.check s fuel none

private def stop {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req}
    (assembled : Assembled linked) (model : Code) : Option (Stopped assembled model) := do
  let ⟨fuel,cost⟩ ← takeChecked assembled.cost
  let ⟨modeled⟩ ← certify (model.stopped = true)
  return ⟨fuel, cost, modeled, ← refused assembled fuel⟩

private def exhaust {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req}
    (assembled : Assembled linked) (model : Code) : Option (PLift (Exhausted assembled model)) := do
  let ⟨looping⟩ ← certify (model.looping = true)
  let ⟨bounded⟩ ← certify (assembled.cost.isSome = true)
  let ⟨exhausted⟩ ← certify (model.exhausted = true)
  let ⟨prefixChecked⟩ ← certify (WorkLimit.canDefer model = true)
  return ⟨{bounded, looping, prefixChecked, exhausted}⟩

/-- Determine the observations before evaluating the source fragments.
All called functions share the model's work and integer limits, including
when one fragment calls the same function many times. -/
private def boundedFragment {json main} {req : Request json main} (linked : Linked req)
    (model : Code) : StorageEntry.CellReplay.CallValue := fun budget fragment args => do
  guard (budget > 0)
  let code ← StorageEntry.valueOf linked fragment
  match code with
  | .call t => ((invoke model model.functions.size t.symbol args).run (budget - 1)).toOption
  | _ =>
    let v ← Evaluation.denote linked.opt.env code args
    guard (bounded v)
    return (v, budget - 1)

private def exchange {json main} {req : Request json main} {linked : Linked req} :
    (assembled : Assembled linked) → (model : Code) → Option (Exchanged assembled model)
  | .functions _, _ => none
  | .entry s, model => do
    guard (s.scheduled.any (·.target == .exchange))
    let ⟨fuel,cost⟩ ← takeChecked (Assembled.entry s).cost
    let (_, _, log) ← StorageEntry.CellReplay.execute s (boundedFragment linked model)
      maxWork StorageEntry.CellReplay.zeroInput
    let _ ← cellResult model log.cells
    let ⟨value, stages⟩ ← StorageEntry.CellReplay.Performed.check s fuel StorageEntry.CellReplay.zeroInput
    let ⟨modeled⟩ ← certify (cellResult model stages.log.cells = some value)
    return ⟨s, rfl, fuel, cost, value, stages, modeled⟩

/-- Translate the functions of a request. -/
def emit {json : Lean.Json} {main : Bool} (req : Request json main) (header : TargetHeader) :
    Option (Artifact req header) := do
  let linked ← link req true
  let assembled ← withResources linked
  let ⟨model,lowered⟩ ← takeChecked (translate assembled.exe header linked.outputs (exportNames req assembled.exe))
  let ⟨target⟩ ← certify (model.header = header)
  return {
    toCheckedSites := ← OperatorSites.check req, linked,
    straight := ← StraightLine.Levels.compute (functions req) (observedEntry req) linked.originals linked.opt,
    assembled, model, lowered, target }

def compile {json : Lean.Json} {main : Bool} (req : Request json main) (header : TargetHeader) :
    Option (Program req header) := do
  let a ← emit req header
  let run ← (.evaluated <$> evaluate a.assembled a.model) <|> (.stopped <$> stop a.assembled a.model) <|>
    (.exchanged <$> exchange a.assembled a.model) <|>
    ((exhaust a.assembled a.model).map fun h => .exhausted h.down)
  return {toArtifact := a, run}

def library {json : Lean.Json} (req : Request json false) (header : TargetHeader) : Option (Library req header) := do
  let a ← emit req header
  let ⟨closed⟩ ← certify (a.model.entry = none)
  return {toArtifact := a, closed}

private theorem taken {α : Type} {x : Option α} {v : α} (h : x = some v) : takeChecked x = some ⟨v,h⟩ := by
  subst x; rfl

private theorem certified {P : Prop} [Decidable P] (h : P) : certify P = some ⟨h⟩ := dite_eq_left h

private theorem stages_complete {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req}
    {assembled : Assembled linked} {fuel : Nat} {value : Int} (s : assembled.Stages fuel value)
    (pure : req.input.entry = none) : stages assembled fuel value = some s := by
  cases assembled with
  | functions =>
    obtain ⟨core, opt, exe⟩ := s
    simp [stages, certified core, certified opt, certified exe]
    rfl
  | entry checked => cases pure.symm.trans checked.selected

/-- `compile` returns every program without a resource entry whose link and
levels are the computed ones and that ran within the limits. The other fields
leave no choice. A closed proof can thus check each part alone. -/
theorem compile_complete {json : Lean.Json} {main : Bool} {req : Request json main} {header : TargetHeader}
    (p : Program req header) (e : Evaluated p.assembled p.model) (ran : p.run = .evaluated e)
    (pure : req.input.entry = none) (linked : link req true = some p.linked)
    (levels : StraightLine.Levels.compute (functions req) (observedEntry req) p.linked.originals p.linked.opt =
      some p.straight) : compile req header = some p := by
  obtain ⟨⟨checked, linking, straight, assembled, model, lowered, target⟩, run⟩ := p
  dsimp only at e ran linked levels
  subst ran
  have evaluated : evaluate assembled model = some e := by
    obtain ⟨fuel, cost, value, modeled, stages⟩ := e
    simp [evaluate, taken cost, taken modeled, stages_complete stages pure]
  have sites : OperatorSites.check req = some checked := by
    simp [OperatorSites.check, OperatorSites.ModuleSites.check_complete checked.toModuleSites]
  have whole : withResources linking = some assembled := by
    cases assembled with
    | functions => simp [withResources, pure]
    | entry checked => cases pure.symm.trans checked.selected
  simp [compile, emit, linked, whole, taken lowered, certified target, evaluated, sites, levels]

end VastitasKernel.LLVM.ExactFlow
