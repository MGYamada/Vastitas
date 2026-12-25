import VastitasKernel.MidIR.OperatorSites
import VastitasKernel.MidIR.PackageObservation
import VastitasKernel.MidIR.StraightLine
import VastitasKernel.LLVM.ExactFlowExecution
import VastitasKernel.LLVM.ExactFlowParse
import VastitasKernel.LLVM.FiniteCost

set_option autoImplicit false

/-! The LLVM program of a checked executable request. -/
namespace VastitasKernel.LLVM.ExactFlow
open MidIR PackageLink

/-- The value of the entry within the limits of one compilation. The returned
Core, both MidIR phases and the model give the same integer. -/
structure Evaluated {json : Lean.Json} {main : Bool} {req : Request json main} (linked : Executable req)
    (model : Code) where
  fuel : Nat
  cost : FiniteCost.entryWith true (core req) = some fuel
  value : Int
  modeled : model.entryValue = some value
  core : FiniteCost.coreEntry (core req) fuel = some (.integer value)
  opt : runEntry linked.opt fuel = some (.integer value)
  exe : runEntry linked.exe fuel = some (.integer value)

/-- A program whose loop runs past the limits of one compilation. Structural
checks connect its stages: the lowering of the checked Core, the translation of
the exact MidIR module and the validity of each. No check compares a value of
the entry, and no theorem states that the stages agree on it. A loop-free
program and one that calls an indexed primitive keep the limits. -/
structure Exhausted (model : Code) : Prop where
  looping : model.looping = true
  noPrimitives : model.primitives = #[]
  exhausted : model.exhausted = true

inductive Run {json : Lean.Json} {main : Bool} {req : Request json main} (linked : Executable req) (model : Code) where
  | evaluated (run : Evaluated linked model)
  | exhausted (run : Exhausted model)

/-- The entry of a request that observes bindings. Its lowering keeps each of
them, so the straight-line validator does not follow it. -/
def observedEntry {json : Lean.Json} {main : Bool} (req : Request json main) : Option Nat :=
  if req.checked.observations.isEmpty then none else (core req).main

/-- The program of one request: the linked MidIR modules, their translation and
what one compilation knows of its run. `straight` has a level for each function
whose Core body is straight, and the validator accepts each of them. -/
structure Program {json : Lean.Json} {main : Bool} (req : Request json main) (header : TargetHeader)
    extends OperatorSites.CheckedSites req where
  linked : Executable req
  straight : StraightLine.Levels (functions req) (observedEntry req) linked.originals linked.opt
  model : Code
  lowered : translate linked.exe header linked.outputs = some model
  target : model.header = header
  run : Run linked model

private def evaluate {json : Lean.Json} {main : Bool} {req : Request json main} (linked : Executable req)
    (model : Code) : Option (Evaluated linked model) := do
  let ⟨fuel,cost⟩ ← takeChecked (FiniteCost.entryWith true (core req))
  let ⟨value,modeled⟩ ← takeChecked model.entryValue
  let ⟨core⟩ ← certify (FiniteCost.coreEntry (core req) fuel = some (.integer value))
  let ⟨opt⟩ ← certify (runEntry linked.opt fuel = some (.integer value))
  let ⟨exe⟩ ← certify (runEntry linked.exe fuel = some (.integer value))
  return {fuel, cost, value, modeled, core, opt, exe}

private def exhaust (model : Code) : Option (PLift (Exhausted model)) := do
  let ⟨looping⟩ ← certify (model.looping = true)
  let ⟨noPrimitives⟩ ← certify (model.primitives = #[])
  let ⟨exhausted⟩ ← certify (model.exhausted = true)
  return ⟨{looping, noPrimitives, exhausted}⟩

def compile {json : Lean.Json} {main : Bool} (req : Request json main) (header : TargetHeader) :
    Option (Program req header) := do
  let linked ← executable req true
  let ⟨model,lowered⟩ ← takeChecked (translate linked.exe header linked.outputs)
  let ⟨target⟩ ← certify (model.header = header)
  let run ← (.evaluated <$> evaluate linked model) <|> ((exhaust model).map fun h => .exhausted h.down)
  return {
    toCheckedSites := ← OperatorSites.check req, linked,
    straight := ← StraightLine.Levels.compute (functions req) (observedEntry req) linked.originals linked.opt,
    model, lowered, target, run }

private theorem taken {α : Type} {x : Option α} {v : α} (h : x = some v) : takeChecked x = some ⟨v,h⟩ := by
  subst x; rfl

private theorem certified {P : Prop} [Decidable P] (h : P) : certify P = some ⟨h⟩ := dite_eq_left h

/-- `compile` returns every program whose link and levels are the computed ones
and that ran within the limits. The other fields leave no choice. A closed
proof can thus check each part alone. -/
theorem compile_complete {json : Lean.Json} {main : Bool} {req : Request json main} {header : TargetHeader}
    (p : Program req header) (e : Evaluated p.linked p.model) (ran : p.run = .evaluated e)
    (linked : executable req true = some p.linked)
    (levels : StraightLine.Levels.compute (functions req) (observedEntry req) p.linked.originals p.linked.opt =
      some p.straight) : compile req header = some p := by
  obtain ⟨checked, link, straight, model, lowered, target, run⟩ := p
  dsimp only at e ran linked levels
  subst ran
  have evaluated : evaluate link model = some e := by
    obtain ⟨fuel, cost, value, modeled, core, opt, exe⟩ := e
    simp [evaluate, taken cost, taken modeled, certified core, certified opt, certified exe]
  have sites : OperatorSites.check req = some checked := by
    simp [OperatorSites.check, OperatorSites.ModuleSites.check_complete checked.toModuleSites]
  simp [compile, linked, taken lowered, certified target, evaluated, sites, levels]

end VastitasKernel.LLVM.ExactFlow
