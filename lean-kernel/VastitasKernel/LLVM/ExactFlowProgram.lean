import VastitasKernel.MidIR.OperatorSites
import VastitasKernel.MidIR.PackageObservation
import VastitasKernel.MidIR.StraightLine
import VastitasKernel.LLVM.ExactFlowExecution
import VastitasKernel.LLVM.ExactFlowParse
import VastitasKernel.LLVM.FiniteCost

set_option autoImplicit false

/-! The LLVM module of a checked request: a program with an entry, or a library
of functions for a foreign caller. -/
namespace VastitasKernel.LLVM.ExactFlow
open MidIR PackageLink

/-- The entry of a request that observes bindings. Its lowering keeps each of
them, so the straight-line validator does not follow it. -/
def observedEntry {json : Lean.Json} {main : Bool} (req : Request json main) : Option Nat :=
  if req.checked.observations.isEmpty then none else (core req).main

/-- A library exports each public top-level function of the root package under
its index in the module. A program exports none. -/
def exportNames {json : Lean.Json} {main : Bool} (req : Request json main) (m : Module .execution) :
    Array (Option String) :=
  if m.entry.isSome then #[] else
    let owners := Std.HashSet.ofList (req.input.pureProgram.source.headers.indexed.declarations.filterMap fun d =>
      if d.owner.scope.path.isEmpty && d.owner.scope.package.source == req.input.root && d.kind == .function &&
        d.isPublic then some d.owner else none)
    m.functions.map fun f => if owners.contains f.id.owner then some f.id.owner.name else none

/-- The module of one request: the linked MidIR modules and their translation.
`straight` has a level for each function whose Core body is straight, and the
validator accepts each of them. -/
structure Artifact {json : Lean.Json} {main : Bool} (req : Request json main) (header : TargetHeader)
    extends OperatorSites.CheckedSites req where
  linked : Linked req
  straight : StraightLine.Levels (functions req) (observedEntry req) linked.originals linked.opt
  model : Code
  lowered : translate linked.exe header linked.outputs (exportNames req linked.exe) = some model
  target : model.header = header

/-- The value of the entry within the limits of one compilation. The returned
Core, both MidIR phases and the model give the same integer. -/
structure Evaluated {json : Lean.Json} {main : Bool} {req : Request json main} (linked : Linked req)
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

inductive Run {json : Lean.Json} {main : Bool} {req : Request json main} (linked : Linked req) (model : Code) where
  | evaluated (run : Evaluated linked model)
  | exhausted (run : Exhausted model)

/-- The module of an executable request and what one compilation knows of its run. -/
structure Program {json : Lean.Json} {main : Bool} (req : Request json main) (header : TargetHeader)
    extends Artifact req header where
  run : Run linked model

/-- The module of a request without an entry. A foreign caller borrows its
arguments to an exported function and owns the result. -/
structure Library {json : Lean.Json} (req : Request json false) (header : TargetHeader)
    extends Artifact req header where
  closed : model.entry = none

private def evaluate {json : Lean.Json} {main : Bool} {req : Request json main} (linked : Linked req)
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

/-- Translate the functions of a request. -/
def emit {json : Lean.Json} {main : Bool} (req : Request json main) (header : TargetHeader) :
    Option (Artifact req header) := do
  let linked ← link req true
  let ⟨model,lowered⟩ ← takeChecked (translate linked.exe header linked.outputs (exportNames req linked.exe))
  let ⟨target⟩ ← certify (model.header = header)
  return {
    toCheckedSites := ← OperatorSites.check req, linked,
    straight := ← StraightLine.Levels.compute (functions req) (observedEntry req) linked.originals linked.opt,
    model, lowered, target }

def compile {json : Lean.Json} {main : Bool} (req : Request json main) (header : TargetHeader) :
    Option (Program req header) := do
  let a ← emit req header
  let run ← (.evaluated <$> evaluate a.linked a.model) <|> ((exhaust a.model).map fun h => .exhausted h.down)
  return {toArtifact := a, run}

def library {json : Lean.Json} (req : Request json false) (header : TargetHeader) : Option (Library req header) := do
  let a ← emit req header
  let ⟨closed⟩ ← certify (a.model.entry = none)
  return {toArtifact := a, closed}

private theorem taken {α : Type} {x : Option α} {v : α} (h : x = some v) : takeChecked x = some ⟨v,h⟩ := by
  subst x; rfl

private theorem certified {P : Prop} [Decidable P] (h : P) : certify P = some ⟨h⟩ := dite_eq_left h

/-- `compile` returns every program whose link and levels are the computed ones
and that ran within the limits. The other fields leave no choice. A closed
proof can thus check each part alone. -/
theorem compile_complete {json : Lean.Json} {main : Bool} {req : Request json main} {header : TargetHeader}
    (p : Program req header) (e : Evaluated p.linked p.model) (ran : p.run = .evaluated e)
    (linked : link req true = some p.linked)
    (levels : StraightLine.Levels.compute (functions req) (observedEntry req) p.linked.originals p.linked.opt =
      some p.straight) : compile req header = some p := by
  obtain ⟨⟨checked, linking, straight, model, lowered, target⟩, run⟩ := p
  dsimp only at e ran linked levels
  subst ran
  have evaluated : evaluate linking model = some e := by
    obtain ⟨fuel, cost, value, modeled, core, opt, exe⟩ := e
    simp [evaluate, taken cost, taken modeled, certified core, certified opt, certified exe]
  have sites : OperatorSites.check req = some checked := by
    simp [OperatorSites.check, OperatorSites.ModuleSites.check_complete checked.toModuleSites]
  simp [compile, emit, linked, taken lowered, certified target, evaluated, sites, levels]

end VastitasKernel.LLVM.ExactFlow
