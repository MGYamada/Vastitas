import VastitasKernel.IndexedSemantics
import VastitasKernel.Limits

set_option autoImplicit false

/-! Bound the cost of observing the closed, pure finite entry before running
the existing Core semantics. A shared callee contributes its cost separately
at every syntactic call site. Independent branch arms are both charged. -/
namespace VastitasKernel.LLVM.FiniteCost
open Indexed Indexed.Core Indexed.Core.Semantics

private def outside : Nat := Limits.elaborationWork + 1

/-- Size of the checked declarations used to recover table data at run time.
Direct tables charge their own axes, rows and output. Recovering a projected
Hom or Monad also rebuilds finite model maps from the declaration environment. -/
private structure Sizes where
  symbols : Nat
  declarations : Nat
  model : Nat
  rows : Std.HashMap DeclId Nat
  arrows : Std.HashMap DeclId Nat
  oppositeWork : Std.HashMap DeclId Nat

private def sizes (m : Module) : Sizes := Id.run do
  let env := m.declarations.indexed
  let mut rows := {}
  let mut model := env.length
  for item in env do
    let n := match item.declaration with
      | .finiteCarrier tags => tags.length
      | .finiteTable axes _ data | .composableTable axes _ _ _ data =>
        (axes.length + 1) * data.length
      | _ => 0
    if n > 0 then rows := rows.insert item.id n
    model := model + n
  let mut arrows := {}
  for item in env do
    if let .finiteCategory _ graph := item.declaration then
      arrows := arrows.insert item.id (rows.getD graph.arrows 0)
  let views := env.filter fun entry => match entry.declaration with
    | .finiteOpposite .. => true
    | _ => false
  let mut oppositeWork := {}
  if !views.isEmpty then
    let byId := Std.HashMap.ofList (env.map fun entry => (entry.id, entry.declaration))
    -- A view can cross at most this many distinct declarations in an accepted graph.
    let scan := env.length * min views.length (Limits.namespaceResolution + 1)
    for item in views do
      oppositeWork := oppositeWork.insert item.id scan
      if let some (_, fields, _) := FiniteCategories.describe (fun id => byId[id]?)
          (Limits.namespaceResolution + 1) item.id then
        arrows := arrows.insert item.id (rows.getD fields.arrows 0)
  return ⟨m.functions.length, env.length, model, rows, arrows, oppositeWork⟩

private def sortWork (s : Sizes) : FiniteSort → Nat
  | .carrier id => s.declarations + s.rows.getD id 0
  | .hom owner .. => s.model + s.oppositeWork.getD owner 0

private def lookupWork (s : Sizes) (site : FiniteLookup) : Nat :=
  let rows := s.rows.getD site.table 0
  let axes := (site.inputs.map (sortWork s)).sum
  let base := s.declarations + rows + axes + sortWork s site.output
  match site.category, site.inputs with
  | none, _ => base
  | some category, [_, _] =>
    -- restrictComposition checks membership in the output Hom for each row.
    -- A binary table has three cells per row. Its output fiber is a subset
    -- of the selected category's arrow carrier.
    base + s.model + s.oppositeWork.getD category 0 + (rows / 3) * s.arrows.getD category 0
  | some _, _ => base + s.model

private structure Work where
  nodes : Nat
  units : Nat
  deriving Inhabited

private def atom (nodes : Nat) (extra : Nat := 0) : Work := ⟨nodes, nodes + extra⟩

private instance : Add Work := ⟨fun a b => ⟨a.nodes + b.nodes, a.units + b.units⟩⟩

/-- Execution fuel that a loop adds. The boxed evaluator runs first and accepts
fewer iterations (`MidIR.Evaluation.loopSteps`). -/
private def loopFuel := 32769

private def flowNodes (flow : Indexed.Core.Flow) : Work :=
  let units := 1 + flow.nodes
  ⟨if flow.loops then units + loopFuel else units, units⟩

private def localWork (exact : Bool) (s : Sizes) : Indexed.Core.Term → Work
  | .unit | .integer _ | .natural _ | .boolean _ | .real .. | .variable .. => atom 1
  | .natToInt arg => if exact then atom 1 + localWork exact s arg else atom outside
  | .pair _ a b => if exact then atom 1 + localWork exact s a + localWork exact s b else atom outside
  | .project _ _ a => if exact then atom 1 + localWork exact s a else atom outside
  | .finiteTag t _ => atom 1 (sortWork s t)
  | .finiteLookup site args => atom (1 + args.length) (lookupWork s site)
  | .unary .neg (.integer _) _ => atom 2
  | .unary .neg arg _ | .unary (.scalar ..) arg _ | .unary (.absent _) arg _ | .unary .present arg _
  | .unary .isPresent arg _ | .unary (.payload _) arg _ | .unary (.emptyVec _) arg _ | .unary .length arg _
  | .unary (.literal ..) arg _ | .unary (.widen _) arg _ | .unary (.encode _) arg _ | .unary (.decode _) arg _
  | .unary (.success _) arg _ | .unary (.failure _) arg _
  | .unary .isSuccess arg _ | .unary (.successValue ..) arg _ | .unary (.failureValue ..) arg _
  | .unary (.fault _) arg _ | .unary .faultTag arg _ | .unary (.faultPart _) arg _
  | .unary (.text _) arg _ | .unary .byteLength arg _ | .unary .scalarLength arg _ =>
    if exact then atom 1 + localWork exact s arg else atom outside
  | .unary .not arg _ => atom 1 + localWork exact s arg
  | .binary op a b _ =>
    match op with
    | .eq | .ne | .and | .or => atom 1 + localWork exact s a + localWork exact s b
    | .add | .sub | .mul | .div | .lt | .le | .gt | .ge | .complex _ | .push | .item | .boundary =>
      if exact then atom 1 + localWork exact s a + localWork exact s b else atom outside
  | .call _ args substitution _ => if substitution.isEmpty || exact then
      args.foldl (fun w t => w + localWork exact s t) (atom 1 s.symbols) else atom outside
  -- `ExactFlow.Code.evaluate` bounds the work inside a call before Core runs.
  | .primitive _ args _ =>
    if exact then args.foldl (fun w t => w + localWork exact s t) (atom 1 s.declarations) else atom outside
  | .scope body | .ascribe _ body => atom 1 + localWork exact s body
  | .letE _ a b => atom 1 + localWork exact s a + localWork exact s b
  | .branch c a b _ => atom 1 + localWork exact s c + localWork exact s a + localWork exact s b
  | .region _ _ flow body => if flow.loops && !exact then atom outside else
      flow.terms.foldl (fun w t => w + localWork exact s t) (flowNodes flow) + localWork exact s body
  | .pack _ witness fields => if exact then
      fields.foldl (fun w t => w + localWork exact s t) (atom 1 + localWork exact s witness) else atom outside
  | .unpack _ _ package body => if exact then atom 1 + localWork exact s package + localWork exact s body
      else atom outside
decreasing_by flow_decreasing

private structure FunctionCost where
  localCost : Work
  calls : List Nat

private abbrev Costs := Std.HashMap Nat Work

private def expanded (fs : Array FunctionCost) : Nat → Nat → StateT Costs Option Work
  | 0, _ => failure
  | depth+1, id => do
    if let some known := (← get)[id]? then return known
    let cost ← liftM (fs[id]?)
    let mut work := cost.localCost
    guard (work.units ≤ Limits.elaborationWork)
    for callee in cost.calls do
      work := work + (← expanded fs depth callee)
      guard (work.units ≤ Limits.elaborationWork)
    modify (·.insert id work)
    return work

/-- The cost of each function at its symbol. The symbols are dense. The list of
functions starts with the generated reverse functions, which have the last ones. -/
private def functionCosts (exact : Bool) (s : Sizes) (m : Module) : Option (Array FunctionCost) := do
  let mut slots : Array (Option FunctionCost) := Array.replicate m.functions.length none
  for f in m.functions do
    guard (slots[f.id]?.any Option.isNone)
    slots := slots.set! f.id (some ⟨localWork exact s f.body, f.body.callIds⟩)
  slots.mapM id

/-- Repeated calls each pay for their callee's complete table work. Only the
node count is used as execution fuel. -/
def entryWith (exact : Bool) (m : Module) : Option Nat := do
  let start ← m.main
  let s := sizes m
  let costs ← functionCosts exact s m
  let cost ← (expanded costs costs.size start).run' {}
  return cost.nodes

def entry := entryWith false

/-- The cost of one run of each listed function, one after another. A repeated
function pays each time. -/
def functionsWith (exact : Bool) (m : Module) (starts : List Nat) : Option Nat := do
  let costs ← functionCosts exact (sizes m) m
  let run : StateT Costs Option Work := starts.foldlM (init := atom 1) fun work id => do
    let work := work + (← expanded costs costs.size id)
    guard (work.units ≤ Limits.elaborationWork)
    return work
  return (← run.run' {}).nodes

/-- Presentation only: a count that no longer matters to a reader. -/
def shownUnits := 10^12

private def total (fs : Array FunctionCost) : Nat → Nat → StateT (Std.HashMap Nat Nat) Option Nat
  | 0, _ => failure
  | depth+1, id => do
    if let some known := (← get)[id]? then return known
    let cost ← liftM (fs[id]?)
    let mut units := cost.localCost.units
    for callee in cost.calls do units := min shownUnits (units + (← total fs depth callee))
    modify (·.insert id units)
    return units

/-- Presentation only: the expanded work of each function that the entry
reaches, and of a term with its calls, up to `shownUnits`. -/
def expansion (exact : Bool) (m : Module) : Option (Std.HashMap Nat Nat × (Indexed.Core.Term → Nat)) := do
  let s := sizes m
  let costs ← functionCosts exact s m
  let (_, units) ← (total costs costs.size (← m.main)).run {}
  return (units, fun term =>
    term.callIds.foldl (fun sum id => sum + units.getD id 0) (localWork exact s term).units)

/-- Enter by the actual symbol and parameter binder of the accepted Core. -/
def coreEntry (m : Module) (fuel : Nat) : Option Value := do
  let id ← m.main
  let f ← m.functions.find? (·.id == id)
  eval m fuel (← bindArguments f.parameters []) f.body

end VastitasKernel.LLVM.FiniteCost
