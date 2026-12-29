import VastitasKernel.MidIR.PackageObservation
import VastitasKernel.MidIR.StorageEffects
import VastitasKernel.MidIR.StorageGuards
import VastitasKernel.MidIR.StoragePlaces
import VastitasKernel.MidIR.StorageOrigins

set_option autoImplicit false

/-! The entry of a resource program as one more function of its MidIR module.

The checker expands every resource call of the entry into one schedule of
storage actions, scalar values and branches. `build` turns this schedule into
the blocks of the optimization phase: a value is a call of the Core function
of its body or a constant, a branch is a branch of the function, and an action
is an effect with its nominal operation. An action on storage with run-time
extents follows the tests of its extents and its guards, and a false test leads
to an exit of its own. `Function.perform` gives the execution phase. Each
physical call that the storage checkers resolved ends its block with an
`invoke`, whose failure edge leads to the one block that ends in `fail`. -/
namespace VastitasKernel.MidIR.StorageEntry
open Storage StorageEffects StorageShaped Indexed.Core.Semantics
open PackageLink (Request Linked certify takeChecked core passes)

/-! ## The schedule as blocks -/

/-- What the schedule names: the operation of each scalar body, and the
nominal operations at the address of their first instruction. -/
structure Names where
  value : Nat → Option (Opcode .optimization)
  meanings : Std.HashMap StorageNominal.Address (List StorageNominal.Meaning)

/-- A scalar slot of a schedule: its value and the type of the value. -/
abbrev Slot := Ref × Ty

/-- The storage with run-time extents between two statements: the frame of the
symbolic checker, the integer of each extent that passed its test and the
products of the GEMM operations that follow. -/
structure Shaping where
  frame : Shapes.Frame := {}
  extents : List (Symbol × Ref) := []
  products : List Shapes.Numerical.Product := []

/-- The blocks of a part of the schedule before its last one, and the
operations of the last block with the values in scope at its end. -/
structure Built where
  closed : Array (Block .optimization)
  ops : Array (Op .optimization)
  slots : List (Symbol × Slot)
  shaping : Option Shaping

/-- Place one event on storage with run-time extents. First each extent that has
no test yet passes the test of its range, then the guards of the event pass
theirs, and then the action is an effect. A GEMM takes the next product. -/
def event (c : Cursor) (slots : List (Symbol × Slot)) (shaping : Shaping) (e : Shapes.Event) :
    Option (Cursor × Shaping) := do
  let (frame, guards) ← match e with
    | .guard conditions => some (shaping.frame, conditions)
    | .action action => (Shapes.checkStep shaping.frame action).toOption.map fun step => (step.after, step.guards)
  let fresh := (e.references ++ guards.flatMap (·.references)).eraseDups.filter
    fun name => (shaping.extents.lookup name).isNone
  let mut c := c
  let mut extents := shaping.extents
  for name in fresh do
    let (value, type) ← slots.lookup name
    match type with
    | .int => extents := (name, value) :: extents
    | .nat =>
      let (next, integer) := c.place (.exactOp .natToInt) [value]
      c := next
      extents := (name, integer) :: extents
    | _ => none
  c ← c.require extents (fresh.flatMap rangeTests) .extent
  c ← c.require extents (guards.flatMap guardTests) .guard
  let .action action := e | return (c, {shaping with frame, extents})
  let (product, products) ← match action, shaping.products with
    | .gemm _, product :: rest => some (some product, rest)
    | .gemm _, [] => none
    | _, products => some (none, products)
  let effect : Effect := ⟨action, ← views shaping.frame action, product⟩
  let (next, _) := c.place (.shaped effect) (← effect.slots.mapM (extents.lookup ·))
  return (next, ⟨frame, extents, products⟩)

/-- The first `n` statements, when all of them are actions. -/
private def slice (n : Nat) (statements : List ValueFlow.Statement) : Option (List Action) := do
  let actions ← (statements.take n).mapM fun | .action a => some a | _ => none
  guard (actions.length == n)
  return actions

/-- The blocks of a part of a schedule, whose first operation follows `ops` in
the block `start`. `path` and `offset` give the address of the next action in
the plan, which has no values. The values of an arm end with it. A block has no
parameter, because no value leaves an arm. Storage with run-time extents has no
place in an arm. -/
def build (names : Names) : Nat → Nat → List (Nat × Bool) → Nat → List (Symbol × Slot) → Option Shaping →
    Array (Op .optimization) → List ValueFlow.Statement → Option Built
  | 0, _, _, _, _, _, _, _ => none
  | fuel + 1, start, path, offset, slots, shaping, ops, statements =>
    let effect (actions : List Action) (meaning : Option StorageNominal.Meaning) : Op .optimization :=
      ⟨.storage actions meaning, []⟩
    let (empty, here) := (names.meanings.getD (path, offset) []).partition (·.code.isEmpty)
    -- An operation without an instruction still has its place in the order.
    let marked := ops ++ (empty.map fun meaning => effect [] (some meaning)).toArray
    match statements with
    | [] => do
      guard here.isEmpty
      return ⟨#[], marked, slots, shaping⟩
    | .runtime e :: rest => do
      let (c, shaping) ← event ⟨start, #[], ops⟩ slots (← shaping) e
      let tail ← build names fuel c.block path offset slots (some shaping) c.ops rest
      return {tail with closed := c.closed ++ tail.closed}
    | .value name fragment arguments :: rest => do
      let op : Op .optimization := ⟨← names.value fragment, ← arguments.mapM fun x => (slots.lookup x).map (·.1)⟩
      build names fuel start path offset ((name, ⟨start, ops.size⟩, op.code.result) :: slots) shaping (ops.push op) rest
    | .action action@(.exchange _ access s slot) :: rest => do
      guard here.isEmpty
      let call := effect [action] none
      if access.reads then
        let reading := marked.push call
        let loaded := (slot, ⟨start, reading.size⟩, Ty.cell s)
        build names fuel start path (offset + 1) (loaded :: slots) shaping
          (reading.push ⟨.transfer s slot true, []⟩) rest
      else
        let (value, ty) ← slots.lookup slot
        guard (ty == Ty.cell s)
        build names fuel start path (offset + 1) slots shaping
          ((marked.push ⟨.transfer s slot false, [value]⟩).push call) rest
    | .action action :: rest => match here with
      | [] => build names fuel start path (offset + 1) slots shaping (marked.push (effect [action] none)) rest
      | [meaning] => do
        let actions ← slice meaning.code.length statements
        build names fuel start path (offset + actions.length) slots shaping
          (marked.push (effect actions (some meaning))) (statements.drop actions.length)
      | _ => none
    | .branch condition yes no :: rest => do
      guard here.isEmpty
      let (choice, ops) ← match condition with
        | .literal bit => some (⟨start, marked.size⟩, marked.push ⟨.boolean bit, []⟩)
        | .slot name => (slots.lookup name).map (·.1, marked)
      let first := start + 1
      let left ← build names fuel first ((offset, true) :: path) 0 slots none #[] yes
      let second := first + left.closed.size + 1
      let right ← build names fuel second ((offset, false) :: path) 0 slots none #[] no
      let join := second + right.closed.size + 1
      let tail ← build names fuel join path (offset + 1) slots shaping #[] rest
      let arm (b : Built) (last : Nat) := b.closed.push ⟨#[], b.ops, .jump ⟨join, ⟨last⟩, []⟩⟩
      let head : Block .optimization := ⟨#[], ops, .branch choice ⟨first, ⟨start⟩, []⟩ ⟨second, ⟨start⟩, []⟩⟩
      return {tail with closed := #[head] ++ arm left (second - 1) ++ arm right (join - 1) ++ tail.closed}

/-! ## The place of a value

A storage call ends a block, and a value that a later block needs passes through
each block before it. So a value has its place directly before the first
statement that needs it, and a program that defines many extents together needs
work in proportion to their number. A value has no effect, and the values of an
entry start from constants, so this order changes no result. -/

mutual

/-- The values that a statement reads. The guards of an event read extents that
this event or an earlier one names. -/
def reads : ValueFlow.Statement → List Symbol
  | .action (.exchange _ access _ slot) => if access.reads then [] else [slot]
  | .action _ => []
  | .runtime e => e.references
  | .value _ _ arguments => arguments
  | .branch condition yes no =>
    (match condition with | .slot name => [name] | .literal _ => []) ++ allReads yes ++ allReads no

def allReads : List ValueFlow.Statement → List Symbol
  | [] => []
  | s :: rest => reads s ++ allReads rest

end

/-- Take the values that `names` need from the ones that wait for their first
use, the last one first. `taken` and `left` are the two parts so far. -/
def take (names : Std.HashSet Symbol) (taken left : List ValueFlow.Statement) :
    List ValueFlow.Statement → List ValueFlow.Statement × List ValueFlow.Statement
  | [] => (taken, left.reverse)
  | s :: earlier => match s with
    | .value name _ arguments =>
      if names.contains name then take (names.insertMany arguments) (s :: taken) left earlier
      else take names taken (s :: left) earlier
    | _ => take names taken (s :: left) earlier

mutual

/-- A schedule with each value directly before its first use. `waiting` has the
values that no statement has read yet, the last one first. A branch reads what
its arms read, and the values that nothing reads stay at the end. -/
def sink (waiting : List ValueFlow.Statement) : List ValueFlow.Statement → List ValueFlow.Statement
  | [] => waiting.reverse
  | s :: rest => match s with
    | .value .. => sink (s :: waiting) rest
    | s => match reads s with
      | [] => sinkArms s :: sink waiting rest
      | names =>
        let (now, later) := take (.ofList names) [] [] waiting
        now ++ sinkArms s :: sink later rest

def sinkArms : ValueFlow.Statement → ValueFlow.Statement
  | .branch condition yes no => .branch condition (sink [] yes) (sink [] no)
  | s => s

end

/-- The nominal operations by address, in the order of the receipts. -/
def meaningsAt (placed : List StorageNominal.Placed) :
    Std.HashMap StorageNominal.Address (List StorageNominal.Meaning) :=
  placed.foldr (fun (address, meaning) table => table.alter address fun rest => some (meaning :: rest.getD [])) {}

/-- The nominal operations of a block. -/
def Block.meanings (b : Block .optimization) : List StorageNominal.Meaning :=
  b.ops.toList.filterMap fun op => match op.code with
    | .storage _ meaning => meaning
    | _ => none

/-- The blocks of a whole schedule that returns the value of the slot
`result`. They hold each placed operation and each product with run-time
extents once. -/
def blocks (value : Nat → Option (Opcode .optimization)) (placed : List StorageNominal.Placed)
    (products : List Shapes.Numerical.Product) (flow : List ValueFlow.Statement) (result : Symbol) :
    Option (Array (Block .optimization)) := do
  let built ← build ⟨value, meaningsAt placed⟩ 4097 0 [] 0 [] (some {products}) #[] (sink [] flow)
  let last := built.closed.size
  let blocks := built.closed.push ⟨#[], built.ops, .ret ⟨last⟩ (← built.slots.lookup result).1⟩
  guard ((blocks.toList.flatMap Block.meanings).length == placed.length && built.shaping.any (·.products.isEmpty))
  return blocks

/-! ## The physical calls -/

/-- The callee of the one physical call of an action. The other actions change
only the state of the storage checker. -/
def callee? : Action → Option Callee
  | .allocate .. => some .allocate
  | .drop _ => some .drop
  | .fill .. => some .fill
  | .store .. => some .store
  | .expect .. => some .expect
  | .exchange .. => some .exchange
  | .copy source target => if source == target then none else some .copy
  | .pack3 .. => some .pack3
  | .regroup3 .. => some .regroup3
  | .gemm _ => some .gemm
  | .diagonalAdjoint _ => some .diagonalAdjoint
  | .diagonalScale _ => some .diagonalScale
  | .diagonalPair _ => some .diagonalPair
  | .move .. | .borrow .. | .release _ | .transpose _ | .captureDependency .. | .requireDependency _ |
    .forgetDependency _ => none

/-- The actions of a block at the extents of a run, in order. -/
def Block.actions (values : Shapes.Valuation) (b : Block .optimization) : List Action :=
  b.ops.toList.flatMap fun op => match op.code with
    | .storage actions _ => actions
    | .shaped effect => [effect.at values]
    | _ => []

/-- The callees of an operation. They do not depend on the extents. -/
def callees (code : Opcode .optimization) : List Callee :=
  match code with
  | .storage actions _ => actions.filterMap callee?
  | .shaped effect => (callee? (effect.at fun _ => 0)).toList
  | _ => []

def Block.callees (b : Block .optimization) : List Callee := b.ops.toList.flatMap fun op => StorageEntry.callees op.code

/-- The place of the physical call that ends a block. -/
def Block.site? (b : Block .execution) : Option (Site Ref) :=
  match b.term with
  | .invoke site .. => some site
  | _ => none

/-- The places of the physical calls of a function in the order of its blocks. -/
def calls (f : Function .execution) : List (Site Ref) := f.blocks.toList.filterMap Block.site?

/-- The execution phase of a function with effects. The actions take the call
sites of the checked schedule in order, and each site must have the callee of
its action. It reads the extents from the operands of the action. A block of
the optimization phase becomes one block for each of its calls and a last one
with its terminator. -/
def Function.perform (env : Indexed.Environment) (f : Function .optimization) (sites : List (Site Symbol)) :
    Option (Function .execution) := do
  guard (validFunction env f)
  let counts := f.blocks.map fun b => (Block.callees b).length + 1
  -- The first block of the execution phase for each block of the other phase.
  let starts := (counts.foldl (fun (starts, next) n => (starts.push next, next + n)) (#[], 0)).1
  let failed := counts.foldl (· + ·) 0
  let mut blocks : Array (Block .execution) := #[]
  let mut sites := sites
  let mut refs : Std.HashMap Ref Ref := {}
  for (b, i) in f.blocks.toList.zipIdx do
    guard (b.params.isEmpty && starts[i]? == some blocks.size)
    let mut ops : Array (Op .execution) := #[]
    for (op, j) in b.ops.toList.zipIdx do
      match op.code with
      | .storage .. | .shaped _ =>
        let extents := Evaluation.opExtents op
        for target in callees op.code do
          let site :: rest := sites | none
          guard (site.target == target)
          let site ← site.mapM fun name => (extents.lookup name).bind (refs[·]?)
          let here := blocks.size
          blocks := blocks.push ⟨#[], ops, .invoke site ⟨here + 1, ⟨here⟩, []⟩ ⟨failed, ⟨here⟩, []⟩⟩
          ops := #[]
          sites := rest
      | code =>
        refs := refs.insert ⟨i, j⟩ ⟨blocks.size, ops.size⟩
        ops := ops.push ⟨← code.execute env, ← op.args.mapM (refs[·]?)⟩
    let here := blocks.size
    let edge (e : Edge) : Option Edge := do
      guard e.args.isEmpty
      return ⟨← starts[e.dest]?, ⟨here⟩, []⟩
    let term : Terminator ← match b.term with
      | .ret _ value => do pure (.ret ⟨here⟩ (← refs[value]?))
      | .jump e => do pure (.jump (← edge e))
      | .branch choice yes no => do pure (.branch (← refs[choice]?) (← edge yes) (← edge no))
      | .fail _ refusal => pure (.fail ⟨here⟩ refusal)
      | .invoke .. => none
    blocks := blocks.push ⟨#[], ops, term⟩
  guard (sites.isEmpty && blocks.size == failed)
  if blocks.any (Block.site? · |>.isSome) then blocks := blocks.push ⟨#[], #[], .fail ⟨failed⟩⟩
  let out : Function .execution := { f with blocks }
  guard (validFunction env out)
  return out

/-! ## The entry of a request -/

/-- The checked schedule of a resource entry with its context. -/
abbrev context {json main} (req : Request json main) (entry : Nat) (selected : req.input.entry = some entry) :
    Storage.Functions.Context := (req.checked.execution entry selected).checked.context

/-- The products of the GEMM operations with run-time extents, in the order of
the schedule. -/
def products (c : Storage.Functions.Context) : List Shapes.Numerical.Product :=
  c.shapes.products.toList.map (·.checked.product)

/-- The operation that gives the value of a scalar body: its constant, or the
call of its Core function in the linked module. -/
def valueOf {json main} {req : Request json main} (linked : Linked req) (fragment : Nat) :
    Option (Opcode .optimization) := do
  let target ← req.checked.targets.entries[fragment]?
  match PackageLink.constantAt req target.function with
  | some constant => return constant
  | none =>
    let f ← linked.opt.functions[← linked.originals.idxOf? target.function]?
    return .call f.target

/-- The entry has the declaration of the resource function `main`. It is the
last function of the module. No prepared definition has its specialization. -/
def function {json main} {req : Request json main} (linked : Linked req) (owner : Namespace.Owner)
    (blocks : Array (Block .optimization)) : Function .optimization :=
  ⟨⟨owner⟩, linked.opt.functions.size, ⟨(passes req).compiler.input.prepared.size, []⟩, #[], .int, blocks⟩

/-- A module with one more function as its entry. -/
def withEntry {p : Phase} (m : Module p) (f : Function p) : Module p :=
  {m with functions := m.functions.push f, entry := some m.functions.size}

/-- The resource entry of a request in both phases, over the linked functions
that it calls. -/
structure Checked {json main} {req : Request json main} (linked : Linked req) where
  entry : Nat
  selected : req.input.entry = some entry
  owner : Namespace.Owner
  ownerAt : req.checked.lowered.owners[entry]? = some owner
  namedMain : owner.scope.package.source = req.input.root ∧ owner.scope.path = [] ∧ owner.name = "main"
  result : Symbol
  returned : (context req entry selected).returnedValue = some (result, .int)
  /-- No observation has a place in the schedule. -/
  silent : linked.outputs = #[]
  body : Array (Block .optimization)
  built : blocks (valueOf linked) (StorageNominal.ofContext (context req entry selected))
    (products (context req entry selected)) (context req entry selected).flow.toList result = some body
  /-- The plan of the storage with constant extents. -/
  physical : Physical (req.checked.execution entry selected).checked.statements
  /-- The source of each `expect` of the schedule. -/
  reports : List (List SourcePlace)
  reported : StoragePlaces.reports req.input.root req.input req.checked.lowered.functions entry = some reports
  /-- The places of the calls of the whole schedule, first without the source of
  each `expect` and then with it. -/
  scheduled : List (Site Symbol)
  resolved : sites (context req entry selected).flow.toList physical = some scheduled
  places : List (Site Symbol)
  located : StoragePlaces.locate reports scheduled = some places
  performed : Function .execution
  phase : Function.perform linked.opt.env (function linked owner body) places = some performed
  /-- Both arms of every branch keep their calls, in the order of the schedule. -/
  complete : (calls performed).map Site.shape = places.map Site.shape
  optValid : (withEntry linked.opt (function linked owner body)).valid = true
  exeValid : (withEntry linked.exe performed).valid = true

namespace Checked
variable {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req}

/-- The optimization phase of the whole module. -/
def opt (s : Checked linked) : Module .optimization := withEntry linked.opt (function linked s.owner s.body)

/-- The execution phase of the whole module. -/
def exe (s : Checked linked) : Module .execution := withEntry linked.exe s.performed

end Checked

/-- Add the resource entry of a request to its linked functions. -/
def check {json main} {req : Request json main} (linked : Linked req) : Option (Checked linked) := do
  let ⟨entry, selected⟩ ← takeChecked req.input.entry
  let ⟨owner, ownerAt⟩ ← takeChecked req.checked.lowered.owners[entry]?
  let ⟨namedMain⟩ ← certify (owner.scope.package.source = req.input.root ∧ owner.scope.path = [] ∧ owner.name = "main")
  let (result, _) ← (context req entry selected).returnedValue
  let ⟨returned⟩ ← certify ((context req entry selected).returnedValue = some (result, .int))
  let ⟨silent⟩ ← certify (linked.outputs = #[])
  let ⟨body, built⟩ ← takeChecked (blocks (valueOf linked) (StorageNominal.ofContext (context req entry selected))
    (products (context req entry selected)) (context req entry selected).flow.toList result)
  let physical ← StorageEffects.physical (req.checked.execution entry selected).checked.statements
  let ⟨reports, reported⟩ ← takeChecked
    (StoragePlaces.reports req.input.root req.input req.checked.lowered.functions entry)
  let ⟨scheduled, resolved⟩ ← takeChecked (sites (context req entry selected).flow.toList physical)
  let ⟨places, located⟩ ← takeChecked (StoragePlaces.locate reports scheduled)
  let ⟨performed, phase⟩ ← takeChecked (Function.perform linked.opt.env (function linked owner body) places)
  let ⟨complete⟩ ← certify ((calls performed).map Site.shape = places.map Site.shape)
  let ⟨optValid⟩ ← certify ((withEntry linked.opt (function linked owner body)).valid = true)
  let ⟨exeValid⟩ ← certify ((withEntry linked.exe performed).valid = true)
  return ⟨entry, selected, owner, ownerAt, namedMain, result, returned, silent, body, built, physical, reports,
    reported, scheduled, resolved, places, located, performed, phase, complete, optValid, exeValid⟩

/-! ## The run of a schedule -/

/-- What a run of a schedule leaves: the values in scope, unless a guard stopped
the run, and the plan that it ran. The plan has the chosen condition of each
branch and the extents of each action. -/
structure Outcome where
  slots : Option (List (Symbol × Value))
  plan : List Statement

/-- The size of a scalar value as a signed native integer. -/
def narrow : Value → Option Nat
  | .natural n => Shapes.narrowNat n
  | .integer n => Shapes.narrowInt n
  | _ => none

/-- The extents that the slots of a run give. -/
def valuation (slots : List (Symbol × Value)) : Shapes.Valuation := fun name =>
  ((slots.lookup name).bind narrow).getD 0

/-- The next frame of the symbolic checker, the guards of an event and its action
at the extents of a run. -/
def eventAt (values : Shapes.Valuation) (frame : Shapes.Frame) : Shapes.Event →
    Option (Shapes.Frame × List Shapes.Guard × List Statement)
  | .guard conditions => some (frame, conditions, [])
  | .action action => (Shapes.checkStep frame action).toOption.map fun step =>
    (step.after, step.guards, [.action (Shapes.action values frame action)])

/-- The extents of an event have native sizes, and its guards hold. -/
def admits (slots : List (Symbol × Value)) (e : Shapes.Event) (guards : List Shapes.Guard) : Bool :=
  (e.references ++ guards.flatMap (·.references)).all (fun name => ((slots.lookup name).bind narrow).isSome) &&
    guards.all (·.eval (valuation slots))

/-- Run a schedule with the values of its scalar bodies. The arm that a branch
does not take keeps its actions. An arm has no storage with run-time extents, so
its run has no frame. The run stops at the first event whose extents or guards
fail, before its action. -/
def run (call : Nat → List Value → Option Value) :
    Option Shapes.Frame → List (Symbol × Value) → List ValueFlow.Statement → Option Outcome
  | _, slots, [] => some ⟨some slots, []⟩
  | none, _, .runtime _ :: _ => none
  | some frame, slots, .runtime e :: rest => do
    let (next, guards, actions) ← eventAt (valuation slots) frame e
    if admits slots e guards then
      let after ← run call (some next) slots rest
      return ⟨after.slots, actions ++ after.plan⟩
    else return ⟨none, []⟩
  | frame, slots, .action action :: rest => do
    let after ← run call frame slots rest
    return ⟨after.slots, .action action :: after.plan⟩
  | frame, slots, .value name fragment arguments :: rest => do
    let value ← call fragment (← arguments.mapM (List.lookup · slots))
    run call frame ((name, value) :: slots) rest
  | frame, slots, .branch condition yes no :: rest => do
    let choice : Value ← match condition with
      | .literal bit => some (.boolean bit)
      | .slot name => slots.lookup name
    match choice with
    | .boolean true =>
      let taken ← run call none slots yes
      let after ← run call frame slots rest
      return ⟨after.slots, .branch true taken.plan (ValueFlow.project no) :: after.plan⟩
    | .boolean false =>
      let taken ← run call none slots no
      let after ← run call frame slots rest
      return ⟨after.slots, .branch false (ValueFlow.project yes) taken.plan :: after.plan⟩
    | _ => none

/-- The actions of the arms that the literal conditions of a plan select. -/
def selectedActions : List Statement → List Action
  | [] => []
  | .action action :: rest => action :: selectedActions rest
  | .branch true yes _ :: rest => selectedActions yes ++ selectedActions rest
  | .branch false _ no :: rest => selectedActions no ++ selectedActions rest

/-- The value of a scalar body in the returned Core. -/
def scalarValue {json main} (req : Request json main) (fuel fragment : Nat) (args : List Value) : Option Value := do
  let target ← req.checked.targets.entries[fragment]?
  let f ← (core req).functions.find? (·.id == target.function)
  eval (core req) fuel (← bindArguments f.parameters args) f.body

/-- The run of the source entry: the value that it returns, unless a guard
stopped it, and its plan. -/
def source {json main} (req : Request json main) (entry : Nat) (selected : req.input.entry = some entry)
    (result : Symbol) (fuel : Nat) : Option (Option Value × List Statement) := do
  let after ← run (scalarValue req fuel) (some {}) [] (context req entry selected).flow.toList
  match after.slots with
  | some slots => return (some (← slots.lookup result), after.plan)
  | none => return (none, after.plan)

/-- The run of the entry of a module. As in `Evaluation.invoke`, the entry takes
one level of the call depth. -/
def traceEntry {p : Phase} (m : Module p) : Nat → Option Evaluation.Trace
  | 0 => none
  | depth + 1 => do
    let f ← m.functions[← m.entry]?
    Evaluation.traceWith m.env f ⟨Evaluation.invoke m depth, Evaluation.primitiveValue m⟩ []

/-- The extents that the effects of a run read. -/
def extentsOf (t : Evaluation.Trace) : Shapes.Valuation := fun name => (t.extents.lookup name).getD 0

/-- The actions of the entered blocks at the extents of the run, in order. -/
def visitedActions (f : Function .optimization) (t : Evaluation.Trace) : List Action :=
  t.path.flatMap fun i => (f.blocks[i]?.map (Block.actions (extentsOf t))).getD []

/-- The physical calls of the entered blocks of the optimization phase, in
order. As in `Function.perform`, the actions of the blocks take the call sites
of the checked schedule one after another. -/
def plannedCalls (f : Function .optimization) (places : List (Site Symbol)) (t : Evaluation.Trace) :
    Option (List Call) :=
  let groups := (f.blocks.foldl (init := ((#[] : Array (List (Site Symbol))), places)) fun (groups, rest) b =>
    let n := (Block.callees b).length
    (groups.push (rest.take n), rest.drop n)).1
  (t.path.flatMap fun i => groups[i]?.getD []).mapM (·.call (t.extents.lookup ·))

/-- One run of a resource entry within the limits of a compilation, for a
storage runtime in which every call succeeds. The source and both phases return
the same integer, or all stop at a false guard. They perform the same actions,
and the calls are those that the storage checker resolves for the source plan,
which has the chosen arms and the extents of the run. A run that returns a value
leaves no owner and no loan. -/
structure Performed {json main} {req : Request json main} {linked : Linked req} (s : Checked linked)
    (fuel : Nat) (value : Option Int) where
  plan : List Statement
  ran : source req s.entry s.selected s.result fuel = some (value.map .integer, plan)
  state : State
  calls : List Call
  planned : planCalls plan = some (state, calls)
  settled : value.isSome = true → state.allocations = [] ∧ state.loans = []
  opt : Evaluation.Trace
  optRan : traceEntry s.opt fuel = some opt
  optValue : opt.value = value.map .integer
  actions : visitedActions (function linked s.owner s.body) opt = selectedActions plan
  logical : plannedCalls (function linked s.owner s.body) s.places opt = some calls
  exe : Evaluation.Trace
  exeRan : traceEntry s.exe fuel = some exe
  exeValue : exe.value = value.map .integer
  performed : exe.calls = calls

def Performed.check {json main} {req : Request json main} {linked : Linked req} (s : Checked linked)
    (fuel : Nat) (value : Option Int) : Option (Performed s fuel value) := do
  let ⟨(_, plan), _⟩ ← takeChecked (source req s.entry s.selected s.result fuel)
  let ⟨ran⟩ ← certify (source req s.entry s.selected s.result fuel = some (value.map .integer, plan))
  let ⟨(state, calls), planned⟩ ← takeChecked (planCalls plan)
  let ⟨settled⟩ ← certify (value.isSome = true → state.allocations = [] ∧ state.loans = [])
  let ⟨opt, optRan⟩ ← takeChecked (traceEntry s.opt fuel)
  let ⟨optValue⟩ ← certify (opt.value = value.map .integer)
  let ⟨actions⟩ ← certify (visitedActions (function linked s.owner s.body) opt = selectedActions plan)
  let ⟨logical⟩ ← certify (plannedCalls (function linked s.owner s.body) s.places opt = some calls)
  let ⟨exe, exeRan⟩ ← takeChecked (traceEntry s.exe fuel)
  let ⟨exeValue⟩ ← certify (exe.value = value.map .integer)
  let ⟨performed⟩ ← certify (exe.calls = calls)
  return ⟨plan, ran, state, calls, planned, settled, opt, optRan, optValue, actions, logical, exe, exeRan, exeValue, performed⟩

end VastitasKernel.MidIR.StorageEntry
