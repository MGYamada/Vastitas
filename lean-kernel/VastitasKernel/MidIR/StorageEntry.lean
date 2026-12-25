import VastitasKernel.MidIR.PackageObservation
import VastitasKernel.MidIR.StorageEffects
import VastitasKernel.MidIR.StorageOrigins

set_option autoImplicit false

/-! The entry of a resource program as one more function of its MidIR module.

The checker expands every resource call of the entry into one schedule of
storage actions, scalar values and branches. `build` turns this schedule into
the blocks of the optimization phase: a value is a call of the Core function
of its body or a constant, a branch is a branch of the function, and an action
is an effect with its nominal operation. `Function.perform` gives the execution
phase. Each physical call that the storage checker resolved ends its block with
an `invoke`, whose failure edge leads to the one block that ends in `fail`. -/
namespace VastitasKernel.MidIR.StorageEntry
open Storage StorageEffects Indexed.Core.Semantics
open PackageLink (Request Linked certify takeChecked core passes)

/-! ## The schedule as blocks -/

/-- What the schedule names: the operation of each scalar body, and the
nominal operations at the address of their first instruction. -/
structure Names where
  value : Nat → Option (Opcode .optimization)
  meanings : Std.HashMap StorageNominal.Address (List StorageNominal.Meaning)

/-- The blocks of a part of the schedule before its last one, and the
operations of the last block with the values in scope at its end. -/
structure Built where
  closed : Array (Block .optimization)
  ops : Array (Op .optimization)
  slots : List (Symbol × Ref)

/-- The first `n` statements, when all of them are actions. -/
private def slice (n : Nat) (statements : List ValueFlow.Statement) : Option (List Action) := do
  let actions ← (statements.take n).mapM fun | .action a => some a | _ => none
  guard (actions.length == n)
  return actions

/-- The blocks of a part of a schedule, whose first operation follows `ops` in
the block `start`. `path` and `offset` give the address of the next action in
the plan, which has no values. The values of an arm end with it. A block has no
parameter, because no value leaves an arm. -/
def build (names : Names) : Nat → Nat → List (Nat × Bool) → Nat → List (Symbol × Ref) →
    Array (Op .optimization) → List ValueFlow.Statement → Option Built
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, start, path, offset, slots, ops, statements =>
    let effect (actions : List Action) (meaning : Option StorageNominal.Meaning) : Op .optimization :=
      ⟨.storage actions meaning, []⟩
    let (empty, here) := (names.meanings.getD (path, offset) []).partition (·.code.isEmpty)
    -- An operation without an instruction still has its place in the order.
    let marked := ops ++ (empty.map fun meaning => effect [] (some meaning)).toArray
    match statements with
    | [] => do
      guard here.isEmpty
      return ⟨#[], marked, slots⟩
    | .runtime _ :: _ => none
    | .value name fragment arguments :: rest => do
      let op : Op .optimization := ⟨← names.value fragment, ← arguments.mapM (List.lookup · slots)⟩
      build names fuel start path offset ((name, ⟨start, ops.size⟩) :: slots) (ops.push op) rest
    | .action action :: rest => match here with
      | [] => build names fuel start path (offset + 1) slots (marked.push (effect [action] none)) rest
      | [meaning] => do
        let actions ← slice meaning.code.length statements
        build names fuel start path (offset + actions.length) slots (marked.push (effect actions (some meaning)))
          (statements.drop actions.length)
      | _ => none
    | .branch condition yes no :: rest => do
      guard here.isEmpty
      let (choice, ops) ← match condition with
        | .literal bit => some (⟨start, marked.size⟩, marked.push ⟨.boolean bit, []⟩)
        | .slot name => (slots.lookup name).map (·, marked)
      let first := start + 1
      let left ← build names fuel first ((offset, true) :: path) 0 slots #[] yes
      let second := first + left.closed.size + 1
      let right ← build names fuel second ((offset, false) :: path) 0 slots #[] no
      let join := second + right.closed.size + 1
      let tail ← build names fuel join path (offset + 1) slots #[] rest
      let arm (b : Built) (last : Nat) := b.closed.push ⟨#[], b.ops, .jump ⟨join, ⟨last⟩, []⟩⟩
      let head : Block .optimization := ⟨#[], ops, .branch choice ⟨first, ⟨start⟩, []⟩ ⟨second, ⟨start⟩, []⟩⟩
      return {tail with closed := #[head] ++ arm left (second - 1) ++ arm right (join - 1) ++ tail.closed}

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
`result`. They hold each placed operation once. -/
def blocks (value : Nat → Option (Opcode .optimization)) (placed : List StorageNominal.Placed)
    (flow : List ValueFlow.Statement) (result : Symbol) : Option (Array (Block .optimization)) := do
  let built ← build ⟨value, meaningsAt placed⟩ 4097 0 [] 0 [] #[] flow
  let last := built.closed.size
  let blocks := built.closed.push ⟨#[], built.ops, .ret ⟨last⟩ (← built.slots.lookup result)⟩
  guard ((blocks.toList.flatMap Block.meanings).length == placed.length)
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
  | .copy source target => if source == target then none else some .copy
  | .pack3 .. => some .pack3
  | .regroup3 .. => some .regroup3
  | .gemm _ => some .gemm
  | .diagonalAdjoint _ => some .diagonalAdjoint
  | .diagonalScale _ => some .diagonalScale
  | .diagonalPair _ => some .diagonalPair
  | .move .. | .borrow .. | .release _ | .transpose _ | .captureDependency .. | .requireDependency _ |
    .forgetDependency _ => none

/-- The actions of a block, in order. -/
def Block.actions (b : Block .optimization) : List Action :=
  b.ops.toList.flatMap fun op => match op.code with
    | .storage actions _ => actions
    | _ => []

/-- The physical call that ends a block. -/
def Block.call? (b : Block .execution) : Option Call :=
  match b.term with
  | .invoke call .. => some call
  | _ => none

/-- The physical calls of a function in the order of its blocks. -/
def calls (f : Function .execution) : List Call := f.blocks.toList.filterMap Block.call?

/-- The execution phase of a function with effects. The actions take the calls
of the checked plan in order, and each call must have the callee of its action.
A block of the optimization phase becomes one block for each of its calls and a
last one with its terminator. -/
def Function.perform (env : Indexed.Environment) (f : Function .optimization) (calls : List Call) :
    Option (Function .execution) := do
  guard (validFunction env f)
  let counts := f.blocks.map fun b => ((Block.actions b).filterMap callee?).length + 1
  -- The first block of the execution phase for each block of the other phase.
  let starts := (counts.foldl (fun (starts, next) n => (starts.push next, next + n)) (#[], 0)).1
  let failed := counts.foldl (· + ·) 0
  let mut blocks : Array (Block .execution) := #[]
  let mut calls := calls
  let mut refs : Std.HashMap Ref Ref := {}
  for (b, i) in f.blocks.toList.zipIdx do
    guard (b.params.isEmpty && starts[i]? == some blocks.size)
    let mut ops : Array (Op .execution) := #[]
    for (op, j) in b.ops.toList.zipIdx do
      match op.code with
      | .storage actions _ =>
        for target in actions.filterMap callee? do
          let call :: rest := calls | none
          guard (call.target == target)
          let here := blocks.size
          blocks := blocks.push ⟨#[], ops, .invoke call ⟨here + 1, ⟨here⟩, []⟩ ⟨failed, ⟨here⟩, []⟩⟩
          ops := #[]
          calls := rest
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
      | .invoke .. | .fail _ => none
    blocks := blocks.push ⟨#[], ops, term⟩
  guard (calls.isEmpty && blocks.size == failed)
  if blocks.any (Block.call? · |>.isSome) then blocks := blocks.push ⟨#[], #[], .fail ⟨failed⟩⟩
  let out : Function .execution := { f with blocks }
  guard (validFunction env out)
  return out

/-! ## The entry of a request -/

/-- The checked schedule of a resource entry with its context. -/
abbrev context {json main} (req : Request json main) (entry : Nat) (selected : req.input.entry = some entry) :
    Storage.Functions.Context := (req.checked.execution entry selected).checked.context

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
    (context req entry selected).flow.toList result = some body
  physical : Physical (req.checked.execution entry selected).checked.statements
  performed : Function .execution
  phase : Function.perform linked.opt.env (function linked owner body) physical.calls = some performed
  /-- Both arms of every branch keep their calls, in the order of the plan. -/
  complete : calls performed = physical.calls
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
    (context req entry selected).flow.toList result)
  let physical ← StorageEffects.physical (req.checked.execution entry selected).checked.statements
  let ⟨performed, phase⟩ ← takeChecked (Function.perform linked.opt.env (function linked owner body) physical.calls)
  let ⟨complete⟩ ← certify (calls performed = physical.calls)
  let ⟨optValid⟩ ← certify ((withEntry linked.opt (function linked owner body)).valid = true)
  let ⟨exeValid⟩ ← certify ((withEntry linked.exe performed).valid = true)
  return ⟨entry, selected, owner, ownerAt, namedMain, result, returned, silent, body, built, physical, performed,
    phase, complete, optValid, exeValid⟩

/-! ## The run of a schedule -/

/-- What a run of a schedule leaves: the values in scope, and the plan with the
chosen condition of each branch that it reached. -/
abbrev Outcome := List (Symbol × Value) × List Statement

/-- Run a schedule with the values of its scalar bodies. The arm that a branch
does not take keeps its actions. -/
def run (call : Nat → List Value → Option Value) :
    List (Symbol × Value) → List ValueFlow.Statement → Option Outcome
  | slots, [] => some (slots, [])
  | _, .runtime _ :: _ => none
  | slots, .action action :: rest => do
    let (after, plan) ← run call slots rest
    return (after, .action action :: plan)
  | slots, .value name fragment arguments :: rest => do
    let value ← call fragment (← arguments.mapM (List.lookup · slots))
    run call ((name, value) :: slots) rest
  | slots, .branch condition yes no :: rest => do
    let choice : Value ← match condition with
      | .literal bit => some (.boolean bit)
      | .slot name => slots.lookup name
    match choice with
    | .boolean true =>
      let (_, taken) ← run call slots yes
      let (after, plan) ← run call slots rest
      return (after, .branch true taken (ValueFlow.project no) :: plan)
    | .boolean false =>
      let (_, taken) ← run call slots no
      let (after, plan) ← run call slots rest
      return (after, .branch false (ValueFlow.project yes) taken :: plan)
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

/-- The value that a run of the source entry returns, and its plan. -/
def source {json main} (req : Request json main) (entry : Nat) (selected : req.input.entry = some entry)
    (result : Symbol) (fuel : Nat) : Option (Value × List Statement) := do
  let (slots, plan) ← run (scalarValue req fuel) [] (context req entry selected).flow.toList
  return (← slots.lookup result, plan)

/-- The value of the entry of a module and the blocks that its run enters. As
in `Evaluation.invoke`, the entry takes one level of the call depth. -/
def traceEntry {p : Phase} (m : Module p) : Nat → Option (Value × List Nat)
  | 0 => none
  | depth + 1 => do
    let f ← m.functions[← m.entry]?
    Evaluation.traceWith m.env f ⟨Evaluation.invoke m depth, Evaluation.primitiveValue m⟩ []

/-- The actions of the entered blocks, in order. -/
def visitedActions (f : Function .optimization) (path : List Nat) : List Action :=
  path.flatMap fun i => (f.blocks[i]?.map Block.actions).getD []

/-- The physical calls of the entered blocks of the optimization phase, in
order. As in `Function.perform`, the actions of the blocks take the calls of the
checked plan one after another. -/
def plannedCalls (f : Function .optimization) (calls : List Call) (path : List Nat) : List Call :=
  let groups := (f.blocks.foldl (init := ((#[] : Array (List Call)), calls)) fun (groups, rest) b =>
    let n := ((Block.actions b).filterMap callee?).length
    (groups.push (rest.take n), rest.drop n)).1
  path.flatMap fun i => groups[i]?.getD []

/-- The physical calls of the entered blocks, in order. -/
def visitedCalls (f : Function .execution) (path : List Nat) : List Call :=
  path.filterMap fun i => f.blocks[i]?.bind Block.call?

/-- One run of a resource entry within the limits of a compilation, for a
storage runtime in which every call succeeds. The source and both phases return
the same integer. They perform the same actions, and the calls are those that
the storage checker resolves for the source plan with its chosen arms. -/
structure Performed {json main} {req : Request json main} {linked : Linked req} (s : Checked linked)
    (fuel : Nat) (value : Int) where
  plan : List Statement
  ran : source req s.entry s.selected s.result fuel = some (.integer value, plan)
  calls : List Call
  planned : planCalls plan = some calls
  optPath : List Nat
  opt : traceEntry s.opt fuel = some (.integer value, optPath)
  actions : visitedActions (function linked s.owner s.body) optPath = selectedActions plan
  logical : plannedCalls (function linked s.owner s.body) s.physical.calls optPath = calls
  exePath : List Nat
  exe : traceEntry s.exe fuel = some (.integer value, exePath)
  performed : visitedCalls s.performed exePath = calls

def Performed.check {json main} {req : Request json main} {linked : Linked req} (s : Checked linked)
    (fuel : Nat) (value : Int) : Option (Performed s fuel value) := do
  let ⟨(_, plan), _⟩ ← takeChecked (source req s.entry s.selected s.result fuel)
  let ⟨ran⟩ ← certify (source req s.entry s.selected s.result fuel = some (.integer value, plan))
  let ⟨calls, planned⟩ ← takeChecked (planCalls plan)
  let (_, optPath) ← traceEntry s.opt fuel
  let ⟨opt⟩ ← certify (traceEntry s.opt fuel = some (.integer value, optPath))
  let ⟨actions⟩ ← certify (visitedActions (function linked s.owner s.body) optPath = selectedActions plan)
  let ⟨logical⟩ ← certify (plannedCalls (function linked s.owner s.body) s.physical.calls optPath = calls)
  let (_, exePath) ← traceEntry s.exe fuel
  let ⟨exe⟩ ← certify (traceEntry s.exe fuel = some (.integer value, exePath))
  let ⟨performed⟩ ← certify (visitedCalls s.performed exePath = calls)
  return ⟨plan, ran, calls, planned, optPath, opt, actions, logical, exePath, exe, performed⟩

end VastitasKernel.MidIR.StorageEntry
