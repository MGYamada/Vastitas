import VastitasKernel.LLVM.ExactFlowExecution

set_option autoImplicit false

/-! A bounded replay of the model. Report the first crossing of the work
budget and which blocks with primitive calls actually completed. -/
namespace VastitasKernel.LLVM.WorkLimit
open Indexed.Core.Semantics

/-- A call by its number in the order of execution, and its function. -/
structure Call where
  number : Nat
  function : Nat

/-- What one run of the boxed code has paid, and the activation in which it
first paid more than `ExactFlow.maxWork`. -/
structure Meter where
  spent : Nat := 0
  calls : Nat := 0
  /-- How often a loop of the entry itself began again before the crossing. -/
  repeats : Nat := 0
  crossing : Option Call := none
  looped : Bool := false
  completed : Std.HashSet (Nat × Nat) := {}
  oversized : Bool := false

private abbrev Metered := ExceptT Unit (StateM Meter)

local instance : MonadLift Option Metered where
  monadLift | some v => pure v | none => throw ()

/-- A run without primitive calls goes on past the limit up to here, to tell
the work that the program needs. -/
def meterLimit := 8 * ExactFlow.maxWork

private def pay (cap : Nat) (activation : Call) (units : Nat) : Metered Unit := do
  let meter ← get
  let spent := meter.spent + units
  let crossing := meter.crossing <|> if spent > ExactFlow.maxWork then some activation else none
  set { meter with spent, crossing }
  if spent > cap then throw ()

/-- `ExactFlow.runBlocks` with a meter in place of its budget. -/
private def meterBlocks (cap : Nat) (call : Nat → List Value → Metered Value) (primitives : Array PrimitiveCall)
    (tables : Array ExactFlow.FiniteTable) (activation : Call) (f : ExactFlow.Func) : Nat → Nat → List Value → Metered Value
  | 0, _, _ => throw ()
  | depth + 1, i, arguments => do
    let b ← liftM (f.blocks[i]?)
    unless arguments.length == b.params.length do throw ()
    pay cap activation (1 + arguments.length + b.ops.length)
    let mut values := arguments.toArray
    for op in b.ops do
      if let .primitive index _ _ slots := op then
        let (call, operands) ← liftM (ExactFlow.primitiveOperands primitives values index slots)
        let some work := PrimitiveCost.work? call operands | do
          modify fun m => { m with oversized := true }
          pay cap activation (cap + 1)
          throw ()
        pay cap activation (work / ExactFlow.primitiveUnit)
      let v ← ExactFlow.evalOp call values op primitives tables
      unless ExactFlow.bounded v do throw ()
      values := values.push v
    if !primitives.isEmpty && b.ops.any (· matches .primitive ..) then
      modify fun m => { m with completed := m.completed.insert (activation.function, i) }
    if (b.back? i).isSome then
      modify fun m => { m with
        looped := true
        repeats := if activation.number == 1 && m.crossing.isNone then m.repeats + 1 else m.repeats }
    let edge ← match b.exit with
      | .ret slot => return ← liftM (values[slot]?)
      | .jump edge => pure edge
      | .invoke storage edge _ => do
        let _ ← liftM (storage.words values)
        pure edge
      | .branch slot yes no => liftM (ExactFlow.branchEdge values slot yes no)
      | .fail _ => throw ()
    meterBlocks cap call primitives tables activation f depth edge.dest (← liftM (edge.args.mapM (values[·]?)))

private def meter (c : ExactFlow.Code) (cap : Nat) : Nat → Nat → List Value → Metered Value
  | 0, _, _ => throw ()
  | depth + 1, i, arguments => do
    let f ← liftM (c.functions[i]?)
    modify fun meter => { meter with calls := meter.calls + 1 }
    let steps := if f.looping then cap + 1 else f.blocks.size
    meterBlocks cap (meter c cap depth) c.primitives c.tables ⟨(← get).calls, i⟩ f steps 0 arguments

def measure (code : ExactFlow.Code) (cap : Nat) : Except Unit Value × Meter :=
  (meter code cap code.functions.size (code.entry.getD 0) []).run.run {}

/-- A loop can exceed the aggregate work budget after every primitive site
has completed within the checked prefix. A single oversized call, a bit
limit or an unvisited site gives no such permission. This is evidence about
the prefix only. It does not predict the cost of future operands. -/
def canDefer (code : ExactFlow.Code) : Bool := Id.run do
  if code.primitives.isEmpty then return true
  let (_, used) := measure code ExactFlow.maxWork
  unless used.looped && used.crossing.isSome && !used.oversized do return false
  for f in code.functions, i in [:code.functions.size] do
    for b in f.blocks, j in [:f.blocks.size] do
      if b.ops.any (· matches .primitive ..) && !used.completed.contains (i, j) then return false
  return true

end VastitasKernel.LLVM.WorkLimit
