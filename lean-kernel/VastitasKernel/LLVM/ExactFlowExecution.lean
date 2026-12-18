import VastitasKernel.LLVM.ExactFlow
import VastitasKernel.MidIR.Evaluation

set_option autoImplicit false

namespace VastitasKernel.LLVM.ExactFlow
open MidIR Indexed.Core.Semantics

def maxBits := 4096

private def bounded : Value → Bool
  | .natural n => n.log2 < maxBits | .integer n => n.natAbs.log2 < maxBits
  | .pairNat a b => a.log2 < maxBits && b.log2 < maxBits
  | .pairInt a b => a.natAbs.log2 < maxBits && b.natAbs.log2 < maxBits
  | .boolean _ | .unit => true | _ => false

def boolean2 (vs : Array Value) (a b : Nat) (op : Bool → Bool → Bool) : Option Value := do
  let .boolean x ← vs[a]? | none
  let .boolean y ← vs[b]? | none
  return .boolean (op x y)

def evalOp {m : Type → Type} [Monad m] [MonadLiftT Option m] (call : Nat → List Value → m Value)
    (vs : Array Value) : Op → m Value
  | .exact (.nat n) => pure (.natural n)
  | .exact (.int n) => pure (.integer n)
  | .exact (.apply op args) => liftM (do Evaluation.exactValue op (← args.mapM (vs[·]?)))
  | .exact (.compare k op a b) =>
    liftM (do Evaluation.compareValues op (pairScalar k) (← vs[a]?) (← vs[b]?))
  | .invoke i args => do call i (← liftM (args.mapM (vs[·]?)))
  | .unit => pure .unit
  | .boolean b => pure (.boolean b)
  | .boolNot a => liftM (do
    let .boolean x ← vs[a]? | none
    return .boolean (!x))
  | .boolAnd a b => liftM (boolean2 vs a b (· && ·))
  | .boolOr a b => liftM (boolean2 vs a b (· || ·))
  | .boolEq a b => liftM (boolean2 vs a b (· == ·))
  | .boolNe a b => liftM (boolean2 vs a b (· != ·))

/-- Resolve the branch from its Boolean SSA slot, preserving the chosen edge's arguments. -/
def branchEdge (values : Array Value) (slot : Nat) (yes no : Edge) : Option Edge := do
  let .boolean bit ← values[slot]? | none
  return if bit then yes else no

inductive EvalError where
  | invalid
  | work
  | bits

private abbrev Eval := StateT Nat (Except EvalError)

local instance : MonadLift Option (Except EvalError) where
  monadLift x := match x with | some v => .ok v | none => .error .invalid

def maxWork := 32768

private def runBlocks (call : Nat → List Value → Eval Value)
    (f : Func) : Nat → Nat → List Value → Eval Value
  | 0, _, _ => throw .invalid
  | depth+1, i, args => do
    let b ← liftM (f.blocks[i]?)
    unless args.length == b.params.length do throw .invalid
    let fuel ← get
    let cost := 1 + args.length + b.ops.length
    unless cost ≤ fuel do throw .work
    set (fuel - cost)
    let mut values := args.toArray
    for op in b.ops do
      let v ← evalOp call values op
      unless bounded v do throw .bits
      values := values.push v
    let edge ← match b.exit with
      | .ret r => return ← liftM (values[r]?)
      | .jump e => pure e
      | .branch r yes no => liftM (branchEdge values r yes no)
    runBlocks call f depth edge.dest (← liftM (edge.args.mapM (values[·]?)))

private def invoke (c : Code) : Nat → Nat → List Value → Eval Value
  | 0, _, _ => throw .invalid
  | depth+1, i, args => do
    let f ← liftM (c.functions[i]?)
    runBlocks (invoke c depth) f f.blocks.size 0 args

def Code.evaluate (c : Code) : Except EvalError Int := do
  let .integer n ← (invoke c c.functions.size c.entry []).run' maxWork | throw .invalid
  return n

def Code.entryValue (c : Code) : Option Int := c.evaluate.toOption

end VastitasKernel.LLVM.ExactFlow
