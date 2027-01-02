import VastitasKernel.LLVM.ExactFlow
import VastitasKernel.LLVM.TableLoad
import VastitasKernel.MidIR.Evaluation
import VastitasKernel.PrimitiveCost

set_option autoImplicit false

namespace VastitasKernel.LLVM.ExactFlow
open MidIR Indexed.Core.Semantics
open Indexed (FiniteLookup)

def maxBits := 4096

def bounded : Value → Bool
  | .natural n => n.log2 < maxBits | .integer n => n.natAbs.log2 < maxBits
  | .pairNat a b => a.log2 < maxBits && b.log2 < maxBits
  | .pairInt a b => a.natAbs.log2 < maxBits && b.natAbs.log2 < maxBits
  | .boolean _ | .unit | .real .. | .complex .. | .absent => true
  | .present value | .success value | .failure value | .fault _ value => bounded value
  | .vector items => items.all fun item => item.natAbs.log2 < maxBits
  -- A string is a literal of the module or a value of the run.
  | .text _ => true
  -- The work of the call that made the value bounds its size.
  | .object _ | .indexed _ | .package .. => true
  | _ => false

def boolean2 (vs : Array Value) (a b : Nat) (op : Bool → Bool → Bool) : Option Value := do
  let .boolean x ← vs[a]? | none
  let .boolean y ← vs[b]? | none
  return .boolean (op x y)

def ordinal? : Value → Option Nat
  | .natural n => some n
  | _ => none

/-- The output ordinal of a finite table for the input ordinals. -/
def FiniteTable.lookup (table : FiniteTable) (args : List Value) : Option Value := do
  let digits ← args.mapM ordinal?
  let row := ((FiniteLookup.Layout.ofWidths table.dims).address digits).bind (table.rows[·]?)
  return .natural (row.getD TableLoad.missing)

/-- Two ordinals. -/
def ordinal2 (vs : Array Value) (a b : Nat) (op : Nat → Nat → Bool) : Option Value := do
  let .natural x ← vs[a]? | none
  let .natural y ← vs[b]? | none
  return .boolean (op x y)

/-- The runtime values of the operands of a primitive call. -/
def primitiveOperands (table : Array PrimitiveCall) (vs : Array Value) (index : Nat) (args : List Nat) :
    Option (PrimitiveCall × List PrimitiveRuntimeValue) := do
  return (← table[index]?, ← (← args.mapM (vs[·]?)).mapM erasePrimitiveValue)

/-- The value of a step on a string: the step of MidIR or the equality of two
strings. -/
def textStepValue : TextStep → List Value → Option Value
  | .bytes, args => Evaluation.textValue .bytes args
  | .scalars, args => Evaluation.textValue .scalars args
  | .boundary, args => Evaluation.textValue .boundary args
  | .equal, [a, b] => Evaluation.compareValues .eq .string a b
  | .differ, [a, b] => Evaluation.compareValues .ne .string a b
  | _, _ => none

/-- The value of an instruction. A finite value is its ordinal here. -/
def evalOp {m : Type → Type} [Monad m] [MonadLiftT Option m] (call : Nat → List Value → m Value)
    (vs : Array Value) (op : Op) (table : Array PrimitiveCall := #[]) (tables : Array FiniteTable := #[])
    (cells : Evaluation.Cells := Evaluation.noCells) :
    m Value :=
  match op with
  | .exact (.nat n) => pure (.natural n)
  | .exact (.int n) => pure (.integer n)
  | .exact (.apply op args) => liftM (do Evaluation.exactValue op (← args.mapM (vs[·]?)))
  | .exact (.compare k op a b) =>
    liftM (do Evaluation.compareValues op (pairScalar k) (← vs[a]?) (← vs[b]?))
  | .invoke i args => do call i (← liftM (args.mapM (vs[·]?)))
  | .unit => pure .unit
  | .transfer s slot src => liftM (do Evaluation.transfer cells s slot src.isNone (← src.toList.mapM (vs[·]?)))
  | .real f bits => pure (.real f bits)
  | .realOp f op args => liftM (do Evaluation.realResult f op (← args.mapM (vs[·]?)))
  | .realCompare f k a b =>
    liftM (do Evaluation.compareValues k (.real f) (← vs[a]?) (← vs[b]?))
  | .boolean b => pure (.boolean b)
  | .boolNot a => liftM (do
    let .boolean x ← vs[a]? | none
    return .boolean (!x))
  | .boolAnd a b => liftM (boolean2 vs a b (· && ·))
  | .boolOr a b => liftM (boolean2 vs a b (· || ·))
  | .boolEq a b => liftM (boolean2 vs a b (· == ·))
  | .boolNe a b => liftM (boolean2 vs a b (· != ·))
  | .primitive index _ _ args => liftM (do
    let (call, operands) ← primitiveOperands table vs index args
    return (← call.run operands).represent)
  | .finite ordinal => pure (.natural ordinal)
  | .finiteEq a b => liftM (ordinal2 vs a b (· == ·))
  | .finiteNe a b => liftM (ordinal2 vs a b (· != ·))
  | .lookup index args => liftM (do (← tables[index]?).lookup (← args.mapM (vs[·]?)))
  | .view a => liftM (do
    let .object object ← vs[a]? | none
    return .object object)
  | .status n => pure (.integer n)
  | .option payload step a => liftM (do Evaluation.optionValue payload.default step [← vs[a]?])
  | .vec _ step args => liftM (do Evaluation.vecValue step (← args.mapM (vs[·]?)))
  | .outcome value error step a => liftM (do Evaluation.resultValue value.default error.default step [← vs[a]?])
  | .string value => pure (.text value)
  | .text step args => liftM (do textStepValue step (← args.mapM (vs[·]?)))

/-- Resolve the branch from its Boolean SSA slot, preserving the chosen edge's arguments. -/
def branchEdge (values : Array Value) (slot : Nat) (yes no : Edge) : Option Edge := do
  let .boolean bit ← values[slot]? | none
  return if bit then yes else no

/-- The words of a storage call, from the values of its block. A value outside
the range of an extent has none. -/
def StorageCall.words (call : StorageCall) (values : Array Value) : Option (List Nat) :=
  call.arguments.mapM (·.word fun slot => (values[slot]?).bind Evaluation.extent?)

inductive EvalError where
  | invalid
  | work
  | bits
  /-- The run reached a first-error exit. -/
  | stopped

abbrev Eval := StateT Nat (Except EvalError)

scoped instance : MonadLift Option (Except EvalError) where
  monadLift x := match x with | some v => .ok v | none => .error .invalid

def maxWork := 32768

/-- Blocks that one activation can enter. A loop has no static bound: each
block pays from `maxWork`, which runs out first. -/
def Func.steps (f : Func) : Nat := if f.looping then Evaluation.loopSteps else f.blocks.size

/-- Units of `Limits.algebraWork` that one unit of `maxWork` pays for. -/
def primitiveUnit := 256

/-- Pay for a primitive call before it runs. -/
def payPrimitive (table : Array PrimitiveCall) (values : Array Value) : Op → Eval Unit
  | .primitive index _ _ args => do
    let (call, operands) ← liftM (primitiveOperands table values index args)
    let some work := PrimitiveCost.work? call operands | throw .work
    let fuel ← get
    unless work / primitiveUnit ≤ fuel do throw .work
    set (fuel - work / primitiveUnit)
  | _ => pure ()

/-- Run one operation within the limits and append its value. -/
def runOp (call : Nat → List Value → Eval Value) (table : Array PrimitiveCall) (tables : Array FiniteTable)
    (values : Array Value) (op : Op) (cells : Evaluation.Cells := Evaluation.noCells) : Eval (Array Value) := do
  payPrimitive table values op
  let v ← evalOp call values op table tables cells
  unless bounded v do throw .bits
  return values.push v

def runBlocks (call : Nat → List Value → Eval Value)
    (table : Array PrimitiveCall) (tables : Array FiniteTable) (f : Func) :
    Nat → Nat → List Value → optParam Evaluation.Cells Evaluation.noCells → Eval Value
  | 0, _, _, _ => throw .invalid
  | depth+1, i, args, cells => do
    let b ← liftM (f.blocks[i]?)
    unless args.length == b.params.length do throw .invalid
    let fuel ← get
    let cost := 1 + args.length + b.ops.length
    unless cost ≤ fuel do throw .work
    set (fuel - cost)
    let values ← b.ops.foldlM (fun vs op => runOp call table tables vs op cells) args.toArray
    let edge ← match b.exit with
      | .ret r => return ← liftM (values[r]?)
      -- The value of a program is the one of a run in which each storage call succeeds.
      | .jump e => pure e
      | .invoke call e _ => do
        let _ ← liftM (call.words values)
        pure e
      | .branch r yes no => liftM (branchEdge values r yes no)
      | .fail _ => throw .stopped
    runBlocks call table tables f depth edge.dest (← liftM (edge.args.mapM (values[·]?))) cells

def invoke (c : Code) : Nat → Nat → List Value → Eval Value
  | 0, _, _ => throw .invalid
  | depth+1, i, args => do
    let f ← liftM (c.functions[i]?)
    runBlocks (invoke c depth) c.primitives c.tables f f.steps 0 args

/-- A transfer in a pure callee still fails. Only the resource entry can
exchange values with its private stack buffer. -/
def Code.evaluateCells (c : Code) (cells : Evaluation.Cells) : Except EvalError Int := do
  let entry ← liftM c.entry
  let f ← liftM (c.functions[entry]?)
  let .integer n ← (runBlocks (invoke c (c.functions.size - 1)) c.primitives c.tables f f.steps 0 [] cells).run' maxWork
    | throw .invalid
  return n

def Code.evaluate (c : Code) : Except EvalError Int := do
  let entry ← liftM c.entry
  let .integer n ← (invoke c c.functions.size entry []).run' maxWork | throw .invalid
  return n

/-- The entry needs more work than one compilation spends, or an integer above
`maxBits`. Its value stays unknown. -/
def Code.exhausted (c : Code) : Bool :=
  match c.evaluate with
  | .error .work | .error .bits => true
  | .ok _ | .error .invalid | .error .stopped => false

/-- The entry ends at a first-error exit when every storage call succeeds. -/
def Code.stopped (c : Code) : Bool := c.evaluate matches .error .stopped

def Code.entryValue (c : Code) : Option Int := c.evaluate.toOption

end VastitasKernel.LLVM.ExactFlow
