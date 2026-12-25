import VastitasKernel.MidIR.IR

set_option autoImplicit false

/-! The guards of storage with run-time extents as operations of a function.

A guard is a test on unbounded integers, so no intermediate result wraps. The
test ends its block in a branch. A true test goes on, and a false one leads to a
block that ends in a refusal, so no action runs after a false guard. -/
namespace VastitasKernel.MidIR.StorageShaped
open Storage Storage.Shapes

/-- An integer of a test, over the extents and constants. -/
inductive Quantity where
  | extent (size : Extent)
  | apply (op : Arithmetic) (left right : Quantity)
  deriving Repr, DecidableEq

/-- A test of a run on unbounded integers. -/
inductive Test where
  | constant (value : Bool)
  | compare (kind : Comparison) (left right : Quantity)
  | and (left right : Test)
  | or (left right : Test)
  deriving Repr, DecidableEq

def Quantity.eval (values : Symbol → Int) : Quantity → Int
  | .extent (.literal n) => n
  | .extent (.slot name) => values name
  | .apply .add a b => a.eval values + b.eval values
  | .apply .sub a b => a.eval values - b.eval values
  | .apply .mul a b => a.eval values * b.eval values
  | .apply .div a b => a.eval values / b.eval values

def Test.eval (values : Symbol → Int) : Test → Bool
  | .constant b => b
  | .compare kind a b => kind.numbers (a.eval values) (b.eval values)
  | .and a b => a.eval values && b.eval values
  | .or a b => a.eval values || b.eval values

def Quantity.literal (n : Nat) : Quantity := .extent (.literal n)

def Quantity.closed : Quantity → Bool
  | .extent (.literal _) => true
  | .extent (.slot _) => false
  | .apply _ a b => a.closed && b.closed

/-- A test without the comparisons that no run can change. -/
def Test.simplify : Test → Test
  | .constant b => .constant b
  | .compare kind a b =>
    if a = b || a.closed && b.closed then .constant ((Test.compare kind a b).eval fun _ => 0) else .compare kind a b
  | .and a b => match a.simplify, b.simplify with
    | .constant true, t | t, .constant true => t
    | .constant false, _ | _, .constant false => .constant false
    | a, b => .and a b
  | .or a b => match a.simplify, b.simplify with
    | .constant false, t | t, .constant false => t
    | .constant true, _ | _, .constant true => .constant true
    | a, b => .or a b

def Test.le (a b : Quantity) : Test := .compare .le a b

def Test.eq (a b : Quantity) : Test := .compare .eq a b

/-- The conjunction of tests. The empty one is true. -/
def Test.all : List Test → Test
  | [] => .constant true
  | [t] => t
  | t :: rest => .and t (all rest)

/-- The tests of a guard, over nonnegative extents. A layout with an empty
extent reaches no byte. Any other reaches the element
`(columns - 1) * leading + rows`. -/
def guardTests : Guard → List Test
  | .bound size maximum => [.le (.extent size) (.literal maximum)]
  | .equal left right => [.eq (.extent left) (.extent right)]
  | .cell layout row column =>
    [.le (.literal (row + 1)) (.extent layout.logicalRows),
      .le (.literal (column + 1)) (.extent layout.logicalColumns)]
  | .layout scalar elements layout =>
    let limit (size : Extent) (bound : Nat) := Test.le (.extent size) (.literal bound)
    [limit elements (byteLimit / scalar.width), limit layout.rows dimensionLimit,
      limit layout.columns dimensionLimit, limit layout.leading dimensionLimit,
      .le (.literal 1) (.extent layout.leading), .le (.extent layout.rows) (.extent layout.leading),
      .or (.eq (.extent layout.rows) (.literal 0)) (.or (.eq (.extent layout.columns) (.literal 0))
        (.le (.apply .add (.apply .mul (.apply .sub (.extent layout.columns) (.literal 1)) (.extent layout.leading))
          (.extent layout.rows)) (.extent elements)))]

/-- An integer is a signed native size. -/
def rangeTests (name : Symbol) : List Test :=
  [.le (.literal 0) (.extent (.slot name)), .le (.extent (.slot name)) (.literal byteLimit)]

/-- A place in the blocks of a function. The open block has the index
`first + closed.size`. -/
structure Cursor where
  first : Nat
  closed : Array (Block .optimization) := #[]
  ops : Array (Op .optimization)

namespace Cursor

def block (c : Cursor) : Nat := c.first + c.closed.size

def place (c : Cursor) (code : Opcode .optimization) (args : List Ref) : Cursor × Ref :=
  ({c with ops := c.ops.push ⟨code, args⟩}, ⟨c.block, c.ops.size⟩)

/-- Compute an integer of a test from the integers of the extents. -/
def quantity (c : Cursor) (extents : List (Symbol × Ref)) : Quantity → Option (Cursor × Ref)
  | .extent (.literal n) => some (c.place (.integer n) [])
  | .extent (.slot name) => (extents.lookup name).map (c, ·)
  | .apply op a b => do
    let (c, x) ← c.quantity extents a
    let (c, y) ← c.quantity extents b
    return c.place (.exactOp (.int op)) [x, y]

def test (c : Cursor) (extents : List (Symbol × Ref)) : Test → Option (Cursor × Ref)
  | .constant b => some (c.place (.boolean b) [])
  | .compare kind a b => do
    let (c, x) ← c.quantity extents a
    let (c, y) ← c.quantity extents b
    return c.place (.compare kind .int) [x, y]
  | .and a b => do
    let (c, x) ← c.test extents a
    let (c, y) ← c.test extents b
    return c.place .boolAnd [x, y]
  | .or a b => do
    let (c, x) ← c.test extents a
    let (c, y) ← c.test extents b
    return c.place .boolOr [x, y]

/-- End the open block with one test for all conditions. A false test leads to
the block that ends in the refusal, and the run goes on in the block after it. -/
def require (c : Cursor) (extents : List (Symbol × Ref)) (conditions : List Test) (refusal : Refusal) :
    Option Cursor :=
  match (Test.all conditions.eraseDups).simplify with
  | .constant true => some c
  | condition => do
    let (c, passed) ← c.test extents condition
    let here := c.block
    let stop : Block .optimization := ⟨#[], #[], .fail ⟨here + 1⟩ (some refusal)⟩
    return {c with
      closed := (c.closed.push ⟨#[], c.ops, .branch passed ⟨here + 2, ⟨here⟩, []⟩ ⟨here + 1, ⟨here⟩, []⟩⟩).push stop
      ops := #[]}

end Cursor

end VastitasKernel.MidIR.StorageShaped
