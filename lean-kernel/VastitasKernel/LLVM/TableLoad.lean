import VastitasKernel.LLVM.Syntax
import VastitasKernel.FiniteLookupLayout

set_option autoImplicit false

/-! The instructions that read a row of a finite table. The rows of a table are
a constant array of `i32`, followed by one cell with the missing ordinal. A read
compares every argument with the size of its axis and computes the row-major
index. It selects the last cell when an argument is outside its axis, so its one
load is always inside the array, and it needs no branch.

An address reads the row as a signed integer with the index width of the target.
A target can give its pointers an index narrower than an `i32`, which would cut
the row. There the table is a function with a `switch` on the row, and the read
calls it. -/
namespace VastitasKernel.LLVM.TableLoad

/-- The result of a read outside the domain. No checked finite value has this
ordinal. -/
def missing : Nat := 0xffffffff

/-- The registers of a read. The first axis needs no register for its index. -/
inductive Reg where
  | ok (axis : Nat)
  | inside (axis : Nat)
  | base (axis : Nat)
  | index (axis : Nat)
  | row
  deriving DecidableEq

inductive Operand where
  /-- The ordinal of an axis. -/
  | arg (axis : Nat)
  | reg (r : Reg)
  | word (n : Nat)
  deriving DecidableEq

inductive Instr where
  /-- `icmp ult i32`. -/
  | below (dst : Reg) (a b : Operand)
  /-- `and i1`. -/
  | both (dst : Reg) (a b : Operand)
  | mul (dst : Reg) (a b : Operand)
  | add (dst : Reg) (a b : Operand)
  /-- `select i1` of two words. -/
  | select (dst : Reg) (condition a b : Operand)
  deriving DecidableEq

/-- The instructions so far, the bit that holds when their arguments are inside
and the row-major index of these arguments. -/
structure Address where
  instrs : List Instr
  inside : Operand
  index : Operand

/-- Extend the address by one axis: `previous * width + argument`. -/
def Address.push (previous : Address) (width axis : Nat) : Address :=
  ⟨previous.instrs ++ [.below (.ok axis) (.arg axis) (.word width),
      .both (.inside axis) previous.inside (.reg (.ok axis)),
      .mul (.base axis) previous.index (.word width),
      .add (.index axis) (.reg (.base axis)) (.arg axis)],
    .reg (.inside axis), .reg (.index axis)⟩

def Address.extend : Address → List Nat → Nat → Address
  | a, [], _ => a
  | a, width :: rest, axis => Address.extend (a.push width axis) rest (axis + 1)

/-- The instructions of a read and the row that it loads. A table without an
axis has one row. -/
def address : List Nat → List Instr × Operand
  | [] => ([], .word 0)
  | first :: rest =>
    let a := Address.extend ⟨[.below (.ok 0) (.arg 0) (.word first)], .reg (.ok 0), .arg 0⟩ rest 1
    (a.instrs ++ [.select .row a.inside a.index (.word (first * rest.prod))], .reg .row)

/-- The cells of the array of a table. -/
def cells (rows : List Nat) : List Nat := rows ++ [missing]

/-- The cases of the function of a table: each row with its ordinal. -/
def cases (rows : List Nat) : List (Nat × Nat) := rows.zipIdx.map fun (ordinal, row) => (row, ordinal)

/-- The result of the function of a table. A row without a case gives the
missing ordinal. -/
def switched (rows : List Nat) (row : Nat) : Nat := ((cases rows).lookup row).getD missing

/-! ## Execution

The words and bits follow the LLVM language reference: unsigned comparison, and
multiplication and addition modulo 2^32. A register is assigned once. -/

inductive Value where
  | bit (b : Bool)
  | word (n : UInt32)
  deriving DecidableEq

abbrev Registers := Reg → Option Value

def operand (args : List UInt32) (regs : Registers) : Operand → Option Value
  | .arg axis => (args[axis]?).map .word
  | .reg r => regs r
  | .word n => some (.word n.toUInt32)

def readWord (args : List UInt32) (regs : Registers) (a : Operand) : Option UInt32 := do
  let .word n ← operand args regs a | none
  return n

def readBit (args : List UInt32) (regs : Registers) (a : Operand) : Option Bool := do
  let .bit b ← operand args regs a | none
  return b

def write (regs : Registers) (dst : Reg) (value : Value) : Option Registers :=
  if (regs dst).isSome then none else some fun r => if r = dst then some value else regs r

def step (args : List UInt32) (regs : Registers) : Instr → Option Registers
  | .below dst a b => do write regs dst (.bit (decide ((← readWord args regs a) < (← readWord args regs b))))
  | .both dst a b => do write regs dst (.bit ((← readBit args regs a) && (← readBit args regs b)))
  | .mul dst a b => do write regs dst (.word ((← readWord args regs a) * (← readWord args regs b)))
  | .add dst a b => do write regs dst (.word ((← readWord args regs a) + (← readWord args regs b)))
  | .select dst condition a b => do
    let inside ← readBit args regs condition
    let a ← readWord args regs a
    let b ← readWord args regs b
    write regs dst (.word (if inside then a else b))

def steps (args : List UInt32) : Registers → List Instr → Option Registers
  | regs, [] => some regs
  | regs, i :: rest => (step args regs i).bind (steps args · rest)

/-- Run a read on argument words. A load outside the array has no result. The
index is below 2^31 in every read that has a result, so its sign extension in
`getelementptr` keeps it. -/
def run (dims rows : List Nat) (args : List UInt32) : Option UInt32 := do
  if args.length ≠ dims.length then none else
  let (instrs, row) := address dims
  let regs ← steps args (fun _ => none) instrs
  let n ← readWord args regs row
  return (← (cells rows)[n.toNat]?).toUInt32

/-- Run a read that calls the function of its table. -/
def runSwitch (dims rows : List Nat) (args : List UInt32) : Option UInt32 := do
  if args.length ≠ dims.length then none else
  let (instrs, row) := address dims
  let regs ← steps args (fun _ => none) instrs
  let n ← readWord args regs row
  return (switched rows n.toNat).toUInt32

end VastitasKernel.LLVM.TableLoad
