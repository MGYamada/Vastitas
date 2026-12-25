import VastitasKernel.LLVM.FiniteNames
import VastitasKernel.LLVM.Syntax
import VastitasKernel.FiniteLookupLayout

set_option autoImplicit false

/-! The LLVM function of one finite table. Each use of an ordered finite lookup
derives it from the checked dense plan of its nominal site. The function
compares every argument with the bound of its axis, computes the row-major
address and selects the output ordinal with a `switch`. An argument outside
its axis gives `0xffffffff`. Identifiers exclude the LLVM percent sign. -/
namespace VastitasKernel.LLVM.LookupFunction
open Indexed FiniteNames

inductive Width where
  | bit | word
  deriving Repr, DecidableEq, BEq

inductive Operand where
  | reg (name : String)
  | literal (value : UInt32)
  deriving Repr, DecidableEq, BEq

structure Arg where
  ty : Width
  value : Operand
  deriving Repr, DecidableEq, BEq

inductive Binary where
  | band | add | mul
  deriving Repr, DecidableEq, BEq

inductive Instr where
  | binary (dst : String) (kind : Binary) (ty : Width) (a b : Operand)
  /-- `icmp ult`. -/
  | below (dst : String) (ty : Width) (a b : Operand)
  deriving Repr, DecidableEq, BEq

inductive Exit where
  | ret (arg : Arg)
  | branch (condition : Operand) (yes no : String)
  | switch (value : Operand) (miss : String) (cases : List (UInt32 × String))
  deriving Repr, DecidableEq, BEq

structure Block where
  label : String
  ops : List Instr
  exit : Exit
  deriving Repr, DecidableEq, BEq

structure Func where
  params : List (Width × String)
  blocks : List Block
  deriving Repr, DecidableEq, BEq

private def lit (n : Nat) := Operand.literal n.toUInt32
private def caseLabel (n : Nat) := s!"case{n}"

def axisName : Nat → String
  | 0 => "x" | 1 => "y" | i => s!"axis{i}"

/-- Compare every argument first. Only the success edge computes the Horner
index, extending the address with `previous * width + coordinate`. -/
structure TableAddress where
  guards : List Instr
  arithmetic : List Instr
  inside : Operand
  index : Operand

def TableAddress.push (prev : TableAddress) (axis : Nat × Nat) : TableAddress :=
  let (width,i) := axis
  let arg := Operand.reg (axisName i)
  let ok := if i == 1 then "colOK" else s!"ok{i}"
  let both := if i == 1 then "both" else s!"inside{i}"
  let base := if i == 1 then "base" else s!"base{i}"
  let index := if i == 1 then "index" else s!"index{i}"
  ⟨prev.guards ++ [.below ok .word arg (.literal width.toUInt32),
      .binary both .band .bit prev.inside (.reg ok)],
    prev.arithmetic ++ [.binary base .mul .word prev.index (.literal width.toUInt32),
      .binary index .add .word (.reg base) arg], .reg both, .reg index⟩

def tableAddress (first : Nat) (rest : List Nat) : TableAddress :=
  (rest.zipIdx 1).foldl TableAddress.push
    ⟨[.below "rowOK" .word (.reg "x") (.literal first.toUInt32)], [], .reg "rowOK", .reg "x"⟩

/-- The nullary product has one row. A unary switch directly checks its
ordinal. A function of several inputs guards every axis before flattening the tuple. -/
def table (dims rows : List Nat) : Option Func := do
  guard (rows.length == dims.prod && rows.length ≤ 4096 && dims.all (· ≤ 4096) && rows.all (· < 4096))
  guard (dims.length ≤ FiniteTables.maxInputs)
  let arms := rows.zipIdx.map fun (_,i) => (i.toUInt32,caseLabel i)
  let leaves := rows.zipIdx.map fun (output,i) => Block.mk (caseLabel i) [] (.ret ⟨.word, lit output⟩)
  let miss : Block := ⟨"miss",[],.ret ⟨.word,.literal 0xffffffff⟩⟩
  let params := dims.zipIdx.map fun (_,i) => (Width.word,axisName i)
  let blocks := match dims with
    | [] => [Block.mk "start" [] (.switch (lit 0) "miss" arms)]
    | [_] => [Block.mk "start" [] (.switch (.reg "x") "miss" arms)]
    | first :: second :: more =>
      let addr := tableAddress first (second :: more)
      [⟨"start",addr.guards,.branch addr.inside "lookup" "miss"⟩,
       ⟨"lookup",addr.arithmetic,.switch addr.index "miss" arms⟩]
  return ⟨params,blocks ++ leaves ++ [miss]⟩

/-! ## Execution

Local registers and integer widths follow the LLVM language reference. The
name tables are tries that the Lean kernel evaluates. -/

namespace Machine
structure Word where
  width : Width
  bits : UInt32

abbrev Registers := NameMap Word

def read (regs : Registers) (w : Width) : Operand → Option UInt32
  | .literal n => do
    guard (w == .word || n < 2)
    return n
  | .reg name => do
    let value ← regs.get? name
    guard (value.width == w)
    return value.bits

def write (regs : Registers) (name : String) (value : Word) : Option Registers := do
  guard (!regs.contains name)
  return regs.insert name value

def bin (op : Binary) (w : Width) (a b : UInt32) : UInt32 :=
  let n := match op with
    | .band => a &&& b
    | .add => a + b
    | .mul => a * b
  if w == .bit then n &&& 1 else n

/-- Execute one assignment. -/
def assign (regs : Registers) : Instr → Option Registers
  | .binary dst op w a b => do
    write regs dst ⟨w, bin op w (← read regs w a) (← read regs w b)⟩
  | .below dst w a b => do
    write regs dst ⟨.bit, if (← read regs w a) < (← read regs w b) then 1 else 0⟩

def bindParams (params : List (Width × String)) (args : List Word) : Option Registers := do
  guard (args.length == params.length)
  (params.zip args).foldlM (init := {}) fun regs ((ty,name),arg) => do
    guard (arg.width == ty)
    write regs name arg

end Machine
open Machine

/-- The address that a guarded function computes before its switch.
The outer Option checks the two-block shape. The inner Option is empty when
the guard takes the miss edge. -/
def Func.guardedIndex (f : Func) (digits : List UInt32) : Option (Option UInt32) := do
  let start :: lookup :: _ := f.blocks | none
  let .branch cond good miss := start.exit | none
  let .switch index fallback _ := lookup.exit | none
  guard (good == lookup.label && miss == fallback)
  let initial ← bindParams f.params (digits.map fun d => ⟨.word,d⟩)
  let checked ← start.ops.foldlM assign initial
  if (← read checked .bit cond) == 0 then return none
  let regs ← lookup.ops.foldlM assign checked
  return some (← read regs .word index)

/-- Run the function on words: its registers, its branches and its switch. -/
def Func.run (f : Func) (digits : List UInt32) : Option UInt32 := do
  let registers ← bindParams f.params (digits.map fun d => ⟨.word,d⟩)
  go (f.blocks.length + 1) (← f.blocks.head?) registers
where
  go : Nat → Block → Registers → Option UInt32
  | 0, _, _ => none
  | fuel + 1, b, registers => do
    let registers ← b.ops.foldlM assign registers
    let next (label : String) := (f.blocks.find? (·.label == label)).bind fun b => go fuel b registers
    match b.exit with
    | .ret arg => read registers arg.ty arg.value
    | .branch condition yes no => next (if (← read registers .bit condition) == 0 then no else yes)
    | .switch value miss cases => next ((cases.lookup (← read registers .word value)).getD miss)

end VastitasKernel.LLVM.LookupFunction
