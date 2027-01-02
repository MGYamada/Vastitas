import VastitasKernel.LLVM.Syntax
import VastitasKernel.MidIR.IR

set_option autoImplicit false

/-! The values and the runtime calls of the exact scalars in LLVM. A function
borrows its integers and pairs, and its caller owns the result. A Boolean is a
canonical unsigned 32-bit scalar and carries no reference count. -/
namespace VastitasKernel.LLVM.ExactLibrary
open MidIR

inductive Step where
  | nat (value : Nat)
  | int (value : Int)
  | apply (op : ExactOp) (args : List Nat)
  | compare (sort : PairElem) (op : Comparison) (left right : Nat)
  deriving DecidableEq

inductive Kind where
  | nat | int | bool | unit
  | pair (element : PairElem)
  /-- A represented real scalar in a register. -/
  | real (format : BinaryFloat.Format)
  | complex (format : BinaryFloat.Format)
  /-- A value of the runtime of the indexed primitives. Its Core type stays in
  the checked MidIR module. -/
  | indexed
  /-- A value of a finite carrier or Hom, as its ordinal. Its sort stays in the
  checked MidIR module. -/
  | finite
  /-- An integer that only the process status observes, as its low eight bits.
  Only the entry of a program holds one. -/
  | status
  /-- An option, as an object of the exact runtime. The type of its payload
  stays in the checked MidIR module. -/
  | option
  /-- A vector, as an object of the exact runtime. The type of its items
  stays in the checked MidIR module. -/
  | vec
  /-- A result, as an object of the exact runtime. The types of its value and
  of its error stay in the checked MidIR module. -/
  | outcome
  /-- An `IOError`, as an object of the exact runtime. -/
  | fault
  /-- A string, as the string object of the runtime. -/
  | text
  deriving DecidableEq, Repr

def Kind.name : Kind → String
  | .nat => "Nat" | .int => "Int" | .bool => "Bool" | .unit => "Unit" | .pair e => s!"Pair<{e.label}>"
  | .complex f => f.label ++ "<CC>"
  | .real f => f.label ++ "<RR>" | .indexed => "Indexed" | .finite => "Finite"
  | .status => "Status" | .option => "Option" | .vec => "Vec" | .outcome => "Result" | .fault => "IOError"
  | .text => "String"
def Kind.read : String → Option Kind
  | "Nat" => some .nat | "Int" => some .int | "Bool" => some .bool
  | "Pair<Nat>" => some (.pair .nat) | "Pair<Int>" => some (.pair .int) | _ => none
def Kind.ofTy : MidIR.Ty → Option Kind
  | .nat => some .nat | .int => some .int | .bool => some .bool | .pair e => some (.pair e)
  | .ioError => some .fault | .string => some .text | _ => none

/-- The kinds of the payload of an option, and of the value and the error of
a result: the objects of the exact runtime with a default value of their kind. -/
def Kind.boxed : Kind → Bool
  | .nat | .int | .pair _ | .option | .vec | .fault | .text => true
  | _ => false

/-- The default value of the payload of an option, by its kind: zero, a
pair of zeros, the option without a value, the vector without an item, the
`IOError` of the first constructor or the string without a byte. -/
def Kind.default : Kind → Indexed.Core.Semantics.Value
  | .nat => .natural 0
  | .int => .integer 0
  | .pair .nat => .pairNat 0 0
  | .pair .int => .pairInt 0 0
  | .option => .absent
  | .vec => .vector []
  | .fault => .fault .unexpectedEof .unit
  | .text => .text ""
  | _ => .unit

/-- The kind of an item of a vector. -/
def Kind.ofElement : VecElem → Kind
  | .int => .int

/-- C uint32_t represents a Boolean without target-specific byte extension attributes. -/
def Kind.abi : Kind → String
  | .bool | .unit | .finite | .status => "i32" | .real .binary32 => "float" | .real .binary64 => "double"
  | .complex .binary32 => "%z32" | .complex .binary64 => "%z64"
  | _ => "ptr"

def slot (i : Nat) := s!"%v{i}"
def symbol (name : String) := "@vastitas_" ++ name ++ "_v1"

def Step.literal : Step → Option String
  | .int n => some (toString n) | .nat n => some (toString n) | _ => none

def predicateName (sort : PairElem) (op : Comparison) : String :=
  let p := match op with
    | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"
  (match sort with | .nat => "nat_" | .int => "int_") ++ p

def Step.owned : Step → Bool | .compare .. => false | _ => true

def Step.abi (s : Step) := if s.owned then "ptr" else "i32"

def Step.callee : Step → String
  | .int _ => "int_decimal" | .nat _ => "nat_decimal" | .apply op _ => op.name
  | .compare sort op .. => predicateName sort op

def Step.argCount : Step → Nat
  | .apply op _ => op.operands.length | .compare .. => 2 | _ => 1

private def operations : List ExactOp :=
  let arith : List Arithmetic := [.add,.sub,.mul,.div]
  arith.map .nat ++ arith.map .int ++ [.natIntDiv,.intNatDiv,.neg,.natToInt] ++
    ([PairElem.nat,.int].flatMap fun e => [.pair e,.project e true,.project e false]) ++
    IOFault.all.map .fault ++ [.faultTag] ++ IOPart.all.map .faultPart

def strip (s left right : String) : Option String := do
  guard (s.startsWith left && s.endsWith right && s.length ≥ left.length + right.length)
  return ((s.drop left.length).dropEnd right.length).toString

/-- A decimal index after a prefix. A block index has at most five digits, and
every other index has at most four. -/
def indexOf (s pre : String) : Option Nat := do
  let digits ← strip s pre ""
  guard (digits.length ≤ 5)
  digits.toNat?

def fields (s : String) := if s.isEmpty then [] else s.splitOn ", "

def readGlobal (line : String) (scope : String := "") : Option (Nat × String) := do
  let [lhs,rhs] := line.splitOn " x i8] c\"" | none
  let [name,_] := lhs.splitOn " = private constant [" | none
  return (← indexOf name ("@c" ++ scope), ← strip rhs "" "\\00\"")

def readCall (constants : Std.HashMap Nat String) (i : Nat) (line : String) (scope : String := "") : Option Step := do
  if let [dst,rhs] := line.splitOn " = call i32 " then
    guard (dst == "  " ++ slot i)
    let [name,tail] := rhs.splitOn "(" | none
    let [a,b] := fields (← strip tail "" ")") | none
    let candidates := [PairElem.nat,.int].flatMap fun sort =>
      [Comparison.eq,.ne,.lt,.le,.gt,.ge].map fun cmp => (sort, cmp)
    let (sort,cmp) ← candidates.find? fun (sort,cmp) => symbol (predicateName sort cmp) == name
    return .compare sort cmp (← indexOf a "ptr %v") (← indexOf b "ptr %v")
  let [dst,rhs] := line.splitOn " = call ptr " | none
  guard (dst == "  " ++ slot i)
  let [name,tail] := rhs.splitOn "(" | none
  let args ← strip tail "" ")"
  if name == symbol "int_decimal" || name == symbol "nat_decimal" then
    -- A literal reads its own global once. Reject a repeated reference before
    -- converting its arbitrary-precision payload.
    guard (args == s!"ptr @c{scope}{i}")
    let value ← constants[i]?
    if name == symbol "int_decimal" then return .int (← value.toInt?)
    else return .nat (← value.toNat?)
  let op ← operations.find? (fun op => symbol op.name == name)
  let operands := fields args
  guard (operands.length == op.operands.length)
  return .apply op (← operands.mapM (indexOf · "ptr %v"))

/-- Maximum size of a pure module. -/
def maxBytes := 16777216

end VastitasKernel.LLVM.ExactLibrary
