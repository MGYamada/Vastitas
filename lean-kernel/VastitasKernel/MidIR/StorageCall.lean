import VastitasKernel.StorageCodegen

set_option autoImplicit false

/-! The physical calls of the fixed synchronous storage ABI. An execution-phase
MidIR `invoke` names one of these calls; only the storage checker's schedule
supplies them. -/
namespace VastitasKernel.MidIR.StorageEffects
open Storage

inductive Callee where
  | allocate | drop | fill | store | expect | exchange | copy | gemm | pack3 | regroup3
  | diagonalScale | diagonalAdjoint | diagonalPair
  deriving DecidableEq, BEq, Repr

def Callee.name : Callee → String
  | .allocate => "allocate" | .drop => "drop" | .fill => "fill"
  | .store => "store" | .expect => "expect" | .exchange => "exchange" | .copy => "copy" | .gemm => "gemm"
  | .pack3 => "pack3" | .regroup3 => "regroup3"
  | .diagonalScale => "diagonal_scale" | .diagonalAdjoint => "diagonal_adjoint" | .diagonalPair => "diagonal_pair"

def Callee.all : List Callee := [.allocate, .drop, .fill, .store, .expect, .exchange, .copy, .gemm, .pack3, .regroup3,
  .diagonalScale, .diagonalAdjoint, .diagonalPair]

def Callee.diagonalCount : Callee → Nat
  | .diagonalAdjoint => 2 | .diagonalScale | .diagonalPair => 1 | _ => 0

/-- All integer arguments use i64 at the C boundary. Layouts are flattened to
five words so the platform ABI for C struct values does not enter the IR. -/
inductive Operand where
  | allocation | extent | flag | scalar | bits | coefficientKind | exchangeKind | dimension | grouping

private def viewSignature : List Operand := [.extent, .extent, .extent, .extent, .flag]

private def matrixSignature := [.allocation] ++ viewSignature
private def packingSignature := matrixSignature ++ matrixSignature ++ [.dimension, .dimension, .dimension]
private def inputMatrixSignature := matrixSignature ++ [.flag]
private def coefficientSignature : List Operand :=
  [.coefficientKind, .scalar, .bits, .bits, .allocation, .extent]

def Callee.signature : Callee → List Operand
  | .allocate => [.allocation, .scalar, .extent]
  | .drop => [.allocation]
  | .fill => [.allocation] ++ viewSignature ++ [.scalar, .bits, .bits]
  | .store | .expect => [.allocation] ++ viewSignature ++ [.extent, .extent, .scalar, .bits, .bits]
  | .exchange => matrixSignature ++ [.extent, .extent, .scalar, .exchangeKind]
  | .copy => matrixSignature ++ matrixSignature
  | .pack3 => packingSignature
  | .regroup3 => packingSignature ++ [.grouping, .grouping]
  | .gemm => [.scalar] ++ inputMatrixSignature ++ inputMatrixSignature ++ matrixSignature ++
      [.flag] ++ coefficientSignature ++ coefficientSignature
  | .diagonalScale | .diagonalAdjoint => [.scalar] ++ matrixSignature ++ matrixSignature ++ [.flag]
  | .diagonalPair => [.scalar] ++ matrixSignature ++ matrixSignature ++ matrixSignature ++ matrixSignature ++ [.flag,.flag]

def Callee.arity (f : Callee) := f.signature.length

def Operand.accepts : Operand → Nat → Bool
  | .allocation, n => n < 2^32
  | .extent, n => n ≤ Storage.byteLimit
  | .flag, n => n < 2
  | .coefficientKind, n | .exchangeKind, n => n < 3
  | .scalar, n => n < 4
  | .bits, n => n < 2^64
  | .dimension, n => n ≤ Storage.dimensionLimit
  | .grouping, n => n < 54

structure Call where
  target : Callee
  arguments : List Nat
  diagonals : List Diagonal := []
  deriving DecidableEq, BEq, Repr

private def literalBits (scalar real imaginary : Nat) : Bool :=
  (scalar != 0 && scalar != 2 || imaginary == 0) &&
  (scalar < 2 || real < 2^32 && imaginary < 2^32)

private def validCoefficient (element : Nat) : List Nat → Bool
  | [0, 0, 0, 0, 0, 0] => true
  | [1, scalar, real, imaginary, 0, 0] => element == scalar && literalBits scalar real imaginary
  | [2, 0, 0, 0, _, _] => true
  | _ => false

private def validGemm (arguments : List Nat) : Bool := Id.run do
  let scalar :: operands := arguments | return false
  -- Only the two inputs may transpose. An overwrite never reads beta.
  let 0 :: mode :: coefficients := operands.drop (2 * inputMatrixSignature.length + matrixSignature.length - 1)
    | return false
  let beta := coefficients.drop coefficientSignature.length
  return validCoefficient scalar (coefficients.take coefficientSignature.length) &&
    validCoefficient scalar beta && (mode != 0 || beta.head? == some 0)

private def matchesGrouping (dimensions : List Nat) (code rows columns : Nat) : Bool :=
  let g : Tensor.Grouping := ⟨[code % 3, code / 3 % 3, code / 9 % 3], code / 27 + 1⟩
  decide (g.Valid 3) && g.rows dimensions == rows && g.columns dimensions == columns

private def validPacking : List Nat → Bool
  | [_, _, rows, cols, _, 0, _, _, rows', cols', _, 0, i, k, j] =>
    rows == i && cols == k*j && rows' == i*j && cols' == k
  | [_, _, rows, cols, _, 0, _, _, rows', cols', _, 0, i, k, j, src, dst] =>
    matchesGrouping [i,k,j] src rows cols && matchesGrouping [i,k,j] dst rows' cols'
  | _ => false

private def readView : List Nat → Option (Layout × List Nat)
  | _id :: offset :: rows :: columns :: leading :: transposed :: rest =>
    some (⟨offset, rows, columns, leading, transposed == 1⟩, rest)
  | _ => none

/-- Interpret the physical view shapes exactly as the native calls do. The
logical resource checker supplies the ownership and nominal metric evidence. -/
private def validDiagonals (c : Call) : Bool := Id.run do
  if c.target.diagonalCount == 0 then return c.diagonals.isEmpty
  let tag :: args := c.arguments | return false
  let limit := if tag < 2 then 2^53 else 2^24
  let some (a, rest) := readView args | return false
  let some (b, rest) := readView rest | return false
  match c.target, c.diagonals with
  | .diagonalScale, [w] => return (!b.transposed && a.logicalColumns == 1 && b.columns == 1 &&
      a.logicalRows == b.rows && w.valid a.logicalRows limit)
  | .diagonalAdjoint, [source,target] => return (!b.transposed &&
      a.logicalRows == b.columns && a.logicalColumns == b.rows &&
      source.valid a.logicalColumns limit && target.valid a.logicalRows limit)
  | .diagonalPair, [w] =>
    let some (out, rest) := readView rest | return false
    let some (scratch, _) := readView rest | return false
    return (!out.transposed && !scratch.transposed && out.rows == 1 && out.columns == 1 &&
      a.logicalColumns == 1 && b.logicalColumns == 1 && scratch.columns == 1 &&
      a.logicalRows == scratch.rows && b.logicalRows == scratch.rows && w.valid scratch.rows limit)
  | _, _ => return false

def Call.valid (c : Call) : Bool :=
  c.arguments.length == c.target.arity && validDiagonals c &&
    (c.target.signature.zip c.arguments).all (fun (ty, n) => ty.accepts n) &&
    (match c.target with
     | .fill | .store | .expect =>
       match c.arguments.reverse with
       | imaginary :: real :: scalar :: _ => literalBits scalar real imaginary
       | _ => false
     | .exchange =>
       match c.arguments.reverse with
       | 0 :: _ :: column :: row :: _ => row == 0 && column == 0
       | _ => true
     | .gemm => validGemm c.arguments
     | .pack3 | .regroup3 => validPacking c.arguments
     | _ => true)

/-! A call site. The size and the layout of storage with run-time extents are
values of the program, so a site names them where a call has a constant. -/

/-- One word of a call site: a constant, or an extent that the run gives. -/
inductive Argument (α : Type) where
  | constant (value : Nat)
  | extent (value : α)
  deriving DecidableEq, BEq, Repr

/-- A position of the source and the function that has it. The function is the
path of its name, which a name of another package starts with that package. -/
structure SourcePlace where
  line : Nat
  column : Nat
  function : List String
  deriving DecidableEq, BEq, Repr, Inhabited

/-- The most octets of the path of a function, with two octets for each separator. -/
def SourcePlace.nameLimit : Nat := 128

/-- The most places of one report: a statement and its innermost calls. -/
def SourcePlace.reported : Nat := 9

/-- A report prints a place inside a string constant, so a name has only the
characters of the names of functions, modules and packages, and the ellipsis of
a name that is cut. -/
def SourcePlace.valid (p : SourcePlace) : Bool :=
  p.line < 2^32 && p.column < 2^32 && !p.function.isEmpty &&
    p.function.all (fun part => !part.isEmpty && part.toList.all fun c => c.isAlphanum || c == '_' || c == '-' || c == '.') &&
    p.function.foldl (fun n part => n + part.utf8ByteSize + 2) 0 ≤ nameLimit + 2

/-- The place of a call in a program. `α` names the values of a run. `places`
has the source of an `expect` for the report of its failure: the statement, and
then the calls that lead to it, the innermost first. -/
structure Site (α : Type) where
  target : Callee
  arguments : List (Argument α)
  diagonals : List Diagonal := []
  places : List SourcePlace := []
  deriving DecidableEq, BEq, Repr

namespace Argument
variable {α β : Type}

/-- The word that a run gives. A value outside the range of an extent has none. -/
def word (read : α → Option Nat) : Argument α → Option Nat
  | .constant n => some n
  | .extent x => do
    let n ← read x
    guard (Operand.extent.accepts n)
    return n

def mapM (f : α → Option β) : Argument α → Option (Argument β)
  | .constant n => some (.constant n)
  | .extent x => (f x).map .extent

/-- The value that the argument reads. -/
def value? : Argument α → Option α
  | .constant _ => none
  | .extent x => some x

end Argument

/-- A call whose words are constants. -/
def Call.site {α : Type} (c : Call) : Site α := ⟨c.target, c.arguments.map .constant, c.diagonals, []⟩

namespace Site
variable {α β : Type}

/-- The call that a run performs at a site. -/
def call (s : Site α) (read : α → Option Nat) : Option Call := do
  return ⟨s.target, ← s.arguments.mapM (·.word read), s.diagonals⟩

def mapM (f : α → Option β) (s : Site α) : Option (Site β) := do
  return ⟨s.target, ← s.arguments.mapM (·.mapM f), s.diagonals, s.places⟩

/-- The values that a site reads, in the order of its words. -/
def reads (s : Site α) : List α := s.arguments.filterMap (·.value?)

/-- The site without the names of its extents. -/
def shape (s : Site α) : Site Unit :=
  ⟨s.target, s.arguments.map fun | .constant n => .constant n | .extent _ => .extent (), s.diagonals, s.places⟩

/-- The calls that can read an extent of the run. The other calls check a
relation between their extents, so they need constants. -/
def flexible : Callee → Bool
  | .allocate | .fill | .expect | .gemm => true
  | _ => false

/-- A site is valid when it is a valid call at the extents zero, and it reads a
value only at the place of an extent. The accepted range of an extent does not
depend on the other words of these calls. Only an `expect` reports its source. -/
def valid (s : Site α) : Bool :=
  (s.call fun _ => some 0).any (·.valid) &&
    (s.places.isEmpty || s.target == .expect) && s.places.length ≤ SourcePlace.reported && s.places.all (·.valid) &&
    (s.target.signature.zip s.arguments).all fun
      | (_, .constant _) => true
      | (kind, .extent _) => flexible s.target && (kind matches .extent)

end Site

end VastitasKernel.MidIR.StorageEffects
