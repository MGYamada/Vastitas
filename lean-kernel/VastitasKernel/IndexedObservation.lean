import VastitasKernel.IndexedCore

/-! The observations of the entry point (#836). `let name = show!(expr);` at
the top level of the body of `fn main` binds the value of `expr`, and the
native program writes `expr = value` and a line feed to standard error when
it binds it. Core stays pure: an observation is metadata of the entry point,
the position of a top-level binding and its output form. A string is the
presentation label of `show!`. A missing label selects the standalone
`println!` statement, which prints only the value to standard output. -/
namespace VastitasKernel.Indexed.Core

structure Observation where
  /-- The position of a `let` among the top-level statements of the body of `main`. -/
  statement : Nat
  /-- A label for `show!`, or none for `println!`. -/
  label : Option String
  deriving Repr, Inhabited, DecidableEq, BEq

namespace Observation

/-- `show!` writes a value of type `Int`, `Nat`, `Bool`, `Unit` or `Pair`, and
of no other type. A represented scalar has no text. -/
def displayable : DataType → Bool
  | .pure (.real _) => false
  | .pure _ => true
  | _ => false

/-- The positions of the observations increase strictly: each statement is
observed at most once, in the order of the statements. -/
def ordered : List Observation → Bool
  | first :: second :: rest => first.statement < second.statement && ordered (second :: rest)
  | _ => true

/-- One top-level statement of an elaborated block. -/
inductive Step where
  | letE (symbol : Nat) (value : Term)
  | unpack (witness : Nat) (fields : List Nat) (package : Term)
  /-- A statement with control flow. It binds the variables that it assigns. -/
  | region (label : Nat) (parameters : List Parameter) (flow : Flow)
  deriving Repr, Inhabited

/-- The first `count` top-level statements of the elaborated body of a block,
and the term after them. Elaboration writes the block `{ s₀; …; sₙ; e }` as
`scope` around one `letE`, `unpack` or `region` for each statement, around the rest of
the block (`FunctionSource.Compiler.statementsThen`), and keeps that spine
through reverse compilation. The result `e` can begin with `letE` too, so the
count comes from the source statements. -/
def statements : Nat → Term → Option (List Step × Term)
  | 0, rest => some ([], rest)
  | count + 1, .letE symbol value body =>
    (statements count body).map fun (steps, rest) => (.letE symbol value :: steps, rest)
  | count + 1, .unpack witness fields package body =>
    (statements count body).map fun (steps, rest) => (.unpack witness fields package :: steps, rest)
  | count + 1, .region label parameters flow body =>
    (statements count body).map fun (steps, rest) => (.region label parameters flow :: steps, rest)
  | _ + 1, _ => none

/-- The number of top-level statements that code generation binds for
`observations`: up to the last observed one. -/
def extent (observations : List Observation) : Nat :=
  observations.foldl (fun count observation => max count (observation.statement + 1)) 0

end Observation

end VastitasKernel.Indexed.Core
