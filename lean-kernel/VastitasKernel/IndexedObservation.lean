import VastitasKernel.IndexedCore

/-! The observations of the entry point (#836). `let name = show!(expr);` at
the top level of the body of `fn main` binds the value of `expr`, and the
native program writes `expr = value` and a line feed to standard error when
it binds it. `println!(expr);` writes only the value, to standard output. It
can also stand in a loop or an `if` of the body, and then it writes a line each
time that it runs (#1224). Core stays pure: an observation is metadata of the
entry point. The source names a statement, and the checked program names the
symbols whose bindings write. -/
namespace VastitasKernel.Indexed.Core

structure Observation where
  /-- The position of a statement among the top-level statements of the body of
  `main`. The number of the statements stands for the result of the body. -/
  statement : Nat
  /-- The label of a `let` with `show!`, or none for a statement that is a
  `println!` or that contains one. -/
  label : Option String
  deriving Repr, Inhabited, DecidableEq, BEq

/-- A binding of the checked entry point whose value the program writes each
time that it binds it. -/
structure Output where
  symbol : Nat
  /-- A label for `show!`, or none for `println!`. -/
  label : Option String
  deriving Repr, Inhabited, DecidableEq, BEq

namespace Observation

/-- Streams display exact data and the unsigned bits of represented reals.
An option, a vector, a result, an error of one number, an `IOError` and a
string have no text. -/
def displayable : DataType → Bool
  | .pure (.complex _) | .pure (.option _) | .pure (.vec _) | .pure (.result _ _) | .pure (.code _)
  | .pure .ioError | .pure .string => false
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

/-- The number of top-level statements up to the last one of `observations`. -/
def extent (observations : List Observation) : Nat :=
  observations.foldl (fun count observation => max count (observation.statement + 1)) 0

end Observation

/-- The number of top-level statements of a body up to the last one that binds
one of `symbols`. -/
def Output.extent (symbols : List Nat) : Term → Nat
  | .letE symbol _ body =>
    let later := extent symbols body
    if later == 0 && !symbols.contains symbol then 0 else later + 1
  | .unpack _ _ _ body | .region _ _ _ body =>
    let later := extent symbols body
    if later == 0 then 0 else later + 1
  | _ => 0

end VastitasKernel.Indexed.Core
