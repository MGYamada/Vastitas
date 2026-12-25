import Std.Data.HashSet.Basic
import VastitasKernel.IndexedFunctionSource
import VastitasKernel.IndexedTermination

set_option autoImplicit false

/-! What the elaborator needs to turn a source loop into one structured loop of
the Core: the variables that a block assigns, whether control can reach the end
of a block, and a proposal for the rank of a loop. The proposal is untrusted.
The type audit runs `Core.Termination.repeats` on the finished loop again. -/
namespace VastitasKernel.Indexed.FunctionSource.Loops
open Core

/- The variables that a block assigns by its statements. An assignment inside a
larger expression stays in that expression. -/
mutual
  def assignedBlock : Block → List String
    | .mk statements result _ => statements.flatMap assignedStatement ++ assignedResult result
  def assignedStatement : Stmt → List String
    | .letE _ _ value _ | .mutE _ _ value _ => assignedLoop value
    | .assign name value _ => name :: assignedLoop value
    | .ifE _ yes no _ => assignedBlock yes ++ (match no with | some body => assignedBlock body | none => [])
    | .forE _ _ _ _ body _ | .whileE _ body _ | .loopE body _ => assignedBlock body
    | .unpack .. | .breakE .. | .continueE _ => []
  /-- The value of a `let` or an assignment runs statements only as a `loop`. -/
  def assignedLoop : Expr → List String
    | .loopE body _ => assignedBlock body
    | _ => []
  def assignedResult : Expr → List String
    | .branch _ yes no _ => assignedBlock yes ++ assignedBlock no
    | .block body _ | .loopE body _ => assignedBlock body
    | _ => []
end

/- Does a statement of the entry point write a line by `println!`? The loops and
conditionals that are statements, or that end a block, belong to that block. The
elaborator refuses a `println!` in any other place. -/
mutual
  def printsBlock : Block → Bool
    | .mk statements result _ => (statements.map printsStatement).any id || printsResult result
  def printsStatement : Stmt → Bool
    | .letE name annotation value span => printBinding name annotation span || printsLoop value
    | .mutE _ _ value _ | .assign _ value _ => printsLoop value
    | .ifE _ yes no _ => printsBlock yes || (match no with | some body => printsBlock body | none => false)
    | .forE _ _ _ _ body _ | .whileE _ body _ | .loopE body _ => printsBlock body
    | .unpack .. | .breakE .. | .continueE _ => false
  def printsLoop : Expr → Bool
    | .loopE body _ => printsBlock body
    | _ => false
  def printsResult : Expr → Bool
    | .branch _ yes no _ => printsBlock yes || printsBlock no
    | .block body _ | .loopE body _ => printsBlock body
    | _ => false
end

/- Can control reach the end of a block? A loop is taken to end: the rank check
decides that. -/
mutual
  def falls : Block → Bool
    | .mk statements result _ => (statements.map fallsStatement).all id && fallsResult result
  def fallsStatement : Stmt → Bool
    | .breakE .. | .continueE _ => false
    | .ifE _ yes (some no) _ => falls yes || falls no
    | _ => true
  def fallsResult : Expr → Bool
    | .branch _ yes no _ => falls yes || falls no
    | .block body _ => falls body
    | _ => true
end

/-- Rename the labels of the repeat paths to the label of their loop. -/
def relabel (repeats : Std.HashSet Nat) (label : Nat) : Flow → Flow
  | .jump target arguments => .jump (if repeats.contains target then label else target) arguments
  | .branch condition yes no => .branch condition (relabel repeats label yes) (relabel repeats label no)
  | .letE symbol value body => .letE symbol value (relabel repeats label body)
  | .join target parameters body rest => .join target parameters (relabel repeats label body) (relabel repeats label rest)
  | .loop target parameters initial rank body => .loop target parameters initial rank (relabel repeats label body)

private def comparisons : Core.Term → List (BinaryOp × Core.Term × Core.Term)
  | .unary .not value _ | .ascribe _ value | .scope value => comparisons value
  | .binary .and left right _ | .binary .or left right _ => comparisons left ++ comparisons right
  | .binary op left right _ => [(op, left, right)]
  | _ => []

/-- The comparisons that can guard a repeat path. A condition of an inner loop
says nothing after that loop. -/
private def guards : Flow → List (BinaryOp × Core.Term × Core.Term)
  | .jump .. | .loop .. => []
  | .branch condition yes no => comparisons condition ++ guards yes ++ guards no
  | .letE _ _ body => guards body
  | .join _ _ body rest => guards rest ++ guards body

private def symbol? : Core.Term → Option Nat
  | .variable symbol _ => some symbol
  | .ascribe _ value | .scope value => symbol? value
  | _ => none

private def bound? (parameters : List Core.Parameter) (term : Core.Term) : Option Bound :=
  match symbol? term with
  | some symbol => if parameters.any (·.symbol == symbol) then none else some (.symbol symbol)
  | none => Termination.literal? term

/-- A comparison keeps a counter in a bound where it holds, and in the opposite
bound where it fails. -/
private def directions : BinaryOp → List (Bool × Bool)
  | .lt => [(true, false), (false, true)]
  | .le => [(true, true), (false, false)]
  | .gt => [(false, false), (true, true)]
  | .ge => [(false, true), (true, false)]
  | .eq | .ne => [(false, false)]
  | _ => []

private def ranks (parameters : List Core.Parameter) (guard : BinaryOp × Core.Term × Core.Term) : List Rank :=
  let (op, left, right) := guard
  let side (counter bound : Core.Term) (op : BinaryOp) : List Rank :=
    match (symbol? counter).filter fun symbol => parameters.any (·.symbol == symbol), bound? parameters bound with
    | some symbol, some bound => (directions op).map fun (increasing, inclusive) => ⟨symbol, increasing, inclusive, bound⟩
    | _, _ => []
  side left right op ++ side right left (Termination.mirrored op)

/-- Distinct proposals, in the order of the source, and those that can be no
evidence because a natural number stays at zero. Each list ends soon after
`limit` entries, so the work is linear in the comparisons. -/
def candidates (limit : Nat) (parameters : List Core.Parameter) (body : Flow) : List Rank × List Rank :=
  let add (found : List Rank) (rank : Rank) :=
    if found.length > limit || found.contains rank then found else found ++ [rank]
  ((guards body).flatMap (ranks parameters)).foldl (init := ([], [])) fun (usable, others) rank =>
    if Termination.countable rank parameters then (add usable rank, others) else (usable, add others rank)

/-- `i != n` and `i == n` propose only a counter that goes down, because no other
one gets evidence from them. The advice for a counter that goes up needs it. -/
def raised? (rank : Rank) : Option Rank :=
  if rank.increasing || rank.inclusive then none else some { rank with increasing := true }

/-- Does some repeat path move the counter by one in the direction of `rank`? -/
def moves (rank : Rank) (labels : Std.HashSet Nat) (parameters : List Core.Parameter) (body : Flow) : Bool :=
  (Termination.exits rank (Termination.header rank parameters) false body).any fun exit =>
    labels.contains exit.label && exit.marks[Termination.position rank parameters]? == some (some .next)

/-- The first repeat path that `rank` does not cover. -/
def uncovered? (rank : Rank) (labels : Std.HashSet Nat) (parameters : List Core.Parameter) (body : Flow) : Option Termination.Exit :=
  (Termination.exits rank (Termination.header rank parameters) false body).find? fun exit =>
    labels.contains exit.label && !Termination.advances rank parameters exit

end VastitasKernel.Indexed.FunctionSource.Loops
