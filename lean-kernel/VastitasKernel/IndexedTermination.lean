import VastitasKernel.IndexedCore

set_option autoImplicit false

/-! The independent check of a loop's rank. The elaborator proposes a counter
and a fixed bound; this module follows every path of the loop body and accepts
the loop only if each jump back to the header happens under a comparison that
keeps the counter within the bound, and carries the counter moved by exactly
one towards it. It reads the selected Core and no source name.

The analysis only ever forgets: a value it does not recognize has no mark.
`VastitasOracle.Termination` proves that an accepted loop ends for every
initial state. A rejected loop may still end; its termination is unknown. -/
namespace VastitasKernel.Indexed.Core.Termination

/-- What a value of the loop body is, relative to the counter at the header. -/
inductive Mark where
  /-- The counter that this iteration started with. -/
  | current
  /-- That counter moved by one towards the bound. -/
  | next
  /-- The fixed bound. -/
  | bound
  deriving Repr, Inhabited, DecidableEq

/-- The innermost binding of a symbol comes first. `none` hides an outer one. -/
abbrev Marks := List (Nat × Option Mark)

def Marks.get (marks : Marks) (symbol : Nat) : Option Mark :=
  (marks.find? fun entry => entry.1 == symbol).bind Prod.snd

def isOne : Term → Bool
  | .natural n => n == 1
  | .integer n => n == 1
  | _ => false

def isZero : Bound → Bool
  | .natural n => n == 0
  | _ => false

/-- A bound that the source writes as a number. -/
def literal? : Term → Option Bound
  | .natural n => some (.natural n)
  | .integer n => some (.integer n)
  | .unary .neg (.integer n) _ => some (.integer (-n))
  | _ => none

def mark (rank : Rank) (marks : Marks) : Term → Option Mark
  | .variable symbol _ => marks.get symbol
  | .natural n => if rank.bound = .natural n then some .bound else none
  | .integer n => if rank.bound = .integer n then some .bound else none
  | .unary .neg (.integer n) _ => if rank.bound = .integer (-n) then some .bound else none
  | .ascribe _ value | .scope value => mark rank marks value
  | .binary .add left right _ =>
      if rank.increasing && ((mark rank marks left == some .current && isOne right) ||
        (isOne left && mark rank marks right == some .current)) then some .next else none
  | .binary .sub left right _ =>
      if !rank.increasing && mark rank marks left == some .current && isOne right then some .next else none
  | _ => none

/-- `counter op bound = truth` keeps the counter within the bound. A natural
counter that is not zero is above the bound zero. -/
def entails (rank : Rank) (truth : Bool) (op : BinaryOp) : Bool :=
  match rank.increasing, op, truth with
  | true, .lt, true | true, .ge, false => true
  | true, .le, true | true, .gt, false => rank.inclusive
  | false, .gt, true | false, .le, false => true
  | false, .ge, true | false, .lt, false => rank.inclusive
  | false, .ne, true | false, .eq, false => isZero rank.bound
  | _, _, _ => false

/-- The same comparison with its operands exchanged. -/
def mirrored : BinaryOp → BinaryOp
  | .lt => .gt | .le => .ge | .gt => .lt | .ge => .le
  | op => op

/-- Does `condition = truth` keep the counter within the bound? -/
def implies (rank : Rank) (marks : Marks) (truth : Bool) : Term → Bool
  | .unary .not operand _ => implies rank marks (!truth) operand
  | .ascribe _ value | .scope value => implies rank marks truth value
  | .binary .and left right _ =>
      if truth then implies rank marks true left || implies rank marks true right
      else implies rank marks false left && implies rank marks false right
  | .binary .or left right _ =>
      if truth then implies rank marks true left && implies rank marks true right
      else implies rank marks false left || implies rank marks false right
  | .binary op left right _ =>
      match mark rank marks left, mark rank marks right with
      | some .current, some .bound => entails rank truth op
      | some .bound, some .current => entails rank truth (mirrored op)
      | _, _ => false
  | _ => false

/-- One jump that leaves a piece of the body, with what is known there. -/
structure Exit where
  label : Nat
  marks : List (Option Mark)
  guarded : Bool
  deriving Repr, Inhabited, DecidableEq

/-- What every one of the jumps to a join carries at each position. -/
def meet : List Exit → List (Option Mark)
  | [] => []
  | first :: rest => first.marks.zipIdx.map fun (known, i) =>
      if rest.all (fun other => other.marks[i]? == some known) then known else none

/-- Bind the parameters of a join or loop with what is known of each value. -/
def bindMarks : List Parameter → List (Option Mark) → Marks → Marks
  | [], _, marks => marks
  | parameter :: rest, known, marks => (parameter.symbol, known.head?.join) :: bindMarks rest known.tail marks

/-- Every jump out of a piece of the loop body. An inner loop forgets what it
changes: its own parameters have no mark in its body. -/
def exits (rank : Rank) (marks : Marks) (guarded : Bool) : Flow → List Exit
  | .jump label arguments => [⟨label, arguments.map (mark rank marks), guarded⟩]
  | .branch condition yes no =>
      exits rank marks (guarded || implies rank marks true condition) yes ++
      exits rank marks (guarded || implies rank marks false condition) no
  | .letE symbol value body => exits rank ((symbol, mark rank marks value) :: marks) guarded body
  | .join label parameters body rest =>
      let all := exits rank marks guarded rest
      let here := all.filter (·.label == label)
      all.filter (·.label != label) ++
        exits rank (bindMarks parameters (meet here) marks) (guarded || here.all (·.guarded)) body
  | .loop label parameters _ _ body =>
      (exits rank (bindMarks parameters [] marks) guarded body).filter (·.label != label)

/-- The marks at the header: the counter, and a bound that is a symbol. A
parameter hides a bound of the same name. -/
def header (rank : Rank) (parameters : List Parameter) : Marks :=
  parameters.map (fun parameter =>
    (parameter.symbol, if parameter.symbol == rank.counter then some .current else none)) ++
  match rank.bound with
  | .symbol id => [(id, some .bound)]
  | _ => []

def position (rank : Rank) (parameters : List Parameter) : Nat :=
  parameters.findIdx (·.symbol == rank.counter)

/-- A repeat path that keeps the counter in its bound and moves it by one. -/
def advances (rank : Rank) (parameters : List Parameter) (exit : Exit) : Bool :=
  exit.guarded && exit.marks[position rank parameters]? == some (some .next)

/-- A natural counter saturates at zero, so only an integer may count down
through its bound. -/
def countable (rank : Rank) (parameters : List Parameter) : Bool :=
  match parameters[position rank parameters]? with
  | some parameter => parameter.result.type == .pure .int ||
      parameter.result.type == .pure .nat && (rank.increasing || !rank.inclusive)
  | none => false

/-- Every path back to the header makes progress. A loop without such a path
needs no rank. -/
def repeats (rank : Option Rank) (label : Nat) (parameters : List Parameter) (body : Flow) : Bool :=
  match rank with
  | none => (exits default [] false body).all (·.label != label)
  | some rank => countable rank parameters &&
      (exits rank (header rank parameters) false body).all fun exit =>
        exit.label != label || advances rank parameters exit

end VastitasKernel.Indexed.Core.Termination
