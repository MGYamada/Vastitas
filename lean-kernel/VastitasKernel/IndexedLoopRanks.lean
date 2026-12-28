import Std.Data.HashSet.Basic
import VastitasKernel.IndexedFunctionSource
import VastitasKernel.IndexedTermination

set_option autoImplicit false

/-! What the elaborator needs to turn a source loop into one structured loop of
the Core: the variables that a block assigns, whether control can reach the end
of a block, and a proposal for the rank of a loop. The proposal is untrusted.
The type audit runs `Core.Termination.repeats` on the finished loop again. -/
namespace VastitasKernel.Indexed.FunctionSource.Loops
open Core Core.Termination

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
    | .ifE c yes none _ => !floatStatement c yes none || falls yes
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

/-! ## The proposal for a rank

A condition of a path to the next iteration gives an inequality `m ≥ 0` between
the values that the iteration started with. Each such `m` is a candidate: the
path can repeat only while it is not negative. -/

/-- A path to the next iteration, with its facts by atom. -/
structure Path where
  exit : Exit
  index : Termination.Index

private def reads : Core.Term → Nat
  | .unary _ value _ | .natToInt value | .ascribe _ value | .scope value => 1 + reads value
  | .binary _ left right _ => 1 + reads left + reads right
  | _ => 1

/-- The nodes of a loop body that the analysis of one path reads. -/
def reading : Flow → Nat
  | .jump _ arguments => 1 + (arguments.map reads).sum
  | .branch condition yes no => 1 + reads condition + reading yes + reading no
  | .letE _ value body => 1 + reads value + reading body
  | .join _ parameters body rest => 1 + parameters.length + reading rest + reading body
  | .loop _ parameters _ _ body => 1 + parameters.length + reading body

/-- The paths to the next iteration, in the order of the source. `start` is the
header of the loop. -/
def paths (width : Nat) (labels : Std.HashSet Nat) (start : State) (body : Flow) : List Path :=
  (exits width start body []).foldl (init := []) fun found exit =>
    if labels.contains exit.label then ⟨exit, .of exit.state.facts⟩ :: found else found

/-- A comparison of a variable with a computed number, joined with a fact that
bounds the number by variables. -/
private def joined (index : Termination.Index) (form : Form) : List Form :=
  match form.terms.filter fun term => match term.1 with | .result _ => true | .header _ => false with
  | [(atom, factor)] => ((index.about atom).take 8).flatMap fun fact =>
      (fact.conclusion :: fact.premises).filterMap fun other =>
        let opposite := other.factor atom
        if factor < 0 && opposite > 0 || factor > 0 && opposite < 0 then
          some ((form.scale opposite.natAbs).add (other.scale factor.natAbs)) else none
  | _ => []

private def measure? (changed : Std.HashSet Nat) (form : Form) : Option Measure := do
  let terms ← form.terms.mapM fun (atom, factor) => match atom with
    | .header symbol => some (symbol, factor)
    | .result _ => none
  guard (terms.any fun term => changed.contains term.1)
  return ⟨form.constant, terms⟩

/-- The distinct candidates in the order of the source. Those that join two
facts and those that say that a natural variable is not negative come last. The
list ends soon after `limit` entries. -/
def candidates (limit : Nat) (start : State) (parameters : List Core.Parameter) (paths : List Path) : List Measure :=
  let changed := Std.HashSet.ofList (parameters.map Parameter.symbol)
  let add (found : List Measure) (form : Form) := match measure? changed form with
    | some measure => if found.contains measure then found else found ++ [measure]
    | none => found
  let start := start.facts
  let known := start.map Fact.conclusion
  let collect (forms : Path → Fact → List Form) (found : List Measure) := paths.foldl (init := found) fun found path =>
    (path.exit.state.facts.take (path.exit.state.facts.length - start.length)).foldr (init := found) fun fact found =>
      if found.length > limit then found else ((forms path fact).filter (!known.contains ·)).foldl add found
  let found := collect (fun _ fact => fact.conclusion :: fact.premises) []
  let found := collect (fun path fact => if fact.premises.isEmpty then joined path.index fact.conclusion else []) found
  start.foldl (fun found fact => if found.length > limit then found else add found fact.conclusion) found

/-- What a path does to a measure. -/
inductive Effect where
  /-- It was not negative and got smaller, or no run takes the path. -/
  | less
  /-- It did not grow, or it ended below zero. -/
  | kept
  | unknown
  deriving BEq, Inhabited

private def before (measure : Measure) : Form := measure.form fun symbol => .atom (.header symbol)
private def after (parameters : List Core.Parameter) (path : Path) (measure : Measure) : Form :=
  measure.form (carried parameters path.exit.items)

def effect (parameters : List Core.Parameter) (path : Path) (measure : Measure) : Effect :=
  let old := before measure
  let new := after parameters path measure
  if proves path.index ((old.sub new).plus (-1)) && proves path.index old ||
    contradicts path.index (old.terms.map Prod.fst) then .less
  else if proves path.index (old.sub new) || proves path.index ((new.scale (-1)).plus (-1)) then .kept
  else .unknown

/-- The work of `effect` on these paths. Units are a policy, not elapsed time. -/
def comparing (paths : List Path) : Nat := (paths.map fun path => 100 + path.exit.state.size).sum

/-- The most measures of a rank. -/
def measures : Nat := 4

/-- Measures that cover the paths, from candidates with their effects on these
paths. Each step takes a candidate that no path left makes larger and drops the
paths that make it smaller. -/
def cover : Nat → List (Measure × List Effect) → List Measure
  | 0, _ => []
  | fuel + 1, table =>
    let count (effects : List Effect) := effects.countP (· == .less)
    let best := table.foldl (init := (none : Option (Measure × List Effect))) fun best (measure, effects) =>
      if effects.contains .unknown || count effects == 0 || best.any fun (_, other) => count other ≥ count effects then best
      else some (measure, effects)
    match best with
    | none => []
    | some (measure, effects) =>
      let stays (others : List Effect) := (others.zip effects).filterMap fun (other, effect) =>
        if effect == .less then none else some other
      measure :: cover fuel (table.map fun (other, effects) => (other, stays effects))

/-! ## Advice for a path without evidence -/

/-- Why a path gives no evidence. -/
inductive Lack where
  /-- The path makes the measure smaller, but the measure can be negative. -/
  | check (measure : Measure)
  /-- The path makes the measure smaller except where a natural variable is zero. -/
  | zero (symbol : Nat)
  /-- Nothing shows that the path makes the measure smaller. `elsewhere` says
  that another path does. -/
  | step (measure : Measure) (elsewhere : Bool)
  | counter

/-- The path with the additional fact `form ≥ 0`, unless its conditions
contradict that fact. -/
private def Path.assuming (path : Path) (form : Form) : Option Path :=
  let atoms := form.terms.map Prod.fst
  let index := atoms.foldl (·.insert ⟨[], form⟩) path.index
  if contradicts index atoms then none else some { path with index }

/-- The first path that `rank` does not cover, and what it lacks. The advice
follows the candidate that the most paths make smaller. -/
def lack (start : State) (parameters : List Core.Parameter) (paths : List Path) (rank : List Measure)
    (table : List (Measure × List Effect)) : Option (Path × Lack) := Id.run do
  let count (effects : List Effect) := effects.countP (· == .less)
  let best := table.foldl (init := (none : Option (Measure × List Effect))) fun best (measure, effects) =>
    if best.any fun (_, other) => count other ≥ count effects then best else some (measure, effects)
  let done := (best.map Prod.snd).getD []
  let left := (paths.zipIdx.filter fun (path, _) => rank.isEmpty || !advances rank parameters path.exit)
  let some (path, _) := (left.find? fun (_, i) => done[i]? != some .less) <|> left.head? | return none
  let some (first, effects) := best | return some (path, .counter)
  let table := (first, effects) :: table.filter (·.1 != first)
  let measures := table.map Prod.fst
  let smaller (path : Path) (measure : Measure) := proves path.index (((before measure).sub (after parameters path measure)).plus (-1))
  let ready := measures.filter fun measure => proves path.index (before measure)
  -- The two sides of `i != n` arrive at one place with the same values. There
  -- `i < n` is the check that one side has and the other side contradicts.
  let twin (other : Path) := other.exit.label == path.exit.label && other.exit.items == path.exit.items
  -- Advice about a measure that another path makes larger would not help.
  let helpful := table.filter fun (_, effects) =>
    (paths.zip effects).all fun (other, effect) => twin other || effect != .unknown
  for (measure, effects) in helpful do
    unless ready.contains measure do
      let checked : Bool := match path.assuming (before measure) with
        | some path => smaller path measure
        | none => (paths.zip effects).any fun (other, effect) =>
            twin other && effect == .less && !contradicts other.index ((before measure).terms.map Prod.fst)
      if checked then return some (path, .check measure)
  for (measure, _) in helpful do
    if ready.contains measure && !smaller path measure then
      for (symbol, _) in measure.terms do
        if parameters.any fun parameter => parameter.symbol == symbol && parameter.result.type == .pure .nat then
          if (path.assuming ((Form.atom (.header symbol)).plus (-1))).any (smaller · measure) then
            return some (path, .zero symbol)
  let elsewhere := count done > 0
  if elsewhere then return some (path, .step first true)
  -- That a natural variable is not negative is no condition of the loop. It
  -- says something of a path that can make the variable smaller.
  let start := start.facts.map Fact.conclusion
  let useful := ready.find? fun measure => !start.contains (before measure) ||
    !proves path.index ((after parameters path measure).sub (before measure))
  return some (path, match useful with | some measure => .step measure false | none => .counter)

/-- A sum with names, without its constant. -/
private def sum (name : Nat → Option String) (terms : List (Nat × Int)) : Option String := do
  let parts ← terms.mapM fun (symbol, factor) => do
    let name ← name symbol
    return if factor == 1 then name else s!"{factor} * {name}"
  return String.intercalate " + " parts

private def sides (measure : Measure) : List (Nat × Int) × List (Nat × Int) :=
  (measure.terms.filter (·.2 > 0), (measure.terms.filter (·.2 < 0)).map fun term => (term.1, -term.2))

/-- The comparison that says `measure ≥ 0`. -/
def comparison (name : Nat → Option String) (measure : Measure) : Option String := do
  let (more, less) := sides measure
  let c := measure.constant
  if less.isEmpty then
    let more ← sum name more
    return if c < 0 then s!"{more} > {-c - 1}" else s!"{more} >= {-c}"
  let less ← sum name less
  if more.isEmpty then return s!"{less} < {c + 1}"
  let more ← sum name more
  return if c == 0 then s!"{less} <= {more}" else if c > 0 then s!"{less} <= {more} + {c}"
    else if c == -1 then s!"{less} < {more}" else s!"{less} + {-c - 1} < {more}"

/-- The expression that gets smaller. -/
def expression (name : Nat → Option String) (measure : Measure) : Option String := do
  let (more, less) := sides measure
  let parts ← less.mapM fun term => sum name [term]
  if more.isEmpty && measure.constant == -1 then return "-" ++ String.intercalate " - " parts
  let left ← if more.isEmpty then some (toString (measure.constant + 1)) else sum name more
  return String.intercalate " - " (left :: parts)

end VastitasKernel.Indexed.FunctionSource.Loops
