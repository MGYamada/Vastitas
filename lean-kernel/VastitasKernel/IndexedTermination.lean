import Std.Data.TreeMap
import Std.Data.TreeSet
import VastitasKernel.IndexedCore

set_option autoImplicit false

/-! The independent check of a loop's rank. The elaborator proposes measures:
linear forms of the variables that the header of the loop can read. This module
follows every path of the loop body, writes each number of the path as a linear
form of the values at the header, and collects the linear inequalities that the
conditions and the arithmetic of the path give. It accepts the loop only if each
jump back to the header makes the measures smaller in lexicographic order, and
the measure that shrinks was not negative. It reads the selected Core and no
source name.

The analysis only ever forgets: a value that it does not recognize is a number
without a known relation. An inequality counts only with a sum of the collected
ones that proves it, so the search for that sum is not trusted.
`VastitasOracle.Termination` proves that an accepted loop ends for every initial
state. A rejected loop may still end; its termination is unknown. -/
namespace VastitasKernel.Indexed.Core.Termination

/-- A number of a path: a variable with its value at the header, or a result of
the path that is no linear form of these. -/
inductive Atom where
  | header (symbol : Nat)
  | result (index : Nat)
  deriving Repr, Inhabited, DecidableEq

def Atom.key : Atom → Nat
  | .header symbol => 2 * symbol
  | .result i => 2 * i + 1

/-- `constant + Σ factor * atom`, with at most one factor for an atom. -/
structure Form where
  constant : Int
  terms : List (Atom × Int) := []
  deriving Repr, Inhabited, DecidableEq

def addTerm (atom : Atom) (factor : Int) : List (Atom × Int) → List (Atom × Int)
  | [] => if factor = 0 then [] else [(atom, factor)]
  | (other, k) :: rest =>
      if other = atom then (if k + factor = 0 then rest else (other, k + factor) :: rest)
      else (other, k) :: addTerm atom factor rest

namespace Form

def atom (a : Atom) : Form := ⟨0, [(a, 1)]⟩

def add (f g : Form) : Form :=
  ⟨f.constant + g.constant, g.terms.foldr (fun term rest => addTerm term.1 term.2 rest) f.terms⟩

def scale (k : Int) (f : Form) : Form :=
  if k = 0 then ⟨0, []⟩ else ⟨k * f.constant, f.terms.map fun term => (term.1, k * term.2)⟩

def sub (f g : Form) : Form := f.add (g.scale (-1))

/-- The largest number of atoms and the bound of the factors of a form that the
analysis keeps. A wider result is a number without a known relation. -/
def width : Nat := 4
def magnitude : Nat := 2 ^ 256

def within (width magnitude : Nat) (f : Form) : Bool :=
  decide (f.terms.length ≤ width) && decide (f.constant.natAbs < magnitude) &&
    f.terms.all fun term => decide (term.2.natAbs < magnitude)

def narrow (f : Form) : Bool := f.within width magnitude

/-- The result that the form is. -/
def result? : Form → Option Nat
  | ⟨0, [(.result i, 1)]⟩ => some i
  | _ => none

/-- `f + k` -/
def plus (f : Form) (k : Int) : Form := { f with constant := f.constant + k }

def factor (f : Form) (a : Atom) : Int := ((f.terms.find? (·.1 == a)).map Prod.snd).getD 0

/-- Does the form read only the header and results below `limit`? -/
def below (limit : Nat) (f : Form) : Bool :=
  f.terms.all fun term => match term.1 with | .header _ => true | .result i => i < limit

end Form

/-- When every premise is at least zero, so is the conclusion. -/
structure Fact where
  premises : List Form := []
  conclusion : Form
  deriving Repr, Inhabited, DecidableEq

/-! ## Linear consequences -/

/-- The sum of the forms with natural weights. -/
def combine : List Nat → List Form → Form
  | weight :: weights, form :: forms => (combine weights forms).add (form.scale weight)
  | _, _ => ⟨0, []⟩

/-- A form with the weights of the assumptions that give it. -/
private structure Row where
  form : Form
  weights : List Nat

private def pairUp (atom : Atom) (up down : Row) : Row :=
  let a := (up.form.factor atom).toNat
  let b := (-(down.form.factor atom)).toNat
  ⟨(up.form.scale b).add (down.form.scale a),
    List.zipWith (fun x y => b * x + a * y) up.weights down.weights⟩

/-- How often each atom has a positive and a negative factor. -/
private def signs (rows : List Row) : Std.TreeMap Nat (Atom × Nat × Nat) :=
  rows.foldl (init := {}) fun signs row => row.form.terms.foldl (init := signs) fun signs (atom, factor) =>
    let (_, up, down) := (signs[atom.key]?).getD (atom, 0, 0)
    signs.insert atom.key (if factor > 0 then (atom, up + 1, down) else (atom, up, down + 1))

/-- Remove one number after the other from the inequalities, until one of them
says that a negative constant is at least zero. An inequality with a number that
no other one bounds from the other side is of no use. The search forgets wide
inequalities and gives up at `limit` of them, so its cost has a bound. -/
private def refute (limit : Nat) : Nat → List Row → Option (List Nat)
  | 0, _ => none
  | fuel + 1, rows =>
    match rows.find? fun row => row.form.terms.isEmpty && decide (row.form.constant < 0) with
    | some row => some row.weights
    | none =>
      let signs := signs rows
      let useful := rows.filter fun row => row.form.within (2 * Form.width) (Form.magnitude ^ 4) && !row.form.terms.isEmpty &&
        row.form.terms.all fun (atom, _) => match signs[atom.key]? with | some (_, up, down) => up > 0 && down > 0 | none => false
      if useful.length < rows.length then refute limit fuel useful else
      let best := signs.foldl (init := (none : Option (Atom × Nat))) fun best _ (atom, up, down) =>
        if best.any (·.2 ≤ up * down) then best else some (atom, up * down)
      match best with
      | none => none
      | some (atom, pairs) =>
        let (reads, others) := rows.partition fun row => row.form.factor atom != 0
        if pairs + others.length > limit then none else
          let (up, down) := reads.partition fun row => decide (0 < row.form.factor atom)
          let made := up.flatMap fun u => down.map fun d => pairUp atom u d
          let kept := made.foldl (init := others) fun (kept : List Row) row =>
            if kept.any fun other => decide (other.form = row.form) then kept else row :: kept
          refute limit fuel kept

/-- The most inequalities that the proof of one inequality reads or makes. -/
def inequalities : Nat := 32

/-- Is `goal ≥ 0` a linear consequence of `forms ≥ 0`? The search proposes the
weights and the last line checks their sum. -/
def entails (forms : List Form) (goal : Form) : Bool :=
  let assumed := (goal.scale (-1)).plus (-1) :: forms
  let size := assumed.length
  let rows := assumed.zipIdx.map fun (form, i) => Row.mk form ((List.range size).map fun j => if i = j then 1 else 0)
  match refute inequalities (3 * size) rows with
  | none => false
  | some weights =>
    let sum := combine weights assumed
    sum.terms.isEmpty && decide (sum.constant < 0)

/-- Add the conclusions whose premises follow. -/
def settle : Nat → List Fact → List Form → List Form
  | 0, _, forms => forms
  | fuel + 1, facts, forms =>
    let (ready, waiting) := facts.partition fun fact => fact.premises.all (entails forms)
    if ready.isEmpty then forms else settle fuel waiting (ready.map Fact.conclusion ++ forms)

def Fact.atoms (fact : Fact) : List Atom :=
  fact.conclusion.terms.map Prod.fst ++ fact.premises.flatMap (·.terms.map Prod.fst)

/-- The facts about each atom. -/
abbrev Index := Std.TreeMap Nat (List Fact)

def Index.about (index : Index) (atom : Atom) : List Fact := (index[atom.key]?).getD []

def Index.insert (index : Index) (fact : Fact) (atom : Atom) : Index :=
  Std.TreeMap.insert index atom.key (fact :: index.about atom)

def Index.of (facts : List Fact) : Index :=
  facts.foldr (fun fact index => fact.atoms.foldl (·.insert fact) index) {}

/-- The most facts that one proof reads. -/
def premises : Nat := 24

/-- Add the facts of `found` that say more than those of `kept`. -/
def gather (kept : List Fact) : List Fact → List Fact
  | [] => kept
  | fact :: rest =>
    if kept.length ≥ premises then kept else
      gather (if fact.conclusion.terms.length > 2 * Form.width || kept.any fun other => other = fact || other.premises.isEmpty && other.conclusion.terms = fact.conclusion.terms &&
          decide (other.conclusion.constant ≤ fact.conclusion.constant) then kept else fact :: kept) rest

/-- The facts that share an atom with `atoms`, directly or through another one.
Those that read no other atom come first. -/
def near : Nat → Index → List Atom → List Fact → List Fact
  | 0, _, _, kept => kept
  | fuel + 1, index, atoms, kept =>
    let found := atoms.flatMap index.about
    -- Keep comparisons of header variables and the signs of natural
    -- arguments ahead of the conditional facts of a difference or quotient.
    let kept := gather kept (found.filter fun fact => fact.premises.isEmpty &&
      fact.conclusion.terms.all (fun term => term.1 matches .header _))
    let kept := gather (gather kept (found.filter fun fact => fact.atoms.all (atoms.contains ·))) found
    near fuel index (kept.flatMap Fact.atoms).eraseDups kept

/-- Do the facts about these atoms prove `goal ≥ 0`? Leaving facts out loses
nothing but proofs. -/
def provesFrom (index : Index) (atoms : List Atom) (goal : Form) : Bool :=
  let (plain, conditional) := (near 3 index atoms []).partition (·.premises.isEmpty)
  entails (settle 3 conditional (plain.map Fact.conclusion)) goal

def proves (index : Index) (goal : Form) : Bool := provesFrom index (goal.terms.map Prod.fst) goal

/-- Do the facts about these atoms contradict each other? No run takes a path
with such facts. -/
def contradicts (index : Index) (atoms : List Atom) : Bool := provesFrom index atoms ⟨-1, []⟩

/-! ## Paths of the loop body -/

/-- A value as a number. A value of another type counts as zero. `natural` says
which of the two types of numbers it has, when that is known. -/
structure Item where
  form : Form
  natural : Option Bool := none
  deriving Repr, Inhabited, DecidableEq

/-- The numbers of the variables that a path binds. -/
abbrev Bindings := Std.TreeMap Nat Item

/-- What a path knows. A variable without an entry in `known` still has its value
at the header. A quotient is a result with its dividend and its divisor. -/
structure State where
  known : Bindings
  /-- When present, only joins carrying one of these symbols split paths.
  This is a search policy. Every other join still checks all incoming paths. -/
  focus : Option (Std.TreeSet Nat) := none
  merged : Bool := false
  facts : List Fact := []
  quotients : Std.TreeMap Nat (Form × Form) := {}
  /-- The number of results so far. -/
  fresh : Nat := 0
  /-- The number of facts, so that a join finds the last ones of a jump. No
  proof depends on it. -/
  size : Nat := 0

/-- A number without a known relation, with facts about it. -/
def State.result (s : State) (natural : Option Bool) (facts : Form → List Fact) : State × Item :=
  let form := Form.atom (.result s.fresh)
  let facts := facts form
  ({ s with facts := facts ++ s.facts, fresh := s.fresh + 1, size := s.size + facts.length }, ⟨form, natural⟩)

/-- Forget what a wide form is equal to. -/
def State.keep (s : State) (item : Item) : State × Item :=
  if item.form.narrow then (s, item) else s.result item.natural fun _ => []

def State.unknown (s : State) : State × Item := s.result none fun _ => []

/-- A natural difference stays at zero. It is smaller than a positive minuend
when the subtrahend is positive. -/
def difference (s : State) (l r : Item) : State × Item :=
  let exact := l.form.sub r.form
  match l.natural <|> r.natural with
  | some false => (s, ⟨exact, some false⟩)
  | kind => s.result kind fun t =>
      [⟨[exact], exact.sub t⟩, ⟨[t.plus (-1)], exact.sub t⟩, ⟨[], t.sub exact⟩,
        ⟨[l.form.plus (-1), r.form.plus (-1)], (l.form.sub t).plus (-1)⟩] ++
        if kind = some true then [⟨[], t⟩, ⟨[], l.form.sub t⟩] else []

def quotient (s : State) (l r : Item) : State × Item :=
  let kind := match l.natural, r.natural with
    | some true, some true => some true
    | some false, _ | _, some false => some false
    | _, _ => none
  if r.form.terms.isEmpty && decide (0 < r.form.constant) then
    let k := r.form.constant
    s.result kind fun q =>
      [⟨[], l.form.sub (q.scale k)⟩, ⟨[], ((q.scale k).plus (k - 1)).sub l.form⟩, ⟨[l.form], q⟩]
  else
    let (next, item) := s.result kind fun q =>
      [⟨[l.form, r.form], q⟩, ⟨[l.form, r.form], l.form.sub q⟩, ⟨[l.form, r.form.plus (-2)], l.form.sub (q.scale 2)⟩]
    ({ next with quotients := next.quotients.insert s.fresh (l.form, r.form) }, item)

/-- What is known of `p = a / b * b`. -/
def remainder (a b p : Form) : List Fact :=
  let rest := a.sub p
  [⟨[b.plus (-1)], rest⟩, ⟨[b.plus (-1)], (b.sub rest).plus (-1)⟩,
    ⟨[(b.scale (-1)).plus (-1)], rest⟩, ⟨[(b.scale (-1)).plus (-1)], ((b.scale (-1)).sub rest).plus (-1)⟩]

/-- The dividend and the divisor of a product `a / b * b`. -/
def State.divided? (s : State) (l r : Form) : Option (Form × Form) :=
  let from? (quotient divisor : Form) := do
    let (a, b) ← s.quotients[← quotient.result?]?
    if divisor = b then some (a, b) else none
  from? l r <|> from? r l

def product (s : State) (l r : Item) : State × Item :=
  let kind := l.natural <|> r.natural
  if r.form.terms.isEmpty then (s, ⟨l.form.scale r.form.constant, kind⟩)
  else if l.form.terms.isEmpty then (s, ⟨r.form.scale l.form.constant, kind⟩)
  else match s.divided? l.form r.form with
    | some (a, b) => s.result kind (remainder a b)
    | none => s.result kind fun p =>
        if l.form = r.form then [⟨[], p⟩, ⟨[], p.sub l.form⟩, ⟨[], p.add l.form⟩] else []

/-- The number that a term gives. -/
def term (s : State) : Term → State × Item
  | .variable symbol _ => (s, (s.known[symbol]?).getD ⟨.atom (.header symbol), none⟩)
  | .natural n => (s, ⟨⟨n, []⟩, some true⟩)
  | .integer n => (s, ⟨⟨n, []⟩, some false⟩)
  | .unary .neg value _ => let (s, value) := term s value; (s, ⟨value.form.scale (-1), value.natural⟩)
  | .natToInt value => let (s, value) := term s value; (s, ⟨value.form, some false⟩)
  -- The conversion of an integer of a fixed width gives the same number as an `Int`.
  | .unary (.widen _) value _ => let (s, value) := term s value; (s, ⟨value.form, some false⟩)
  | .ascribe _ value | .scope value => term s value
  | .binary op left right _ =>
      let (s, l) := term s left
      let (s, r) := term s right
      let (s, item) : State × Item := match op with
        | .add => (s, ⟨l.form.add r.form, l.natural <|> r.natural⟩)
        | .sub => difference s l r
        | .mul => product s l r
        | .div => quotient s l r
        | _ => s.unknown
      s.keep item
  | _ => s.unknown

def terms (s : State) : List Term → State × List Item
  | [] => (s, [])
  | first :: rest =>
      let (s, item) := term s first
      let (s, items) := terms s rest
      (s, item :: items)

/-- The cases of `left op right = truth` between two numbers, each with forms that
are at least zero. A natural number other than zero is above it. -/
def compared (op : BinaryOp) (truth natural : Bool) (left right : Form) : Option (List (List Form)) :=
  let zero : Form := ⟨0, []⟩
  let less := (right.sub left).plus (-1)
  let more := (left.sub right).plus (-1)
  let same := [right.sub left, left.sub right]
  let apart := if natural && right = zero then [[more]] else if natural && left = zero then [[less]] else [[less], [more]]
  match op, truth with
  | .lt, true | .ge, false => some [[less]]
  | .le, true | .gt, false => some [[right.sub left]]
  | .gt, true | .le, false => some [[more]]
  | .ge, true | .lt, false => some [[left.sub right]]
  | .eq, true | .ne, false => some [same]
  | .eq, false | .ne, true => some apart
  | _, _ => none

/-- The states of the cases in which `condition = truth`, at most `paths`. A
comparison says something only of numbers. -/
def assume (paths : Nat) (s : State) (truth : Bool) : Term → List State
  | .unary .not operand _ => assume paths s (!truth) operand
  | .ascribe _ value | .scope value => assume paths s truth value
  | .binary .and left right _ =>
      if truth then
        let first := assume paths s true left
        first.flatMap fun s => assume (paths / first.length) s true right
      else if paths < 2 then [s] else assume (paths / 2) s false left ++ assume (paths / 2) s false right
  | .binary .or left right _ =>
      if truth then
        if paths < 2 then [s] else assume (paths / 2) s true left ++ assume (paths / 2) s true right
      else
        let first := assume paths s false left
        first.flatMap fun s => assume (paths / first.length) s false right
  | .binary op left right _ =>
      let (next, l) := term s left
      let (next, r) := term next right
      let kind := l.natural <|> r.natural
      match compared op truth (kind == some true) l.form r.form with
      | some cases =>
          if kind.isSome && (cases.length ≤ paths || cases.length ≤ 1) then
            let signs := if kind = some true then [⟨[], l.form⟩, ⟨[], r.form⟩] else []
            cases.map fun forms =>
              let facts := forms.map (⟨[], ·⟩) ++ signs
              { next with facts := facts ++ next.facts, size := next.size + facts.length }
          else [s]
      | none => [s]
  | _ => [s]

/-- One jump that leaves a piece of the body, with what is known there. -/
structure Exit where
  label : Nat
  items : List Item
  state : State

/-- Bind the parameters of a join to what the jump carries. -/
def bindItems : List Parameter → List Item → Bindings → Bindings
  | parameter :: rest, item :: items, known => (bindItems rest items known).insert parameter.symbol item
  | _, _, known => known

/-- Bind parameters to numbers without a known relation. -/
def bindUnknown : List Parameter → State → State
  | [], s => s
  | parameter :: rest, s =>
      let (next, item) := (bindUnknown rest s).unknown
      { next with known := next.known.insert parameter.symbol item }

/-- Bind the parameters of a join to what every jump to it carries. -/
def bindCommon (limit : Nat) : List Parameter → List (List Item) → State → State
  | [], _, s => s
  | parameter :: rest, jumps, s =>
      let inner := bindCommon limit rest (jumps.map List.tail) s
      let common := match jumps.map List.head? with
        | some item :: others => if item.form.below limit && others.all (· == some item) then some item else none
        | _ => none
      match common with
      | some item => { inner with known := inner.known.insert parameter.symbol item }
      | none =>
          let (next, item) := inner.unknown
          { next with known := next.known.insert parameter.symbol item }

/-- One state for all the jumps to a join. It keeps the facts before the join and
the last ones that each of the jumps has about the numbers before the join. -/
def merge (s : State) (parameters : List Parameter) (jumps : List Exit) : State :=
  let last (jump : Exit) := jump.state.facts.take (min 8 (jump.state.size - s.size))
  let facts := match jumps with
    | first :: rest => (last first).filter fun fact =>
        fact.conclusion.below s.fresh && fact.premises.all (·.below s.fresh) && rest.all fun jump => (last jump).contains fact
    | [] => []
  bindCommon s.fresh parameters (jumps.map Exit.items)
    { s with facts := facts ++ s.facts, size := s.size + facts.length, merged := true }

/-- Every jump out of a piece of the loop body, before the exits in `found`. The
analysis follows the jumps to a join one by one as long as `paths` allows it, so
it reads each statement at most `paths` times. An inner loop forgets what it
changes. -/
def exits (paths : Nat) (s : State) (flow : Flow) (found : List Exit) : List Exit :=
  match flow with
  | .jump label arguments => let (s, items) := terms s arguments; ⟨label, items, s⟩ :: found
  | .branch condition yes no =>
      let first := assume paths s true condition
      let second := assume paths s false condition
      second.foldl (fun found s => exits (paths / second.length) s no found) <|
        first.foldl (fun found s => exits (paths / first.length) s yes found) found
  | .letE symbol value body =>
      let (s, item) := term s value
      exits paths { s with known := s.known.insert symbol item } body found
  | .join label parameters body rest =>
      let (here, others) := (exits paths s rest []).partition (·.label == label)
      let found := others ++ found
      if here.length ≤ paths && (here.length ≤ 1 || s.focus.all fun used =>
          parameters.any (fun p => used.contains p.symbol)) then
        here.foldl (fun found jump =>
          exits (paths / here.length) { jump.state with known := bindItems parameters jump.items s.known } body found) found
      else exits paths (merge s parameters here) body found
  | .loop label parameters _ _ body =>
      (exits paths (bindUnknown parameters s) body []).filter (·.label != label) ++ found

/-- The paths that the analysis tells apart. -/
def limit : Nat := 32

/-- The variables in the integer operations and the conditions of a term. -/
def Term.uses : Term → Std.TreeSet Nat → Std.TreeSet Nat
  | .variable symbol _, found => found.insert symbol
  | .unary _ value _, found | .natToInt value, found | .ascribe _ value, found | .scope value, found => uses value found
  | .binary _ left right _, found => uses right (uses left found)
  | _, found => found

def Flow.uses : Flow → Std.TreeSet Nat → Std.TreeSet Nat
  | .jump _ arguments, found => arguments.foldl (fun found term => Term.uses term found) found
  | .branch condition yes no, found => uses no (uses yes (Term.uses condition found))
  | .letE _ value body, found => uses body (Term.uses value found)
  | .join _ _ body rest, found => uses body (uses rest found)
  | .loop _ _ _ _ body, found => uses body found

/-- Follow the values carried to selected header positions backwards. A
join binds fresh symbols, so visit its continuation before its incoming
jumps. A missing dependency can only make the search merge more paths. -/
private def demanded (targets : Std.TreeMap Nat (List Bool)) :
    Flow → Std.TreeSet Nat → Std.TreeSet Nat
  | .jump label arguments, used =>
    (arguments.zip (targets[label]?.getD [])).foldl (fun out (t, needed) =>
      if needed then Term.uses t out else out) used
  | .branch _ yes no, used => demanded targets no (demanded targets yes used)
  | .letE symbol value body, used =>
    let used := demanded targets body used
    if used.contains symbol then Term.uses value used else used
  | .join label parameters body rest, used =>
    let used := demanded targets body used
    let mask := parameters.map (fun p => used.contains p.symbol)
    demanded (targets.insert label mask) rest used
  | .loop _ _ _ _ body, used => demanded targets body used

/-- Try a common path first. For a loop with a guard, reserve the path
budget for the updates of its counters. Retain the general search for
measures discovered elsewhere in the body. -/
def searches (labels : List Nat) (parameters : List Parameter) (body : Flow) :
    List (Nat × Option (Std.TreeSet Nat)) := Id.run do
  let ordinary := [(1, none), (limit, none)]
  let .branch condition _ _ := body | return ordinary
  let guardVars := Term.uses condition {}
  let mask := parameters.map (fun p => guardVars.contains p.symbol)
  if !mask.contains true || !mask.contains false then return ordinary
  let targets := labels.foldl (fun targets label => targets.insert label mask)
    ({} : Std.TreeMap Nat (List Bool))
  return [(1, none), (limit, some (demanded targets body {})), (limit, none)]

/-- The variables whose types the analysis of a loop starts with: the parameters
and what the body uses of the context outside. -/
def variables (ctx parameters : List Parameter) (body : Flow) : List Parameter :=
  let used := Flow.uses body {}
  parameters ++ ctx.filter fun outer => used.contains outer.symbol

/-- These variables at the header. A natural one is not negative. -/
def header (variables : List Parameter) : State :=
  let facts := (variables.filter (·.result.type = .pure .nat)).map fun parameter => ⟨[], .atom (.header parameter.symbol)⟩
  { facts, size := facts.length, known := variables.foldr (fun parameter known => known.insert parameter.symbol {
        form := .atom (.header parameter.symbol)
        natural := if parameter.result.type = .pure .nat then some true
          else if parameter.result.type = .pure .int then some false else none }) {} }

/-! ## The rank -/

/-- The measure of the numbers that `read` gives to the variables. -/
def _root_.VastitasKernel.Indexed.Core.Measure.form (m : Measure) (read : Nat → Form) : Form :=
  m.terms.foldr (fun term rest => rest.add ((read term.1).scale term.2)) ⟨m.constant, []⟩

/-- The value of a variable after a jump to the header with `items`. -/
def carried (parameters : List Parameter) (items : List Item) (symbol : Nat) : Form :=
  match items[parameters.findIdx (·.symbol == symbol)]? with
  | some item => item.form
  | none => .atom (.header symbol)

/-- The measures get smaller in lexicographic order. A measure is at its least
when it is negative, so one that ends there has not grown. -/
def descends (facts : Index) (before after : Measure → Form) : List Measure → Bool
  | [] => false
  | measure :: rest =>
      let here := before measure
      let next := after measure
      proves facts ((here.sub next).plus (-1)) && proves facts here ||
        (proves facts (here.sub next) || proves facts ((next.scale (-1)).plus (-1))) && descends facts before after rest

/-- Does this path back to the header make progress? A path that no run takes
needs no progress. -/
def advances (rank : List Measure) (parameters : List Parameter) (exit : Exit) : Bool :=
  let index := Index.of exit.state.facts
  let before (measure : Measure) := measure.form fun symbol => .atom (.header symbol)
  descends index before (·.form (carried parameters exit.items)) rank ||
    contradicts index (rank.flatMap fun measure => (before measure).terms.map Prod.fst)

/-- Every path back to the header makes progress. A loop without such a path
needs no measure. Most loops pass without telling their paths apart. -/
def repeats (rank : List Measure) (label : Nat) (ctx parameters : List Parameter) (body : Flow) : Bool :=
  let start := header (variables ctx parameters body)
  (searches [label] parameters body).any fun (paths, focus) =>
    (exits paths { start with focus } body []).all fun exit =>
    exit.label != label || !rank.isEmpty && advances rank parameters exit

end VastitasKernel.Indexed.Core.Termination
