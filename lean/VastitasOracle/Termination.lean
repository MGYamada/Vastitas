import VastitasKernel.IndexedSemantics

/-! Soundness of the rank check of loops (`Core.Termination.repeats`). An
accepted loop body that jumps back to its header has moved the counter by one
towards a bound that the loop cannot change, so a natural number decreases on
every repeat path. The statements read the actual evaluator of control flow;
`IndexedEvaluationSafety` turns the decrease into termination. -/
namespace VastitasOracle.Termination
open VastitasKernel (BinaryOp)
open VastitasKernel.Indexed.Core VastitasKernel.Indexed.Core.Termination
open VastitasKernel.Indexed.Core.Semantics (Value Values eval evalBinary evalNatBinary evalIntBinary evalUnary
  bindValue bindParameters execFlow iterate)

/-- One step of the counter. A natural counter saturates at zero. -/
def Stepped (increasing : Bool) : Value → Value → Prop
  | .natural a, .natural b => b = if increasing then a + 1 else a - 1
  | .integer a, .integer b => b = if increasing then a + 1 else a - 1
  | _, _ => False

/-- What a mark claims of a value, for the counter and bound of an iteration. -/
def Holds (rank : Rank) (counter bound : Value) : Mark → Value → Prop
  | .current, value => value = counter
  | .next, value => Stepped rank.increasing counter value
  | .bound, value => value = bound

/-- The counter has not reached the bound. No step advances a represented
scalar (`Stepped`), so its comparison claims nothing. -/
def Within (rank : Rank) : Value → Value → Prop
  | .natural a, .natural b => match rank.increasing, rank.inclusive with
    | true, false => a < b | true, true => a ≤ b | false, false => b < a | false, true => b ≤ a
  | .integer a, .integer b => match rank.increasing, rank.inclusive with
    | true, false => a < b | true, true => a ≤ b | false, false => b < a | false, true => b ≤ a
  | .real _ _, _ => True
  | _, _ => False

/-- The value of a bound that the loop writes as a literal. -/
def Literal (rank : Rank) (bound : Value) : Prop :=
  match rank.bound with
  | .symbol _ => True
  | .natural n => bound = .natural n
  | .integer n => bound = .integer n

def Marked (rank : Rank) (counter bound : Value) (values : Values) (marks : Marks) : Prop :=
  ∀ symbol known value, marks.get symbol = some known → values symbol = some value →
    Holds rank counter bound known value

variable {rank : Rank} {counter bound : Value}

theorem add_one {l r v : Value} {right : Term} (one : isOne right = true) {module : Module} {values : Values}
    {fuel : Nat} (evaluated : eval module fuel values right = some r)
    (sum : evalBinary .add l r = some v ∨ evalBinary .add r l = some v) : Stepped true l v := by
  cases fuel with
  | zero => simp [eval] at evaluated
  | succ fuel =>
    cases right <;> simp only [isOne, Bool.false_eq_true, beq_iff_eq] at one
    all_goals
      subst one
      simp only [eval, Option.some.injEq] at evaluated
      subst evaluated
      cases l <;> simp [evalBinary, evalNatBinary, evalIntBinary, (by decide : (BinaryOp.add == .div) = false)] at sum
      all_goals rcases sum with sum | sum <;> subst sum <;> simp [Stepped, Nat.add_comm, Int.add_comm]

theorem sub_one {l r v : Value} {right : Term} (one : isOne right = true) {module : Module} {values : Values}
    {fuel : Nat} (evaluated : eval module fuel values right = some r)
    (difference : evalBinary .sub l r = some v) : Stepped false l v := by
  cases fuel with
  | zero => simp [eval] at evaluated
  | succ fuel =>
    cases right <;> simp only [isOne, Bool.false_eq_true, beq_iff_eq] at one
    all_goals
      subst one
      simp only [eval, Option.some.injEq] at evaluated
      subst evaluated
      cases l <;> simp [evalBinary, evalNatBinary, evalIntBinary, (by decide : (BinaryOp.sub == .div) = false)]
        at difference
      all_goals subst difference; simp [Stepped]

/-- A marked term evaluates to what its mark claims. -/
theorem mark_sound (literal : Literal rank bound) (module : Module) (fuel : Nat) :
    ∀ {values : Values} {marks : Marks} {term : Term} {value : Value} {known : Mark},
      Marked rank counter bound values marks → eval module fuel values term = some value →
      mark rank marks term = some known → Holds rank counter bound known value := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ evaluated; simp [eval] at evaluated
  | succ fuel ih =>
    intro values marks term value known marked evaluated marking
    cases term <;> try simp only [mark, reduceCtorEq] at marking
    case «variable» symbol result =>
      simp only [eval] at evaluated
      exact marked symbol known value marking evaluated
    case natural n =>
      split at marking <;> simp only [reduceCtorEq, Option.some.injEq] at marking
      rename_i same
      simp only [eval, Option.some.injEq] at evaluated
      subst marking evaluated
      simp only [Literal, same] at literal
      exact literal.symm
    case integer n =>
      split at marking <;> simp only [reduceCtorEq, Option.some.injEq] at marking
      rename_i same
      simp only [eval, Option.some.injEq] at evaluated
      subst marking evaluated
      simp only [Literal, same] at literal
      exact literal.symm
    case unary op operand result =>
      cases op <;> cases operand <;> simp only [mark, reduceCtorEq] at marking
      split at marking <;> simp only [reduceCtorEq, Option.some.injEq] at marking
      rename_i same
      cases fuel with
      | zero => simp [eval] at evaluated
      | succ fuel =>
        simp only [eval, bind, Option.bind_some, evalUnary, Option.some.injEq] at evaluated
        subst marking evaluated
        simp only [Literal, same] at literal
        exact literal.symm
    case ascribe => simp only [eval] at evaluated; exact ih marked evaluated marking
    case scope => simp only [eval] at evaluated; exact ih marked evaluated marking
    case binary op left right result =>
      cases op <;> simp only [mark, reduceCtorEq] at marking
      case add =>
        split at marking <;> simp only [reduceCtorEq, Option.some.injEq] at marking
        rename_i step
        subst marking
        simp only [eval, bind, Option.bind_eq_some_iff] at evaluated
        obtain ⟨l, hl, r, hr, sum⟩ := evaluated
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at step
        obtain ⟨up, ⟨current, one⟩ | ⟨one, current⟩⟩ := step
        · have same : l = counter := ih marked hl current
          simp only [Holds, up, ← same]
          exact add_one one hr (.inl sum)
        · have same : r = counter := ih marked hr current
          simp only [Holds, up, ← same]
          exact add_one one hl (.inr sum)
      case sub =>
        split at marking <;> simp only [reduceCtorEq, Option.some.injEq] at marking
        rename_i step
        subst marking
        simp only [eval, bind, Option.bind_eq_some_iff] at evaluated
        obtain ⟨l, hl, r, hr, difference⟩ := evaluated
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at step
        obtain ⟨⟨down, current⟩, one⟩ := step
        have same : l = counter := ih marked hl current
        simp only [Holds, down, ← same]
        exact sub_one one hr difference

theorem entails_sound (literal : Literal rank bound) {op : BinaryOp} {truth : Bool}
    (compared : evalBinary op counter bound = some (.boolean truth)) (claim : entails rank truth op = true) :
    Within rank counter bound := by
  obtain ⟨_, up, incl, limit⟩ := rank
  cases op <;> cases truth <;> cases up <;> simp only [entails, Bool.false_eq_true] at claim <;>
    cases counter <;> cases bound <;>
    simp_all [evalBinary, evalNatBinary, evalIntBinary, Within, Literal, isZero] <;>
    (try cases incl) <;> (try cases limit) <;> simp_all <;> omega

theorem mirrored_sound (literal : Literal rank bound) {op : BinaryOp} {truth : Bool}
    (compared : evalBinary op bound counter = some (.boolean truth))
    (claim : entails rank truth (mirrored op) = true) : Within rank counter bound := by
  obtain ⟨_, up, incl, limit⟩ := rank
  cases op <;> cases truth <;> cases up <;> simp only [entails, mirrored, Bool.false_eq_true] at claim <;>
    cases counter <;> cases bound <;>
    simp_all [evalBinary, evalNatBinary, evalIntBinary, Within, Literal, isZero] <;>
    (try cases incl) <;> (try cases limit) <;> simp_all <;> omega

/-- A condition keeps the counter within the bound when it has the truth value
that `implies` names. -/
theorem implies_sound (literal : Literal rank bound) (module : Module) (fuel : Nat) :
    ∀ {values : Values} {marks : Marks} {term : Term} {truth : Bool},
      Marked rank counter bound values marks → eval module fuel values term = some (.boolean truth) →
      implies rank marks truth term = true → Within rank counter bound := by
  induction fuel with
  | zero => intro _ _ _ _ _ evaluated; simp [eval] at evaluated
  | succ fuel ih =>
    intro values marks term truth marked evaluated claim
    cases term <;> try simp only [implies, Bool.false_eq_true] at claim
    case ascribe => simp only [eval] at evaluated; exact ih marked evaluated claim
    case scope => simp only [eval] at evaluated; exact ih marked evaluated claim
    case unary op operand result =>
      cases op <;> simp only [implies, Bool.false_eq_true] at claim
      simp only [eval, bind, Option.bind_eq_some_iff] at evaluated
      obtain ⟨v, hv, negated⟩ := evaluated
      cases v <;> simp only [evalUnary, reduceCtorEq, Option.some.injEq, Value.boolean.injEq] at negated
      subst negated
      rw [Bool.not_not] at claim
      exact ih marked hv claim
    case binary op left right result =>
      simp only [eval, bind, Option.bind_eq_some_iff] at evaluated
      obtain ⟨l, hl, r, hr, compared⟩ := evaluated
      have comparison : (match mark rank marks left, mark rank marks right with
          | some .current, some .bound => entails rank truth op
          | some .bound, some .current => entails rank truth (mirrored op)
          | _, _ => false) = true → Within rank counter bound := by
        intro claim
        split at claim
        · next hl' hr' =>
          have a : l = counter := mark_sound literal module fuel marked hl hl'
          have b : r = bound := mark_sound literal module fuel marked hr hr'
          subst a b
          exact entails_sound literal compared claim
        · next hl' hr' =>
          have a : l = bound := mark_sound literal module fuel marked hl hl'
          have b : r = counter := mark_sound literal module fuel marked hr hr'
          subst a b
          exact mirrored_sound literal compared claim
        · cases claim
      cases op <;> simp only [implies] at claim <;> try exact comparison claim
      case and =>
        cases l <;> cases r <;> simp only [evalBinary, reduceCtorEq, Option.some.injEq, Value.boolean.injEq] at compared
        all_goals try (simp [evalNatBinary, evalIntBinary] at compared; done)
        case real.real => split at compared <;> cases compared
        rename_i x y
        cases x <;> cases y <;> simp only [Bool.and_true, Bool.and_false] at compared <;>
          subst compared <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at claim
        · exact ih marked hl claim.1
        · exact ih marked hl claim.1
        · exact ih marked hr claim.2
        · exact claim.elim (ih marked hl) (ih marked hr)
      case or =>
        cases l <;> cases r <;> simp only [evalBinary, reduceCtorEq, Option.some.injEq, Value.boolean.injEq] at compared
        all_goals try (simp [evalNatBinary, evalIntBinary] at compared; done)
        case real.real => split at compared <;> cases compared
        rename_i x y
        cases x <;> cases y <;> simp only [Bool.or_true, Bool.or_false] at compared <;>
          subst compared <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at claim
        · exact claim.elim (ih marked hl) (ih marked hr)
        · exact ih marked hr claim.2
        · exact ih marked hl claim.1
        · exact ih marked hl claim.1

/-! ## Paths of the loop body -/

/-- The marks of a jump hold for the values that it carries. -/
def Carries (rank : Rank) (counter bound : Value) (known : List (Option Mark)) (values : List Value) : Prop :=
  ∀ (i : Nat) (claim : Mark) (value : Value), known[i]? = some (some claim) → values[i]? = some value → Holds rank counter bound claim value

theorem marked_cons {values : Values} {marks : Marks} {symbol : Nat} {known : Option Mark} {value : Value}
    (marked : Marked rank counter bound values marks)
    (holds : ∀ claim, known = some claim → Holds rank counter bound claim value) :
    Marked rank counter bound (bindValue values symbol value) ((symbol, known) :: marks) := by
  intro other claim found getting reading
  by_cases same : symbol = other
  · subst same
    simp only [Marks.get, List.find?_cons, beq_self_eq_true, Option.bind_some] at getting
    simp only [bindValue, ↓reduceIte, Option.some.injEq] at reading
    subst reading
    exact holds claim getting
  · have distinct : (symbol == other) = false := by simpa using same
    apply marked other claim found
    · simpa only [Marks.get, List.find?_cons, distinct] using getting
    · simpa [bindValue, Ne.symm same, same] using reading

theorem marked_bind {marks : Marks} {values : Values} (marked : Marked rank counter bound values marks) :
    ∀ {parameters : List Parameter} {known : List (Option Mark)} {carried : List Value} {opened : Values},
      Carries rank counter bound known carried → bindParameters values parameters carried = some opened →
      Marked rank counter bound opened (bindMarks parameters known marks)
  | [], _, [], opened, _, bound => by
    simp only [bindParameters, Option.some.injEq] at bound
    exact bound ▸ marked
  | [], _, _ :: _, _, _, bound => by simp [bindParameters] at bound
  | _ :: _, _, [], _, _, bound => by simp [bindParameters] at bound
  | parameter :: rest, known, value :: carried, opened, carries, bound => by
    simp only [bindParameters, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at bound
    obtain ⟨inner, inside, rfl⟩ := bound
    refine marked_cons (marked_bind marked (known := known.tail) ?_ inside) ?_
    · intro i claim found here there
      exact carries (i + 1) claim found (by simpa using here) (by simpa using there)
    · intro claim here
      refine carries 0 claim value ?_ rfl
      cases known <;> simp_all

theorem meet_known {all : List Termination.Exit} {i : Nat} {claim : Mark} (claimed : (meet all)[i]? = some (some claim)) :
    ∀ exit ∈ all, exit.marks[i]? = some (some claim) := by
  cases all with
  | nil => simp [meet] at claimed
  | cons first rest =>
    simp only [meet, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff] at claimed
    obtain ⟨⟨known, j⟩, ⟨known', here, pair⟩, chosen⟩ := claimed
    simp only [Nat.zero_add, Prod.mk.injEq] at pair
    obtain ⟨rfl, rfl⟩ := pair
    split at chosen
    · next agree =>
      simp only at chosen agree
      subst chosen
      intro exit member
      rcases List.mem_cons.mp member with rfl | member
      · exact here
      · simpa using List.all_eq_true.mp agree exit member
    · simp at chosen

theorem arguments_marked (literal : Literal rank bound) {module : Module} {fuel : Nat} {values : Values}
    {marks : Marks} (marked : Marked rank counter bound values marks) :
    ∀ {arguments : List Term} {results : List Value}, arguments.mapM (eval module fuel values) = some results →
      Carries rank counter bound (arguments.map (mark rank marks)) results
  | [], _, _ => by intro i claim value here; simp at here
  | argument :: rest, results, evaluated => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at evaluated
    obtain ⟨head, headEval, tail, tailEval, rfl⟩ := evaluated
    intro i claim value here there
    cases i with
    | zero =>
      simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at here there
      exact there ▸ mark_sound literal module fuel marked headEval here
    | succ i =>
      exact arguments_marked literal marked tailEval i claim value (by simpa using here) (by simpa using there)

/-- A finished loop left its body through a jump to another label. -/
theorem iterate_exit {step : Values → Option Semantics.Exit} {label : Nat} {parameters : List Parameter}
    {values : Values} : ∀ {fuel : Nat} {state : List Value} {exit : Semantics.Exit},
      iterate step label parameters values fuel state = some exit →
      exit.label ≠ label ∧ ∃ last opened, bindParameters values parameters last = some opened ∧ step opened = some exit
  | 0, _, _, finished => by simp [iterate] at finished
  | fuel + 1, state, exit, finished => by
    simp only [iterate, bind, Option.bind_eq_some_iff] at finished
    obtain ⟨opened, opening, found, stepped, rest⟩ := finished
    split at rest
    · exact iterate_exit rest
    · next other =>
      simp only [Option.some.injEq] at rest
      subst rest
      exact ⟨other, state, opened, opening, stepped⟩

/-- Every way that a piece of the loop body ends is among the exits that the
check inspects, and what the check knows of that exit holds. -/
theorem exits_sound (literal : Literal rank bound) (module : Module) (fuel : Nat) : ∀ (steps : Nat)
    {values : Values} {marks : Marks} {guarded : Bool} {flow : Flow} {exit : Semantics.Exit},
    Marked rank counter bound values marks → (guarded = true → Within rank counter bound) →
    execFlow (eval module fuel) steps values flow = some exit →
    ∃ found ∈ exits rank marks guarded flow, found.label = exit.label ∧
      Carries rank counter bound found.marks exit.values ∧ (found.guarded = true → Within rank counter bound)
  | 0, _, _, _, _, _, _, _, ended => by simp [execFlow] at ended
  | steps + 1, values, marks, guarded, flow, exit, marked, within, ended => by
    cases flow with
    | jump label arguments =>
      simp only [execFlow, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ended
      obtain ⟨results, evaluated, rfl⟩ := ended
      exact ⟨_, List.mem_singleton.mpr rfl, rfl, arguments_marked literal marked evaluated, within⟩
    | branch condition yes no =>
      simp only [execFlow, bind, Option.bind_eq_some_iff] at ended
      obtain ⟨choice, evaluated, ended⟩ := ended
      cases choice <;> simp only [reduceCtorEq] at ended
      rename_i choice
      cases choice <;> simp only [Bool.false_eq_true, ↓reduceIte] at ended
      · obtain ⟨found, member, rest⟩ := exits_sound literal module fuel steps
          (guarded := guarded || implies rank marks false condition) marked
          (fun known => (Bool.or_eq_true _ _ ▸ known).elim within (implies_sound literal module fuel marked evaluated)) ended
        exact ⟨found, List.mem_append_right _ member, rest⟩
      · obtain ⟨found, member, rest⟩ := exits_sound literal module fuel steps
          (guarded := guarded || implies rank marks true condition) marked
          (fun known => (Bool.or_eq_true _ _ ▸ known).elim within (implies_sound literal module fuel marked evaluated)) ended
        exact ⟨found, List.mem_append_left _ member, rest⟩
    | letE symbol value body =>
      simp only [execFlow, bind, Option.bind_eq_some_iff] at ended
      obtain ⟨result, evaluated, ended⟩ := ended
      have inner := exits_sound literal module fuel steps
        (marked_cons marked fun claim known => mark_sound literal module fuel marked evaluated known) within ended
      simpa only [exits] using inner
    | join label parameters body rest =>
      simp only [execFlow, bind, Option.bind_eq_some_iff] at ended
      obtain ⟨first, arrived, ended⟩ := ended
      obtain ⟨found, member, same, carries, inside⟩ := exits_sound literal module fuel steps marked within arrived
      split at ended
      · next here =>
        simp only [Option.bind_eq_some_iff] at ended
        obtain ⟨opened, opening, ended⟩ := ended
        have joined : found ∈ (exits rank marks guarded rest).filter (·.label == label) :=
          List.mem_filter.mpr ⟨member, by simp [same, here]⟩
        obtain ⟨last, member, rest⟩ := exits_sound literal module fuel steps
          (guarded := guarded || ((exits rank marks guarded rest).filter (·.label == label)).all (·.guarded))
          (marked_bind marked (fun i claim value known reading =>
            carries i claim value (meet_known known found joined) reading) opening)
          (fun known => (Bool.or_eq_true _ _ ▸ known).elim within fun all =>
            inside (List.all_eq_true.mp all found joined)) ended
        exact ⟨last, List.mem_append_right _ member, rest⟩
      · next other =>
        simp only [Option.some.injEq] at ended
        subst ended
        exact ⟨found, List.mem_append_left _ (List.mem_filter.mpr ⟨member, by simp [same, other]⟩), same, carries, inside⟩
    | loop label parameters initial inner body =>
      simp only [execFlow, bind, Option.bind_eq_some_iff] at ended
      obtain ⟨state, _, finished⟩ := ended
      obtain ⟨other, last, opened, opening, ended⟩ := iterate_exit finished
      obtain ⟨found, member, same, rest⟩ := exits_sound literal module fuel steps
        (marked_bind marked (known := []) (fun i claim value known => by simp at known) opening) within ended
      exact ⟨found, List.mem_filter.mpr ⟨member, by simp [same, other]⟩, same, rest⟩

/-! ## The decreasing measure -/

/-- The bound that every iteration of the loop reads. -/
def limit (rank : Rank) (values : Values) : Value :=
  match rank.bound with
  | .symbol id => (values id).getD .unit
  | .natural n => .natural n
  | .integer n => .integer n

theorem limit_literal (rank : Rank) (values : Values) : Literal rank (limit rank values) := by
  unfold Literal limit
  split <;> simp_all

/-- How far the counter is from the end of the loop. -/
def distance (rank : Rank) : Value → Value → Nat
  | .natural a, .natural b => if rank.increasing then b + 1 - a else a - b
  | .integer a, .integer b => (if rank.increasing then b + 1 - a else a + 1 - b).toNat
  | _, _ => 0

theorem distance_decreases {next : Value} (within : Within rank counter bound)
    (stepped : Stepped rank.increasing counter next)
    (counts : ∀ n, counter = .natural n → rank.increasing = true ∨ rank.inclusive = false) :
    distance rank next bound < distance rank counter bound := by
  obtain ⟨_, up, incl, _⟩ := rank
  cases counter <;> cases bound <;> simp only [Within] at within <;>
    cases next <;> simp only [Stepped] at stepped <;> cases up <;> cases incl <;>
    simp_all [distance] <;> omega

theorem bind_outside {values : Values} {symbol : Nat} : ∀ {parameters : List Parameter} {state : List Value}
    {opened : Values}, bindParameters values parameters state = some opened →
      (∀ parameter ∈ parameters, parameter.symbol ≠ symbol) → opened symbol = values symbol
  | [], [], _, opening, _ => by simp only [bindParameters, Option.some.injEq] at opening; rw [opening]
  | [], _ :: _, _, opening, _ => by simp [bindParameters] at opening
  | _ :: _, [], _, opening, _ => by simp [bindParameters] at opening
  | parameter :: rest, value :: state, opened, opening, absent => by
    simp only [bindParameters, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at opening
    obtain ⟨inner, inside, rfl⟩ := opening
    have other := absent parameter List.mem_cons_self
    simpa [bindValue, other, Ne.symm other] using
      bind_outside inside fun parameter member => absent parameter (List.mem_cons_of_mem _ member)

/-- A loop parameter reads the value at its first position. -/
theorem bind_position {values : Values} {symbol : Nat} : ∀ {parameters : List Parameter} {state : List Value}
    {opened : Values} {parameter : Parameter}, bindParameters values parameters state = some opened →
      parameters[parameters.findIdx (·.symbol == symbol)]? = some parameter →
      opened symbol = state[parameters.findIdx (·.symbol == symbol)]? ∧ parameter.symbol = symbol
  | [], _, _, _, _, found => by simp at found
  | _ :: _, [], _, _, opening, _ => by simp [bindParameters] at opening
  | head :: rest, value :: state, opened, parameter, opening, found => by
    simp only [bindParameters, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at opening
    obtain ⟨inner, inside, rfl⟩ := opening
    rw [List.findIdx_cons] at found ⊢
    by_cases same : head.symbol = symbol
    · simp only [same, beq_self_eq_true, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at found ⊢
      subst found
      simp [bindValue, same]
    · have other : (head.symbol == symbol) = false := by simpa using same
      simp only [other, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ] at found ⊢
      obtain ⟨reading, named⟩ := bind_position inside found
      exact ⟨by simpa [bindValue, same, Ne.symm same] using reading, named⟩

theorem header_marked {values opened : Values} {parameters : List Parameter} {state : List Value}
    (opening : bindParameters values parameters state = some opened) (current : opened rank.counter = some counter) :
    Marked rank counter (limit rank values) opened (header rank parameters) := by
  intro symbol claim value getting reading
  unfold Marks.get header at getting
  rw [List.find?_append] at getting
  cases inside : (parameters.map fun parameter =>
      (parameter.symbol, if parameter.symbol == rank.counter then some Mark.current else none)).find?
        (fun entry => entry.1 == symbol) with
  | some entry =>
    rw [inside, Option.some_or, Option.bind_some] at getting
    obtain ⟨parameter, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some inside)
    have named : parameter.symbol = symbol := by simpa using List.find?_some inside
    simp only at getting
    split at getting <;> simp only [reduceCtorEq, Option.some.injEq] at getting
    rename_i counts
    subst getting
    have counts : parameter.symbol = rank.counter := by simpa using counts
    rw [← named, counts, current, Option.some.injEq] at reading
    exact reading.symm
  | none =>
    rw [inside, Option.none_or] at getting
    split at getting
    · next id shape =>
      simp only [List.find?_cons, List.find?_nil] at getting
      split at getting <;> simp only [Option.bind_some, Option.bind_none, reduceCtorEq, Option.some.injEq] at getting
      rename_i named
      have named : id = symbol := by simpa using named
      subst getting named
      have outer := bind_outside (symbol := id) opening fun parameter member same => by
        have := List.find?_eq_none.mp inside _ (List.mem_map_of_mem member)
        simp [same] at this
      rw [outer] at reading
      simp [Holds, limit, shape, reading]
    · simp at getting

theorem bind_length {values : Values} : ∀ {parameters : List Parameter} {state : List Value} {opened : Values},
    bindParameters values parameters state = some opened → state.length = parameters.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, opening => by simp [bindParameters] at opening
  | _ :: _, [], _, opening => by simp [bindParameters] at opening
  | _ :: rest, _ :: state, _, opening => by
    simp only [bindParameters, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at opening
    obtain ⟨inner, inside, _⟩ := opening
    simpa using bind_length inside

/-- How many repetitions a state of the loop can still make. -/
def remaining (rank : Rank) (parameters : List Parameter) (values : Values) (state : List Value) : Nat :=
  distance rank ((state[position rank parameters]?).getD .unit) (limit rank values)

/-- One accepted repetition: the next state is closer to the end. -/
theorem repeat_decreases {module : Module} {fuel steps label : Nat} {values opened : Values}
    {parameters : List Parameter} {body : Flow} {state : List Value} {exit : Semantics.Exit}
    (accepted : repeats (some rank) label parameters body = true)
    (opening : bindParameters values parameters state = some opened)
    (kinds : ∀ (i : Nat) (parameter : Parameter) (n : Nat), parameters[i]? = some parameter →
      state[i]? = some (.natural n) → parameter.result.type = .pure .nat)
    (ended : execFlow (eval module fuel) steps opened body = some exit) (again : exit.label = label)
    (full : exit.values.length = parameters.length) :
    remaining rank parameters values exit.values < remaining rank parameters values state := by
  simp only [repeats, Bool.and_eq_true, List.all_eq_true] at accepted
  obtain ⟨counts, accepted⟩ := accepted
  unfold countable at counts
  split at counts <;> try contradiction
  rename_i parameter here
  obtain ⟨current, _⟩ := bind_position opening here
  have inside : position rank parameters < parameters.length := (List.getElem?_eq_some_iff.mp here).1
  obtain ⟨counter, reading⟩ : ∃ counter, state[position rank parameters]? = some counter :=
    ⟨_, List.getElem?_eq_getElem (bind_length opening ▸ inside)⟩
  obtain ⟨next, following⟩ : ∃ next, exit.values[position rank parameters]? = some next :=
    ⟨_, List.getElem?_eq_getElem (full ▸ inside)⟩
  obtain ⟨found, member, same, carries, within⟩ := exits_sound (limit_literal rank values) module fuel steps
    (guarded := false) (header_marked (counter := counter) opening (current.trans reading)) (fun no => by cases no) ended
  have advanced := accepted found member
  simp only [same, again, bne_self_eq_false, Bool.false_or, advances, Bool.and_eq_true, beq_iff_eq] at advanced
  have stepped := carries _ _ next advanced.2 following
  simp only [remaining, reading, following, Option.getD_some]
  refine distance_decreases (within advanced.1) stepped fun n natural => ?_
  have kind := kinds _ parameter n here (natural ▸ reading)
  simpa [kind] using counts

/-- A loop without a rank has no path back to its header. -/
theorem no_repeat {module : Module} {fuel steps label : Nat} {parameters : List Parameter} {opened : Values}
    {body : Flow} {exit : Semantics.Exit} (accepted : repeats none label parameters body = true)
    (ended : execFlow (eval module fuel) steps opened body = some exit) : exit.label ≠ label := by
  obtain ⟨found, member, same, _⟩ := exits_sound (rank := default) (counter := .unit) (bound := .unit)
    (by simp [Literal, default, instInhabitedRank.default, instInhabitedBound.default]) module fuel steps (marks := []) (guarded := false)
    (fun _ _ _ known => by simp [Marks.get] at known) (fun no => by cases no) ended
  have other := List.all_eq_true.mp accepted found member
  simpa [same] using other

end VastitasOracle.Termination
