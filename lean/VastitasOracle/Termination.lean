import VastitasKernel.IndexedTermination
import VastitasKernel.IndexedSemantics

/-! Soundness of the rank check of loops (`Core.Termination.repeats`). Every way
that a piece of the loop body ends is among the exits that the check inspects,
and the linear facts of that exit hold for the numbers of the run. An accepted
body that jumps back to its header has made the measures of the rank smaller in
a well-founded order. The statements read the actual evaluator of control flow;
`IndexedEvaluationSafety` turns the decrease into termination. -/
set_option autoImplicit false

namespace VastitasOracle.Termination
open VastitasKernel (BinaryOp UnaryOp)
open VastitasKernel.Indexed.Core VastitasKernel.Indexed.Core.Termination
open VastitasKernel.Indexed.Core.Semantics (Value Values eval evalBinary evalNatBinary evalIntBinary evalRealBinary evalUnary
  bindValue bindParameters execFlow iterate)

/-! ## Linear forms -/

/-- The number of a value. A value of another type counts as zero. -/
def number : Value → Int
  | .natural n => n
  | .integer n => n
  | _ => 0

/-- A number of a path. `start` has the values at the header. -/
def atomValue (start : Values) (results : List Int) : Atom → Option Int
  | .header symbol => some (((start symbol).map number).getD 0)
  | .result i => results[i]?

def termsValue (start : Values) (results : List Int) : List (Atom × Int) → Option Int
  | [] => some 0
  | (atom, factor) :: rest => do return factor * (← atomValue start results atom) + (← termsValue start results rest)

def value (start : Values) (results : List Int) (f : Form) : Option Int :=
  (termsValue start results f.terms).map (f.constant + ·)

section
variable {start : Values} {results : List Int}

theorem terms_cons {atom : Atom} {factor x y : Int} {rest : List (Atom × Int)}
    (here : atomValue start results atom = some x) (there : termsValue start results rest = some y) :
    termsValue start results ((atom, factor) :: rest) = some (factor * x + y) := by
  simp [termsValue, here, there]

theorem terms_cons_inv {atom : Atom} {factor z : Int} {rest : List (Atom × Int)}
    (found : termsValue start results ((atom, factor) :: rest) = some z) :
    ∃ x y, atomValue start results atom = some x ∧ termsValue start results rest = some y ∧ z = factor * x + y := by
  simp only [termsValue, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  obtain ⟨x, hx, y, hy, rfl⟩ := found
  exact ⟨x, y, hx, hy, rfl⟩

theorem addTerm_value {atom : Atom} {factor x : Int} (here : atomValue start results atom = some x) :
    ∀ {terms : List (Atom × Int)} {y : Int}, termsValue start results terms = some y →
      termsValue start results (addTerm atom factor terms) = some (factor * x + y)
  | [], y, there => by
    simp only [termsValue, Option.some.injEq] at there
    subst there
    unfold addTerm
    split
    · next zero => simp [termsValue, zero]
    · exact terms_cons here rfl
  | (other, k) :: rest, y, there => by
    obtain ⟨a, b, ha, hb, rfl⟩ := terms_cons_inv there
    unfold addTerm
    split
    · next same =>
      subst same
      rw [ha, Option.some.injEq] at here
      subst here
      split
      · next zero =>
        rw [hb, ← Int.add_assoc, ← Int.add_mul, Int.add_comm factor k, zero]
        simp
      · rw [terms_cons ha hb, Int.add_mul, Option.some.injEq]
        omega
    · rw [terms_cons ha (addTerm_value here hb), Option.some.injEq]
      omega

theorem value_inv {f : Form} {x : Int} (found : value start results f = some x) :
    termsValue start results f.terms = some (x - f.constant) := by
  simp only [value, Option.map_eq_some_iff] at found
  obtain ⟨y, hy, rfl⟩ := found
  rw [hy, Option.some.injEq]
  omega

theorem value_add {f g : Form} {x y : Int} (hf : value start results f = some x)
    (hg : value start results g = some y) : value start results (f.add g) = some (x + y) := by
  have base := value_inv hf
  have more := value_inv hg
  have folded : ∀ (terms : List (Atom × Int)) (z : Int), termsValue start results terms = some z →
      termsValue start results (terms.foldr (fun term rest => addTerm term.1 term.2 rest) f.terms) =
        some (z + (x - f.constant)) := by
    intro terms
    induction terms with
    | nil => intro z h; simp only [termsValue, Option.some.injEq] at h; subst h; simpa using base
    | cons head tail ih =>
      intro z h
      obtain ⟨a, b, ha, hb, rfl⟩ := terms_cons_inv (factor := head.2) h
      rw [List.foldr_cons, addTerm_value ha (ih b hb), Option.some.injEq]
      omega
  simp only [value, Form.add, folded _ _ more, Option.map_some, Option.some.injEq]
  omega

theorem value_scale {f : Form} {x : Int} (k : Int) (hf : value start results f = some x) :
    value start results (f.scale k) = some (k * x) := by
  have base := value_inv hf
  unfold Form.scale
  split
  · next zero => simp [value, termsValue, zero]
  · have scaled : ∀ (terms : List (Atom × Int)) (z : Int), termsValue start results terms = some z →
        termsValue start results (terms.map fun term => (term.1, k * term.2)) = some (k * z) := by
      intro terms
      induction terms with
      | nil => intro z h; simp only [termsValue, Option.some.injEq] at h; subst h; simp [termsValue]
      | cons head tail ih =>
        intro z h
        obtain ⟨a, b, ha, hb, rfl⟩ := terms_cons_inv (factor := head.2) h
        rw [List.map_cons, terms_cons ha (ih b hb), Int.mul_add, Int.mul_assoc]
    simp only [value, scaled _ _ base, Option.map_some, Option.some.injEq, Int.mul_sub]
    omega

theorem value_sub {f g : Form} {x y : Int} (hf : value start results f = some x)
    (hg : value start results g = some y) : value start results (f.sub g) = some (x - y) := by
  rw [Form.sub, value_add hf (value_scale _ hg), Option.some.injEq]
  omega

theorem value_plus {f : Form} {x : Int} (k : Int) (hf : value start results f = some x) :
    value start results (f.plus k) = some (x + k) := by
  have base := value_inv hf
  simp only [value, Form.plus, base, Option.map_some, Option.some.injEq]
  omega

theorem value_atom {atom : Atom} {x : Int} (here : atomValue start results atom = some x) :
    value start results (.atom atom) = some x := by
  simp [value, Form.atom, termsValue, here]

theorem value_constant {f : Form} (empty : f.terms = []) : value start results f = some f.constant := by
  simp [value, empty, termsValue]

/-- A result keeps its number when the path goes on. -/
theorem value_more {f : Form} {x : Int} (more : List Int) (hf : value start results f = some x) :
    value start (results ++ more) f = some x := by
  have grown : ∀ (terms : List (Atom × Int)) (z : Int), termsValue start results terms = some z →
      termsValue start (results ++ more) terms = some z := by
    intro terms
    induction terms with
    | nil => intro z h; exact h
    | cons head tail ih =>
      intro z h
      obtain ⟨a, b, ha, hb, rfl⟩ := terms_cons_inv (factor := head.2) h
      refine terms_cons ?_ (ih b hb)
      cases kind : head.1 with
      | header symbol => rw [kind] at ha; exact ha
      | result i =>
        rw [kind] at ha
        simp only [atomValue] at ha ⊢
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1, ha]
  have base := value_inv hf
  simp only [value, grown _ _ base, Option.map_some, Option.some.injEq]
  omega

/-- A form that reads no later result had its number before. -/
theorem value_before {f : Form} {x : Int} {more : List Int} (hf : value start (results ++ more) f = some x)
    (below : f.below results.length = true) : value start results f = some x := by
  have shrunk : ∀ (terms : List (Atom × Int)) (z : Int), termsValue start (results ++ more) terms = some z →
      (terms.all fun term => match term.1 with | .header _ => true | .result i => decide (i < results.length)) = true →
      termsValue start results terms = some z := by
    intro terms
    induction terms with
    | nil => intro z h _; exact h
    | cons head tail ih =>
      intro z h small
      simp only [List.all_cons, Bool.and_eq_true] at small
      obtain ⟨a, b, ha, hb, rfl⟩ := terms_cons_inv (factor := head.2) h
      refine terms_cons ?_ (ih b hb small.2)
      cases kind : head.1 with
      | header symbol => rw [kind] at ha; exact ha
      | result i =>
        rw [kind] at ha small
        simp only [atomValue, decide_eq_true_eq] at ha small ⊢
        rw [← ha, List.getElem?_append_left small.1]
  have base := value_inv hf
  simp only [value, shrunk _ _ base below, Option.map_some, Option.some.injEq]
  omega

/-! ## Linear consequences -/

def Defined (start : Values) (results : List Int) (f : Form) : Prop := ∃ x, value start results f = some x

def AtLeastZero (start : Values) (results : List Int) (f : Form) : Prop := ∃ x, value start results f = some x ∧ 0 ≤ x

def Holds (start : Values) (results : List Int) (fact : Fact) : Prop :=
  (∀ premise ∈ fact.premises, Defined start results premise) ∧
    ((∀ premise ∈ fact.premises, AtLeastZero start results premise) → AtLeastZero start results fact.conclusion)

theorem combine_least : ∀ (weights : List Nat) (forms : List Form),
    (∀ form ∈ forms, AtLeastZero start results form) → AtLeastZero start results (combine weights forms)
  | [], _, _ => ⟨0, rfl, Int.le_refl 0⟩
  | _ :: _, [], _ => ⟨0, rfl, Int.le_refl 0⟩
  | weight :: weights, form :: forms, all => by
    obtain ⟨x, hx, least⟩ := all form List.mem_cons_self
    obtain ⟨y, hy, rest⟩ := combine_least weights forms fun f member => all f (List.mem_cons_of_mem _ member)
    exact ⟨_, value_add hy (value_scale _ hx), Int.add_nonneg rest (Int.mul_nonneg (Int.natCast_nonneg _) least)⟩

theorem entails_sound {forms : List Form} {goal : Form} (all : ∀ form ∈ forms, AtLeastZero start results form)
    (defined : Defined start results goal) (proof : entails forms goal = true) : AtLeastZero start results goal := by
  obtain ⟨x, hx⟩ := defined
  refine ⟨x, hx, Classical.byContradiction fun negative => ?_⟩
  unfold entails at proof
  dsimp only at proof
  split at proof
  · cases proof
  · rename_i weights _
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at proof
    obtain ⟨y, hy, least⟩ := combine_least (start := start) (results := results) weights ((goal.scale (-1)).plus (-1) :: forms) (by
      intro form member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨_, value_plus _ (value_scale _ hx), by omega⟩
      · exact all form member)
    rw [value_constant proof.1, Option.some.injEq] at hy
    omega

theorem settle_sound : ∀ (fuel : Nat) {facts : List Fact} {forms : List Form},
    (∀ fact ∈ facts, Holds start results fact) → (∀ form ∈ forms, AtLeastZero start results form) →
    ∀ form ∈ settle fuel facts forms, AtLeastZero start results form
  | 0, _, _, _, all => all
  | fuel + 1, facts, forms, hold, all => by
    unfold settle
    simp only [List.partition_eq_filter_filter]
    split
    · exact all
    · refine settle_sound fuel (fun fact member => hold fact (List.mem_filter.mp member).1) ?_
      intro form member
      rcases List.mem_append.mp member with member | member
      · obtain ⟨fact, ready, rfl⟩ := List.mem_map.mp member
        obtain ⟨inside, proved⟩ := List.mem_filter.mp ready
        exact (hold fact inside).2 fun premise here =>
          entails_sound all ((hold fact inside).1 premise here) (List.all_eq_true.mp proved premise here)
      · exact all form member

theorem gather_mem {fact : Fact} : ∀ {found kept : List Fact}, fact ∈ gather kept found → fact ∈ kept ∨ fact ∈ found
  | [], _, member => .inl member
  | first :: rest, kept, member => by
    unfold gather at member
    split at member
    · exact .inl member
    · rcases gather_mem member with member | member
      · split at member
        · exact .inl member
        · exact (List.mem_cons.mp member).elim (fun same => .inr (same ▸ List.mem_cons_self)) .inl
      · exact .inr (List.mem_cons_of_mem _ member)

/-- An index has no other facts than those that it was made of. -/
theorem index_mem {facts : List Fact} {fact : Fact} {atom : Atom} (member : fact ∈ (Index.of facts).about atom) : fact ∈ facts := by
  have one : ∀ {index : Index} {new : Fact} {at' : Atom} {known : Fact → Prop}, known new →
      (∀ atom, ∀ fact ∈ index.about atom, known fact) → ∀ atom, ∀ fact ∈ (index.insert new at').about atom, known fact := by
    intro index new at' known here all atom fact member
    simp only [Index.about, Index.insert, Std.TreeMap.getElem?_insert] at member
    split at member
    · rcases List.mem_cons.mp (by simpa using member) with rfl | member
      · exact here
      · exact all at' fact member
    · exact all atom fact member
  have many : ∀ {atoms : List Atom} {index : Index} {new : Fact} {known : Fact → Prop}, known new →
      (∀ atom, ∀ fact ∈ index.about atom, known fact) →
      ∀ atom, ∀ fact ∈ (atoms.foldl (·.insert new) index).about atom, known fact := by
    intro atoms
    induction atoms with
    | nil => intro index new known _ all; exact all
    | cons head tail ih => intro index new known here all; exact ih here (one here all)
  have all : ∀ (facts : List Fact), ∀ atom, ∀ fact ∈ (Index.of facts).about atom, fact ∈ facts := by
    intro facts
    induction facts with
    | nil => intro atom fact member; simp [Index.of, Index.about] at member
    | cons head tail ih =>
      exact many (known := (· ∈ head :: tail)) List.mem_cons_self fun atom fact member => List.mem_cons_of_mem _ (ih atom fact member)
  exact all facts atom fact member

theorem near_mem {facts : List Fact} {fact : Fact} : ∀ {fuel : Nat} {atoms : List Atom} {kept : List Fact},
    (∀ fact ∈ kept, fact ∈ facts) → fact ∈ near fuel (.of facts) atoms kept → fact ∈ facts
  | 0, _, _, inside, member => inside fact member
  | fuel + 1, atoms, kept, inside, member => by
    refine near_mem (fuel := fuel) (fun fact member => ?_) member
    have about : ∀ {fact}, fact ∈ atoms.flatMap (Index.of facts).about → fact ∈ facts := by
      intro fact member
      obtain ⟨atom, _, member⟩ := List.mem_flatMap.mp member
      exact index_mem member
    rcases gather_mem member with member | member
    · rcases gather_mem member with member | member
      · rcases gather_mem member with member | member
        · exact inside fact member
        · exact about (List.mem_filter.mp member).1
      · exact about (List.mem_filter.mp member).1
    · exact about member

theorem provesFrom_sound {facts : List Fact} {atoms : List Atom} {goal : Form} (hold : ∀ fact ∈ facts, Holds start results fact)
    (defined : Defined start results goal) (proof : provesFrom (.of facts) atoms goal = true) : AtLeastZero start results goal := by
  unfold provesFrom at proof
  simp only [List.partition_eq_filter_filter] at proof
  have chosen : ∀ {fact : Fact} {atoms : List Atom}, fact ∈ near 3 (.of facts) atoms [] → Holds start results fact :=
    fun member => hold _ (near_mem (by simp) member)
  refine entails_sound (settle_sound 3 (fun fact member => chosen (List.mem_filter.mp member).1) ?_) defined proof
  intro form member
  obtain ⟨fact, plain, rfl⟩ := List.mem_map.mp member
  obtain ⟨inside, none⟩ := List.mem_filter.mp plain
  exact (chosen inside).2 fun premise here => by simp [List.isEmpty_iff.mp none] at here

theorem proves_sound {facts : List Fact} {goal : Form} (hold : ∀ fact ∈ facts, Holds start results fact)
    (defined : Defined start results goal) (proof : proves (.of facts) goal = true) : AtLeastZero start results goal :=
  provesFrom_sound hold defined proof

/-- Facts that hold do not contradict each other. -/
theorem no_contradiction {facts : List Fact} {atoms : List Atom} (hold : ∀ fact ∈ facts, Holds start results fact) :
    contradicts (.of facts) atoms ≠ true := fun proof => by
  obtain ⟨x, here, least⟩ := provesFrom_sound hold (goal := ⟨-1, []⟩) ⟨_, value_constant rfl⟩ proof
  rw [value_constant rfl, Option.some.injEq] at here
  dsimp only at here
  omega

theorem result_eq {f : Form} {i : Nat} (found : f.result? = some i) : f = .atom (.result i) := by
  unfold Form.result? at found
  split at found <;> simp only [reduceCtorEq, Option.some.injEq] at found
  subst found
  rfl

theorem defined_more {f : Form} (more : List Int) : Defined start results f → Defined start (results ++ more) f
  | ⟨x, h⟩ => ⟨x, value_more more h⟩

theorem least_more {f : Form} (more : List Int) : AtLeastZero start results f → AtLeastZero start (results ++ more) f
  | ⟨x, h, least⟩ => ⟨x, value_more more h, least⟩

theorem least_before {f : Form} {more : List Int} (below : f.below results.length = true) :
    AtLeastZero start (results ++ more) f → AtLeastZero start results f
  | ⟨x, h, least⟩ => ⟨x, value_before h below, least⟩

theorem holds_more {fact : Fact} (more : List Int) (hold : Holds start results fact) :
    Holds start (results ++ more) fact := by
  refine ⟨fun premise member => defined_more more (hold.1 premise member), fun all => least_more more (hold.2 ?_)⟩
  intro premise member
  obtain ⟨x, hx⟩ := hold.1 premise member
  obtain ⟨y, hy, least⟩ := all premise member
  rw [value_more more hx, Option.some.injEq] at hy
  exact ⟨x, hx, hy ▸ least⟩

theorem holds_before {fact : Fact} {more : List Int} (hold : Holds start (results ++ more) fact)
    (conclusion : fact.conclusion.below results.length = true)
    (premises : fact.premises.all (·.below results.length) = true) : Holds start results fact := by
  refine ⟨fun premise member => ?_, fun all => least_before conclusion (hold.2 fun premise member => least_more more (all premise member))⟩
  obtain ⟨x, hx⟩ := hold.1 premise member
  exact ⟨x, value_before hx (List.all_eq_true.mp premises premise member)⟩

end

/-! ## The values of a path -/

/-- An item says the number of the value, and its type when it has one. -/
structure Reads (start : Values) (results : List Int) (item : Item) (v : Value) : Prop where
  number : value start results item.form = some (number v)
  natural : item.natural = some true → ∃ n, v = .natural n
  integer : item.natural = some false → ∃ n, v = .integer n

/-- What a path knows of the numbers in `results` holds. -/
structure Facts (start : Values) (results : List Int) (s : State) : Prop where
  fresh : results.length = s.fresh
  facts : ∀ fact ∈ s.facts, Holds start results fact
  quotients : ∀ (i : Nat) (a b : Form), s.quotients[i]? = some (a, b) → ∃ x y, value start results a = some x ∧ value start results b = some y ∧
    results[i]? = some (x / y)

/-- What a path knows of the variables holds. -/
def Known (start : Values) (results : List Int) (values : Values) (known : Bindings) : Prop :=
  ∀ symbol v, values symbol = some v → match known[symbol]? with
    | some item => Reads start results item v
    | none => start symbol = some v

section
variable {start values : Values} {results : List Int}

theorem Reads.more {item : Item} {v : Value} (h : Reads start results item v) (more : List Int) :
    Reads start (results ++ more) item v := ⟨value_more more h.number, h.natural, h.integer⟩

theorem Known.more {known : Bindings} (h : Known start results values known) (more : List Int) :
    Known start (results ++ more) values known := by
  intro symbol v here
  have := h symbol v here
  split <;> simp_all [Reads.more]

theorem Facts.more {s : State} (h : Facts start results s) (number : Int) {facts : List Fact} {known : Bindings} {size : Nat}
    (new : ∀ fact ∈ facts, Holds start (results ++ [number]) fact) :
    Facts start (results ++ [number]) { s with facts := facts ++ s.facts, fresh := s.fresh + 1, known, size } where
  fresh := by simp [h.fresh]
  facts := by
    intro fact member
    rcases List.mem_append.mp member with member | member
    · exact new fact member
    · exact holds_more _ (h.facts fact member)
  quotients := by
    intro i a b found
    obtain ⟨x, y, hx, hy, there⟩ := h.quotients i a b found
    refine ⟨x, y, value_more _ hx, value_more _ hy, ?_⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1, there]

theorem Facts.forget {s : State} (h : Facts start results s) (known : Bindings) :
    Facts start results { s with known } := ⟨h.fresh, h.facts, h.quotients⟩

theorem known_insert {known : Bindings} {symbol : Nat} {item : Item} {v : Value}
    (h : Known start results values known) (here : Reads start results item v) :
    Known start results (bindValue values symbol v) (known.insert symbol item) := by
  intro other w reading
  unfold bindValue at reading
  by_cases same : other = symbol
  · subst same
    simp only [↓reduceIte, Option.some.injEq] at reading
    subst reading
    simpa using here
  · simp only [same, ↓reduceIte] at reading
    have := h other w reading
    simpa [Std.TreeMap.getElem?_insert, Ne.symm same] using this

theorem value_new (x : Int) : value start (results ++ [x]) (.atom (.result results.length)) = some x :=
  value_atom (by simp [atomValue])

/-- A fact with premises and a conclusion that all have numbers. -/
theorem holds_of {premises : List Form} {conclusion : Form} {x : Int} (here : value start results conclusion = some x)
    (defined : ∀ premise ∈ premises, Defined start results premise)
    (proof : (∀ premise ∈ premises, AtLeastZero start results premise) → 0 ≤ x) :
    Holds start results ⟨premises, conclusion⟩ :=
  ⟨defined, fun all => ⟨x, here, proof all⟩⟩

theorem holds_none {conclusion : Form} {x : Int} (here : value start results conclusion = some x) (proof : 0 ≤ x) :
    Holds start results ⟨[], conclusion⟩ := holds_of here (by simp) fun _ => proof

theorem least_value {f : Form} {x : Int} (h : value start results f = some x) (least : AtLeastZero start results f) : 0 ≤ x := by
  obtain ⟨y, hy, positive⟩ := least
  rw [h, Option.some.injEq] at hy
  exact hy ▸ positive

theorem holds_one {premise conclusion : Form} {x y : Int} (hy : value start results premise = some y)
    (here : value start results conclusion = some x) (proof : 0 ≤ y → 0 ≤ x) :
    Holds start results ⟨[premise], conclusion⟩ :=
  holds_of here (by simpa using ⟨y, hy⟩) fun all => proof (least_value hy (all _ List.mem_cons_self))

theorem holds_two {first second conclusion : Form} {x y z : Int} (hy : value start results first = some y)
    (hz : value start results second = some z) (here : value start results conclusion = some x)
    (proof : 0 ≤ y → 0 ≤ z → 0 ≤ x) : Holds start results ⟨[first, second], conclusion⟩ :=
  holds_of here (by simpa using ⟨⟨y, hy⟩, ⟨z, hz⟩⟩) fun all =>
    proof (least_value hy (all _ (by simp))) (least_value hz (all _ (by simp)))

/-- A path after one more step: it has some more numbers. -/
def Goes (start : Values) (results : List Int) (values : Values) (s : State) (item : Item) (v : Value) : Prop :=
  ∃ more, Facts start (results ++ more) s ∧ Known start (results ++ more) values s.known ∧
    Reads start (results ++ more) item v

theorem result_goes {s : State} {natural : Option Bool} {facts : Form → List Fact} {v : Value}
    (known : Facts start results s) (reads : Known start results values s.known)
    (kinds : (natural = some true → ∃ n, v = .natural n) ∧ (natural = some false → ∃ n, v = .integer n))
    (new : ∀ t, value start (results ++ [number v]) t = some (number v) →
      ∀ fact ∈ facts t, Holds start (results ++ [number v]) fact) :
    Goes start results values (s.result natural facts).1 (s.result natural facts).2 v := by
  have here : value start (results ++ [number v]) (.atom (.result s.fresh)) = some (number v) :=
    known.fresh ▸ value_new _
  exact ⟨[number v], known.more _ (known := s.known) (new _ here), reads.more _, ⟨here, kinds.1, kinds.2⟩⟩

theorem unknown_goes {s : State} (v : Value) (known : Facts start results s) (reads : Known start results values s.known) :
    Goes start results values s.unknown.1 s.unknown.2 v :=
  result_goes known reads ⟨by simp, by simp⟩ (by simp)

theorem stays {s : State} {item : Item} {v : Value} (known : Facts start results s)
    (reads : Known start results values s.known) (here : Reads start results item v) :
    Goes start results values s item v := ⟨[], by simpa using known, by simpa using reads, by simpa using here⟩

theorem keep_goes {s : State} {item : Item} {v : Value} (goes : Goes start results values s item v) :
    Goes start results values (s.keep item).1 (s.keep item).2 v := by
  unfold State.keep
  split
  · exact goes
  · obtain ⟨more, k, h, here⟩ := goes
    obtain ⟨rest, k, h, here⟩ := result_goes (facts := fun _ => []) k h ⟨here.natural, here.integer⟩ (by simp)
    exact ⟨more ++ rest, by simpa using k, by simpa using h, by simpa using here⟩

/-! ## Arithmetic -/

theorem either_natural {l r : Item} (kind : (l.natural <|> r.natural) = some true) : l.natural = some true ∨ r.natural = some true := by
  cases h : l.natural with
  | none => simp [h] at kind; exact .inr kind
  | some k => simp [h] at kind; exact .inl (by simp [kind])

theorem either_integer {l r : Item} (kind : (l.natural <|> r.natural) = some false) : l.natural = some false ∨ r.natural = some false := by
  cases h : l.natural with
  | none => simp [h] at kind; exact .inr kind
  | some k => simp [h] at kind; exact .inl (by simp [kind])

/-- The value of an operation other than the division has the type of its operands. -/
theorem kinds_of {l r : Item} {a b v : Value} (left : Reads start results l a) (right : Reads start results r b)
    (naturals : ∀ m n, a = .natural m → b = .natural n → ∃ k, v = .natural k)
    (integers : ∀ m n, a = .integer m → b = .integer n → ∃ k, v = .integer k)
    (same : ((∃ m, a = .natural m) ↔ ∃ n, b = .natural n) ∧ ((∃ m, a = .integer m) ↔ ∃ n, b = .integer n)) :
    ((l.natural <|> r.natural) = some true → ∃ n, v = .natural n) ∧
      ((l.natural <|> r.natural) = some false → ∃ n, v = .integer n) := by
  refine ⟨fun kind => ?_, fun kind => ?_⟩
  · have : ∃ m, a = .natural m := (either_natural kind).elim left.natural fun h => same.1.mpr (right.natural h)
    obtain ⟨m, hm⟩ := this
    obtain ⟨n, hn⟩ := same.1.mp ⟨m, hm⟩
    exact naturals m n hm hn
  · have : ∃ m, a = .integer m := (either_integer kind).elim left.integer fun h => same.2.mpr (right.integer h)
    obtain ⟨m, hm⟩ := this
    obtain ⟨n, hn⟩ := same.2.mp ⟨m, hm⟩
    exact integers m n hm hn

/-- Both operands of an operation other than the division, the steps on a
vector and the boundary of a string have one type. -/
theorem numbers {op : BinaryOp} {a b v : Value} (evaluated : evalBinary op a b = some v)
    (other : (op == .div || op == .push || op == .item || op == .boundary) = false) :
    (∃ m n, a = .natural m ∧ b = .natural n ∧ evalNatBinary op m n = some v) ∨
    (∃ m n, a = .integer m ∧ b = .integer n ∧ evalIntBinary op m n = some v) ∨
    ((∀ m, a ≠ .natural m) ∧ (∀ m, a ≠ .integer m) ∧ (∀ m, b ≠ .natural m) ∧ (∀ m, b ≠ .integer m) ∧
      ((∀ n, v ≠ .natural n) ∧ ∀ n, v ≠ .integer n)) := by
  have whole : (op == .div) = false := by cases op <;> first | rfl | exact absurd other (by decide)
  cases a <;> cases b <;> simp only [evalBinary, reduceCtorEq] at evaluated
  case natural.natural => exact .inl ⟨_, _, rfl, rfl, evaluated⟩
  case integer.integer => exact .inr (.inl ⟨_, _, rfl, rfl, evaluated⟩)
  case natural.integer | integer.natural => simp [whole] at evaluated
  case real.real f x g y =>
    split at evaluated <;> try contradiction
    refine .inr (.inr ⟨by simp, by simp, by simp, by simp, ?_⟩)
    cases op <;> simp [evalRealBinary, Semantics.realValue] at evaluated
    case complex => obtain ⟨_,rfl⟩ := evaluated; simp
    all_goals subst evaluated <;> simp
  case finiteTag.finiteTag =>
    split at evaluated <;> try contradiction
    refine .inr (.inr ⟨by simp, by simp, by simp, by simp, ?_⟩)
    cases op <;> simp at evaluated <;> subst evaluated <;> simp
  case vector.integer => cases op <;> first | exact absurd other (by decide) | simp at evaluated
  case text.integer => cases op <;> first | exact absurd other (by decide) | simp at evaluated
  all_goals
    refine .inr (.inr ⟨by simp, by simp, by simp, by simp, ?_⟩)
    cases op <;> simp at evaluated <;> subst evaluated <;> simp

theorem number_other {v : Value} (a : ∀ n, v ≠ .natural n) (b : ∀ n, v ≠ .integer n) : number v = 0 := by
  cases v <;> simp_all [number]

theorem kinds_binary {op : BinaryOp} {l r : Item} {a b v : Value} (left : Reads start results l a)
    (right : Reads start results r b) (evaluated : evalBinary op a b = some v) (arithmetic : op = .add ∨ op = .sub ∨ op = .mul) :
    ((l.natural <|> r.natural) = some true → ∃ n, v = .natural n) ∧
      ((l.natural <|> r.natural) = some false → ∃ n, v = .integer n) := by
  rcases numbers evaluated (by rcases arithmetic with rfl | rfl | rfl <;> decide) with ⟨m, n, rfl, rfl, h⟩ | ⟨m, n, rfl, rfl, h⟩ | ⟨h1, h2, h3, h4, _⟩
  · refine kinds_of left right ?_ (by simp) (by simp)
    intro _ _ _ _
    rcases arithmetic with rfl | rfl | rfl <;> simp only [evalNatBinary, Option.some.injEq] at h <;> exact ⟨_, h.symm⟩
  · refine kinds_of left right (by simp) ?_ (by simp)
    intro _ _ _ _
    rcases arithmetic with rfl | rfl | rfl <;> simp only [evalIntBinary, Option.some.injEq] at h <;> exact ⟨_, h.symm⟩
  · exact kinds_of left right (fun m _ h _ => absurd h (h1 m)) (fun m _ h _ => absurd h (h2 m)) (by simp [h1, h2, h3, h4])

theorem add_number {a b v : Value} (evaluated : evalBinary .add a b = some v) : number v = number a + number b := by
  rcases numbers evaluated (by decide) with ⟨m, n, rfl, rfl, h⟩ | ⟨m, n, rfl, rfl, h⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · simp only [evalNatBinary, Option.some.injEq] at h; subst h; simp [number]
  · simp only [evalIntBinary, Option.some.injEq] at h; subst h; simp [number]
  · rw [number_other h1 h2, number_other h3 h4, number_other h5 h6]; rfl

theorem mul_number {a b v : Value} (evaluated : evalBinary .mul a b = some v) : number v = number a * number b := by
  rcases numbers evaluated (by decide) with ⟨m, n, rfl, rfl, h⟩ | ⟨m, n, rfl, rfl, h⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · simp only [evalNatBinary, Option.some.injEq] at h; subst h; simp [number]
  · simp only [evalIntBinary, Option.some.injEq] at h; subst h; simp [number]
  · rw [number_other h1 h2, number_other h3 h4, number_other h5 h6]; rfl

theorem sub_number {a b v : Value} (evaluated : evalBinary .sub a b = some v) :
    number v = number a - number b ∨ (∃ m n k, a = .natural m ∧ b = .natural n ∧ v = .natural k) ∧
      number v = max (number a - number b) 0 := by
  rcases numbers evaluated (by decide) with ⟨m, n, rfl, rfl, h⟩ | ⟨m, n, rfl, rfl, h⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · simp only [evalNatBinary, Option.some.injEq] at h; subst h
    refine .inr ⟨⟨m, n, _, rfl, rfl, rfl⟩, ?_⟩
    simp only [number]; omega
  · simp only [evalIntBinary, Option.some.injEq] at h; subst h; exact .inl rfl
  · rw [number_other h1 h2, number_other h3 h4, number_other h5 h6]; exact .inl rfl

theorem difference_goes {s : State} {l r : Item} {a b v : Value} (known : Facts start results s)
    (reads : Known start results values s.known) (left : Reads start results l a) (right : Reads start results r b)
    (evaluated : evalBinary .sub a b = some v) :
    Goes start results values (difference s l r).1 (difference s l r).2 v := by
  have exact' := value_sub left.number right.number
  have kinds := kinds_binary left right evaluated (.inr (.inl rfl))
  have numbered := sub_number evaluated
  unfold difference
  dsimp only
  generalize (l.natural <|> r.natural) = kind at kinds
  split
  · refine stays known reads ⟨?_, by simp, fun _ => kinds.2 rfl⟩
    obtain ⟨k, rfl⟩ := kinds.2 rfl
    rcases numbered with same | ⟨⟨_, _, _, _, _, no⟩, _⟩
    · rw [same]; exact exact'
    · cases no
  · refine result_goes known reads kinds ?_
    intro t ht fact member
    have e := value_more [number v] exact'
    have a' := value_more [number v] left.number
    have most : 0 ≤ number a - number b → number v = number a - number b := by
      rcases numbered with same | ⟨_, same⟩ <;> omega
    have least : number a - number b ≤ number v := by rcases numbered with same | ⟨_, same⟩ <;> omega
    rcases List.mem_append.mp member with member | member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · exact holds_one e (value_sub e ht) (by omega)
      · refine holds_one (value_plus _ ht) (value_sub e ht) ?_
        rcases numbered with same | ⟨_, same⟩ <;> omega
      · exact holds_none (value_sub ht e) (by omega)
      · refine holds_two (value_plus _ a') (value_plus _ (value_more [number v] right.number)) (value_plus _ (value_sub a' ht)) ?_
        rcases numbered with same | ⟨_, same⟩ <;> omega
    · split at member
      · next natural =>
        obtain ⟨k, hk⟩ := kinds.1 natural
        obtain ⟨m, n, _, rfl, rfl, _⟩ : ∃ m n k, a = .natural m ∧ b = .natural n ∧ v = .natural k := by
          rcases numbers evaluated (by decide) with ⟨m, n, rfl, rfl, _⟩ | ⟨m, n, rfl, rfl, h⟩ | ⟨_, _, _, _, h5, _⟩
          · exact ⟨m, n, k, rfl, rfl, hk⟩
          · simp [evalIntBinary, hk] at h
          · exact absurd hk (h5 k)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · refine holds_none ht ?_
          simp only [hk, number]; omega
        · refine holds_none (value_sub a' ht) ?_
          simp only [number] at most least numbered ⊢
          rcases numbered with same | ⟨_, same⟩ <;> omega
      · simp at member

theorem div_number {a b v : Value} (evaluated : evalBinary .div a b = some v) :
    number v = number a / number b ∧
      ((∃ m n k, a = .natural m ∧ b = .natural n ∧ v = .natural k) ∨
        (∃ k, v = .integer k) ∧ ((∃ m, a = .integer m) ∨ ∃ n, b = .integer n) ∨
        ((∀ n, a ≠ .natural n) ∧ (∀ n, a ≠ .integer n) ∧ (∀ n, b ≠ .natural n) ∧ ∀ n, b ≠ .integer n)) := by
  cases a <;> cases b <;>
    simp [evalBinary, evalNatBinary, evalIntBinary, (by decide : (BinaryOp.div == .div) = true)] at evaluated
  case natural.natural => subst evaluated; simp [number]
  case natural.integer => subst evaluated; simp [number]
  case integer.natural => subst evaluated; simp [number]
  case integer.integer => subst evaluated; simp [number]
  case real.real =>
    obtain ⟨_, evaluated⟩ := evaluated
    simp only [evalRealBinary, Semantics.realValue, Option.some.injEq] at evaluated
    subst evaluated
    simp [number]

theorem quotient_kinds {l r : Item} {a b v : Value} (left : Reads start results l a) (right : Reads start results r b)
    (evaluated : evalBinary .div a b = some v) {kind : Option Bool}
    (chosen : kind = match l.natural, r.natural with
      | some true, some true => some true
      | some false, _ | _, some false => some false
      | _, _ => none) :
    (kind = some true → ∃ n, v = .natural n) ∧ (kind = some false → ∃ n, v = .integer n) := by
  have cases' := (div_number evaluated).2
  subst chosen
  constructor
  · intro natural
    split at natural <;> simp only [reduceCtorEq, Option.some.injEq, Bool.false_eq_true] at natural
    rename_i hl hr
    obtain ⟨m, rfl⟩ := left.natural hl
    obtain ⟨n, rfl⟩ := right.natural hr
    simpa using cases'
  · intro integer
    have some' : l.natural = some false ∨ r.natural = some false := by
      split at integer <;> simp_all
    rcases some' with h | h
    · obtain ⟨m, rfl⟩ := left.integer h
      simpa using cases'
    · obtain ⟨m, rfl⟩ := right.integer h
      simpa using cases'

theorem quotient_goes {s : State} {l r : Item} {a b v : Value} (known : Facts start results s)
    (reads : Known start results values s.known) (left : Reads start results l a) (right : Reads start results r b)
    (evaluated : evalBinary .div a b = some v) :
    Goes start results values (quotient s l r).1 (quotient s l r).2 v := by
  have kinds := quotient_kinds left right evaluated rfl
  have numbered := (div_number evaluated).1
  unfold quotient
  dsimp only
  split
  · next constant =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at constant
    have divisor := right.number
    rw [value_constant constant.1, Option.some.injEq] at divisor
    refine result_goes known reads kinds ?_
    intro t ht fact member
    have a' := value_more [number v] left.number
    have scaled := value_scale r.form.constant ht
    have below : r.form.constant * number v ≤ number a := by
      rw [numbered, ← divisor]; exact Int.mul_ediv_self_le (by omega)
    have above : number a < r.form.constant * number v + r.form.constant := by
      rw [numbered, ← divisor]; exact Int.lt_mul_ediv_self_add constant.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact holds_none (value_sub a' scaled) (by omega)
    · exact holds_none (value_sub (value_plus _ scaled) a') (by omega)
    · refine holds_one a' ht fun positive => ?_
      rw [numbered, ← divisor]
      exact Int.ediv_nonneg positive (by omega)
  · have here : value start (results ++ [number v]) (.atom (.result s.fresh)) = some (number v) :=
      known.fresh ▸ value_new _
    have a' := value_more [number v] left.number
    have b' := value_more [number v] right.number
    have base := known.more (size := s.size) (number v) (known := s.known) (facts := [⟨[l.form, r.form], .atom (.result s.fresh)⟩,
        ⟨[l.form, r.form], l.form.sub (.atom (.result s.fresh))⟩,
        ⟨[l.form, r.form.plus (-2)], l.form.sub ((Form.atom (.result s.fresh)).scale 2)⟩]) (by
      intro fact member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact holds_two a' b' here fun x y => numbered ▸ Int.ediv_nonneg x y
      · refine holds_two a' b' (value_sub a' here) fun x y => ?_
        have := Int.ediv_le_self (number b) x
        omega
      · refine holds_two a' (value_plus _ b') (value_sub a' (value_scale _ here)) fun x y => ?_
        have most : number b * (number a / number b) ≤ number a := Int.mul_ediv_self_le (by omega)
        have least : 0 ≤ number a / number b := Int.ediv_nonneg x (by omega)
        have := Int.mul_le_mul_of_nonneg_right (show (2 : Int) ≤ number b by omega) least
        omega)
    refine ⟨[number v], ⟨base.fresh, base.facts, ?_⟩, reads.more _, ⟨here, kinds.1, kinds.2⟩⟩
    intro i m n found
    simp only [Std.TreeMap.getElem?_insert] at found
    split at found
    · next same =>
      have same : s.fresh = i := by simpa using same
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      refine ⟨number a, number b, a', b', ?_⟩
      simp [← same, ← known.fresh, numbered]
    · exact base.quotients i m n found

theorem divided_sound {s : State} {l r a b : Form} (known : Facts start results s) (found : s.divided? l r = some (a, b))
    {x y : Int} (left : value start results l = some x) (right : value start results r = some y) :
    ∃ m n, value start results a = some m ∧ value start results b = some n ∧ x * y = m / n * n := by
  have one : ∀ {quotient divisor : Form} {x y : Int}, (do
        let (a, b) ← s.quotients[← quotient.result?]?
        if divisor = b then some (a, b) else none) = some (a, b) →
      value start results quotient = some x → value start results divisor = some y →
      ∃ m n, value start results a = some m ∧ value start results b = some n ∧ x * y = m / n * n := by
    intro quotient divisor x y found left right
    simp only [bind, Option.bind_eq_some_iff] at found
    obtain ⟨i, shape, ⟨a', b'⟩, there, found⟩ := found
    split at found <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at found
    rename_i same
    obtain ⟨rfl, rfl⟩ := found
    obtain ⟨m, n, hm, hn, here⟩ := known.quotients i _ _ there
    rw [result_eq shape, value_atom (atom := .result i) (x := m / n) here, Option.some.injEq] at left
    rw [same, hn, Option.some.injEq] at right
    exact ⟨m, n, hm, hn, by rw [← left, ← right]⟩
  unfold State.divided? at found
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff] at found
  rcases found with found | ⟨_, found⟩
  · exact one found left right
  · obtain ⟨m, n, hm, hn, same⟩ := one found right left
    exact ⟨m, n, hm, hn, by rw [Int.mul_comm, same]⟩

theorem square_bounds (x : Int) : 0 ≤ x * x ∧ x ≤ x * x ∧ -x ≤ x * x := by
  have := Int.natAbs_mul_self (a := x)
  have := Nat.le_mul_self x.natAbs
  omega

theorem product_goes {s : State} {l r : Item} {a b v : Value} (known : Facts start results s)
    (reads : Known start results values s.known) (left : Reads start results l a) (right : Reads start results r b)
    (evaluated : evalBinary .mul a b = some v) :
    Goes start results values (product s l r).1 (product s l r).2 v := by
  have kinds := kinds_binary left right evaluated (.inr (.inr rfl))
  have numbered := mul_number evaluated
  unfold product
  dsimp only
  split
  · next constant =>
    have factor := right.number
    rw [value_constant (List.isEmpty_iff.mp constant), Option.some.injEq] at factor
    refine stays known reads ⟨?_, kinds.1, kinds.2⟩
    rw [value_scale _ left.number, numbered, factor, Int.mul_comm]
  · split
    · next constant =>
      have factor := left.number
      rw [value_constant (List.isEmpty_iff.mp constant), Option.some.injEq] at factor
      refine stays known reads ⟨?_, kinds.1, kinds.2⟩
      rw [value_scale _ right.number, numbered, factor]
    · split
      · next p q found =>
        refine result_goes known reads kinds ?_
        intro t ht fact member
        obtain ⟨m, n, hm, hn, same⟩ := divided_sound known found left.number right.number
        have hm := value_more [number v] hm
        have hn := value_more [number v] hn
        have rest := value_sub hm ht
        have split' : m - number v = m % n := by
          have := Int.mul_ediv_add_emod m n
          have := Int.mul_comm (m / n) n
          omega
        rw [split'] at rest
        have minus := value_scale (-1) hn
        simp only [remainder, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl
        · exact holds_one (value_plus _ hn) rest fun _ => Int.emod_nonneg _ (by omega)
        · refine holds_one (value_plus _ hn) (value_plus _ (value_sub hn rest)) fun _ => ?_
          have := Int.emod_lt_of_pos m (show 0 < n by omega)
          omega
        · exact holds_one (value_plus _ minus) rest fun _ => Int.emod_nonneg _ (by omega)
        · refine holds_one (value_plus _ minus) (value_plus _ (value_sub minus rest)) fun _ => ?_
          have := Int.emod_lt_of_neg m (show n < 0 by omega)
          omega
      · refine result_goes known reads kinds ?_
        intro t ht fact member
        split at member
        · next same =>
          have left := value_more [number v] left.number
          have equal := left.symm.trans ((congrArg _ same).trans (value_more [number v] right.number))
          rw [Option.some.injEq] at equal
          rw [← equal] at numbered
          obtain ⟨least, up, down⟩ := square_bounds (number a)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl
          · exact holds_none ht (by omega)
          · exact holds_none (value_sub ht left) (by omega)
          · exact holds_none (value_add ht left) (by omega)
        · simp at member

/-- A term reads its value, with more numbers where its value is no linear form. -/
theorem term_goes {module : Module} : ∀ {fuel : Nat} {t : Term} {s : State} {results : List Int} {v : Value},
    Facts start results s → Known start results values s.known → eval module fuel values t = some v →
      Goes start results values (term s t).1 (term s t).2 v := by
  intro fuel
  induction fuel with
  | zero => intro t s results v _ _ evaluated; simp [eval] at evaluated
  | succ fuel ih =>
    intro t s results v known reads evaluated
    cases t with
    | «variable» symbol type =>
      simp only [term]
      simp only [eval] at evaluated
      have here := reads symbol v evaluated
      refine stays known reads ?_
      split at here
      · next item found => simpa only [found, Option.getD_some] using here
      · next found =>
        simp only [found, Option.getD_none]
        exact ⟨value_atom (by simp [atomValue, here]), by simp, by simp⟩
    | natural n =>
      simp only [term]
      simp only [eval, Option.some.injEq] at evaluated
      subst evaluated
      exact stays known reads ⟨by simp [value, termsValue, number], by simp, by simp⟩
    | integer n =>
      simp only [term]
      simp only [eval, Option.some.injEq] at evaluated
      subst evaluated
      exact stays known reads ⟨by simp [value, termsValue, number], by simp, by simp⟩
    | natToInt inner =>
      simp only [term]
      simp only [eval, bind, Option.bind_eq_some_iff] at evaluated
      obtain ⟨w, inside, evaluated⟩ := evaluated
      cases w <;> simp only [reduceCtorEq, pure, Option.some.injEq] at evaluated
      subst evaluated
      obtain ⟨more, k, h, here⟩ := ih known reads inside
      exact ⟨more, k, h, ⟨by simpa [number] using here.number, by simp, by simp⟩⟩
    | ascribe type inner => simp only [term]; simp only [eval] at evaluated; exact ih known reads evaluated
    | scope inner => simp only [term]; simp only [eval] at evaluated; exact ih known reads evaluated
    | unary op inner type =>
      cases op with
      | not | scalar | absent | present | isPresent | payload | emptyVec | length | literal | encode | decode
      | success | failure | isSuccess | successValue | failureValue | fault | faultTag | faultPart
      | text | byteLength | scalarLength =>
        exact unknown_goes v known reads
      | widen kind =>
        simp only [term]
        simp only [eval, bind, Option.bind_eq_some_iff] at evaluated
        obtain ⟨w, inside, evaluated⟩ := evaluated
        obtain ⟨more, k, h, here⟩ := ih known reads inside
        cases w <;> simp only [evalUnary, reduceCtorEq, Option.some.injEq] at evaluated <;> subst evaluated <;>
          exact ⟨more, k, h, ⟨by simpa [number] using here.number, by simp, by simp⟩⟩
      | neg =>
        simp only [eval, bind, Option.bind_eq_some_iff] at evaluated
        obtain ⟨w, inside, evaluated⟩ := evaluated
        obtain ⟨more, k, h, here⟩ := ih known reads inside
        refine ⟨more, k, h, ?_, ?_, ?_⟩
        · have negated : number v = -1 * number w := by
            cases w <;> simp only [evalUnary, reduceCtorEq, Option.some.injEq] at evaluated <;> subst evaluated <;>
              simp [number, Semantics.realValue]
          rw [negated]
          exact value_scale _ here.number
        · intro natural
          obtain ⟨n, rfl⟩ := here.natural natural
          simp [evalUnary] at evaluated
        · intro integer
          obtain ⟨n, rfl⟩ := here.integer integer
          simp only [evalUnary, Option.some.injEq] at evaluated
          exact ⟨_, evaluated.symm⟩
    | binary op left right type =>
      simp only [term]
      simp only [eval, bind, Option.bind_eq_some_iff] at evaluated
      obtain ⟨a, leftEval, b, rightEval, evaluated⟩ := evaluated
      obtain ⟨first, k, h, hl⟩ := ih known reads leftEval
      obtain ⟨second, k, h, hr⟩ := ih k h rightEval
      have hl := hl.more second
      have finish : ∀ {s' : State} {item : Item}, Goes start (results ++ first ++ second) values s' item v →
          Goes start results values (s'.keep item).1 (s'.keep item).2 v := by
        intro s' item goes
        obtain ⟨more, k, h, here⟩ := keep_goes goes
        exact ⟨first ++ second ++ more, by simpa using k, by simpa using h, by simpa using here⟩
      cases op with
      | add =>
        have kinds := kinds_binary hl hr evaluated (.inl rfl)
        refine finish (stays k h ⟨?_, kinds.1, kinds.2⟩)
        rw [add_number evaluated]
        exact value_add hl.number hr.number
      | sub => exact finish (difference_goes k h hl hr evaluated)
      | mul => exact finish (product_goes k h hl hr evaluated)
      | div => exact finish (quotient_goes k h hl hr evaluated)
      | _ => exact finish (unknown_goes v k h)
    | _ => exact unknown_goes v known reads
end

section
variable {start values : Values} {results : List Int}

/-! ## Conditions -/

/-- A path with what it knows of the variables. -/
def Follows (start : Values) (results : List Int) (values : Values) (s : State) : Prop :=
  ∃ more, Facts start (results ++ more) s ∧ Known start (results ++ more) values s.known

theorem compared_sound {op : BinaryOp} {truth natural : Bool} {l r : Form} {cases' : List (List Form)}
    (found : compared op truth natural l r = some cases') {x y : Int} (hl : value start results l = some x)
    (hr : value start results r = some y) {a b : Value} (evaluated : evalBinary op a b = some (.boolean truth))
    (left : number a = x) (right : number b = y) (signs : natural = true → 0 ≤ x ∧ 0 ≤ y)
    (typed : (∃ n, a = .natural n) ∨ (∃ n, a = .integer n) ∨ (∃ n, b = .natural n) ∨ ∃ n, b = .integer n) :
    ∃ forms ∈ cases', ∀ form ∈ forms, AtLeastZero start results form := by
  have less : x < y → AtLeastZero start results ((r.sub l).plus (-1)) := fun h => ⟨_, value_plus _ (value_sub hr hl), by omega⟩
  have more : y < x → AtLeastZero start results ((l.sub r).plus (-1)) := fun h => ⟨_, value_plus _ (value_sub hl hr), by omega⟩
  have most : x ≤ y → AtLeastZero start results (r.sub l) := fun h => ⟨_, value_sub hr hl, by omega⟩
  have least : y ≤ x → AtLeastZero start results (l.sub r) := fun h => ⟨_, value_sub hl hr, by omega⟩
  have apart : x ≠ y → ∃ forms ∈ (if (natural && decide (r = ⟨0, []⟩)) = true then [[(l.sub r).plus (-1)]]
      else if (natural && decide (l = ⟨0, []⟩)) = true then [[(r.sub l).plus (-1)]]
      else [[(r.sub l).plus (-1)], [(l.sub r).plus (-1)]]), ∀ form ∈ forms, AtLeastZero start results form := by
    intro distinct
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.2, value_constant rfl, Option.some.injEq] at hr
      dsimp only at hr
      simpa using more (by have := signs h.1; omega)
    · split
      · next h =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [h.2, value_constant rfl, Option.some.injEq] at hl
        dsimp only at hl
        simpa using less (by have := signs h.1; omega)
      · simpa using (Int.lt_or_gt_of_ne distinct).imp less more
  have other : (op == .div || op == .push || op == .item || op == .boundary) = false := by
    cases op <;> first | rfl | simp [compared] at found
  rcases numbers evaluated other with ⟨m, n, rfl, rfl, h⟩ | ⟨m, n, rfl, rfl, h⟩ | ⟨h1, h2, h3, h4, _⟩
  · subst left right
    cases op <;> cases truth <;> simp only [compared, reduceCtorEq, Option.some.injEq] at found <;> subst found <;>
      simp only [evalNatBinary, Option.some.injEq, Value.boolean.injEq, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq,
        beq_eq_false_iff_ne, bne_iff_ne, bne_eq_false_iff_eq, ne_eq] at h <;>
      simp only [number] at less more most least apart <;>
      first
        | exact apart (by omega)
        | (simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, forall_eq_or_imp, forall_eq]
           first
            | exact less (by omega) | exact more (by omega) | exact most (by omega) | exact least (by omega)
            | exact ⟨most (by omega), least (by omega)⟩)
  · subst left right
    cases op <;> cases truth <;> simp only [compared, reduceCtorEq, Option.some.injEq] at found <;> subst found <;>
      simp only [evalIntBinary, Option.some.injEq, Value.boolean.injEq, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq,
        beq_eq_false_iff_ne, bne_iff_ne, bne_eq_false_iff_eq, ne_eq] at h <;>
      simp only [number] at less more most least apart <;>
      first
        | exact apart (by omega)
        | (simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, forall_eq_or_imp, forall_eq]
           first
            | exact less (by omega) | exact more (by omega) | exact most (by omega) | exact least (by omega)
            | exact ⟨most (by omega), least (by omega)⟩)
  · rcases typed with ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩
    · exact absurd h (h1 n)
    · exact absurd h (h2 n)
    · exact absurd h (h3 n)
    · exact absurd h (h4 n)

theorem Follows.after {s : State} {more : List Int} (h : Follows start (results ++ more) values s) :
    Follows start results values s := by
  obtain ⟨rest, k, r⟩ := h
  exact ⟨more ++ rest, by simpa using k, by simpa using r⟩

/-- One of the cases of a condition is the case of the run. -/
theorem assume_sound {module : Module} : ∀ {fuel : Nat} {condition : Term} {paths : Nat} {s : State} {results : List Int}
    {truth : Bool}, Facts start results s → Known start results values s.known →
      eval module fuel values condition = some (.boolean truth) →
      ∃ next ∈ assume paths s truth condition, Follows start results values next := by
  intro fuel
  induction fuel with
  | zero => intro condition paths s results truth _ _ evaluated; simp [eval] at evaluated
  | succ fuel ih =>
    intro condition paths s results truth known reads evaluated
    have same : ∃ next ∈ [s], Follows start results values next :=
      ⟨s, List.mem_singleton.mpr rfl, [], by simpa using known, by simpa using reads⟩
    have compare : ∀ {op : BinaryOp} {left right : Term} {type : Result},
        eval module (fuel + 1) values (.binary op left right type) = some (.boolean truth) → op ≠ .and → op ≠ .or →
        ∃ next ∈ assume paths s truth (.binary op left right type), Follows start results values next := by
      intro op left right type evaluated notAnd notOr
      simp only [eval, bind, Option.bind_eq_some_iff] at evaluated
      obtain ⟨a, leftEval, b, rightEval, evaluated⟩ := evaluated
      rw [assume]
      · dsimp only
        split
        · next cases' found =>
          split
          · next chosen =>
            obtain ⟨first, k, h, hl⟩ := term_goes known reads leftEval
            obtain ⟨second, k, h, hr⟩ := term_goes k h rightEval
            have hl := hl.more second
            simp only [Bool.and_eq_true] at chosen
            have kinds : (∃ n, a = .natural n) ∨ (∃ n, a = .integer n) ∨ (∃ n, b = .natural n) ∨ ∃ n, b = .integer n := by
              cases hn : (term s left).2.natural with
              | some kind =>
                cases kind
                · exact .inr (.inl (hl.integer hn))
                · exact .inl (hl.natural hn)
              | none =>
                cases hm : (term (term s left).1 right).2.natural with
                | some kind =>
                  cases kind
                  · exact .inr (.inr (.inr (hr.integer hm)))
                  · exact .inr (.inr (.inl (hr.natural hm)))
                | none => simp [hn, hm] at chosen
            have signs : ((term s left).2.natural <|> (term (term s left).1 right).2.natural) = some true →
                0 ≤ number a ∧ 0 ≤ number b := by
              intro natural
              have other : (op == .div || op == .push || op == .item || op == .boundary) = false := by
                cases op <;> first | rfl | simp [compared] at found
              rcases numbers evaluated other with ⟨m, n, rfl, rfl, _⟩ | ⟨m, n, rfl, rfl, _⟩ | ⟨h1, h2, h3, h4, _⟩
              · simp [number]
              · cases hn : (term s left).2.natural with
                | some kind =>
                  simp only [hn, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or, Option.some.injEq] at natural
                  subst natural
                  obtain ⟨_, h⟩ := hl.natural hn
                  cases h
                | none =>
                  simp only [hn, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or] at natural
                  obtain ⟨_, h⟩ := hr.natural natural
                  cases h
              · rcases kinds with ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩
                · exact absurd h (h1 n)
                · exact absurd h (h2 n)
                · exact absurd h (h3 n)
                · exact absurd h (h4 n)
            obtain ⟨forms, member, all⟩ := compared_sound found hl.number hr.number evaluated rfl rfl
              (fun natural => signs (by simpa using natural)) kinds
            refine ⟨_, List.mem_map_of_mem member, Follows.after (more := first ++ second) ⟨[], ?_, ?_⟩⟩
            · refine ⟨by simpa using k.fresh, ?_, by simpa using k.quotients⟩
              intro fact here
              rcases List.mem_append.mp here with here | here
              · rcases List.mem_append.mp here with here | here
                · obtain ⟨form, inside, rfl⟩ := List.mem_map.mp here
                  have := all form inside
                  exact ⟨by simp, fun _ => by simpa using this⟩
                · split at here
                  · next natural =>
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at here
                    rcases here with rfl | rfl
                    · simpa using holds_none hl.number (signs natural).1
                    · simpa using holds_none hr.number (signs natural).2
                  · simp at here
              · simpa using k.facts fact here
            · simpa using h
          · exact same
        · exact same
      · exact notAnd
      · exact notOr
    have through : ∀ {first : List State} {next : Term} {truth : Bool} {n : Nat},
        eval module fuel values next = some (.boolean truth) → (∃ s ∈ first, Follows start results values s) →
        ∃ s ∈ first.flatMap (fun s => assume n s truth next), Follows start results values s := by
      rintro first next truth n evaluated ⟨s', member, more, k, h⟩
      obtain ⟨last, inside, follows⟩ := ih (paths := n) k h evaluated
      exact ⟨last, List.mem_flatMap.mpr ⟨s', member, inside⟩, follows.after⟩
    cases condition with
    | ascribe type inner => simp only [assume]; simp only [eval] at evaluated; exact ih known reads evaluated
    | scope inner => simp only [assume]; simp only [eval] at evaluated; exact ih known reads evaluated
    | unary op inner type =>
      cases op with
      | neg | scalar | absent | present | isPresent | payload | emptyVec | length | literal | widen | encode | decode
      | success | failure | isSuccess | successValue | failureValue | fault | faultTag | faultPart
      | text | byteLength | scalarLength =>
        simpa only [assume] using same
      | not =>
        simp only [assume]
        simp only [eval, bind, Option.bind_eq_some_iff] at evaluated
        obtain ⟨w, inside, evaluated⟩ := evaluated
        cases w <;> simp only [evalUnary, reduceCtorEq, Option.some.injEq, Value.boolean.injEq] at evaluated
        subst evaluated
        exact ih known reads (by simpa using inside)
    | binary op left right type =>
      cases op with
      | and =>
        simp only [eval, bind, Option.bind_eq_some_iff] at evaluated
        obtain ⟨a, leftEval, b, rightEval, evaluated⟩ := evaluated
        obtain ⟨x, y, rfl, rfl, rfl⟩ : ∃ x y, a = .boolean x ∧ b = .boolean y ∧ (x && y) = truth := by
          cases a <;> cases b <;> simp [evalBinary, evalNatBinary, evalIntBinary, evalRealBinary,
            (by decide : (BinaryOp.and == .div) = false)] at evaluated ⊢
          exact evaluated
        simp only [assume]
        cases x <;> cases y <;> simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        case true.true => exact through rightEval (ih known reads leftEval)
        all_goals
          split
          · exact same
          · first
              | obtain ⟨next, member, follows⟩ := ih (paths := paths / 2) known reads leftEval
                exact ⟨next, List.mem_append_left _ member, follows⟩
              | obtain ⟨next, member, follows⟩ := ih (paths := paths / 2) known reads rightEval
                exact ⟨next, List.mem_append_right _ member, follows⟩
      | or =>
        simp only [eval, bind, Option.bind_eq_some_iff] at evaluated
        obtain ⟨a, leftEval, b, rightEval, evaluated⟩ := evaluated
        obtain ⟨x, y, rfl, rfl, rfl⟩ : ∃ x y, a = .boolean x ∧ b = .boolean y ∧ (x || y) = truth := by
          cases a <;> cases b <;> simp [evalBinary, evalNatBinary, evalIntBinary, evalRealBinary,
            (by decide : (BinaryOp.or == .div) = false)] at evaluated ⊢
          exact evaluated
        simp only [assume]
        cases x <;> cases y <;> simp only [Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        case false.false => exact through rightEval (ih known reads leftEval)
        all_goals
          split
          · exact same
          · first
              | obtain ⟨next, member, follows⟩ := ih (paths := paths / 2) known reads leftEval
                exact ⟨next, List.mem_append_left _ member, follows⟩
              | obtain ⟨next, member, follows⟩ := ih (paths := paths / 2) known reads rightEval
                exact ⟨next, List.mem_append_right _ member, follows⟩
      | _ => exact compare evaluated (by simp) (by simp)
    | _ => simpa only [assume] using same

/-! ## Paths -/

def AllRead (start : Values) (results : List Int) : List Item → List Value → Prop
  | [], [] => True
  | item :: items, v :: rest => Reads start results item v ∧ AllRead start results items rest
  | _, _ => False

theorem AllRead.more : ∀ {items : List Item} {state : List Value} (_ : AllRead start results items state) (more : List Int),
    AllRead start (results ++ more) items state
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, ⟨here, rest⟩, more => ⟨here.more more, rest.more more⟩

theorem AllRead.get : ∀ {items : List Item} {state : List Value} (_ : AllRead start results items state) {i : Nat} {v : Value},
    state[i]? = some v → ∃ item, items[i]? = some item ∧ Reads start results item v
  | [], [], _, _, _, there => by simp at there
  | item :: _, _ :: _, ⟨here, rest⟩, i, v, there => by
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at there; exact ⟨item, rfl, there ▸ here⟩
    | succ i => simpa using rest.get (by simpa using there)

theorem terms_sound {module : Module} {fuel : Nat} : ∀ {arguments : List Term} {s : State} {results : List Int} {state : List Value},
    Facts start results s → Known start results values s.known → arguments.mapM (eval module fuel values) = some state →
      ∃ more, Facts start (results ++ more) (terms s arguments).1 ∧ AllRead start (results ++ more) (terms s arguments).2 state
  | [], s, results, state, known, _, evaluated => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at evaluated
    subst evaluated
    exact ⟨[], by simpa [terms] using known, trivial⟩
  | first :: rest, s, results, state, known, reads, evaluated => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at evaluated
    obtain ⟨head, headEval, tail, tailEval, rfl⟩ := evaluated
    obtain ⟨one, k, h, here⟩ := term_goes known reads headEval
    obtain ⟨two, k, there⟩ := terms_sound k h tailEval
    exact ⟨one ++ two, by simpa [terms] using k, by simpa [terms] using here.more two, by simpa [terms] using there⟩

/-- What the check knows of an exit holds. -/
def Ends (start : Values) (results : List Int) (found : Exit) (exit : Semantics.Exit) : Prop :=
  found.label = exit.label ∧ ∃ more, Facts start (results ++ more) found.state ∧ AllRead start (results ++ more) found.items exit.values

theorem Ends.after {found : Exit} {exit : Semantics.Exit} {more : List Int}
    (h : Ends start (results ++ more) found exit) : Ends start results found exit := by
  obtain ⟨same, rest, k, r⟩ := h
  exact ⟨same, more ++ rest, by simpa using k, by simpa using r⟩

theorem bindItems_sound : ∀ {parameters : List Parameter} {items : List Item} {state : List Value} {opened : Values}
    {known : Bindings}, Known start results values known → AllRead start results items state →
      bindParameters values parameters state = some opened → Known start results opened (bindItems parameters items known)
  | [], [], [], opened, known, reads, _, opening => by
    simp only [bindParameters, Option.some.injEq] at opening
    exact opening ▸ reads
  | [], _, _ :: _, _, _, _, _, opening => by simp [bindParameters] at opening
  | [], _ :: _, [], _, _, _, all, _ => all.elim
  | _ :: _, _, [], _, _, _, _, opening => by simp [bindParameters] at opening
  | _ :: _, [], _ :: _, _, _, _, all, _ => all.elim
  | parameter :: rest, item :: items, v :: state, opened, known, reads, ⟨here, there⟩, opening => by
    simp only [bindParameters, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at opening
    obtain ⟨inner, inside, rfl⟩ := opening
    exact known_insert (bindItems_sound reads there inside) here

theorem bindUnknown_sound : ∀ {parameters : List Parameter} {state : List Value} {opened : Values} {s : State}
    {results : List Int}, Facts start results s → Known start results values s.known →
      bindParameters values parameters state = some opened → Follows start results opened (bindUnknown parameters s)
  | [], [], opened, s, results, known, reads, opening => by
    simp only [bindParameters, Option.some.injEq] at opening
    exact ⟨[], by simpa [bindUnknown] using known, by simpa [bindUnknown, ← opening] using reads⟩
  | [], _ :: _, _, _, _, _, _, opening => by simp [bindParameters] at opening
  | _ :: _, [], _, _, _, _, _, opening => by simp [bindParameters] at opening
  | parameter :: rest, v :: state, opened, s, results, known, reads, opening => by
    simp only [bindParameters, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at opening
    obtain ⟨inner, inside, rfl⟩ := opening
    obtain ⟨more, k, h⟩ := bindUnknown_sound known reads inside
    obtain ⟨last, k, h, here⟩ := unknown_goes v k h
    exact ⟨more ++ last, by simpa [bindUnknown] using k.forget _, by simpa [bindUnknown] using known_insert h here⟩

theorem bindCommon_sound : ∀ {parameters : List Parameter} {state : List Value} {opened : Values} {s : State}
    {results more : List Int} {jumps : List (List Item)} {items : List Item}, Facts start results s →
      Known start results values s.known → items ∈ jumps → AllRead start (results ++ more) items state →
      bindParameters values parameters state = some opened →
      Follows start results opened (bindCommon results.length parameters jumps s)
  | [], [], opened, s, results, more, jumps, items, known, reads, _, _, opening => by
    simp only [bindParameters, Option.some.injEq] at opening
    exact ⟨[], by simpa [bindCommon] using known, by simpa [bindCommon, ← opening] using reads⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, opening => by simp [bindParameters] at opening
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, opening => by simp [bindParameters] at opening
  | _ :: _, _ :: _, _, _, _, _, _, [], _, _, _, all, _ => all.elim
  | parameter :: rest, v :: state, opened, s, results, more, jumps, item :: items, known, reads, member, ⟨here, there⟩, opening => by
    simp only [bindParameters, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at opening
    obtain ⟨inner, inside, rfl⟩ := opening
    obtain ⟨extra, k, h⟩ := bindCommon_sound (jumps := jumps.map List.tail) known reads
      (List.mem_map.mpr ⟨_, member, rfl⟩) there inside
    simp only [bindCommon]
    split
    · next common found =>
      have same : common = item := by
        split at found <;> try (cases found; done)
        rename_i head tail shape
        split at found <;> simp only [reduceCtorEq, Option.some.injEq] at found
        rename_i agree
        subst found
        have inside : some item ∈ jumps.map List.head? := List.mem_map.mpr ⟨_, member, rfl⟩
        rw [shape] at inside
        simp only [Bool.and_eq_true] at agree
        rcases List.mem_cons.mp inside with same | inside
        · exact (Option.some.inj same).symm
        · have := List.all_eq_true.mp agree.2 _ inside
          exact (Option.some.inj (by simpa using this)).symm
      have small : common.form.below results.length = true := by
        split at found <;> try (cases found; done)
        split at found <;> simp only [reduceCtorEq, Option.some.injEq] at found
        rename_i agree
        subst found
        simp only [Bool.and_eq_true] at agree
        exact agree.1
      subst same
      refine ⟨extra, k.forget _, known_insert h (Reads.more ⟨value_before here.number small, here.natural, here.integer⟩ extra)⟩
    · obtain ⟨last, k, h, here⟩ := unknown_goes v k h
      exact ⟨extra ++ last, by simpa using k.forget _, by simpa using known_insert h here⟩

theorem merge_sound {parameters : List Parameter} {state : List Value} {opened : Values} {s : State} {jumps : List Exit}
    {found : Exit} {more : List Int} (known : Facts start results s) (reads : Known start results values s.known)
    (member : found ∈ jumps) (ends : Facts start (results ++ more) found.state)
    (all : AllRead start (results ++ more) found.items state) (opening : bindParameters values parameters state = some opened) :
    Follows start results opened (merge s parameters jumps) := by
  unfold merge
  dsimp only
  rw [← known.fresh]
  refine bindCommon_sound (items := found.items) ⟨rfl, ?_, known.quotients⟩ reads (List.mem_map_of_mem member) all opening
  intro fact here
  rcases List.mem_append.mp here with here | here
  · split at here
    · rename_i first rest
      obtain ⟨inside, kept⟩ := List.mem_filter.mp here
      simp only [Bool.and_eq_true] at kept
      refine holds_before (ends.facts fact ?_) kept.1.1 kept.1.2
      rcases List.mem_cons.mp member with rfl | member
      · exact List.mem_of_mem_take inside
      · exact List.mem_of_mem_take (by simpa using List.all_eq_true.mp kept.2 found member)
    · simp at here
  · exact known.facts fact here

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

theorem foldl_kept {α β : Type} {step : List β → α → List β} (grows : ∀ found a, ∀ b ∈ found, b ∈ step found a) :
    ∀ {list : List α} {found : List β}, ∀ b ∈ found, b ∈ list.foldl step found
  | [], _, _, member => member
  | first :: rest, found, b, member => foldl_kept (list := rest) (found := step found first) grows b (grows _ _ _ member)

theorem foldl_reached {α β : Type} {step : List β → α → List β} (grows : ∀ found a, ∀ b ∈ found, b ∈ step found a)
    {P : β → Prop} {a : α} (reached : ∀ found, ∃ b ∈ step found a, P b) :
    ∀ {list : List α} {found : List β}, a ∈ list → ∃ b ∈ list.foldl step found, P b
  | [], _, member => by simp at member
  | first :: rest, found, member => by
    rcases List.mem_cons.mp member with rfl | member
    · obtain ⟨b, inside, holds⟩ := reached found
      exact ⟨b, foldl_kept (list := rest) grows b inside, holds⟩
    · exact foldl_reached (list := rest) grows reached member

/-- The exits that were found before stay. -/
theorem exits_kept (flow : Flow) : ∀ (paths : Nat) (s : State) (found : List Exit), ∀ exit ∈ found, exit ∈ exits paths s flow found := by
  refine Flow.rec (motive_1 := fun _ => True) (motive_3 := fun _ => True)
    (motive_2 := fun flow => ∀ (paths : Nat) (s : State) (found : List Exit), ∀ exit ∈ found, exit ∈ exits paths s flow found)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ flow
  all_goals try (intros; trivial)
  · intro label arguments _ paths s found exit member
    exact List.mem_cons_of_mem _ member
  · intro condition yes no _ yesKept noKept paths s found exit member
    simp only [exits]
    exact foldl_kept (fun found s => noKept _ s found) _ (foldl_kept (fun found s => yesKept _ s found) _ member)
  · intro symbol value body _ kept paths s found exit member
    exact kept _ _ _ exit member
  · intro label parameters body rest kept _ paths s found exit member
    simp only [exits]
    split
    · exact foldl_kept (fun found s => kept _ _ found) _ (List.mem_append_right _ member)
    · exact kept _ _ _ exit (List.mem_append_right _ member)
  · intro label parameters initial rank body _ _ paths s found exit member
    simp only [exits]
    exact List.mem_append_right _ member

/-- Every way that a piece of the loop body ends is among the exits that the
check inspects, and what the check knows of that exit holds. -/
theorem exits_sound (module : Module) (fuel : Nat) : ∀ (steps : Nat) {values : Values} {results : List Int} {paths : Nat} {s : State}
    {flow : Flow} {before : List Exit} {exit : Semantics.Exit}, Facts start results s → Known start results values s.known →
    execFlow (eval module fuel) steps values flow = some exit → ∃ found ∈ exits paths s flow before, Ends start results found exit
  | 0, _, _, _, _, _, _, _, _, _, ended => by simp [execFlow] at ended
  | steps + 1, values, results, paths, s, flow, before, exit, known, reads, ended => by
    cases flow with
    | jump label arguments =>
      simp only [execFlow, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ended
      obtain ⟨state, evaluated, rfl⟩ := ended
      exact ⟨_, List.mem_cons_self, rfl, terms_sound known reads evaluated⟩
    | branch condition yes no =>
      simp only [execFlow, bind, Option.bind_eq_some_iff] at ended
      obtain ⟨choice, evaluated, ended⟩ := ended
      cases choice <;> simp only [reduceCtorEq] at ended
      rename_i choice
      simp only [exits]
      cases choice <;> simp only [Bool.false_eq_true, ↓reduceIte] at ended
      · obtain ⟨next, member, more, k, h⟩ := assume_sound (paths := paths) known reads evaluated
        refine foldl_reached (fun found s => exits_kept no _ s found) (fun found => ?_) member
        obtain ⟨found, inside, ends⟩ := exits_sound module fuel steps k h ended
        exact ⟨found, inside, ends.after⟩
      · obtain ⟨next, member, more, k, h⟩ := assume_sound (paths := paths) known reads evaluated
        obtain ⟨found, inside, ends⟩ := foldl_reached (list := assume paths s true condition) (found := before)
          (P := fun found => Ends start results found exit) (fun found s => exits_kept yes _ s found) (fun found => by
            obtain ⟨found, inside, ends⟩ := exits_sound module fuel steps k h ended
            exact ⟨found, inside, ends.after⟩) member
        exact ⟨found, foldl_kept (fun found s => exits_kept no _ s found) _ inside, ends⟩
    | letE symbol value body =>
      simp only [execFlow, bind, Option.bind_eq_some_iff] at ended
      obtain ⟨result, evaluated, ended⟩ := ended
      obtain ⟨more, k, h, here⟩ := term_goes known reads evaluated
      obtain ⟨found, member, ends⟩ := exits_sound module fuel steps (paths := paths) (k.forget _) (known_insert h here) ended
      exact ⟨found, by simp only [exits]; exact member, ends.after⟩
    | join label parameters body rest =>
      simp only [execFlow, bind, Option.bind_eq_some_iff] at ended
      obtain ⟨first, arrived, ended⟩ := ended
      obtain ⟨found, member, same, more, k, all⟩ := exits_sound module fuel steps (paths := paths) (before := []) known reads arrived
      simp only [exits, List.partition_eq_filter_filter]
      split at ended
      · next here =>
        simp only [Option.bind_eq_some_iff] at ended
        obtain ⟨opened, opening, ended⟩ := ended
        have joined : found ∈ (exits paths s rest []).filter (·.label == label) :=
          List.mem_filter.mpr ⟨member, by simp [same, here]⟩
        split
        · refine foldl_reached (fun found s => exits_kept body _ _ found) (fun before => ?_) joined
          obtain ⟨last, inside, ends⟩ := exits_sound module fuel steps (k.forget _)
            (bindItems_sound (reads.more more) all opening) ended
          exact ⟨last, inside, ends.after⟩
        · obtain ⟨extra, k, h⟩ := merge_sound known reads joined k all opening
          obtain ⟨last, inside, ends⟩ := exits_sound module fuel steps (paths := paths) k h ended
          exact ⟨last, inside, ends.after⟩
      · next other =>
        simp only [Option.some.injEq] at ended
        subst ended
        have other : found ∈ (exits paths s rest []).filter (not ∘ (·.label == label)) ++ before :=
          List.mem_append_left _ (List.mem_filter.mpr ⟨member, by simp [same, other]⟩)
        refine ⟨found, ?_, same, more, k, all⟩
        split
        · exact foldl_kept (fun found s => exits_kept body _ _ found) _ other
        · exact exits_kept body _ _ _ _ other
    | loop label parameters initial inner body =>
      simp only [execFlow, bind, Option.bind_eq_some_iff] at ended
      obtain ⟨state, _, finished⟩ := ended
      obtain ⟨other, last, opened, opening, ended⟩ := iterate_exit finished
      obtain ⟨more, k, h⟩ := bindUnknown_sound known reads opening
      obtain ⟨found, member, ends⟩ := exits_sound module fuel steps (paths := paths) (before := []) k h ended
      simp only [exits]
      exact ⟨found, List.mem_append_left _ (List.mem_filter.mpr ⟨member, by simp [ends.1, other]⟩), ends.after⟩
end

/-! ## The order of the measures -/

/-- Lexicographic order of lists of natural numbers. An earlier number need not
stay the same. -/
def Smaller : List Nat → List Nat → Prop
  | a :: as, b :: bs => a < b ∨ a ≤ b ∧ Smaller as bs
  | _, _ => False

/-- The order between lists of one length. -/
def Below (a b : List Nat) : Prop := a.length = b.length ∧ Smaller a b

theorem below_acc : ∀ (n : Nat) (l : List Nat), l.length = n → Acc Below l := by
  intro n
  induction n with
  | zero =>
    intro l empty
    refine ⟨_, fun y less => ?_⟩
    rw [List.length_eq_zero_iff.mp empty] at less
    cases y <;> exact less.2.elim
  | succ n ih =>
    intro l long
    cases l with
    | nil => simp at long
    | cons head tail =>
      induction head using Nat.strongRecOn generalizing tail with
      | _ head outer =>
        have size : tail.length = n := by simpa using long
        induction ih tail size with
        | intro tail _ next =>
          refine ⟨_, fun y ⟨same, less⟩ => ?_⟩
          cases y with
          | nil => exact less.elim
          | cons first rest =>
            have short : rest.length = tail.length := by simpa using same
            rcases less with less | ⟨most, less⟩
            · exact outer first less rest (by simp [short, size])
            · rcases Nat.lt_or_eq_of_le most with less' | rfl
              · exact outer first less' rest (by simp [short, size])
              · exact next rest ⟨short, less⟩ (by simp [short, size]) (short.trans size)

theorem below_wellFounded : WellFounded Below := ⟨fun l => below_acc l.length l rfl⟩

/-! ## One repetition -/

section
variable {start : Values} {results : List Int}

/-- The number of a measure. -/
def amount (values : Values) (m : Measure) : Int :=
  m.terms.foldr (fun term rest => rest + term.2 * ((values term.1).map number).getD 0) m.constant

theorem measure_value {values : Values} {read : Nat → Form}
    (reads : ∀ symbol, value start results (read symbol) = some (((values symbol).map number).getD 0)) (m : Measure) :
    value start results (m.form read) = some (amount values m) := by
  obtain ⟨constant, terms⟩ := m
  simp only [Measure.form, amount]
  induction terms with
  | nil => simp [value, termsValue]
  | cons head tail ih => exact value_add ih (value_scale _ (reads head.1))

theorem descends_sound {facts : List Fact} {before after : Values} {from' to' : Measure → Form}
    (hold : ∀ fact ∈ facts, Holds start results fact)
    (old : ∀ m, value start results (from' m) = some (amount before m))
    (new : ∀ m, value start results (to' m) = some (amount after m)) :
    ∀ {rank : List Measure}, descends (.of facts) from' to' rank = true →
      Smaller (rank.map fun m => (amount after m + 1).toNat) (rank.map fun m => (amount before m + 1).toNat)
  | [], proof => by simp [descends] at proof
  | m :: rest, proof => by
    have by' : ∀ {goal : Form} {x : Int}, value start results goal = some x → proves (.of facts) goal = true → 0 ≤ x :=
      fun here proof => least_value here (proves_sound hold ⟨_, here⟩ proof)
    simp only [descends, Bool.or_eq_true, Bool.and_eq_true] at proof
    simp only [List.map_cons, Smaller]
    rcases proof with ⟨less, least⟩ | ⟨most, rest'⟩
    · have := by' (value_plus _ (value_sub (old m) (new m))) less
      have := by' (old m) least
      exact .inl (by omega)
    · refine .inr ⟨?_, descends_sound hold old new rest'⟩
      rcases most with most | most
      · have := by' (value_sub (old m) (new m)) most
        omega
      · have := by' (value_plus _ (value_scale _ (new m))) most
        omega
end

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

theorem bind_length {values : Values} : ∀ {parameters : List Parameter} {state : List Value} {opened : Values},
    bindParameters values parameters state = some opened → state.length = parameters.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, opening => by simp [bindParameters] at opening
  | _ :: _, [], _, opening => by simp [bindParameters] at opening
  | _ :: rest, _ :: state, _, opening => by
    simp only [bindParameters, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at opening
    obtain ⟨inner, inside, _⟩ := opening
    simpa using bind_length inside

/-- The variables have values of their integer types. -/
def Typed (values : Values) (variables : List Parameter) : Prop :=
  ∀ parameter ∈ variables, ∃ v, values parameter.symbol = some v ∧
    (parameter.result.type = .pure .nat → ∃ n, v = .natural n) ∧ (parameter.result.type = .pure .int → ∃ n, v = .integer n)

/-- The item of a parameter at the header. -/
theorem header_item {symbol : Nat} {item : Item} : ∀ {parameters : List Parameter}, (header parameters).known[symbol]? = some item →
    ∃ parameter ∈ parameters, parameter.symbol = symbol ∧ item = {
      form := .atom (.header parameter.symbol)
      natural := if parameter.result.type = .pure .nat then some true
        else if parameter.result.type = .pure .int then some false else none }
  | [], found => by simp [header] at found
  | first :: rest, found => by
    simp only [header, List.foldr_cons, Std.TreeMap.getElem?_insert] at found
    split at found
    · next same => exact ⟨first, List.mem_cons_self, by simpa using same, by simpa using found.symm⟩
    · obtain ⟨parameter, member, rest⟩ := header_item (parameters := rest) found
      exact ⟨parameter, List.mem_cons_of_mem _ member, rest⟩

theorem header_sound {opened : Values} {variables : List Parameter} (reads : Typed opened variables) :
    Facts opened [] (header variables) ∧ Known opened [] opened (header variables).known := by
  refine ⟨⟨rfl, ?_, by simp [header]⟩, ?_⟩
  · intro fact member
    simp only [header, List.mem_map, List.mem_filter] at member
    obtain ⟨parameter, ⟨member, kind⟩, rfl⟩ := member
    obtain ⟨v, reading, natural, _⟩ := reads parameter member
    obtain ⟨n, rfl⟩ := natural (by simpa using kind)
    exact holds_none (value_atom (x := (n : Int)) (by simp [atomValue, reading, number])) (by omega)
  · intro symbol v reading
    split
    · next item found =>
      obtain ⟨parameter, member, rfl, rfl⟩ := header_item found
      obtain ⟨w, there, natural, integer⟩ := reads parameter member
      rw [reading, Option.some.injEq] at there
      subst there
      refine ⟨value_atom (by simp [atomValue, reading]), fun kind => ?_, fun kind => ?_⟩
      · dsimp only at kind
        split at kind
        · next h => exact natural h
        · split at kind <;> simp at kind
      · dsimp only at kind
        split at kind
        · simp at kind
        · split at kind
          · next h => exact integer h
          · simp at kind
    · exact reading

/-- What the loop makes smaller. -/
def remaining (rank : List Measure) (values : Values) (parameters : List Parameter) (state : List Value) : List Nat :=
  rank.map fun m => (amount ((bindParameters values parameters state).getD values) m + 1).toNat

/-- One accepted repetition: the next state is closer to the end. -/
theorem repeat_decreases {module : Module} {fuel steps label : Nat} {values opened : Values} {rank : List Measure}
    {parameters : List Parameter} {body : Flow} {state : List Value} {exit : Semantics.Exit}
    {ctx : List Parameter} (accepted : repeats rank label ctx parameters body = true)
    (opening : bindParameters values parameters state = some opened) (typed : Typed opened (parameters ++ ctx))
    (ended : execFlow (eval module fuel) steps opened body = some exit) (again : exit.label = label)
    {next : Values} (following : bindParameters values parameters exit.values = some next) :
    Below (remaining rank values parameters exit.values) (remaining rank values parameters state) := by
  obtain ⟨known, reads⟩ := header_sound (variables := variables ctx parameters body) fun parameter member =>
    typed parameter (by
      simp only [variables, List.mem_append, List.mem_filter] at member ⊢
      exact member.imp_right And.left)
  unfold repeats at accepted
  obtain ⟨⟨paths, focus⟩, _, accepted⟩ := List.any_eq_true.mp accepted
  have focused : Facts opened [] { header (variables ctx parameters body) with focus } :=
    ⟨known.fresh, known.facts, known.quotients⟩
  obtain ⟨found, member, same, more, k, all⟩ := exits_sound module fuel steps (paths := paths) (before := []) focused reads ended
  have proof := List.all_eq_true.mp accepted found member
  simp only [same, again, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at proof
  replace proof := proof.2
  unfold advances at proof
  simp only [Bool.or_eq_true] at proof
  replace proof := proof.resolve_right (no_contradiction k.facts)
  refine ⟨by simp [remaining], ?_⟩
  simp only [remaining, opening, following, Option.getD_some]
  refine descends_sound (start := opened) k.facts (fun m => measure_value (fun symbol => value_atom rfl) m)
    (fun m => measure_value (fun symbol => ?_) m) proof
  unfold carried
  split
  · next item there =>
    have inside : parameters.findIdx (·.symbol == symbol) < parameters.length := by
      have length : ∀ {items : List Item} {state : List Value} {results : List Int}, AllRead opened results items state →
          items.length = state.length := by
        intro items
        induction items with
        | nil => intro state _ h; cases state <;> first | rfl | exact h.elim
        | cons _ _ ih => intro state _ h; cases state with
          | nil => exact h.elim
          | cons _ _ => simp [ih h.2]
      rw [← bind_length following, ← length all]
      exact (List.getElem?_eq_some_iff.mp there).1
    obtain ⟨reading, _⟩ := bind_position following (List.getElem?_eq_getElem inside)
    obtain ⟨v, here⟩ : ∃ v, exit.values[parameters.findIdx (·.symbol == symbol)]? = some v :=
      ⟨_, List.getElem?_eq_getElem (bind_length following ▸ inside)⟩
    obtain ⟨other, found, read⟩ := all.get here
    rw [there, Option.some.injEq] at found
    subst found
    rw [reading, here]
    exact read.number
  · next absent =>
    have outside : ∀ parameter ∈ parameters, parameter.symbol ≠ symbol := by
      intro parameter inside same
      have small : parameters.findIdx (·.symbol == symbol) < parameters.length :=
        List.findIdx_lt_length_of_exists ⟨parameter, inside, by simp [same]⟩
      obtain ⟨v, here⟩ : ∃ v, exit.values[parameters.findIdx (·.symbol == symbol)]? = some v :=
        ⟨_, List.getElem?_eq_getElem (bind_length following ▸ small)⟩
      obtain ⟨item, there, _⟩ := all.get here
      rw [absent] at there
      cases there
    refine value_atom ?_
    simp only [atomValue, bind_outside following outside, bind_outside opening outside]

end VastitasOracle.Termination
