import VastitasKernel.IndexedValidity

set_option autoImplicit false

/-! **Class ranks under insertion (#770).** The table of class ranks
(`Indexed.classRanks`) is unchanged by entries that are no classifications.

`classRanks` starts from an empty table and runs a pass over the environment
until a pass adds no rank. A pass skips every entry that is not a
classification, so inserted entries of another kind change no pass. They do
change the fuel, which is the length of the environment. More fuel changes
nothing: a pass that adds no rank ends the loop, every other pass ranks one
more classification entry (`rankPass_eq_or_pending`), and the environment has
no more classification entries than entries. So the loop ends within the
length of the environment, and it ends in the same table with any larger fuel
(`rankLoop_stable`).

- `classRanks_insert_nonclassification`: `pre ++ extra ++ post` and
  `pre ++ post` have the same table, when no entry of `extra` is a
  classification. The tables are equal lists, not only equal as functions, and
  no hypothesis on ids is needed;
- `classRanks_append_nonclassification`: the same at the end of an
  environment.

`rankPass` and `rankLoop` of the kernel are private. This module states their
equations with definitions of its own, and `classRanks_eq` proves, by the
defining equations, that the kernel's `classRanks` is the loop below. If the
kernel's passes change, that proof fails. `EnvironmentWeakening` applies the
theorems to whole environments. -/
namespace VastitasOracle.ClassRanks

open VastitasKernel VastitasKernel.Indexed

/-- A classification: the only declaration that has a class rank. -/
def ClassificationDeclaration : Declaration → Prop
  | .classification .. => True
  | _ => False

/-- The executable test of `ClassificationDeclaration`. -/
def isClassification : Declaration → Bool
  | .classification .. => true
  | _ => false

theorem isClassification_iff (declaration : Declaration) :
    isClassification declaration = true ↔ ClassificationDeclaration declaration := by
  cases declaration <;> simp [isClassification, ClassificationDeclaration]

/-! ## The rank passes of the kernel -/

/-- The ranks that a pass knows. -/
abbrev Ranks := Std.HashMap DeclId Nat

/-- One entry of a pass: a classification without a rank gets one when all its
parents have one. -/
def rankStep (known : Ranks) (entry : Entry) : Ranks :=
  if known.contains entry.id then known else
  match entry.declaration with
  | .classification parents _ =>
    match parents.mapM (fun id => known[id]?) with
    | some levels => known.insert entry.id (1 + levels.foldl max 0)
    | none => known
  | _ => known

/-- One pass over the environment. -/
def rankPass (env : Environment) (ranks : Ranks) : Ranks := env.foldl rankStep ranks

/-- Passes until one adds no rank, or until the fuel ends. -/
def rankLoop (env : Environment) : Nat → Ranks → Ranks
  | 0, known => known
  | fuel + 1, known =>
    if (rankPass env known).size = known.size then known else rankLoop env fuel (rankPass env known)

/-- **The kernel's table is this loop**, with the length of the environment as
fuel. -/
theorem classRanks_eq (env : Environment) : classRanks env = (rankLoop env env.length {}).toList := by
  unfold classRanks
  congr 1
  generalize env.length = fuel
  generalize ({} : Ranks) = known
  induction fuel generalizing known with
  | zero => rfl
  | succ fuel ih =>
    show (if (rankPass env known).size = known.size then known else _) = _
    rw [rankLoop]
    split
    · rfl
    · exact ih _

/-! ## A pass skips the entries that are no classifications -/

theorem rankStep_nonclassification (known : Ranks) {entry : Entry}
    (other : ¬ ClassificationDeclaration entry.declaration) : rankStep known entry = known := by
  unfold rankStep
  split
  · rfl
  · cases h : entry.declaration <;> first | rfl | exact absurd (by rw [h]; exact trivial) other

theorem foldl_nonclassification {extra : List Entry}
    (other : ∀ entry ∈ extra, ¬ ClassificationDeclaration entry.declaration) (known : Ranks) :
    extra.foldl rankStep known = known := by
  induction extra with
  | nil => rfl
  | cons entry extra ih =>
    rw [List.foldl_cons, rankStep_nonclassification known (other entry (by simp))]
    exact ih fun entry' member => other entry' (by simp [member])

theorem rankPass_insert {pre extra post : Environment}
    (other : ∀ entry ∈ extra, ¬ ClassificationDeclaration entry.declaration) :
    rankPass (pre ++ extra ++ post) = rankPass (pre ++ post) := by
  funext known
  simp only [rankPass, List.foldl_append, foldl_nonclassification other]

theorem rankLoop_congr {first second : Environment} (same : rankPass first = rankPass second) (fuel : Nat)
    (known : Ranks) : rankLoop first fuel known = rankLoop second fuel known := by
  induction fuel generalizing known with
  | zero => rfl
  | succ fuel ih => simp only [rankLoop, same, ih]

/-! ## The fuel suffices -/

/-- The number of classification entries without a rank. -/
def pending (env : Environment) (known : Ranks) : Nat :=
  env.countP fun entry => isClassification entry.declaration && !known.contains entry.id

theorem countP_lt {α : Type} {p q : α → Bool} {l : List α} (weaker : ∀ a, p a = true → q a = true) {a : α}
    (member : a ∈ l) (holds : q a = true) (fails : p a = false) : l.countP p < l.countP q := by
  induction l with
  | nil => cases member
  | cons b l ih =>
    have le : l.countP p ≤ l.countP q := List.countP_mono_left fun a _ => weaker a
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp member with rfl | member
    · simp only [holds, fails, ite_true, Bool.false_eq_true, ite_false]
      omega
    · have lt := ih member
      cases h : p b
      · simp only [Bool.false_eq_true, ite_false]
        split <;> omega
      · simp only [weaker b h, ite_true]
        omega

/-- A new rank leaves one classification entry less without a rank. -/
theorem pending_insert {env : Environment} {known : Ranks} {entry : Entry} (member : entry ∈ env)
    (classification : isClassification entry.declaration = true) (unranked : known.contains entry.id = false)
    (rank : Nat) : pending env (known.insert entry.id rank) < pending env known := by
  apply countP_lt (a := entry) _ member
  · simp [classification, unranked]
  · simp
  · intro other
    simp only [Std.HashMap.contains_insert, Bool.not_or, Bool.and_eq_true]
    exact fun h => ⟨h.1, h.2.2⟩

theorem rankStep_eq_or_pending {env : Environment} (known : Ranks) {entry : Entry} (member : entry ∈ env) :
    rankStep known entry = known ∨ pending env (rankStep known entry) < pending env known := by
  unfold rankStep
  split
  · exact .inl rfl
  · rename_i unranked
    cases h : entry.declaration with
    | classification parents implementations =>
      dsimp only
      split
      · exact .inr (pending_insert member (by rw [h]; rfl) (by simpa using unranked) _)
      · exact .inl rfl
    | _ => exact .inl rfl

/-- A pass that changes the table ranks at least one more classification
entry. -/
theorem foldl_eq_or_pending {env : Environment} (part : List Entry) (sub : ∀ entry ∈ part, entry ∈ env)
    (known : Ranks) :
    part.foldl rankStep known = known ∨ pending env (part.foldl rankStep known) < pending env known := by
  induction part generalizing known with
  | nil => exact .inl rfl
  | cons entry part ih =>
    rw [List.foldl_cons]
    have rest := ih (fun entry' member => sub entry' (by simp [member])) (rankStep known entry)
    rcases rankStep_eq_or_pending known (sub entry (by simp)) with same | less
    · rw [same] at rest ⊢
      exact rest
    · rcases rest with same | less'
      · rw [same]
        exact .inr less
      · exact .inr (Nat.lt_trans less' less)

theorem rankPass_eq_or_pending (env : Environment) (known : Ranks) :
    rankPass env known = known ∨ pending env (rankPass env known) < pending env known :=
  foldl_eq_or_pending env (fun _ member => member) known

/-- **More fuel changes nothing.** With at least as much fuel as there are
classification entries without a rank, the loop ends in the table that any
larger fuel gives. -/
theorem rankLoop_stable (env : Environment) (more : Nat) {fuel : Nat} {known : Ranks}
    (enough : pending env known ≤ fuel) : rankLoop env (fuel + more) known = rankLoop env fuel known := by
  induction fuel generalizing known with
  | zero =>
    have same : rankPass env known = known := by
      rcases rankPass_eq_or_pending env known with same | less
      · exact same
      · omega
    cases more with
    | zero => rfl
    | succ more => rw [Nat.zero_add, rankLoop, rankLoop, same, ite_eq_left rfl]
  | succ fuel ih =>
    rw [Nat.succ_add, rankLoop, rankLoop]
    split
    · rfl
    · rename_i grows
      refine ih ?_
      rcases rankPass_eq_or_pending env known with same | less
      · exact absurd (by rw [same]) grows
      · omega

/-! ## Class ranks under insertion -/

/-- **The class ranks do not depend on entries that are no classifications
(#770).** Entries that are no classifications, valid or not, inserted at any
position of an environment leave its table of class ranks unchanged. No
hypothesis on ids is needed. -/
theorem classRanks_insert_nonclassification {pre extra post : Environment}
    (other : ∀ entry ∈ extra, ¬ ClassificationDeclaration entry.declaration) :
    classRanks (pre ++ extra ++ post) = classRanks (pre ++ post) := by
  have length : (pre ++ extra ++ post).length = (pre ++ post).length + extra.length := by
    simp only [List.length_append]
    omega
  rw [classRanks_eq, classRanks_eq, rankLoop_congr (rankPass_insert other), length,
    rankLoop_stable (pre ++ post) extra.length List.countP_le_length]

/-- The same at the end of an environment. -/
theorem classRanks_append_nonclassification {env extra : Environment}
    (other : ∀ entry ∈ extra, ¬ ClassificationDeclaration entry.declaration) :
    classRanks (env ++ extra) = classRanks env := by
  have := classRanks_insert_nonclassification (pre := env) (post := []) other
  simpa using this

end VastitasOracle.ClassRanks
