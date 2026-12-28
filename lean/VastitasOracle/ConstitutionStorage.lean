import VastitasOracle.Constitution
import VastitasOracle.StorageDependencies
import VastitasOracle.StorageCodegen

set_option autoImplicit false

/-! # MS_fin (#763)

The proof of `MSFin` from `VastitasOracle.Constitution`. Every checked
storage plan is memory safe:
- Every state that the plan checker visits is audited, so active loans with
  a writer are byte-disjoint and reading loans see initialized bytes
  (`visits_safe`).
- Along every path, owners are linear (`owners_linear`). Only `allocate` and
  the target of `move` create an owner, and only `drop` and the source of
  `move` end one. Every other action keeps the owner of every allocation,
  including the compound diagonal pair. Each accepted action conserves the
  owners it creates and ends (`action_step`). A path, as the checker runs it,
  steps through accepted actions and hops over the start of a `no` arm and
  over each join, which keep the owners of either arm (`join_counts`).
  Fresh names are never reused, so a name that is ended is never live again.

Published storage modules with steps release their arena and refine the
source's call trace and exit (`StageValidation.published_validated`). Modules
without steps exit immediately with the source's value. -/
namespace VastitasOracle.Constitution
open VastitasKernel VastitasKernel.Storage

/-- The owners of a state's live allocations. -/
def owners (state : State) : List Symbol := state.allocations.map (·.owner)

private theorem markWritten_owners (s : State) (a : Nat) (l : Layout) : owners (s.markWritten a l) = owners s := by
  simp only [owners, State.markWritten, List.map_map]
  congr 1
  funext x
  simp only [Function.comp]
  split <;> rfl

private theorem borrow_allocations {s t : State} {name source layout access}
    (h : borrowTransition s name source layout access = .ok t) : t.allocations = s.allocations := by
  unfold borrowTransition at h
  simp only [Bind.bind, Except.bind] at h
  repeat' (split at h <;> try simp_all only [reduceCtorEq])
  all_goals try contradiction
  all_goals have same := Except.ok.inj h
  all_goals subst t
  all_goals rfl

private theorem release_allocations {s t : State} {name}
    (h : releaseTransition s name = .ok t) : t.allocations = s.allocations := by
  unfold releaseTransition at h
  simp only [Bind.bind, Except.bind] at h
  repeat' (split at h <;> try simp_all only [reduceCtorEq])
  all_goals try contradiction
  all_goals have same := Except.ok.inj h
  all_goals subst t
  all_goals rfl

private theorem audited_ok {r : Except Error State} {t : State} (h : auditedTransition r = .ok t) : r = .ok t := by
  unfold auditedTransition at h
  cases r with
  | error e => simp [Bind.bind, Except.bind] at h
  | ok s =>
    simp only [Bind.bind, Except.bind] at h
    split at h
    · contradiction
    · split at h
      · exact congrArg Except.ok (Except.ok.inj h)
      · contradiction

private theorem expansion_owners {s t : State} {req : DiagonalPair} (h : diagonalPairExpansion s req = .ok t) :
    owners t = owners s := by
  unfold diagonalPairExpansion at h
  simp only [Bind.bind, Except.bind] at h
  repeat' (split at h <;> try simp_all only [reduceCtorEq])
  all_goals try contradiction
  rename_i _ _ _ _ _ _ _ _ w hw _ o _ _ wd hwd _ r hr _ rd hrd _ _ _ _ _ tr htr _ g _ _ out hout _ ret hret
  have e1 := borrow_allocations (audited_ok hw)
  have e2 := Except.ok.inj (audited_ok hwd)
  have e3 := release_allocations (audited_ok hr)
  have e4 := borrow_allocations (audited_ok hrd)
  have e5 := borrow_allocations (audited_ok htr)
  have e6 := Except.ok.inj (audited_ok hout)
  have e7 := release_allocations (audited_ok hret)
  have e8 := release_allocations (audited_ok h)
  subst e2 e6
  simp only [owners] at *
  rw [e8, e7, ← owners, markWritten_owners, owners, e5, e4, e3, ← owners, markWritten_owners, owners, e1]

private theorem pair_owners {s t : State} {req : DiagonalPair} (h : diagonalPairTransition s req = .ok t) :
    owners t = owners s := by
  unfold diagonalPairTransition at h
  simp only [Bind.bind, Except.bind] at h
  repeat' (split at h <;> try simp_all only [reduceCtorEq])
  all_goals try contradiction
  all_goals have same := Except.ok.inj h
  all_goals subst t
  all_goals exact expansion_owners (by assumption)

/-! ## List counting -/

private theorem countP_unique {α : Type} {p : α → Bool} {l : List α} (one : l.countP p = 1)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (pa : p a = true) (pb : p b = true) : a = b := by
  induction l with
  | nil => cases ha
  | cons c rest ih =>
    rw [List.countP_cons] at one
    by_cases pc : p c = true
    · simp only [pc, ite_true] at one
      have none : rest.countP p = 0 := by omega
      have outside : ∀ x ∈ rest, p x = false := by
        intro x hx; exact Bool.eq_false_iff.mpr (List.countP_eq_zero.mp none x hx)
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · simp [outside b hb'] at pb
      · simp [outside a ha'] at pa
    · simp only [pc, Bool.false_eq_true, ite_false, Nat.add_zero] at one
      have notc : ∀ x, p x = true → x ≠ c := fun x px eq => pc (eq ▸ px)
      exact ih one ((List.mem_cons.mp ha).resolve_left (notc a pa)) ((List.mem_cons.mp hb).resolve_left (notc b pb))

private theorem countP_split {α : Type} (l : List α) (p q : α → Bool) :
    l.countP p = l.countP (fun x => q x && p x) + l.countP (fun x => !q x && p x) := by
  induction l with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.countP_cons, ih]
    cases q c <;> cases p c <;> simp <;> omega

/-- Removing the single element `A` with its key from the count of `P`. -/
private theorem countP_without {α : Type} {l : List α} (key : α → Nat) {A : α} (member : A ∈ l)
    (unique : l.countP (fun x => key x == key A) = 1) (P : α → Bool) :
    l.countP (fun x => key x != key A && P x) + (if P A then 1 else 0) = l.countP P := by
  have same : l.countP (fun x => (key x == key A) && P x) = if P A then 1 else 0 := by
    have eq : ∀ x ∈ l, ((key x == key A) && P x) = ((key x == key A) && P A) := by
      intro x hx
      cases hk : (key x == key A)
      · rfl
      · simp only [Bool.true_and]
        rw [countP_unique unique hx member hk (by simp)]
    rw [List.countP_congr (fun x hx => by rw [eq x hx])]
    cases hP : P A
    · simp
    · simpa using unique
  rw [countP_split l P (fun x => key x == key A), same]
  have bang : ∀ x, (!(key x == key A) && P x) = (key x != key A && P x) := by intro x; simp [bne]
  simp only [bang]
  omega

/-- Only `A` has its key, so the count of `key = key A ∧ P` is `P A`. -/
private theorem countP_only {α : Type} {l : List α} (key : α → Nat) {A : α} (member : A ∈ l)
    (unique : l.countP (fun x => key x == key A) = 1) (P : α → Bool) :
    l.countP (fun x => (key x == key A) && P x) = if P A then 1 else 0 := by
  have eq : ∀ x ∈ l, ((key x == key A) && P x) = ((key x == key A) && P A) := by
    intro x hx
    cases hk : (key x == key A)
    · rfl
    · simp only [Bool.true_and]
      rw [countP_unique unique hx member hk (by simp)]
  rw [List.countP_congr (fun x hx => by rw [eq x hx])]
  cases hP : P A
  · simp
  · simpa using unique

private theorem count_owners (l : List Allocation) (n : Symbol) :
    (l.map (·.owner)).count n = l.countP (fun x => x.owner == n) := by
  rw [List.count_eq_countP, List.countP_map]
  rfl

/-! ## Audit facts -/

private theorem audit_allocation {s : State} (audited : auditState s = true) {A : Allocation}
    (member : A ∈ s.allocations) :
    A.owner ∈ s.used ∧ s.allocations.countP (fun x => x.identity == A.identity) = 1 ∧
      s.allocations.countP (fun x => x.owner == A.owner) = 1 := by
  simp only [auditState, Bool.and_eq_true, List.all_eq_true] at audited
  have h := audited.1.1.2 A member
  simp only [beq_iff_eq, List.contains_iff_mem] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.2, h.1.2⟩

private theorem owners_used {s : State} (audited : auditState s = true) {n : Symbol} (member : n ∈ owners s) :
    n ∈ s.used := by
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp member
  exact (audit_allocation audited hA).1

private theorem owners_count {s : State} (audited : auditState s = true) (n : Symbol) : (owners s).count n ≤ 1 := by
  rw [owners, count_owners]
  by_cases present : ∃ A ∈ s.allocations, A.owner = n
  · obtain ⟨A, hA, rfl⟩ := present
    exact Nat.le_of_eq (audit_allocation audited hA).2.2
  · have zero : s.allocations.countP (fun x => x.owner == n) = 0 :=
      List.countP_eq_zero.mpr fun A hA h => present ⟨A, hA, by simpa using h⟩
    omega

private theorem owned_member {s : State} {name : Symbol} {A : Allocation} (h : owned s name = .ok A) :
    A ∈ s.allocations ∧ A.owner = name := by
  unfold owned State.owner? at h
  split at h
  · rename_i found
    cases h
    exact ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩
  · contradiction

private theorem fresh_not_used {s : State} {name : Symbol} (h : freshName s name = .ok ()) : name ∉ s.used := by
  unfold freshName State.fresh at h
  split at h
  · rename_i ok; simpa using ok
  · contradiction

/-! ## Allocate, move and drop -/

private theorem allocate_shape {s t : State} {owner : Symbol} {scalar elements}
    (h : executeAction s (.allocate owner scalar elements) = .ok t) :
    owner ∉ s.used ∧ t.used = owner :: s.used ∧ owners t = owner :: owners s := by
  simp only [executeAction, Bind.bind, Except.bind] at h
  repeat' (split at h <;> try simp_all only [reduceCtorEq])
  all_goals try contradiction
  all_goals have same := Except.ok.inj h
  all_goals subst t
  all_goals exact ⟨fresh_not_used (by assumption), rfl, rfl⟩

private theorem move_shape {s t : State} {source target : Symbol}
    (h : executeAction s (.move source target) = .ok t) :
    target ∉ s.used ∧ t.used = target :: s.used ∧ ∃ A ∈ s.allocations, A.owner = source ∧
      t.allocations = s.allocations.map fun c =>
        if c.identity == A.identity then { c with owner := target } else c := by
  simp only [executeAction, Bind.bind, Except.bind] at h
  repeat' (split at h <;> try simp_all only [reduceCtorEq])
  all_goals try contradiction
  all_goals have same := Except.ok.inj h
  all_goals subst t
  all_goals rename_i fresh _ A found _
  all_goals exact ⟨fresh_not_used fresh, rfl, A, (owned_member found).1, (owned_member found).2, rfl⟩

private theorem drop_shape {s t : State} {owner : Symbol}
    (h : executeAction s (.drop owner) = .ok t) :
    t.used = s.used ∧ ∃ A ∈ s.allocations, A.owner = owner ∧
      t.allocations = s.allocations.filter (·.identity != A.identity) := by
  simp only [executeAction, Bind.bind, Except.bind] at h
  repeat' (split at h <;> try simp_all only [reduceCtorEq])
  all_goals try contradiction
  all_goals have same := Except.ok.inj h
  all_goals subst t
  all_goals rename_i _ A found _
  all_goals exact ⟨rfl, A, (owned_member found).1, (owned_member found).2, rfl⟩

private theorem borrow_owner {s t : State} {name o : Symbol} {layout access}
    (h : borrowTransition s name (.owner o) layout access = .ok t) : o ∈ owners s := by
  cases ho : owned s o with
  | ok A => exact List.mem_map.mpr ⟨A, (owned_member ho).1, (owned_member ho).2⟩
  | error e =>
    unfold borrowTransition at h
    simp only [Bind.bind, Except.bind, ho] at h
    repeat' (split at h <;> try simp_all only [reduceCtorEq])
    all_goals contradiction

private theorem cell_owners {s t : State} {name access scalar}
    (h : cellTransition s name access scalar = .ok t) : owners t = owners s := by
  cases access <;> simp only [cellTransition, CellAccess.reads, Bind.bind, Except.bind] at h
  all_goals repeat' (split at h <;> try simp_all only [reduceCtorEq])
  all_goals try contradiction
  all_goals have same := Except.ok.inj h
  all_goals subst t
  all_goals first | rfl | exact markWritten_owners _ _ _

private theorem kept_owners {s t : State} {a : Action} (h : executeAction s a = .ok t)
    (hc : creates a = []) (he : ends a = []) : owners t = owners s := by
  cases a <;> simp only [creates, ends, List.cons_ne_nil] at hc he
  all_goals simp only [executeAction, Bind.bind, Except.bind] at h
  all_goals repeat' (split at h <;> try simp_all only [reduceCtorEq])
  all_goals try contradiction
  all_goals try (have same := Except.ok.inj h; subst t)
  all_goals first
    | rfl
    | exact markWritten_owners _ _ _
    | simp only [owners, borrow_allocations h]
    | simp only [owners, release_allocations h]
    | exact cell_owners h
    | exact pair_owners h

private theorem owner_mem {s : State} {A : Allocation} (member : A ∈ s.allocations) : A.owner ∈ owners s :=
  List.mem_map_of_mem member

private theorem move_count {l : List Allocation} {A : Allocation} (member : A ∈ l)
    (unique : l.countP (fun x => x.identity == A.identity) = 1) (tgt n : Symbol) :
    ((l.map fun c => if c.identity == A.identity then { c with owner := tgt } else c).map (·.owner)).count n +
        (if A.owner == n then 1 else 0) =
      (l.map (·.owner)).count n + (if tgt == n then 1 else 0) := by
  rw [List.map_map, List.count_eq_countP, List.countP_map, List.count_eq_countP, List.countP_map]
  have e1 : l.countP ((fun x => x == n) ∘ ((·.owner) ∘ fun c =>
        if c.identity == A.identity then { c with owner := tgt } else c)) =
      l.countP (fun c => (c.identity == A.identity) && (tgt == n)) +
        l.countP (fun c => c.identity != A.identity && c.owner == n) := by
    rw [countP_split l _ (fun c => c.identity == A.identity)]
    congr 1 <;> apply List.countP_congr <;> intro c _ <;>
      by_cases hc : c.identity == A.identity <;> simp [hc, Function.comp, bne]
  have e2 := countP_only (·.identity) member unique (fun _ => tgt == n)
  have e3 := countP_without (·.identity) member unique (fun c => c.owner == n)
  have e4 : l.countP ((fun x => x == n) ∘ (·.owner)) = l.countP (fun c => c.owner == n) := rfl
  rw [e1, e4, ← e3, e2]
  omega

private theorem drop_count {l : List Allocation} {A : Allocation} (member : A ∈ l)
    (unique : l.countP (fun x => x.identity == A.identity) = 1) (n : Symbol) :
    ((l.filter (·.identity != A.identity)).map (·.owner)).count n + (if A.owner == n then 1 else 0) =
      (l.map (·.owner)).count n := by
  rw [List.count_eq_countP, List.countP_map, List.countP_filter, List.count_eq_countP, List.countP_map]
  have e3 := countP_without (·.identity) member unique (fun c => c.owner == n)
  have e4 : l.countP ((fun x => x == n) ∘ (·.owner)) = l.countP (fun c => c.owner == n) := rfl
  have e5 : l.countP (fun a => ((fun x => x == n) ∘ (·.owner)) a && a.identity != A.identity) =
      l.countP (fun c => c.identity != A.identity && c.owner == n) := by
    apply List.countP_congr; intro c _; simp [Function.comp, Bool.and_comm]
  rw [e4, e5, ← e3]

/-- The effect of one accepted action on owners and names. -/
structure Step (s t : State) (a : Action) : Prop where
  conserve : ∀ n, (owners t).count n + (ends a).count n = (owners s).count n + (creates a).count n
  fresh : ∀ c ∈ creates a, c ∉ s.used
  live : ∀ o ∈ uses a, o ∈ owners s
  used : ∀ n ∈ s.used, n ∈ t.used
  recorded : ∀ c ∈ creates a, c ∈ t.used
  single : (creates a).length ≤ 1

/-- Every accepted action conserves owners, creates fresh names and uses live owners. -/
theorem action_step {s t : State} {a : Action} (h : checkAction s a = .ok t) : Step s t a := by
  obtain ⟨audited, executed, _⟩ := checkAction_eq_ok.mp h
  have used : ∀ n ∈ s.used, n ∈ t.used := fun _ m => StorageDependencies.action_used_mono h m
  cases a with
  | allocate o scalar elements =>
    obtain ⟨fresh, usedEq, ownersEq⟩ := allocate_shape executed
    refine ⟨fun n => ?_, by simpa [creates] using fresh, by simp [uses], used,
      by simp [creates, usedEq], by simp [creates]⟩
    simp only [ownersEq, ends, creates, List.count_cons, List.count_nil]
    omega
  | move src tgt =>
    obtain ⟨fresh, usedEq, A, member, owner, allocs⟩ := move_shape executed
    have facts := audit_allocation audited member
    refine ⟨fun n => ?_, by simpa [creates] using fresh, ?_, used, by simp [creates, usedEq], by simp [creates]⟩
    · have count := move_count member facts.2.1 tgt n
      simp only [owners, allocs, ends, creates, List.count_cons, List.count_nil, owner] at count ⊢
      omega
    · intro o ho
      simp only [uses, List.mem_singleton] at ho
      subst ho
      rw [← owner]
      exact owner_mem member
  | drop o =>
    obtain ⟨usedEq, A, member, owner, allocs⟩ := drop_shape executed
    have facts := audit_allocation audited member
    refine ⟨fun n => ?_, by simp [creates], ?_, used, by simp [creates], by simp [creates]⟩
    · have count := drop_count member facts.2.1 n
      simp only [owners, allocs, ends, creates, List.count_cons, List.count_nil, owner] at count ⊢
      omega
    · intro o' ho
      simp only [uses, List.mem_singleton] at ho
      subst ho
      rw [← owner]
      exact owner_mem member
  | borrow name source layout access =>
    have same := kept_owners executed rfl rfl
    refine ⟨fun n => (by rw [same]; rfl), (fun _ hc => by cases hc), ?_, used, (fun _ hc => by cases hc),
      Nat.zero_le _⟩
    intro o member
    cases source with
    | owner owner =>
      simp only [uses, List.mem_singleton] at member
      subst member
      exact borrow_owner executed
    | loan _ => cases member
  | _ =>
    have same := kept_owners executed rfl rfl
    exact ⟨fun n => (by rw [same]; rfl), (fun _ hc => by cases hc), (fun _ hc => by cases hc), used,
      (fun _ hc => by cases hc), Nat.zero_le _⟩

/-! ## Branch joins -/

private theorem mapM_map_eq {α β γ ε : Type} {f : α → Except ε β} {g : α → γ} {g' : β → γ}
    (pres : ∀ a b, f a = .ok b → g' b = g a) :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → l'.map g' = l.map g
  | [], l', h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    simp only [Bind.bind, Except.bind] at h
    split at h
    · contradiction
    · rename_i b fb
      split at h
      · contradiction
      · rename_i bs fbs
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp only [List.map_cons, pres a b fb, mapM_map_eq pres fbs]

private theorem join_facts {left right joined : State} (h : join left right = .ok joined) :
    auditState left = true ∧ auditState right = true ∧ owners joined = owners left ∧
      left.allocations.length = right.allocations.length ∧
      (∀ a ∈ left.allocations, a.owner ∈ owners right) ∧
      (∀ n ∈ left.used, n ∈ joined.used) ∧ (∀ n ∈ right.used, n ∈ joined.used) := by
  unfold join at h
  simp only [Bind.bind, Except.bind] at h
  repeat' (split at h <;> try simp_all only [reduceCtorEq])
  all_goals try contradiction
  all_goals have same := Except.ok.inj h
  all_goals subst joined
  all_goals rename_i audits _ shape _ allocs mapped _ _
  all_goals simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at audits shape
  all_goals refine ⟨audits.1, audits.2, ?_, ?_, ?_, ?_, ?_⟩
  · refine mapM_map_eq (fun a b fb => ?_) mapped
    try simp only at fb
    repeat' (split at fb <;> try simp_all only [reduceCtorEq])
    all_goals try contradiction
    all_goals (have e := Except.ok.inj fb; subst e; rfl)
  · simpa using shape.1.1
  · intro a ha
    obtain ⟨_, _, fb⟩ := Support.mapM_ok_of_mem mapped a ha
    try simp only at fb
    split at fb
    · rename_i b hb
      split at fb
      · split at fb <;> contradiction
      · rename_i cond
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at cond
        rw [cond.1.1]
        exact owner_mem (List.mem_of_find?_eq_some hb)
    · contradiction
  · intro n hn
    exact List.mem_append_left _ hn
  · intro n hn
    by_cases hl : n ∈ left.used
    · exact List.mem_append_left _ hl
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hn, by simpa using hl⟩)

private theorem owners_nodup {s : State} (audited : auditState s = true) : (owners s).Nodup :=
  List.nodup_iff_count.mpr (owners_count audited)

/-- The joined state has the owners of either arm. -/
theorem join_counts {left right joined : State} (h : join left right = .ok joined) (n : Symbol) :
    (owners joined).count n = (owners left).count n ∧ (owners joined).count n = (owners right).count n := by
  obtain ⟨auditL, auditR, same, length, partner, _, _⟩ := join_facts h
  have nodupL := owners_nodup auditL
  have nodupR := owners_nodup auditR
  have sub : owners left ⊆ owners right := by
    intro m hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    exact partner a ha
  have back : ∀ m ∈ owners right, m ∈ owners left := by
    intro m hm
    by_cases present : m ∈ owners left
    · exact present
    exfalso
    have absent := present
    have bigger := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨absent, nodupL⟩)
      (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hm) (fun hx => sub hx))
    simp only [owners, List.length_cons, List.length_map, length] at bigger
    omega
  rw [same]
  refine ⟨rfl, ?_⟩
  rw [List.Nodup.count nodupL, List.Nodup.count nodupR]
  by_cases hn : n ∈ owners left
  · simp [hn, sub hn]
  · have : n ∉ owners right := fun h' => hn (back n h')
    simp [hn, this]

/-! ## Paths as the checker runs them -/

/-- One path of a plan as the checker runs it: accepted actions, and hops that
keep owners and names, at the start of a `no` arm and at each join. -/
inductive Exec : State → List Action → State → Prop
  | nil {s : State} : Exec s [] s
  | step {s t e : State} {a : Action} {rest : List Action} :
      checkAction s a = .ok t → Exec t rest e → Exec s (a :: rest) e
  | hop {s s' e : State} {rest : List Action} :
      (∀ n, (owners s').count n = (owners s).count n) → (∀ n ∈ s.used, n ∈ s'.used) →
      Exec s' rest e → Exec s rest e

/-- Path executions compose. -/
theorem Exec.append {s m e : State} {xs ys : List Action} (first : Exec s xs m) (second : Exec m ys e) :
    Exec s (xs ++ ys) e := by
  induction first with
  | nil => exact second
  | step accepted _ ih => exact .step accepted (ih second)
  | hop counts used _ ih => exact .hop counts used (ih second)

/-- Each path of an accepted plan is a path execution from its start to its end. -/
theorem exec_of_run {fuel : Nat} {s e : State} {plan : List Statement}
    (accepted : run fuel s plan = .ok e) {acts : List Action} (path : Path plan acts) : Exec s acts e := by
  induction fuel generalizing s e plan acts with
  | zero =>
    cases plan with
    | nil => cases path; cases accepted; exact .nil
    | cons _ _ => contradiction
  | succ fuel ih =>
    cases plan with
    | nil => cases path; cases accepted; exact .nil
    | cons statement rest =>
      cases statement with
      | action a =>
        cases step : checkAction s a with
        | error _ => simp [run, step, Bind.bind, Except.bind] at accepted
        | ok t =>
          have tail : run fuel t rest = .ok e := by simpa only [run, step, Bind.bind, Except.bind] using accepted
          cases path with
          | action restPath => exact .step step (ih tail restPath)
      | branch condition yes no =>
        cases first : run fuel s yes with
        | error _ => simp [run, first, Bind.bind, Except.bind] at accepted
        | ok left =>
          cases second : run fuel {s with nextAllocation := left.nextAllocation} no with
          | error _ => simp [run, first, second, Bind.bind, Except.bind] at accepted
          | ok right =>
            cases merged : join left right with
            | error _ => simp [run, first, second, merged, Bind.bind, Except.bind] at accepted
            | ok joined =>
              have tail : run fuel joined rest = .ok e := by
                simpa only [run, first, second, merged, Bind.bind, Except.bind] using accepted
              have facts := join_facts merged
              cases path with
              | yes inside after =>
                exact (ih first inside).append
                  (.hop (fun n => (join_counts merged n).1) facts.2.2.2.2.2.1 (ih tail after))
              | no inside after =>
                exact .hop (s' := {s with nextAllocation := left.nextAllocation}) (fun _ => rfl) (fun _ h => h)
                  ((ih second inside).append
                    (.hop (fun n => (join_counts merged n).2) facts.2.2.2.2.2.2 (ih tail after)))

private theorem ends_uses {a : Action} {o : Symbol} (h : o ∈ ends a) : o ∈ uses a := by
  cases a <;> simp_all [ends, uses]

private theorem nodup_of_length_le_one {l : List Symbol} (h : l.length ≤ 1) : l.Nodup := by
  match l, h with
  | [], _ => exact List.nodup_nil
  | [_], _ => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | _ :: _ :: _, h => simp at h

/-- The owner invariants of a path execution. -/
structure Linear (s : State) (acts : List Action) (e : State) : Prop where
  conserve : ∀ n, (owners e).count n + (acts.flatMap ends).count n =
    (owners s).count n + (acts.flatMap creates).count n
  nodup : (acts.flatMap creates).Nodup
  fresh : ∀ c ∈ acts.flatMap creates, c ∉ s.used
  live : ∀ (i : Nat) (a : Action) (o : Symbol), acts[i]? = some a → o ∈ uses a →
    (o ∈ owners s ∨ ∃ j < i, ∃ b, acts[j]? = some b ∧ o ∈ creates b) ∧
    ∀ j < i, ∀ b, acts[j]? = some b → o ∉ ends b

/-- Every path execution satisfies the owner invariants. -/
theorem exec_linear {s e : State} {acts : List Action} (h : Exec s acts e) : Linear s acts e := by
  induction h with
  | nil =>
    exact ⟨fun _ => (by simp), List.nodup_nil, (fun _ h => by cases h), (fun _ _ _ h => by simp at h)⟩
  | @step s t e a rest accepted _ ih =>
    have st := action_step accepted
    have audited := (checkAction_eq_ok.mp accepted).1
    refine ⟨fun n => ?_, ?_, ?_, ?_⟩
    · have := ih.conserve n
      have := st.conserve n
      simp only [List.flatMap_cons, List.count_append]
      omega
    · rw [List.flatMap_cons, List.nodup_append]
      refine ⟨nodup_of_length_le_one st.single, ih.nodup, fun x hx y hy e => ?_⟩
      subst e
      exact ih.fresh x hy (st.recorded x hx)
    · intro c hc
      rw [List.flatMap_cons, List.mem_append] at hc
      rcases hc with hc | hc
      · exact st.fresh c hc
      · exact fun used => ih.fresh c hc (st.used c used)
    · intro i b o hi ho
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨Or.inl (st.live o ho), fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      | succ k =>
        simp only [List.getElem?_cons_succ] at hi
        obtain ⟨disj, notEnds⟩ := ih.live k b o hi ho
        refine ⟨?_, ?_⟩
        · rcases disj with live | ⟨j, hj, b', hb', hc⟩
          · have := st.conserve o
            have pos := List.count_pos_iff.mpr live
            by_cases inS : o ∈ owners s
            · exact Or.inl inS
            · have zero := List.count_eq_zero.mpr inS
              have created : o ∈ creates a := List.count_pos_iff.mp (by omega)
              exact Or.inr ⟨0, Nat.zero_lt_succ k, a, rfl, created⟩
          · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, b', by simpa using hb', hc⟩
        · intro j hj b' hb'
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hb'
            subst hb'
            intro ended
            have inS := st.live o (ends_uses ended)
            have usedS := owners_used audited inS
            have notCreated : (creates a).count o = 0 := List.count_eq_zero.mpr (fun c => st.fresh o c usedS)
            have one := owners_count audited o
            have endedPos := List.count_pos_iff.mpr ended
            have conserve := st.conserve o
            have goneT : o ∉ owners t := fun live => by
              have := List.count_pos_iff.mpr live
              omega
            rcases disj with live | ⟨j, _, b'', hb'', hc⟩
            · exact goneT live
            · exact ih.fresh o (List.mem_flatMap.mpr ⟨b'', List.mem_of_getElem? hb'', hc⟩) (st.used o usedS)
          | succ j =>
            exact notEnds j (Nat.lt_of_succ_lt_succ hj) b' (by simpa using hb')
  | hop counts used _ ih =>
    refine ⟨fun n => by rw [← counts n]; exact ih.conserve n, ih.nodup,
      fun c hc inS => ih.fresh c hc (used c inS), fun i b o hi ho => ?_⟩
    obtain ⟨disj, notEnds⟩ := ih.live i b o hi ho
    refine ⟨disj.imp_left fun live => ?_, notEnds⟩
    exact List.count_pos_iff.mp ((counts o) ▸ List.count_pos_iff.mpr live)

/-- A plan that the storage checker replays to a state without an owner has linear
owners on every path. -/
theorem replayed_linear {plan : List Statement} {state : State} (accepted : run 4096 {} plan = .ok state)
    (closed : state.allocations = []) {acts : List Action} (path : Path plan acts) : OwnersLinear acts := by
  have lin := exec_linear (exec_of_run accepted path)
  have final : owners state = [] := by simp [owners, closed]
  intro owner
  refine ⟨?_, ?_, fun i action hi ho => ?_⟩
  · rw [List.Nodup.count lin.nodup]
    split <;> omega
  · have := lin.conserve owner
    simp only [final, List.count_nil, Nat.zero_add] at this
    simpa [owners] using this.symm
  · obtain ⟨disj, notEnds⟩ := lin.live i action owner hi ho
    exact ⟨disj.resolve_left (by simp [owners]), notEnds⟩

/-- On every path of a checked plan, owners are linear. -/
theorem owners_linear {plan : List Statement} (checked : CheckedPlan plan) {acts : List Action}
    (path : Path plan acts) : OwnersLinear acts := replayed_linear checked.accepted checked.closed.1 path

/-! ## Visited states -/

/-- An audited state is memory safe. -/
theorem safe_of_audit {state : State} (audited : auditState state = true) : SafeState state :=
  ⟨fun _ leftLive _ rightLive different same _ lookup leftActive rightActive writes _ first =>
    StorageSafety.active_loans_disjoint audited leftLive rightLive different same lookup leftActive rightActive
      writes first,
   fun _ live _ lookup reads _ inside => StorageSafety.read_initialization audited live lookup reads inside⟩

/-- A joined state passes the audit. -/
theorem join_audited {left right joined : State} (h : join left right = .ok joined) :
    auditState joined = true := by
  unfold join at h
  simp only [Bind.bind, Except.bind] at h
  repeat' (split at h <;> try simp_all only [reduceCtorEq])
  all_goals try contradiction
  all_goals have same := Except.ok.inj h
  all_goals subst joined
  all_goals simp_all

/-- Every state visited from a safe state is safe. -/
theorem visits_safe {fuel : Nat} {state visited : State} {plan : List Statement}
    (visits : Visits fuel state plan visited) (safe : SafeState state) : SafeState visited := by
  induction visits with
  | start => exact safe
  | action step _ ih => exact ih (safe_of_audit (checkAction_eq_ok.mp step).2.2)
  | yes _ ih => exact ih safe
  | no _ _ ih => exact ih safe
  | joined _ _ merged _ ih => exact ih (safe_of_audit (join_audited merged))

/-- Every checked plan is memory safe. -/
theorem plan_safe {plan : List Statement} (checked : CheckedPlan plan) : PlanSafe plan :=
  ⟨fun _ visits => visits_safe visits ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩,
    fun _ path => owners_linear checked path⟩

private theorem performed {json : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput json main}
    {linked : MidIR.PackageLink.Linked req} {assembled : LLVM.ExactFlow.Assembled linked} {model : LLVM.ExactFlow.Code}
    {s : MidIR.StorageEntry.Checked linked} (resource : assembled = .entry s)
    (run : LLVM.ExactFlow.Evaluated assembled model) :
    Nonempty (MidIR.StorageEntry.Performed s run.fuel (some run.value)) :=
  ⟨cast (congrArg (·.Stages run.fuel run.value) resource) run.stages⟩

private theorem safe_run {plan : List Statement} {state : State} {calls} {value : Option Int}
    (planned : MidIR.StorageEffects.planCalls plan = some (state, calls))
    (settled : value.isSome = true → state.allocations = [] ∧ state.loans = []) :
    (∀ visited, Visits 4096 {} plan visited → SafeState visited) ∧
    (value.isSome = true → ∀ actions, Path plan actions → OwnersLinear actions) := by
  simp only [MidIR.StorageEffects.planCalls] at planned
  split at planned
  next lowered =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at planned
    obtain ⟨_, _, _, _, rfl, _⟩ := planned
    have accepted := StorageCodegen.lowered_state lowered
    exact ⟨fun _ visits => visits_safe visits ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩,
      fun returns _ path => replayed_linear accepted (settled returns).1 path⟩
  next => cases planned

open StageValidation in
/-- Every request accepted by the public check is storage safe. -/
theorem storage_safe {json : Lean.Json} {main : Bool} (req : ResourceSource.Wire.CheckedInput json main) :
    StorageSafe req where
  bodies result _ := plan_safe result.resources
  entry entry found := plan_safe (req.checked.execution entry found).checked.resources
  runs _ _ _ _ _ r := by
    exact safe_run r.planned r.settled
  transfers _ a s resource _ _ _ r := by
    obtain ⟨safe, linear⟩ := safe_run r.planned r.settled
    have lowered := a.lowered
    rw [resource] at lowered
    obtain ⟨_, _, _, run⟩ := ResourceProgram.cell_process s lowered r
    exact ⟨safe, linear, fun _ state host =>
      ⟨(run host).2 state, (ResourceProgram.acquired_run host _ state _).2⟩⟩
  stopped _ a s resource run := by
    have r : MidIR.StorageEntry.Performed s run.fuel none := cast (congrArg (·.Refused run.fuel) resource) run.stages
    have stored := effects_of_stop resource r
    obtain ⟨f, found, effects⟩ := id stored
    have lowered := a.lowered
    rw [resource] at lowered
    obtain ⟨f', found', runs⟩ := ResourceProgram.entry_process s lowered
    cases Option.some.inj (found'.symm.trans found)
    refine ⟨stored, r.calls, published_source r, fun σ state host => ?_⟩
    have ends := HostRun.runCalls_prefix host (none : Option UInt8) r.calls state
    refine ⟨_, ends.1, (((runs r host).2 effects).2 state).trans ?_⟩
    have stops : (HostRun.runCalls host (none : Option UInt8) state r.calls).2 = none := by
      rcases ends.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    simp [ResourceProgram.processCalls, stops]
  ran _ a s resource constant loopless := by
    cases a.run with
    | evaluated run => exact .inl ⟨run⟩
    | exchanged run =>
      have eq := LLVM.ExactFlow.Assembled.entry.inj (run.same.symm.trans resource)
      subst s
      exact .inr ⟨run, (StorageEntry.cell_returns run.stages constant).1⟩
    | stopped run =>
      have r : MidIR.StorageEntry.Performed s run.fuel none := cast (congrArg (·.Refused run.fuel) resource) run.stages
      exact absurd ((ResourceProgram.source_run r).2.1 constant).1 (by simp)
    | exhausted run => exact absurd run.looping (by simp [loopless])
  released _ a s resource stored _ state host depth _ calls exit ran := by
    obtain ⟨f, found, effects⟩ := stored
    have lowered := a.lowered
    rw [resource] at lowered
    obtain ⟨_, entry, _⟩ := ResourceProgram.entry_run s lowered
    exact ResourceProgram.process_releases (by simp [entry, found]) effects ran
  cleanup _ a s resource stored run _ state host := by
    obtain ⟨f, found, effects⟩ := stored
    obtain ⟨r⟩ := performed resource run
    have lowered := a.lowered
    rw [resource] at lowered
    obtain ⟨calls, exit, ran, _, released⟩ := ResourceProgram.selected_cleanup s lowered r found effects host state
    exact ⟨calls, exit, ran, released⟩
  refines _ a s bytes resource stored run read _ state host := by
    obtain ⟨r⟩ := performed resource run
    exact ((published_validated resource r bytes read stored).2.2.2.2 state host).2.2.2.2.1
  immediate _ a s resource plain run := by
    obtain ⟨r⟩ := performed resource run
    have lowered := a.lowered
    rw [resource] at lowered
    obtain ⟨f, found, runs⟩ := ResourceProgram.entry_process s lowered
    have none : f.effects = false := by
      cases effects : f.effects with
      | false => rfl
      | true => exact absurd ⟨f, found, effects⟩ plain
    have source := published_source r
    rw [((runs r HostRun.accept).1 none).1] at source
    refine ⟨source, fun _ arena host => ?_⟩
    obtain ⟨_, _, same, ran⟩ := (runs r host).1 none
    cases same
    exact ran arena

/-- **MS_fin** holds. -/
theorem ms_fin : MSFin := fun _ _ req _ => storage_safe req

end VastitasOracle.Constitution
