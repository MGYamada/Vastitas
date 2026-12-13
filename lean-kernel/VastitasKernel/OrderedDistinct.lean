import VastitasKernel.Identity

/-! Duplicate checks by sorting (#1037). `distinct cmp l` sorts `l` by a
lawful total order and checks that neighbours are strictly ascending, so it
compares O(n log n) pairs. Every recursion is structural or bounded by fuel,
so the Lean kernel reduces it as well as compiled code does; the hash-set
check `Finite.distinct` is linear but the kernel cannot hash. `distinct_iff`
proves that it decides `List.Nodup`. -/
namespace VastitasKernel.Ordered

variable {α : Type}

/-- `List.merge`, with fuel for the kernel; `merge_eq` proves them equal when
the fuel covers both lists. -/
def merge (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | fuel + 1, x :: xs, y :: ys =>
    if le x y then x :: merge le fuel xs (y :: ys) else y :: merge le fuel (x :: xs) ys

theorem merge_eq (le : α → α → Bool) : ∀ (fuel : Nat) (xs ys : List α),
    xs.length + ys.length ≤ fuel → merge le fuel xs ys = List.merge xs ys le
  | 0, [], [], _ => by simp [merge]
  | 0, _ :: _, _, h => by simp at h
  | 0, [], _ :: _, h => by simp at h
  | _ + 1, [], ys, _ => by simp [merge]
  | _ + 1, x :: xs, [], _ => by simp [merge]
  | fuel + 1, x :: xs, y :: ys, h => by
    simp only [merge, List.cons_merge_cons]
    split
    · rw [merge_eq le fuel xs (y :: ys) (by simp at h ⊢; omega)]
    · rw [merge_eq le fuel (x :: xs) ys (by simp at h ⊢; omega)]

/-- Alternate elements into two halves. -/
def halve : List α → List α × List α
  | a :: b :: rest => let p := halve rest; (a :: p.1, b :: p.2)
  | rest => (rest, [])

theorem halve_perm : ∀ l : List α, ((halve l).1 ++ (halve l).2).Perm l
  | a :: b :: rest => by
    simp only [halve, List.cons_append]
    exact .cons a (List.perm_middle.trans (.cons b (halve_perm rest)))
  | [] => by simp [halve]
  | [_] => by simp [halve]

/-- Merge sort; the fuel bounds the depth, and `sort_pairwise` needs at most
the length. -/
def sort (le : α → α → Bool) : Nat → List α → List α
  | fuel + 1, a :: b :: rest =>
    let p := halve (a :: b :: rest)
    merge le (rest.length + 2) (sort le fuel p.1) (sort le fuel p.2)
  | _, xs => xs

theorem halve_lengths (a b : α) (rest : List α) :
    (halve (a :: b :: rest)).1.length ≤ rest.length + 1 ∧
      (halve (a :: b :: rest)).2.length ≤ rest.length + 1 := by
  have total := (halve_perm (a :: b :: rest)).length_eq
  simp only [halve, List.length_append, List.length_cons] at total ⊢
  omega

theorem sort_perm (le : α → α → Bool) : ∀ (fuel : Nat) (l : List α), (sort le fuel l).Perm l
  | 0, l => by simp [sort]
  | _ + 1, [] => by simp [sort]
  | _ + 1, [_] => by simp [sort]
  | fuel + 1, a :: b :: rest => by
    have left := sort_perm le fuel (halve (a :: b :: rest)).1
    have right := sort_perm le fuel (halve (a :: b :: rest)).2
    have total := (halve_perm (a :: b :: rest)).length_eq
    simp only [List.length_append, List.length_cons] at total
    simp only [sort]
    rw [merge_eq le _ _ _ (by rw [left.length_eq, right.length_eq]; omega)]
    exact (List.merge_perm_append le).trans ((left.append right).trans (halve_perm _))

theorem sort_pairwise (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a) :
    ∀ (fuel : Nat) (l : List α), l.length ≤ fuel → (sort le fuel l).Pairwise (fun a b => le a b)
  | 0, [], _ => by simp [sort]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => by simp [sort]
  | _ + 1, [_], _ => by simp [sort]
  | fuel + 1, a :: b :: rest, h => by
    have lengths := halve_lengths a b rest
    simp only [List.length_cons] at h
    have left := sort_perm le fuel (halve (a :: b :: rest)).1
    have right := sort_perm le fuel (halve (a :: b :: rest)).2
    have total' := (halve_perm (a :: b :: rest)).length_eq
    simp only [List.length_append, List.length_cons] at total'
    simp only [sort]
    rw [merge_eq le _ _ _ (by rw [left.length_eq, right.length_eq]; omega)]
    exact List.pairwise_merge trans total _ _
      (sort_pairwise le trans total fuel _ (by omega))
      (sort_pairwise le trans total fuel _ (by omega))

/-- Each element is below the next. -/
def ascending (lt : α → α → Bool) : List α → Bool
  | a :: b :: rest => lt a b && ascending lt (b :: rest)
  | _ => true

/-- No two elements of `l` are equal under the lawful order `cmp`. -/
def distinct (cmp : α → α → Ordering) (l : List α) : Bool :=
  ascending (fun a b => cmp a b == .lt) (sort (fun a b => (cmp a b).isLE) l.length l)

section
variable {cmp : α → α → Ordering}

theorem ascending_pairwise [Std.TransCmp cmp] :
    ∀ {l : List α}, ascending (fun a b => cmp a b == .lt) l = true →
      l.Pairwise (fun a b => cmp a b = .lt)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [ascending, Bool.and_eq_true, beq_iff_eq] at h
    have tail := ascending_pairwise h.2
    refine .cons ?_ tail
    intro c member
    rcases List.mem_cons.mp member with rfl | member
    · exact h.1
    · exact Std.TransCmp.lt_trans h.1 (List.rel_of_pairwise_cons tail member)

theorem pairwise_ascending [Std.LawfulEqCmp cmp] :
    ∀ {l : List α}, l.Pairwise (fun a b => (cmp a b).isLE = true) →
      l.Nodup → ascending (fun a b => cmp a b == .lt) l = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, sorted, unique => by
    simp only [ascending, Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, pairwise_ascending sorted.tail unique.tail⟩
    have le := List.rel_of_pairwise_cons sorted (List.mem_cons_self)
    have ne : a ≠ b := fun same => (List.nodup_cons.mp unique).1 (same ▸ List.mem_cons_self)
    have : cmp a b ≠ .eq := fun eq => ne (Std.LawfulEqCmp.eq_of_compare eq)
    cases h : cmp a b <;> simp_all

theorem distinct_iff [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (l : List α) :
    distinct cmp l = true ↔ l.Nodup := by
  have perm := sort_perm (fun a b => (cmp a b).isLE) l.length l
  constructor
  · intro accepted
    refine perm.nodup_iff.mp ((ascending_pairwise accepted).imp ?_)
    intro a b lt same
    subst same
    simp [Std.ReflCmp.compare_self] at lt
  · intro unique
    apply pairwise_ascending _ (perm.nodup_iff.mpr unique)
    apply sort_pairwise _ (fun _ _ _ => Std.TransCmp.isLE_trans)
      (fun a b => by
        cases h : cmp a b
        · simp
        · simp
        · simp [Std.OrientedCmp.lt_of_gt h])
      _ _ (Nat.le_refl _)
end

end VastitasKernel.Ordered

namespace VastitasKernel.Namespace

/-- The lexicographic order of declaration IDs, field by field. -/
def Owner.compare : Owner → Owner → Ordering :=
  compareLex (compareOn fun o : Owner => o.scope.package.source) <|
  compareLex (compareOn fun o : Owner => o.scope.package.name) <|
  compareLex (compareOn fun o : Owner => o.scope.package.version) <|
  compareLex (compareOn fun o : Owner => o.scope.path) (compareOn fun o : Owner => o.name)

instance : Std.TransCmp Owner.compare := by unfold Owner.compare; infer_instance

instance : Std.LawfulEqCmp Owner.compare where
  eq_of_compare {a b} h := by
    simp only [Owner.compare, compareLex_eq_eq, compareOn] at h
    obtain ⟨source, name, version, path, last⟩ := h
    have := Std.LawfulEqOrd.eq_of_compare source
    have := Std.LawfulEqOrd.eq_of_compare name
    have := Std.LawfulEqOrd.eq_of_compare version
    have := Std.LawfulEqOrd.eq_of_compare path
    have := Std.LawfulEqOrd.eq_of_compare last
    obtain ⟨⟨⟨_, _, _⟩, _⟩, _⟩ := a
    obtain ⟨⟨⟨_, _, _⟩, _⟩, _⟩ := b
    simp_all

/-- `List.Nodup` of declaration IDs in O(n log n) comparisons (#1037). -/
def distinctIds (ids : List Owner) : Bool := Ordered.distinct Owner.compare ids

theorem distinctIds_iff (ids : List Owner) : distinctIds ids = true ↔ ids.Nodup :=
  Ordered.distinct_iff ids

end VastitasKernel.Namespace
