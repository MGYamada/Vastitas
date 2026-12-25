import VastitasKernel.ExactOperators
import VastitasKernel.IndexedTypeAudit

set_option autoImplicit false

namespace VastitasKernel.Indexed.ExactOperators

/-- Every exact arithmetic operation in a well-typed Core term selects
one method of its canonical family, with the same result type as Core. -/
theorem typed_operator_method {env : Core.Declarations} {functions : Core.Typing.Signatures}
    {ctx : Core.Typing.Context} {t : Core.Term} {s : Selection}
    (typed : Core.Typing.HasType env functions ctx t) (site : selection? t = some s) :
    ∃ ordinal, candidates s = [(ordinal, t.result.type)] := by
  cases t <;> try (simp [selection?] at site)
  case unary op a result =>
    cases op <;> simp at site
    obtain ⟨exact, rfl⟩ := site
    rw [Core.Typing.HasType.eq_def] at typed
    obtain ⟨ha | ha, hr⟩ := typed.2.2
    case inr => simp [exact] at ha
    change ∃ ordinal, candidates ⟨_, [a.result.type]⟩ = [(ordinal, result.type)]
    rw [hr, ha]
    exact ⟨0, rfl⟩
  case binary op a b result =>
    cases op <;> simp at site
    all_goals obtain ⟨exact, rfl⟩ := site
    all_goals
      rw [Core.Typing.HasType.eq_def] at typed
      have types := typed.2.2.2
      change ∃ ordinal, candidates ⟨_, [a.result.type, b.result.type]⟩ = [(ordinal, result.type)]
    all_goals first
      | (obtain ⟨same, h | h | h, out⟩ := types <;> first
          | (simp [exact] at h; done)
          | (rw [out, ← same, h]; exact ⟨_, rfl⟩))
      | (rcases types with h | h | h | h | h <;> obtain ⟨left, right, out⟩ := h <;> first
          | (simp [exact] at left; done)
          | (rw [left, right, out]; exact ⟨_, rfl⟩))

private def Resolved (sites : List Selection) : Prop :=
  ∀ s ∈ sites, ∃ ordinal result, candidates s = [(ordinal, result)]

private theorem no_sites : Resolved [] := fun _ h => by simp at h

private theorem joined {xs ys} (a : Resolved xs) (b : Resolved ys) : Resolved (xs ++ ys) :=
  fun s member => (List.mem_append.mp member).elim (a s) (b s)

private theorem node {env functions ctx t} {children : List Selection}
    (typed : Core.Typing.HasType env functions ctx t) (rest : Resolved children) :
    Resolved ((selection? t).toList ++ children) := by
  apply joined _ rest
  intro s member
  have h : selection? t = some s := by
    cases e : selection? t <;> simp_all
  obtain ⟨i, single⟩ := typed_operator_method typed h
  exact ⟨i, t.result.type, single⟩

private def Sound (env : Core.Declarations) (functions : Core.Typing.Signatures) (t : Core.Term) : Prop :=
  ∀ ctx, Core.Typing.HasType env functions ctx t → Resolved (collect t)

private theorem list_sites {ts : List Core.Term} (each : ∀ t ∈ ts, Resolved (collect t)) :
    Resolved (ts.flatMap collect) := fun s member =>
  let ⟨t, inside, here⟩ := List.mem_flatMap.mp member
  each t inside s here

private theorem all_sites {env functions} (t : Core.Term) : Sound env functions t := by
  induction t using Core.Term.each_rec <;> intro ctx typed <;> rw [collect] <;> apply node typed <;>
    rw [Core.Typing.HasType.eq_def] at typed
  all_goals try exact no_sites
  case unary ih => exact ih ctx typed.2.1
  case project ih => exact ih ctx typed.2.1
  case scope ih => exact ih ctx typed.2.1
  case ascribe ih => exact ih ctx typed.2.1
  case natToInt ih => exact ih ctx typed.2.1
  case binary l r => exact joined (l ctx typed.2.1) (r ctx typed.2.2.1)
  case pair l r => exact joined (l ctx typed.2.1) (r ctx typed.2.2.1)
  case letE v b => exact joined (v ctx typed.2.1) (b _ typed.2.2.2)
  case call ih => exact list_sites fun t member => ih t member ctx (typed.2.1.each t member)
  case primitive ih => exact list_sites fun t member => ih t member ctx (typed.2.1.each t member)
  case branch c y n => exact joined (joined (c ctx typed.2.1) (y ctx typed.2.2.2.1)) (n ctx typed.2.2.2.2.1)
  case pack w fs =>
    exact joined (w ctx typed.2.1) (list_sites fun t member => fs t member ctx (typed.2.2.1.each t member))
  case unpack hp hb =>
    apply joined (hp ctx typed.2.1)
    have inner := typed.2.2.2.2.2
    split at inner <;> try contradiction
    split at inner <;> try contradiction
    exact hb _ inner.2.1
  case region flow b =>
    refine joined (list_sites fun t member => ?_) (b _ typed.2.2.2.2)
    obtain ⟨inner, inside⟩ := typed.2.2.2.1.each t member
    exact flow t member _ inside

/-- Every operator reported by an accepted Core module resolves to exactly one
protected method in its defining family. The key includes the operand order. -/
theorem module_method {m : Core.Module} (typed : Core.Typing.ModuleTyped m) (site : Nat × Selection)
    (member : site ∈ selections m) : ∃ ordinal result, candidates site.2 = [(ordinal, result)] := by
  obtain ⟨f, hf, mapped⟩ := List.mem_flatMap.mp member
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mapped
  exact all_sites f.body f.parameters (typed.functions f hf).2.1 s hs

/-- The head is total because the checked module supplies a unique method.
Its ordinal is relative to its own family's immutable method list. -/
def methodAt {m : Core.Module} (typed : Core.Typing.ModuleTyped m) (site : Nat × Selection)
    (member : site ∈ selections m) : Nat × Core.DataType :=
  (candidates site.2).head (by
    obtain ⟨i, t, same⟩ := module_method typed site member
    simp [same])

theorem methodAt_sole {m : Core.Module} (typed : Core.Typing.ModuleTyped m) (site : Nat × Selection)
    (member : site ∈ selections m) : candidates site.2 = [methodAt typed site member] := by
  obtain ⟨i, t, same⟩ := module_method typed site member
  simp [methodAt, same]

end VastitasKernel.Indexed.ExactOperators
