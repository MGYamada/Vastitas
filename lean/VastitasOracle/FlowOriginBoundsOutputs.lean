import VastitasOracle.FlowOriginBounds
set_option autoImplicit false
namespace VastitasOracle.FlowOriginBounds
open VastitasKernel LLVM LLVM.ExactFlow ResourceSource
open Indexed MidIR

private theorem loop_invariant {α β : Type} {xs : List α} {s t : β}
    {f : α → β → Option (ForInStep β)}
    (h : forIn xs s f = some t) (P : β → Prop) (init : P s)
    (step : ∀ x acc out, P acc → f x acc = some out → P out.value) : P t := by
  induction xs generalizing s with
  | nil =>
    simp at h
    exact h ▸ init
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨next, hstep, hrest⟩ := Option.bind_eq_some_iff.mp h
    cases next with
    | done u =>
      have h' : u = t := Option.some.inj hrest
      exact h' ▸ step x s _ init hstep
    | yield u => exact ih hrest (step x s _ init hstep)

private def inRange (outputs : Array (Nat × Option String)) : Prop :=
  ∀ row ∈ outputs, row.1 < 4096

private theorem observed_indices {env origin f resolve observations out outputs}
    (h : lowerObservedEntry env origin f resolve observations = some (out,outputs)) :
    inRange outputs := by
  simp only [lowerObservedEntry, Option.pure_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at h
  obtain ⟨_,_,h⟩ := h
  split at h <;> try contradiction
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨⟨steps,rest⟩,_,state,hloop,tail⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := tail
  rw [← (Prod.mk.inj eq).2]
  apply loop_invariant hloop (fun st => inRange st.2.1)
  · simp [inRange]
  intro ⟨x,i⟩ st next init step
  cases x <;> simp only [Option.bind_eq_some_iff] at step
  · obtain ⟨_,_,h⟩ := step
    split at h
    · split at h
      · simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
        obtain ⟨_,_,_,bound,_,_,rfl⟩ := h
        simp [guard] at bound
        intro row mem
        cases Array.mem_push.mp mem with
        | inl prev => exact init _ prev
        | inr e => rw [e]; exact bound
      · rw [← Option.some.inj h]; exact init
    · rw [← Option.some.inj h]; exact init
  · obtain ⟨_,_,h⟩ := step
    split at h
    · simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
      obtain ⟨_,_,rfl⟩ := h
      exact init
    · contradiction
  · obtain ⟨_,_,_,_,h⟩ := step
    rw [← Option.some.inj h]
    exact init

private theorem body_indices {env origin f resolve observations out outputs}
    (h : PackageLink.lowerBody env origin f resolve observations = some (out,outputs)) :
    inRange outputs := by
  unfold PackageLink.lowerBody at h
  split at h
  · exact observed_indices h
  · obtain ⟨_,_,e⟩ := Option.map_eq_some_iff.mp h
    rw [← (Prod.mk.inj e).2]
    simp [inRange]

private theorem linked_indices {json main} {req : Wire.CheckedInput json main}
    {originals functions outputs}
    (h : PackageLink.lowerFunctions req originals = some (functions,outputs)) :
    inRange outputs := by
  simp only [PackageLink.lowerFunctions, Option.pure_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨bodies,mapped,_,_,_,_,_,_,eq⟩ := h
  rw [← (Prod.mk.inj eq).2]
  intro row mem
  obtain ⟨⟨fn,obs⟩, body, found⟩ := Array.mem_flatMap.mp mem
  obtain ⟨_,_,hbody⟩ := Support.mapM_some_mem (Support.array_list_mapM mapped) _
    (Array.mem_toList_iff.mpr body)
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hbody
  obtain ⟨_,_,_,_,_,_,⟨_,_⟩,h,eq⟩ := hbody
  rw [← (Prod.mk.inj eq).2] at found
  exact body_indices h row found

theorem artifact_output_indices {json main} {req : Wire.CheckedInput json main}
    {header : TargetHeader} (a : Artifact req header) :
    ∀ row ∈ a.model.outputs, row.1 < 4096 := by
  rw [(FlowRefinement.translate_frame a.lowered).2.2]
  exact linked_indices a.linked.bodies


private theorem loop_length {α β : Type} {f : α → β → Id (ForInStep β)} {xs : List α} {s : β}
    {out : Id β} (loop : forIn xs s f = out)
    (rank : β → Nat) (accept : β → Bool)
    (h : accept out = true) (init : rank s < 4096)
    (step : ∀ x ∈ xs, ∀ st t, f x st = t → match t with
      | .done t => accept t = false
      | .yield t => rank st < rank t ∧ rank t < 4096) :
    rank s + xs.length < 4096 := by
  subst out
  induction xs generalizing s with
  | nil => exact init
  | cons x xs ih =>
    have first := step x (by simp) s _ rfl
    rw [List.forIn_cons] at h
    cases e : f x s with
    | done u =>
      rw [e] at first h
      exact absurd h (by change accept u ≠ true; simp [show accept u = false from first])
    | yield u =>
      rw [e] at h first
      have inc : rank s < rank u ∧ rank u < 4096 := first
      have tail := ih (s := u) inc.2 (fun a ha => step a (List.mem_cons_of_mem x ha)) h
      rw [List.length_cons]
      omega

private theorem valid_entry_output_bound {c : Code} {entry}
    (h : Code.validEntry c entry = true) (bound : inRange c.outputs) : c.outputs.size < 4096 := by
  simp only [Code.validEntry, Id.run, ← Array.forIn_toList] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  generalize loop : forIn (m := Id) c.outputs.toList ((none,0,0) : Option Bool × Nat × Nat) _ = result at h
  rw [← Array.length_toList, ← Nat.zero_add c.outputs.toList.length]
  refine loop_length loop (fun st => st.2.1)
    (fun st => match st.1 with | some b => b | none => true) ?_ (by decide) ?_
  · obtain ⟨_ | _,_⟩ := result <;> exact h
  · intro x hx st t eq
    split at eq
    · split at eq
      all_goals split at eq
      all_goals rw [← eq]
      all_goals first | rfl | (rename_i cond; simp only [Bool.and_eq_true,decide_eq_true_eq] at cond; exact ⟨cond.1.1.1,bound x (Array.mem_toList_iff.mp hx)⟩)
    · rw [← eq]; rfl

theorem output_limit {c : Code} (v : c.valid = true)
    (bound : ∀ row ∈ c.outputs, row.1 < 4096) : c.outputs.size < 4096 := by
  simp only [Code.valid,Code.validFrame,Bool.and_eq_true] at v
  have frame := v.1.1.1.1.2
  split at frame
  · exact valid_entry_output_bound (Bool.and_eq_true _ _ |>.mp frame).1 bound
  · simp only [Bool.and_eq_true,Array.isEmpty_iff] at frame
    rw [frame.1]
    decide

theorem artifact_output_limit {json main} {req : Wire.CheckedInput json main}
    {header : TargetHeader} (a : Artifact req header) : a.model.outputs.size < 4096 :=
  output_limit (FlowRefinement.translate_valid a.lowered) (artifact_output_indices a)

end VastitasOracle.FlowOriginBounds
