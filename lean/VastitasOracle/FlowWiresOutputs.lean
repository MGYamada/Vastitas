import VastitasOracle.FlowWiresValid

set_option autoImplicit false
namespace VastitasOracle.FlowWires
open VastitasKernel LLVM ExactFlow

private theorem loop_all {α σ : Type} {xs : List α} {s : σ} {t : Id σ}
    {step : α → σ → Id (ForInStep σ)} (loop : forIn xs s step = t)
    (accept : σ → Bool) (ok : accept t = true) (p : α → Prop)
    (pass : ∀ x st out, step x st = out → match out with
      | .done bad => accept bad = false
      | .yield _ => p x) : ∀ x ∈ xs, p x := by
  subst t
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    cases h : step x s with
    | done bad =>
      rw [h] at ok
      have deny : accept bad = false := pass x s _ h
      exact absurd (show accept bad = true from ok) (by simp [deny])
    | yield st =>
      rw [h] at ok
      intro a ha
      rcases List.mem_cons.mp ha with rfl | mem
      · exact pass _ _ _ h
      · exact ih (s := st) ok _ mem

/-- The parser's five-digit decimal index bound already follows from
validity. The distinct bound on the number of output sites is separate. -/
theorem output_indices {c : Code} (v : c.valid = true) :
    ∀ row ∈ c.outputs, row.1 < 100000 := by
  simp only [Code.valid,Code.validFrame,Bool.and_eq_true] at v
  have frame := v.1.1.1.1.2
  split at frame
  case h_2 =>
    simp only [Bool.and_eq_true,Array.isEmpty_iff] at frame
    simp [frame.1]
  have ent := (Bool.and_eq_true_iff.mp frame).1
  simp only [Code.validEntry,Id.run,← Array.forIn_toList] at ent
  split at ent <;> try contradiction
  rename_i start hit
  have mem : start ∈ c.functions.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit)
  have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp v.2 start mem)).2
  have bound := (typed ok).2.1
  unfold maxBlocks maxSlots at bound
  split at ent <;> try contradiction
  generalize loop : forIn (m := Id) c.outputs.toList ((none,0,0) : Option Bool × Nat × Nat) _ = result at ent
  simp only [← Array.mem_toList_iff]
  refine loop_all loop (fun st => match st.1 with | some b => b | none => true) ?_
    (fun row => row.1 < 100000) ?_
  · obtain ⟨_|_,_⟩ := result <;> exact ent
  · intro row st out eq
    split at eq
    · rename_i block present
      have lt := (Array.getElem?_eq_some_iff.mp present).choose
      split at eq
      all_goals split at eq
      all_goals rw [← eq]
      all_goals first | rfl | exact Nat.lt_trans lt (by omega)
    · rw [←eq]; rfl
end VastitasOracle.FlowWires
