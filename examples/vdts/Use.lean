import Step

-- A caller obtains both facts from the returned value.
example (x : Int) (h : VDTS.Pre x) :
    x < (VDTS.verified x h).val ∧ (VDTS.verified x h).val ≤ 10 :=
  (VDTS.verified x h).property

example : (VDTS.verified 9 (by unfold VDTS.Pre; decide)).val = 10 := by rfl
