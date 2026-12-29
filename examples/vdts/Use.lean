import Step

-- A caller obtains both facts from the returned value.
example (x : Int) (h : VDTS.Pre x) :
    x < (VDTS.verified x h).val ∧ (VDTS.verified x h).val ≤ 10 :=
  (VDTS.verified x h).property

example : (VDTS.verified 9 (by unfold VDTS.Pre; decide)).val = 10 := by rfl

-- This implication requires the receipt for this particular request.
-- No caller selects a different module or proves a fresh shape premise.
open VastitasKernel.Indexed.Core.Semantics in
example (b : VDTS.Binding) (x : Int) (h : VDTS.Pre x) :
    b.fn.definition.name = "step" ∧ b.fn.id = 0 ∧
    (bindArguments b.fn.parameters [.integer x] >>= fun env =>
      eval b.receipt.checked.pureProgram.executable.core.module 3 env b.fn.body) =
      some (.integer (VDTS.verified x h).val) := by
  refine ⟨?_, b.index, (VDTS.certified b x h).1⟩
  exact congrArg (fun n : VastitasKernel.Namespace.Owner => n.name) b.named
