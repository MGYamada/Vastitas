import VastitasOracle.FlowWiresValid

set_option autoImplicit false

namespace VastitasOracle.FlowExact
open VastitasKernel.LLVM ExactFlow ExactLibrary FlowWires

/-- The checked argument list determines both the arity of the printed
operation and the decimal width needed for every operand index. -/
theorem valid {fs : Array Signature} {slots : Array Kind} {s : Step} {dst : Nat}
    (h : OpTyped fs slots (.exact s,dst)) (hd : dst < 4096) :
    (match s with
     | .apply op args => args.length = op.operands.length ∧ ∀ a ∈ args, a < 100000
     | .compare _ _ a b => a < 100000 ∧ b < 100000
     | _ => True : Prop) := by
  obtain ⟨args,ps,inputs,small,typed⟩ := h
  have bound : ∀ x ∈ args, x < 100000 :=
    fun x hx => Nat.lt_trans (small x hx) (Nat.lt_trans hd (by decide))
  cases s with
  | nat | int => trivial
  | apply op xs =>
    simp only [Op.inputs,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at inputs
    obtain ⟨_,types,rfl,rfl⟩ := inputs
    exact ⟨(Support.mapM_some_index typed).1.symm.trans (Support.mapM_some_index types).1,bound⟩
  | compare k op a b =>
    simp only [Op.inputs,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at inputs
    obtain ⟨_,_,rfl,_⟩ := inputs
    exact ⟨bound a (.head _),bound b (.tail _ (.head _))⟩

end VastitasOracle.FlowExact
