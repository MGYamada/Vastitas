import VastitasOracle.FlowOriginBounds
set_option autoImplicit false
namespace VastitasOracle.FlowOriginBounds
open VastitasKernel LLVM LLVM.ExactFlow ResourceSource
open Indexed MidIR

/-- The link checks the complete descriptor table. The entry validator checks
the existence and increasing order of the referenced blocks separately. -/
theorem artifact_output_limit {json main} {req : Wire.CheckedInput json main}
    {header : TargetHeader} (a : Artifact req header) : a.model.outputs.size ≤ 4096 := by
  rw [(FlowRefinement.translate_frame a.lowered).2.2]
  have bodies := a.linked.bodies
  simp only [PackageLink.lowerFunctions, bind, Option.bind_eq_some_iff, guard] at bodies
  obtain ⟨_, _, _, count, _, _, _, _, last⟩ := bodies
  split at count
  · rename_i checked
    rw [← (Prod.mk.inj (Option.some.inj last)).2]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2
  · cases count

end VastitasOracle.FlowOriginBounds
