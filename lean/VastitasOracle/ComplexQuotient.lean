import VastitasKernel.ComplexDivision
import VastitasOracle.BinaryFloat

set_option autoImplicit false

namespace VastitasOracle.BinaryFloat

namespace Complex
open VastitasKernel VastitasKernel.BinaryFloat

private def localResult {α : Type} (r : Local α) : ComplexDivision.Local α :=
  ⟨r.value, r.flags.mask⟩

/-- An instance of the ordered quotient's scalar interface for the selected bit format. -/
def quotientOps (f : Format) : ComplexDivision.ScalarOps (Scalar f) where
  one := one f
  plusZero := zero f
  isZero := isZero
  abs a := ⟨absolute a, 0⟩
  add a b := localResult (BinaryFloat.add a b)
  sub a b := localResult (BinaryFloat.sub a b)
  mul a b := localResult (BinaryFloat.mul a b)
  rawDiv a b := localResult (ieeeDiv a b)

def components {f : Format} (x : Complex f) : ComplexDivision.Complex (Scalar f) := ⟨x.re, x.im⟩

private def accumulate {α : Type} (r : Local α) : StateM Nat α :=
  fun s => (r.value, s ||| r.flags.mask)

private theorem accumulate_bind {α β : Type} (r : Local α) (k : α → Local β) :
    accumulate (r >>= k) = (accumulate r >>= fun a => accumulate (k a)) := by
  funext s
  simp [accumulate, bind, StateT.bind, Flags.mask_merge, Nat.or_assoc]

private theorem accumulate_pure {α : Type} (x : α) :
    accumulate (pure x) = pure x := by
  funext s
  simp [accumulate, pure, StateT.pure, Flags.mask_empty]

private theorem graph_rdiv {f : Format} (a b : Scalar f) :
    ComplexDivision.rdiv (quotientOps f) a b = localResult (realDiv a b) := by
  unfold ComplexDivision.rdiv realDiv
  by_cases h : isZero b <;> simp [quotientOps, h]

private theorem record_local {α : Type} (r : Local α) :
    ComplexDivision.record (localResult r) = accumulate r := rfl

private theorem record_no_flags {α : Type} (a : α) :
    ComplexDivision.record ⟨a, 0⟩ = pure a := by
  funext s
  change (a, s ||| 0) = (a, s)
  simp

private theorem ordered_graph {f : Format} (x y : Complex f) :
    ComplexDivision.graph (quotientOps f) (components x) (components y) =
      accumulate (do return components (← div x y)) := by
  simp only [div, accumulate_bind, accumulate_pure]
  simp only [ComplexDivision.graph, ComplexDivision.graphM, graph_rdiv]
  simp only [quotientOps, components, record_local,
    record_no_flags, pure_bind, bind_assoc]

/-- The 20-step graph returns both component bit patterns and the five
reference flags of the binary32 or binary64 quotient for every input. -/
theorem div_ordered {f : Format} (x y : Complex f) :
    ComplexDivision.divide (quotientOps f) x.components y.components =
      ⟨(div x y).value.components, (div x y).flags.mask⟩ := by
  unfold ComplexDivision.divide
  rw [ordered_graph]
  cases h : div x y with
  | mk z flags =>
    simp [accumulate, StateT.run, bind, pure, Flags.mask_merge, Flags.mask_empty]

theorem inverse_ordered {f : Format} (y : Complex f) :
    ComplexDivision.reciprocal (quotientOps f) y.components =
      ⟨(inverse y).value.components, (inverse y).flags.mask⟩ :=
  div_ordered ⟨one f, zero f⟩ y

end Complex
end VastitasOracle.BinaryFloat
