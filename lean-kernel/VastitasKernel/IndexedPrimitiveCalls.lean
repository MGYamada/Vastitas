import VastitasKernel.IndexedPrimitiveRegistry

set_option autoImplicit false

/-! The erased call of a checked primitive binding (#1018): which operation of
the linked runtime a native program calls, with its exact data. A binding with
no call has no native lowering yet, and `build` refuses a program that uses it. -/
namespace VastitasKernel.Indexed
open Core.Semantics

def PrimitiveBinding.erasedCall? : PrimitiveBinding → Option PrimitiveCall
  | .descriptor _ => some .descriptor
  | .global _ => some .baseObject
  | .origin .. => some .origin
  | .identity .. => some .identity
  | .dimension _ => some .dimension
  | .compose _ => some .compose
  | .apply .. => some .apply
  | .relativeConstant _ map => some (.relativeMap map)
  | .relativeCompose _ => some .relativeCompose
  | .relativeView .. => some .relativeView
  | .relativeEqual _ => some .relativeEqual
  | .relativeCoefficient _ _ _ coordinate monomial => some (.relativeCoefficient coordinate monomial)
  | .relativeIntPoint .. => some .relativeIntPoint
  | .relativePair .. => some .relativePair
  | .smoothConstant _ map => some (.smoothMap map)
  | .smoothCompose _ => some .smoothCompose
  | .smoothEqual _ => some .smoothEqual
  | .smoothIntPoint .. => some .smoothIntPoint
  | .smoothComposite _ => some .smoothComposite
  | .smoothApply _ => some .smoothApply
  | .fiberVector .. => some .fiberVector
  | .fiberAt .. => some .fiberAt
  | .fiberEqual _ => some .fiberEqual
  | .fiberPairing .. => some .fiberPairing
  | .fiberComponent _ _ coordinate => some (.fiberComponent coordinate)
  | .cotangentPullback _ _ mode => some (.pullback mode)
  | .differential .. => some .differential
  | .linearize .. => some .linearize
  | .cotangentBackward .. => some .backward
  | .metricFlat _ _ gram _ _ => some (.transform gram)
  | .metricSharp _ _ _ _ inverse _ _ => some (.transform inverse)
  | .averageAt _ _ average => some (.averageAt average.branch.localize average.numerator average.denominator)
  | _ => none

/-- The runtime operation is the erased evaluator of the registry entry, on
every operand list. With the erasure law that the oracle proves per entry, a
native call therefore returns the erased value of the checked Core call. -/
theorem PrimitiveBinding.erasedCall_run {binding : PrimitiveBinding} {call : PrimitiveCall}
    (selected : binding.erasedCall? = some call) (values : List PrimitiveRuntimeValue) :
    binding.contract.evalRuntime values = call.run values := by
  cases binding <;> simp only [erasedCall?, Option.some.injEq, reduceCtorEq] at selected <;> subst selected <;>
    simp only [PrimitiveBinding.contract, PrimitiveDescriptor.ofBool] <;>
    first
    | rfl
    | (unfold PrimitiveCall.run; split <;> simp_all [SmoothRuntime.flat, SmoothRuntime.sharp]; done)
    | (rcases values with _ | ⟨value, _ | _⟩ <;> first | rfl | cases value <;> rfl)

end VastitasKernel.Indexed
