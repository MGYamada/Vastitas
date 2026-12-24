import VastitasKernel.IndexedPrimitiveRegistry

set_option autoImplicit false

/-! The erased call of a checked primitive binding (#1018): which operation of
the linked runtime a native program calls, with its exact data. The checker
admits no call of the bindings without a row: a relative isomorphism, a
Cartesian square and a Jacobian step without a source and a target object. -/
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
  | .spectralInvariant _ map _ => some (.smoothMap map)
  | .annihilates _ spectrum element => some (.annihilates spectrum.endomorphism.rows element)
  | .actionEntry _ spectrum element row column =>
    some (.actionEntry spectrum.endomorphism.rows element row column)
  | .onBranch _ _ branch => some (.onBranch branch.localize branch.spectrum.characteristic)
  | .branchDifferential _ _ _ branch => some (.branchDifferential branch.localize branch.spectrum.characteristic)
  | .branchProjector _ _ branch row column =>
    some (.branchProjector branch.localize branch.spectrum.characteristic branch.spectrum.adjugate row column)
  | .frameEncode variance _ _ frame => some (.frameEncode (variance == .cotangent) (frame.encodeMatrix variance))
  | .frameDecode variance _ _ frame => some (.frameDecode (variance == .cotangent) (frame.decodeMatrix variance))
  | .frameVector .. => some .fiberVector
  | .frameMatrix _ _ source target => some (.frameMatrix source.matrix target.inverse)
  | .frameTransition _ _ source target => some (.frameTransition source.matrix target.inverse)
  | .frameApply .. => some .frameApply
  | .frameCoapply .. => some .frameCoapply
  | .frameCompose _ => some .frameCompose
  | .framePairing .. => some .fiberPairing
  | .frameComponent _ index => some (.fiberComponent index)
  | .frameEntry _ row column => some (.frameEntry row column)
  | .frameEqual _ => some .frameEqual
  | .frameAt .. => some .fiberAt
  -- With other indices the checker admits no call of the step.
  | .cotangentJacobian _ ⟨_, [.object _, .object _]⟩ map =>
    some (.jacobianStep map.images.length (SmoothRuntime.jacobian map))
  | _ => none

/-- The runtime operation is the erased evaluator of the registry entry, on
every operand list. With the erasure law that the oracle proves per entry, a
native call therefore returns the erased value of the checked Core call. -/
theorem PrimitiveBinding.erasedCall_run {binding : PrimitiveBinding} {call : PrimitiveCall}
    (selected : binding.erasedCall? = some call) (values : List PrimitiveRuntimeValue) :
    binding.contract.evalRuntime values = call.run values := by
  cases binding
  case' frameEncode variance _ _ _ => cases variance
  case' frameDecode variance _ _ _ => cases variance
  case' cotangentJacobian _ application _ =>
    rcases application with ⟨_, _ | ⟨_ | _, _ | ⟨_ | _, _ | _⟩⟩⟩
  all_goals
    simp only [erasedCall?, Option.some.injEq, reduceCtorEq] at selected
  all_goals
    subst selected
    simp only [PrimitiveBinding.contract, PrimitiveDescriptor.ofBool]
    -- The shapes of at most three operands decide both sides.
    first
    | rfl
    | rcases values with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  all_goals
    first
    | rfl
    | (cases a <;> first | rfl | cases b <;> first | rfl | cases c <;> rfl)

end VastitasKernel.Indexed
