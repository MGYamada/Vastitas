import VastitasOracle.ReaderWriter
import VastitasKernel.RegressionSupport

set_option autoImplicit false

namespace VastitasOracle.FloatProfile.Regression
open BinaryFloat ExactAffine ExactComplex
open VastitasKernel.Indexed (DeclId ExactModelProfile)

private def named (s : String) : DeclId := ⟨default, s⟩
private abbrev rr := ExactModelProfile.cauchy (named "Cauchy")
private abbrev cc := ExactModelProfile.pairs (named "Pairs") (named "RR") (named "Cauchy")
private def r32 := F32 (named "RR") rr
private def r64 := F64 (named "RR") rr
private def c32 := F32 (named "CC") cc
private def c64 := F64 (named "CC") cc

example : (representation r32, representation r64, representation c32, representation c64) =
    (.real32, .real64, .complex32, .complex64) := rfl

-- Bind fixes the width and the named meadow even for a common Boolean payload.
#check_failure bind (unit r32 true) (unit r64)
#check_failure bind (unit r32 true) (unit c32)
#check_failure bind (unit r32 true) (unit (F32 (named "Other") rr))

-- Arbitrary Cauchy reals have no executable universal conversion.
#check_failure fun (x : RR) => round r32 x

private def runRound (p : Profile) (q : Coordinate p.model) := (round p q).run ()

-- Evaluation complements the uniform proofs with known bit and flag outcomes.
#eval show IO Unit from do
  let check := VastitasKernel.RegressionSupport.check "Float profiles"
  let third : Rat := 1 / 3
  let inexact : Flags := { inexact := true }
  let a := runRound r32 third
  let b := runRound r64 third
  check "binary32 one third" (a.value.bits.toNat == 0x3eaaaaab && a.flags == inexact)
  check "binary64 one third" (b.value.bits.toNat == 0x3fd5555555555555 && b.flags == inexact)
  let halfStep : Rat := 1 + Rat.divInt 1 (2^24)
  let lo := runRound r32 halfStep
  let hi := runRound r64 halfStep
  check "binary32 midpoint ties to even; binary64 is exact"
    (lo.value.bits.toNat == 0x3f800000 && lo.flags == inexact && hi.value.bits.toNat == 0x3ff0000010000000 &&
      hi.flags == {})
  let z := runRound c32 ⟨1, third⟩
  let w := runRound c64 ⟨third, 1⟩
  check "binary32 imaginary conversion" (z.value.re == one _ && z.value.im == a.value && z.flags == inexact)
  check "binary64 real conversion" (w.value.re == b.value && w.value.im == one _ && w.flags == inexact)
  let payload := fromBits .binary32 0x7f800041
  let exceptional : Rep c32 := (⟨zero _ true, payload⟩ : Complex .binary32)
  let preserved := (unit c32 exceptional).run ()
  check "pure preserves negative zero and signaling NaN payload"
    (preserved.value.re.bits.toNat == 0x80000000 && preserved.value.im.bits.toNat == 0x7f800041 &&
      preserved.flags == {} && (coordinates c32 preserved.value).isNone)
  check "nonfinite real and complex inputs"
    ((coordinates r64 (infinity _ true)).isNone &&
      (coordinates c64 ⟨infinity _, one _⟩).isNone)
  let sameComplex := BEq.beq (α := QQi)
  let sameReal := BEq.beq (α := Rat)
  check "Gaussian rational inverse" (sameComplex (Coordinate.inv cc ⟨3/2, 2⟩) ⟨6/25, -8/25⟩)
  check "exact real and complex zero divisors"
    (sameReal (Coordinate.div rr third (0 : Rat)) 0 &&
      sameComplex (Coordinate.div cc ⟨1,2⟩ ⟨0,0⟩) ⟨0,0⟩)

-- Two NaNs agree and the two zeros do not, although the coarser observation joins both pairs.
private def quiet := fromBits .binary64 0x7ff8000000000000
private def signaling := fromBits .binary64 0xfff0000000000001
example : Agree quiet signaling := .inr (by decide)
example : ¬ Agree (zero .binary64) (zero .binary64 true) := by unfold Agree; decide
example : BinaryFloat.observe (zero .binary64) = BinaryFloat.observe (zero .binary64 true) := by decide

-- Flags stay outside the relations, and raw division is not closed under the coarser one.
example : (add quiet (one _)).flags ≠ (add signaling (one _)).flags := by decide
example : ¬ ∀ a b b' : Scalar .binary64, BinaryFloat.observe b = BinaryFloat.observe b' →
    BinaryFloat.observe (ieeeDiv a b).value = BinaryFloat.observe (ieeeDiv a b').value := by
  intro h
  exact absurd (h (one _) (zero _) (zero _ true) (by decide)) (by decide)

#eval show IO Unit from do
  let check := VastitasKernel.RegressionSupport.check "Float relations"
  let inf := infinity .binary64
  -- Each operation keeps the class of a NaN from either operand.
  for op in [add, sub, mul, ieeeDiv, realDiv] do
    for x in [quiet, signaling] do
      for y in [zero _, one _, inf, infinity _ true] do
        check "a NaN operand gives a NaN" (isNaN (op x y).value && isNaN (op y x).value)
  check "infinity over zero is a NaN with either sign"
    (isNaN (realDiv inf (zero _)).value && isNaN (realDiv inf (zero _ true)).value)
  check "a NaN compares as unordered and unequal"
    (!eqIEEE quiet quiet && !ltIEEE signaling inf && !ltIEEE inf signaling)
  -- The Writer collects both flags in order, and the native profile reports neither.
  let twice := bind (round r32 (Rat.divInt 1 3)) fun a => arithmetic r32 .mul a (infinity _)
  let zeroTimes := bind twice fun b => arithmetic r32 .mul (zero _) b
  let ran := ReaderWriter.ofProfile zeroTimes ()
  check "the Writer keeps inexact and adds invalid"
    (isNaN (f := .binary32) ran.1 && ran.2 == { inexact := true, invalid := true })
  let hidden := ReaderWriter.toNative zeroTimes ()
  check "forgetting the flags keeps the value"
    ((show Scalar .binary32 from hidden.1) == (show Scalar .binary32 from ran.1))

-- An output of one profile does not merge with an output of another.
#check_failure fun (x : ReaderWriter.Computation Unit ReaderWriter.Native Bool) =>
  ReaderWriter.bind ReaderWriter.flags x (ReaderWriter.unit ReaderWriter.flags)

end VastitasOracle.FloatProfile.Regression
