import VastitasOracle.NewMath
import VastitasOracle.RationalMeadow

set_option autoImplicit false

/-! Ordinary rational arithmetic and the optional transport of the integer
policy into an inverse on the fixed rational commutative ring. The scoped
slash alone leaves the library's named inverse unchanged. -/
namespace VastitasOracle.QQNewMath
open RationalMeadow

/-- The actual integer policy, embedded into the rationals. -/
def chosen (k : Int) : Rat := (NewMath.div 1 0 k : Rat)

theorem chosen_eq (k : Int) : chosen k = (k : Rat) := by
  rw [chosen, NewMath.one_div_zero]
  rfl

theorem chosen_zero_iff (k : Int) : chosen k = 0 ↔ k = 0 := by
  rw [chosen_eq, Rat.intCast_eq_zero_iff]

/-- Specialize the repository's general compatibility notion to QQ. -/
theorem compatible_iff (k : Int) : NewMath.Compatible QQ k ↔ k = 0 := by
  rw [NewMath.compatible_iff]
  exact Rat.intCast_eq_zero_iff

theorem admits_iff (k : Int) : NewMath.admitsMeadow k = true ↔ NewMath.Compatible QQ k := by
  rw [compatible_iff, NewMath.admitsMeadow, NewMath.one_div_zero, beq_iff_eq]
  rfl

private theorem ordinary_zero : QQ.inv (0 : Rat) = 0 := QQ.inv_zero

/-- Only the two equations are assumed. In particular inv(0) = 0 is
not included in the hypotheses. The underlying ring is always Rat. -/
def Laws (i : Rat → Rat) : Prop :=
  (∀ x, i (i x) = x) ∧ (∀ x, x * (x * i x) = x)

/-- No choice of inverse, even one modified at other arguments, can
satisfy both laws and agree with a nonzero selection at zero. -/
theorem exists_inverse_iff (k : Int) :
    (∃ i : Rat → Rat, Laws i ∧ i 0 = chosen k) ↔ k = 0 := by
  constructor
  · rintro ⟨i, ⟨reflection, restriction⟩, hi⟩
    exact (chosen_zero_iff k).mp (hi.symm.trans (inverse_zero i reflection restriction))
  · intro h
    exact ⟨QQ.inv, ⟨QQ.inv_inv, QQ.restricted⟩,
      ordinary_zero.trans ((chosen_zero_iff k).mpr h).symm⟩

/-- The rational inverse with the selected value at zero. -/
def invK (k : Int) (x : Rat) : Rat :=
  if x = 0 then chosen k else QQ.inv x

theorem invK_zero (k : Int) : invK k 0 = chosen k := ite_eq_left rfl

/-- Division on QQ induced by the chosen inverse. The integer slash is
used only for the policy, never for ordinary rational quotients. -/
def divK (k : Int) (a b : Rat) : Rat := a * invK k b

theorem divK_zero (k : Int) (a : Rat) : divK k a 0 = a * (k : Rat) := by
  rw [divK, invK_zero, chosen_eq]

theorem divK_nonzero (k : Int) (a : Rat) {b : Rat} (hb : b ≠ 0) :
    divK k a b = a / b := by
  rw [divK, invK, ite_eq_right hb, Rat.div_def]
  rfl

theorem agreement_at_zero (k a : Int) :
    divK k (a : Rat) 0 = (NewMath.div a 0 k : Rat) := by
  rw [divK_zero, NewMath.div, ite_eq_left rfl, Rat.intCast_mul]

theorem invK_standard (x : Rat) : invK 0 x = QQ.inv x := by
  by_cases h : x = 0
  · rw [h, invK_zero, ordinary_zero, chosen_zero_iff]
  · exact ite_eq_right h

theorem restriction (k : Int) (x : Rat) : x * (x * invK k x) = x := by
  by_cases h : x = 0
  · rw [h, Rat.zero_mul]
  · rw [invK, ite_eq_right h]
    exact QQ.restricted x

theorem reflection_nonzero (k : Int) {x : Rat} (h : x ≠ 0) : invK k (invK k x) = x := by
  have hx : QQ.inv x ≠ 0 := by
    intro e
    apply h
    rw [← QQ.inv_inv x, e, ordinary_zero]
  have hi : invK k x = QQ.inv x := ite_eq_right h
  rw [hi, invK, ite_eq_right hx, QQ.inv_inv]

theorem twice_zero (k : Int) : invK k (invK k 0) = QQ.inv (chosen k) := by
  rw [invK_zero]
  by_cases h : chosen k = 0
  · rw [h, invK_zero, h, ordinary_zero]
  · exact ite_eq_right h

theorem reflection_zero_iff (k : Int) : invK k (invK k 0) = 0 ↔ k = 0 := by
  rw [twice_zero, ← chosen_zero_iff k]
  constructor
  · intro h
    rw [← QQ.inv_inv (chosen k), h, ordinary_zero]
  · intro h
    rw [h, ordinary_zero]

theorem laws_iff (k : Int) : Laws (invK k) ↔ k = 0 := by
  constructor
  · intro h
    exact (reflection_zero_iff k).mp (h.1 0)
  · rintro rfl
    exact ⟨fun x => by rw [invK_standard, invK_standard, QQ.inv_inv], restriction 0⟩

/-- Connect the executable test to the transported rational laws. -/
theorem test_iff_laws (k : Int) : NewMath.admitsMeadow k = true ↔ Laws (invK k) := by
  rw [admits_iff, compatible_iff, laws_iff]

/- Integer-pair representation used by QQ, including noncanonical inputs. -/
def z : Pair := (0, 1)

theorem decode_z : decode z = 0 := Rat.zero_divInt 1

def invWithZero (k : Int) (x : Pair) : Pair :=
  if eq x z then fraction k 1 else inv x

def divWithZero (k : Int) (x y : Pair) : Pair := mul x (invWithZero k y)

private theorem cast_int (k : Int) : Rat.divInt k 1 = (k : Rat) := by
  rw [Rat.divInt_eq_div, Rat.div_def]
  have h : (1 : Rat)⁻¹ = 1 := by
    have t := Rat.mul_inv_cancel 1 (by decide)
    rw [Rat.one_mul] at t
    exact t
  simp only [Rat.intCast_one]
  rw [h, Rat.mul_one]

theorem invWithZero_correct (k : Int) (x : Pair) :
    decode (invWithZero k x) = invK k (decode x) := by
  unfold invWithZero invK
  simp only [eq_correct, decode_z]
  split
  · rw [fraction_correct, cast_int, chosen_eq]
  · exact inv_correct x

theorem divWithZero_correct (k : Int) (x y : Pair) :
    decode (divWithZero k x y) = divK k (decode x) (decode y) := by
  rw [divWithZero, mul_correct, invWithZero_correct, divK]

theorem pair_twice_zero (k : Int) :
    decode (invWithZero k (invWithZero k z)) = Rat.divInt 1 k := by
  rw [invWithZero_correct, invWithZero_correct, decode_z, twice_zero, chosen_eq]
  rw [← cast_int k]
  exact Rat.inv_divInt k 1

theorem pair_reflection_zero_iff (k : Int) :
    eq (invWithZero k (invWithZero k z)) z = true ↔ k = 0 := by
  rw [eq_correct, invWithZero_correct, invWithZero_correct, decode_z, reflection_zero_iff]

theorem pair_restriction (k : Int) (x : Pair) :
    eq (mul x (mul x (invWithZero k x))) x = true := by
  rw [eq_correct, mul_correct, mul_correct, invWithZero_correct, restriction]

theorem pair_laws_iff (k : Int) :
    (∀ x : Pair, eq (invWithZero k (invWithZero k x)) x = true ∧
      eq (mul x (mul x (invWithZero k x))) x = true) ↔ k = 0 := by
  constructor
  · intro h
    exact (pair_reflection_zero_iff k).mp (h z).1
  · intro h x
    refine ⟨?_, pair_restriction k x⟩
    rw [eq_correct, invWithZero_correct, invWithZero_correct]
    exact ((laws_iff k).mpr h).1 (decode x)

theorem nonzero_counterexample (k : Int) (hk : k ≠ 0) :
    invK k (invK k 0) ≠ 0 ∧ ¬ Laws (invK k) :=
  ⟨fun h => hk ((reflection_zero_iff k).mp h), fun h => hk ((laws_iff k).mp h)⟩

/-- The Reader's decision matches the two laws on all integer pairs.
The equivalence also covers unreduced pairs and denominators equal to zero. -/
theorem test_iff_pair_laws (k : Int) :
    NewMath.admitsMeadow k = true ↔
    (∀ x : Pair, eq (invWithZero k (invWithZero k x)) x = true ∧
      eq (mul x (mul x (invWithZero k x))) x = true) := by
  rw [admits_iff, compatible_iff, pair_laws_iff]

end VastitasOracle.QQNewMath
