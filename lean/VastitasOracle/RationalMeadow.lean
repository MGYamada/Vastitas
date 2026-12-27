import VastitasOracle.ExactComplexField

set_option autoImplicit false

/-! The rational meadow and the integer-pair algorithm in std::algebra::field::QQ.
These theorems concern the mathematical model and its coordinate formulas.
The public compiler and native execution have separate example tests. -/
namespace VastitasOracle.RationalMeadow

private theorem restricted (x : Rat) : x * (x * x⁻¹) = x := by
  by_cases h : x = 0
  · rw [h, Rat.zero_mul]
  · rw [Rat.mul_inv_cancel _ h, Rat.mul_one]

/-- The two meadow equations already force the inverse of zero. -/
theorem inverse_zero {A : Type} [r : Lean.Grind.CommRing A] (inv : A → A)
    (involution : ∀ x, inv (inv x) = x)
    (restriction : ∀ x, x * (x * inv x) = x) : inv 0 = 0 := by
  have h := restriction (inv 0)
  rw [involution, r.mul_zero, r.mul_zero] at h
  exact h.symm

def QQ : ExactComplex.Meadow Rat where
  reduct := inferInstance
  inv := Rat.inv
  inv_zero := inverse_zero Rat.inv Rat.inv_inv restricted
  inv_inv := Rat.inv_inv
  restricted := restricted

/-- One iteration of the source loop, using Euclidean integer division. -/
private theorem smaller (a b : Int) (h : b ≠ 0) :
    (a - a / b * b).natAbs < b.natAbs := by
  rw [Int.mul_comm, ← Int.emod_def]
  have := Int.emod_nonneg a h
  have := Int.emod_lt a h
  omega

def euclid (a b : Int) : Int :=
  if b = 0 then a else euclid b (a - a / b * b)
termination_by b.natAbs
decreasing_by exact smaller a b (by assumption)

theorem euclid_gcd (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    euclid a b = ↑(Int.gcd a b) := by
  rw [euclid]
  split
  · next h => rw [h, Int.gcd_zero_right, Int.natAbs_of_nonneg ha]
  · next h =>
    have hr : 0 ≤ a - a / b * b := by
      rw [Int.mul_comm, ← Int.emod_def]
      exact Int.emod_nonneg a h
    rw [euclid_gcd b _ hb hr, ← Int.gcd_add_mul_right_right b (a - a / b * b) (a / b),
        Int.sub_add_cancel, Int.gcd_comm]
termination_by b.natAbs
decreasing_by exact smaller a b (by assumption)

abbrev Pair := Int × Int

def decode (x : Pair) : Rat := Rat.divInt x.1 x.2

def fraction (n d : Int) : Pair :=
  if n = 0 ∨ d = 0 then (0, 1)
  else
    let a := euclid n.natAbs d.natAbs
    let g := if d < 0 then -a else a
    (n / g, d / g)

/-- The coordinates agree with the reduced numerator and positive denominator
of the rational, including the two branches that return (0, 1). -/
theorem canonical (n d : Int) :
    fraction n d = ((Rat.divInt n d).num, ((Rat.divInt n d).den : Int)) := by
  unfold fraction
  split
  · next h =>
    rcases h with h | h
    · rw [h, Rat.zero_divInt]; rfl
    · rw [h, Rat.divInt_zero]; rfl
  · next h =>
    have hd : d ≠ 0 := fun e => h (.inr e)
    have g : euclid n.natAbs d.natAbs = ↑(Int.gcd n d) := by
      rw [euclid_gcd _ _ (by omega) (by omega)]
      rfl
    simp only [g, Rat.num_divInt, Rat.den_divInt, ite_eq_right hd, Int.gcd_comm d n, Int.natCast_ediv]
    split
    · next hneg =>
      rw [Int.sign_eq_neg_one_of_neg hneg, Int.neg_one_mul, Int.ofNat_natAbs_of_nonpos (by omega),
          Int.neg_ediv_of_dvd (Int.gcd_dvd_left n d), Int.neg_ediv_of_dvd (Int.gcd_dvd_right n d),
          Int.ediv_neg, Int.ediv_neg]
    · next hpos =>
      rw [Int.sign_eq_one_of_pos (by omega), Int.one_mul, Int.natAbs_of_nonneg (by omega)]

theorem fraction_correct (n d : Int) : decode (fraction n d) = Rat.divInt n d := by
  rw [canonical]
  exact Rat.num_divInt_den _

def representative (x : Pair) : Pair := if x.2 = 0 then (0, 1) else x

private theorem nonzero (x : Pair) : (representative x).2 ≠ 0 := by
  unfold representative
  split <;> simp_all

private theorem same (x : Pair) : decode (representative x) = decode x := by
  unfold representative decode
  split <;> simp_all

def eq (x y : Pair) : Bool :=
  let a := representative x
  let b := representative y
  a.1 * b.2 == b.1 * a.2

theorem eq_correct (x y : Pair) : eq x y = true ↔ decode x = decode y := by
  rw [← same x, ← same y]
  exact beq_iff_eq.trans (Rat.divInt_eq_divInt_iff (nonzero x) (nonzero y)).symm

def add (x y : Pair) : Pair :=
  let a := representative x
  let b := representative y
  fraction (a.1 * b.2 + b.1 * a.2) (a.2 * b.2)

def neg (x : Pair) : Pair := fraction (-x.1) x.2
def mul (x y : Pair) : Pair := fraction (x.1 * y.1) (x.2 * y.2)
def inv (x : Pair) : Pair := fraction x.2 x.1
def div (x y : Pair) : Pair := mul x (inv y)

theorem add_correct (x y : Pair) : decode (add x y) = decode x + decode y := by
  rw [← same x, ← same y]
  unfold add
  rw [fraction_correct]
  exact (Rat.divInt_add_divInt _ _ (nonzero x) (nonzero y)).symm

theorem neg_correct (x : Pair) : decode (neg x) = -decode x := by
  rw [neg, fraction_correct, decode, Rat.neg_divInt]

theorem mul_correct (x y : Pair) : decode (mul x y) = decode x * decode y := by
  rw [mul, fraction_correct, decode, decode, Rat.divInt_mul_divInt]

theorem inv_correct (x : Pair) : decode (inv x) = QQ.inv (decode x) := by
  rw [inv, fraction_correct]
  exact (Rat.inv_divInt _ _).symm

theorem div_correct (x y : Pair) : decode (div x y) = decode x / decode y := by
  rw [div, mul_correct, inv_correct, Rat.div_def]
  rfl

theorem meadow (x : Pair) : eq (inv (inv x)) x = true ∧ eq (mul x (mul x (inv x))) x = true := by
  rw [eq_correct, eq_correct, inv_correct, inv_correct, mul_correct, mul_correct, inv_correct]
  exact ⟨QQ.inv_inv _, QQ.restricted _⟩

end VastitasOracle.RationalMeadow
