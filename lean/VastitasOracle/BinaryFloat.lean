import Init.Data.Rat

set_option autoImplicit false

/-! Fixed binary32 and binary64 reference operations for #758. Bits, integer
division and exact rational arithmetic determine the answers. Flags are local
reference data. The native execution profile reports its own observations. -/
namespace VastitasOracle.BinaryFloat

inductive Format where
  | binary32 | binary64
  deriving DecidableEq, Repr

def Format.width : Format → Nat | .binary32 => 32 | .binary64 => 64
def Format.fractionBits : Format → Nat | .binary32 => 23 | .binary64 => 52
def Format.bias : Format → Nat | .binary32 => 127 | .binary64 => 1023

structure Scalar (f : Format) where
  bits : BitVec f.width
  deriving DecidableEq, Repr

structure Flags where
  invalid : Bool := false
  divideByZero : Bool := false
  overflow : Bool := false
  underflow : Bool := false
  inexact : Bool := false
  deriving DecidableEq, Repr

def Flags.merge (a b : Flags) : Flags :=
  ⟨a.invalid || b.invalid, a.divideByZero || b.divideByZero, a.overflow || b.overflow,
    a.underflow || b.underflow, a.inexact || b.inexact⟩

private def flagBit (set : Bool) (bit : Nat) : Nat := if set then bit else 0

/-- The five reference exceptions use the bit positions of the numerical fixtures. -/
def Flags.mask (f : Flags) : Nat :=
  flagBit f.invalid 1 ||| flagBit f.divideByZero 2 ||| flagBit f.overflow 4 |||
    flagBit f.underflow 8 ||| flagBit f.inexact 16

@[simp] theorem Flags.mask_empty : ({} : Flags).mask = 0 := rfl

private theorem flagBit_or (x y : Bool) (n : Nat) :
    flagBit (x || y) n = flagBit x n ||| flagBit y n := by
  cases x <;> cases y <;> simp [flagBit]

theorem Flags.mask_merge (a b : Flags) : (a.merge b).mask = a.mask ||| b.mask := by
  simp only [Flags.mask, Flags.merge, flagBit_or]
  ac_rfl

structure Local (α : Type) where
  value : α
  flags : Flags := {}
  deriving DecidableEq, Repr

instance : Monad Local where
  pure a := { value := a }
  bind a cont :=
    let b := cont a.value
    ⟨b.value, a.flags.merge b.flags⟩

variable {f : Format}

def fromBits (f : Format) (n : Nat) : Scalar f := ⟨BitVec.ofNat f.width n⟩
private def hidden (f : Format) := 2 ^ f.fractionBits
private def signBit (f : Format) := 2 ^ (f.width - 1)
private def infinityBits (f : Format) := (2 * f.bias + 1) * hidden f
private def quietBit (f : Format) := 2 ^ (f.fractionBits - 1)

def negative (a : Scalar f) : Bool := a.bits.toNat ≥ signBit f
private def magnitude (a : Scalar f) := a.bits.toNat % signBit f
def isZero (a : Scalar f) : Bool := magnitude a == 0
def isInf (a : Scalar f) : Bool := magnitude a == infinityBits f
def isNaN (a : Scalar f) : Bool := magnitude a > infinityBits f
def isSignaling (a : Scalar f) : Bool := isNaN a && magnitude a % hidden f < quietBit f

private def signed (f : Format) (neg : Bool) (mag : Nat) : Scalar f :=
  fromBits f (mag + if neg then signBit f else 0)

def zero (f : Format) (neg := false) := signed f neg 0
def one (f : Format) := fromBits f (f.bias * hidden f)
def infinity (f : Format) (neg := false) := signed f neg (infinityBits f)
def negate (a : Scalar f) := signed f (!negative a) (magnitude a)
def absolute (a : Scalar f) := fromBits f (magnitude a)

private def pow2 (e : Int) : Rat :=
  if e < 0 then Rat.divInt 1 (2 ^ e.natAbs : Nat) else (2 ^ e.toNat : Nat)

private def finiteValue (a : Scalar f) : Rat :=
  let encoded := magnitude a / hidden f
  let fraction := magnitude a % hidden f
  let significand := fraction + if encoded == 0 then 0 else hidden f
  let exponent := (max 1 encoded : Int) - (f.bias : Int) - (f.fractionBits : Int)
  let v : Rat := (significand : Rat) * pow2 exponent
  if negative a then -v else v

def denote? (a : Scalar f) : Option Rat :=
  if isInf a || isNaN a then none else some (finiteValue a)

theorem finite_of_denote {a : Scalar f} {q : Rat} (h : denote? a = some q) :
    isNaN a = false ∧ isInf a = false := by
  cases hn : isNaN a <;> cases hi : isInf a <;> simp_all [denote?]

/-- Quantize on adjacent representable values. The quotient parity resolves
exact midpoints. Test tininess after rounding, including the boundary where a
subnormal input rounds to the smallest normal. -/
def roundRNE (f : Format) (q : Rat) (negativeZero := false) : Local (Scalar f) := Id.run do
  if q == 0 then return pure (zero f negativeZero)
  let negative := q < 0
  let mag : Rat := if negative then -q else q
  let top : Int := (mag.num.natAbs.log2 : Int) - (mag.den.log2 : Int)
  let exponent := if mag < pow2 top then top - 1 else top
  let mut spacing := max (exponent - (f.fractionBits : Int)) (1 - (f.bias : Int) - (f.fractionBits : Int))
  let scaled := mag / pow2 spacing
  let (n, d) := (scaled.num.natAbs, scaled.den)
  let rem := n % d
  let mut mantissa := n / d
  if 2 * rem > d || (2 * rem == d && mantissa % 2 == 1) then mantissa := mantissa + 1
  if mantissa == 2 * hidden f then
    mantissa := hidden f
    spacing := spacing + 1
  let inexact := rem != 0
  let unbiased := spacing + (f.fractionBits : Int)
  if unbiased > (f.bias : Int) then
    return ⟨infinity f negative, { overflow := true, inexact := true }⟩
  if mantissa < hidden f then
    return ⟨signed f negative mantissa, { underflow := inexact, inexact }⟩
  let encoded := (unbiased + (f.bias : Int)).toNat * hidden f + (mantissa - hidden f)
  return ⟨signed f negative encoded, { inexact }⟩

private def invalid (f : Format) : Local (Scalar f) :=
  ⟨fromBits f (infinityBits f + quietBit f), { invalid := true }⟩

private def propagateNaN (a b : Scalar f) : Option (Local (Scalar f)) := do
  guard (isNaN a || isNaN b)
  let selected := if isNaN a then a else b
  return ⟨fromBits f (selected.bits.toNat ||| quietBit f), { invalid := isSignaling a || isSignaling b }⟩

def add (a b : Scalar f) : Local (Scalar f) := Id.run do
  if let some result := propagateNaN a b then return result
  if isInf a && isInf b && negative a != negative b then return invalid f
  if isInf a then return pure a
  if isInf b then return pure b
  return roundRNE f (finiteValue a + finiteValue b) (negative a && negative b)

def sub (a b : Scalar f) : Local (Scalar f) :=
  match propagateNaN a b with
  | some result => result
  | none => add a (negate b)

def mul (a b : Scalar f) : Local (Scalar f) := Id.run do
  if let some result := propagateNaN a b then return result
  let sign := negative a != negative b
  if isInf a || isInf b then
    if isZero a || isZero b then return invalid f
    return pure (infinity f sign)
  return roundRNE f (finiteValue a * finiteValue b) sign

def ieeeDiv (a b : Scalar f) : Local (Scalar f) := Id.run do
  if let some result := propagateNaN a b then return result
  let sign := negative a != negative b
  if (isZero a && isZero b) || (isInf a && isInf b) then return invalid f
  if isInf a then return pure (infinity f sign)
  if isZero b then return ⟨infinity f sign, { divideByZero := true }⟩
  if isInf b then return pure (zero f sign)
  return roundRNE f (finiteValue a / finiteValue b) sign

/-- Gradual underflow: the operation-effective zeros are exactly the signed zeros. -/
def realDiv (a b : Scalar f) : Local (Scalar f) :=
  if isZero b then mul a b else ieeeDiv a b

def eqIEEE (a b : Scalar f) : Bool :=
  !(isNaN a || isNaN b) && (a.bits == b.bits || (isZero a && isZero b))

def ltIEEE (a b : Scalar f) : Bool :=
  !(isNaN a || isNaN b || eqIEEE a b) &&
    (if negative a != negative b then negative a
     else if negative a then magnitude b < magnitude a else magnitude a < magnitude b)

structure Complex (f : Format) where
  re : Scalar f
  im : Scalar f
  deriving DecidableEq, Repr

def Complex.conj (a : Complex f) : Complex f := ⟨a.re, negate a.im⟩

def Complex.add (a b : Complex f) : Local (Complex f) := do
  return ⟨← BinaryFloat.add a.re b.re, ← BinaryFloat.add a.im b.im⟩

def Complex.sub (a b : Complex f) : Local (Complex f) := do
  return ⟨← BinaryFloat.sub a.re b.re, ← BinaryFloat.sub a.im b.im⟩

def Complex.mul (a b : Complex f) : Local (Complex f) := do
  let rr ← BinaryFloat.mul a.re b.re
  let ii ← BinaryFloat.mul a.im b.im
  let ri ← BinaryFloat.mul a.re b.im
  let ir ← BinaryFloat.mul a.im b.re
  return ⟨← BinaryFloat.sub rr ii, ← BinaryFloat.add ri ir⟩

/-- Same-precision quotient (#855), with every internal real division
totalized, including both reciprocal scale factors. -/
def Complex.div (x y : Complex f) : Local (Complex f) := do
  let s ← BinaryFloat.add (absolute y.re) (absolute y.im)
  let t ← realDiv (one f) s
  let a ← BinaryFloat.mul x.re t
  let b ← BinaryFloat.mul x.im t
  let c ← BinaryFloat.mul y.re t
  let d ← BinaryFloat.mul y.im t
  let v ← BinaryFloat.add (← BinaryFloat.mul c c) (← BinaryFloat.mul d d)
  let u ← realDiv (one f) v
  let re ← BinaryFloat.mul (← BinaryFloat.add (← BinaryFloat.mul a c) (← BinaryFloat.mul b d)) u
  let im ← BinaryFloat.mul (← BinaryFloat.sub (← BinaryFloat.mul b c) (← BinaryFloat.mul a d)) u
  return ⟨re, im⟩

def Complex.inverse (y : Complex f) := Complex.div ⟨one f, zero f⟩ y

/-- The fixed-order cell kernels use the supplied coefficient representation throughout. -/
structure CellOps (α : Type) where
  zero : α
  isZero : α → Bool
  isOne : α → Bool
  add : α → α → Local α
  mul : α → α → Local α

def realOps (f : Format) : CellOps (Scalar f) :=
  ⟨zero f, isZero, fun a => eqIEEE a (one f), add, mul⟩

def complexOps (f : Format) : CellOps (Complex f) :=
  ⟨⟨zero f, zero f⟩, fun a => isZero a.re && isZero a.im,
    fun a => eqIEEE a.re (one f) && isZero a.im, Complex.add, Complex.mul⟩

/-- old and input are reads. The zero-coefficient paths bypass those reads,
including on exceptional data. The dot loop follows increasing p. -/
def dotUpdate {α : Type} (op : CellOps α) (alpha beta : α) (old : Unit → α)
    (count : Nat) (input : Nat → α × α) : Local α := do
  let base ← if op.isZero beta then pure op.zero
    else if op.isOne beta then pure (old ()) else op.mul beta (old ())
  if count == 0 || op.isZero alpha then return base
  let mut acc := op.zero
  for p in [:count] do
    let (left, right) := input p
    acc ← op.add acc (← op.mul left right)
  let scaled ← if op.isOne alpha then pure acc else op.mul alpha acc
  op.add base scaled

/-- Integer diagonal weights are exactly representable in the selected width.
The binary64 bound agrees with vdiagonal_validate. -/
structure Weight (f : Format) where
  integer : Int
  nonzero : integer ≠ 0
  bounded : integer.natAbs ≤ 2 * hidden f

def Weight.ofInt? (f : Format) (i : Int) : Option (Weight f) :=
  if h : i ≠ 0 ∧ i.natAbs ≤ 2 * hidden f then some ⟨i, h.1, h.2⟩ else none

def Weight.scalar (w : Weight f) : Scalar f := (roundRNE f w.integer).value

def diagonalScale (x : Scalar f) (w : Weight f) := mul x w.scalar

def adjointCell (x : Scalar f) (target source : Weight f) : Local (Scalar f) := do
  ieeeDiv (← diagonalScale x target) source.scalar

def Complex.diagonalScale (x : Complex f) (w : Weight f) (conjugate : Bool) :
    Local (Complex f) := do
  let im := if conjugate then negate x.im else x.im
  return ⟨← BinaryFloat.diagonalScale x.re w, ← BinaryFloat.diagonalScale im w⟩

/-- At transposed position (column,row), using the target weight of the
original row and the source weight of the original column. -/
def Complex.adjointCell (x : Complex f) (target source : Weight f) (conjugate : Bool) :
    Local (Complex f) := do
  let im := if conjugate then negate x.im else x.im
  return ⟨← BinaryFloat.adjointCell x.re target source, ← BinaryFloat.adjointCell im target source⟩

theorem realDiv_zero {a b : Scalar f} (h : isZero b = true) :
    realDiv a b = mul a b := by simp [realDiv, h]

theorem realDiv_nonzero {a b : Scalar f} (h : isZero b = false) :
    realDiv a b = ieeeDiv a b := by simp [realDiv, h]

private theorem magnitude_of_zero {b : Scalar f} (hb : isZero b = true) : magnitude b = 0 := by
  simpa [isZero] using hb

/-- Finite numerators totalize division by *either* signed zero to the
exclusive-or sign, with no reference exception. This includes zero numerators. -/
theorem finite_realDiv_zero {a b : Scalar f} (ha : isNaN a = false)
    (ia : isInf a = false) (hb : isZero b = true) :
    realDiv a b = ⟨zero f (negative a != negative b), {}⟩ := by
  have hm := magnitude_of_zero hb
  have bn : isNaN b = false := by simp [isNaN, hm]
  have bi : isInf b = false := by
    cases f <;> simp_all [isInf, infinityBits, hidden, Format.bias, Format.fractionBits]
  have bv : finiteValue b = 0 := by simp [finiteValue, hm]
  simp [realDiv, hb, mul, propagateNaN, ha, ia, bn, bi, bv, roundRNE,
    pure, guard]
  rfl

/-- Zero-sign identification fails for raw division: the quotients are
different infinities, although the same exception is raised in both cases. -/
theorem raw_division_separates_zeros (f : Format) :
    ieeeDiv (one f) (zero f) = ⟨infinity f, { divideByZero := true }⟩ ∧
    ieeeDiv (one f) (zero f true) = ⟨infinity f true, { divideByZero := true }⟩ ∧
    infinity f ≠ infinity f true := by
  cases f <;> decide

/-- Non-NaN inputs may produce a NaN under either multiplication or
totalized division. This holds for both signs of infinity and zero. -/
theorem infinity_zero_invalid (f : Format) (si sz : Bool) :
    let x := infinity f si
    let y := zero f sz
    isNaN x = false ∧ isNaN y = false ∧ isNaN (mul x y).value = true ∧
      (mul x y).flags = { invalid := true } ∧ realDiv x y = mul x y := by
  cases f <;> cases si <;> cases sz <;> decide

/-- An empty contraction only scales the prior destination, independent of alpha,
including exceptional coefficients. The unit beta path preserves its raw bits. -/
theorem empty_dot_preserves {α : Type} (op : CellOps α) (alpha beta : α)
    (old : Unit → α) (input : Nat → α × α) (nz : op.isZero beta = false)
    (oneBeta : op.isOne beta = true) :
    dotUpdate op alpha beta old 0 input = ⟨old (), {}⟩ := by
  simp [dotUpdate, nz, oneBeta, bind, pure, Flags.merge]

/-- With a zero alpha, even nonempty or exceptional input cells cannot
contribute a result or a local exception. -/
theorem zero_alpha_skips_inputs {α : Type} (op : CellOps α) (alpha beta : α)
    (old : Unit → α) (count : Nat) (input other : Nat → α × α)
    (ha : op.isZero alpha = true) :
    dotUpdate op alpha beta old count input = dotUpdate op alpha beta old count other := by
  simp [dotUpdate, ha]

/-- Zero beta discards the prior destination, including its payload bits.
The two evaluations agree on both the returned cell and the local flags. -/
theorem zero_beta_skips_old {α : Type} (op : CellOps α) (alpha beta : α)
    (old other : Unit → α) (count : Nat) (input : Nat → α × α)
    (hb : op.isZero beta = true) :
    dotUpdate op alpha beta old count input = dotUpdate op alpha beta other count input := by
  simp [dotUpdate, hb]

/-! ### One-operation observations on related non-NaN inputs -/

/-- The input domain for one operation excludes NaNs. It identifies the two
signed zeros and otherwise requires bit identity. -/
def RelatedInputs (a b : Scalar f) : Prop :=
  isNaN a = false ∧ isNaN b = false ∧ (a = b ∨ (isZero a = true ∧ isZero b = true))

inductive Observation (f : Format) where
  | zero
  | nan
  | bits (value : BitVec f.width)
  deriving DecidableEq

/-- Used only at the end of a single operation. -/
def observe (a : Scalar f) : Observation f :=
  if isZero a then .zero else if isNaN a then .nan else .bits a.bits

def observeLocal (r : Local (Scalar f)) := (observe r.value, r.flags)

private theorem observe_zero (s : Bool) : observe (zero f s) = .zero := by
  cases f <;> cases s <;> decide

private theorem observe_round (q : Rat) (s t : Bool) :
    observeLocal (roundRNE f q s) = observeLocal (roundRNE f q t) := by
  by_cases h : q == 0
  · simp [roundRNE, h, observeLocal, pure, Id.run, observe_zero]
  · simp [roundRNE, h]

private theorem zero_facts {z : Scalar f} (h : isZero z = true) :
    isNaN z = false ∧ isInf z = false ∧ finiteValue z = 0 := by
  have m := magnitude_of_zero h
  refine ⟨by simp [isNaN, m], ?_, by simp [finiteValue, m]⟩
  cases f <;> simp_all [isInf, infinityBits, hidden, Format.bias, Format.fractionBits]

private theorem noNaN {a b : Scalar f} (ha : isNaN a = false) (hb : isNaN b = false) :
    propagateNaN a b = none := by
  simp [propagateNaN, guard, ha, hb]

private theorem add_zero_left {z w y : Scalar f} (hz : isZero z = true)
    (hw : isZero w = true) (hy : isNaN y = false) :
    observeLocal (add z y) = observeLocal (add w y) := by
  obtain ⟨zn, zi, zv⟩ := zero_facts hz
  obtain ⟨wn, wi, wv⟩ := zero_facts hw
  cases hi : isInf y <;>
    simp [add, Id.run, pure, noNaN zn hy, noNaN wn hy, zi, wi, hi, zv, wv] <;> apply observe_round

private theorem add_zero_right {x z w : Scalar f} (hx : isNaN x = false)
    (hz : isZero z = true) (hw : isZero w = true) :
    observeLocal (add x z) = observeLocal (add x w) := by
  obtain ⟨zn, zi, zv⟩ := zero_facts hz
  obtain ⟨wn, wi, wv⟩ := zero_facts hw
  cases hi : isInf x <;>
    simp [add, Id.run, pure, noNaN hx zn, noNaN hx wn, zi, wi, hi, zv, wv] <;> apply observe_round

private theorem mul_zero_left {z w y : Scalar f} (hz : isZero z = true)
    (hw : isZero w = true) (hy : isNaN y = false) :
    observeLocal (mul z y) = observeLocal (mul w y) := by
  obtain ⟨zn, zi, zv⟩ := zero_facts hz
  obtain ⟨wn, wi, wv⟩ := zero_facts hw
  cases hi : isInf y <;>
    simp [mul, Id.run, pure, noNaN zn hy, noNaN wn hy, zi, wi, hi, hz, hw, zv, wv] <;> apply observe_round

private theorem mul_zero_right {x z w : Scalar f} (hx : isNaN x = false)
    (hz : isZero z = true) (hw : isZero w = true) :
    observeLocal (mul x z) = observeLocal (mul x w) := by
  obtain ⟨zn, zi, zv⟩ := zero_facts hz
  obtain ⟨wn, wi, wv⟩ := zero_facts hw
  cases hi : isInf x <;>
    simp [mul, Id.run, pure, noNaN hx zn, noNaN hx wn, zi, wi, hi, hz, hw, zv, wv] <;> apply observe_round

private theorem div_zero_left {z w y : Scalar f} (hz : isZero z = true)
    (hw : isZero w = true) (hy : isNaN y = false) :
    observeLocal (realDiv z y) = observeLocal (realDiv w y) := by
  cases h : isZero y with
  | true => simpa [realDiv, h] using mul_zero_left hz hw hy
  | false =>
    obtain ⟨zn, zi, zv⟩ := zero_facts hz
    obtain ⟨wn, wi, wv⟩ := zero_facts hw
    cases hi : isInf y with
    | false =>
      simp [realDiv, h, ieeeDiv, noNaN zn hy, noNaN wn hy, hi, zi, wi, zv, wv, Id.run, pure]
      apply observe_round
    | true =>
      simp [realDiv, h, ieeeDiv, noNaN zn hy, noNaN wn hy, hi, zi, wi, Id.run, pure,
        observeLocal, observe_zero]

private theorem div_zero_right {x z w : Scalar f} (hx : isNaN x = false)
    (hz : isZero z = true) (hw : isZero w = true) :
    observeLocal (realDiv x z) = observeLocal (realDiv x w) := by
  simpa [realDiv, hz, hw] using mul_zero_right hx hz hw

private theorem magnitude_negate (a : Scalar f) : magnitude (negate a) = magnitude a := by
  cases f <;> simp [negate, signed, fromBits, magnitude, signBit, Format.width, BitVec.toNat_ofNat]
  all_goals split <;> omega

/-- Flipping the sign bit realizes exact negation on finite values, and
preserves the exceptional domain of the partial decoder. -/
theorem denote_negate (a : Scalar f) : denote? (negate a) = (denote? a).map Neg.neg := by
  have signed_sign (s : Bool) (n : Nat) (bound : n < signBit f) :
      negative (signed f s n) = s := by
    cases f <;> cases s <;> simp [negative, signed, fromBits, signBit, Format.width] at * <;> omega
  have pos : 0 < signBit f := by cases f <;> decide
  have sign := signed_sign (!negative a) (magnitude a) (Nat.mod_lt _ pos)
  change negative (negate a) = !negative a at sign
  simp only [denote?, isInf, isNaN, magnitude_negate]
  split <;> rename_i h
  · simp only [h, ite_true, Option.map_none]
  · simp only [h, finiteValue, magnitude_negate, sign]
    cases negative a <;> simp

private theorem negate_related {a b : Scalar f} (h : RelatedInputs a b) :
    RelatedInputs (negate a) (negate b) := by
  obtain ⟨ha, hb, eq | ⟨za, zb⟩⟩ := h
  · subst b
    simp_all [RelatedInputs, isNaN, magnitude_negate]
  · exact ⟨by simpa [isNaN, magnitude_negate] using ha,
           by simpa [isNaN, magnitude_negate] using hb, Or.inr
           ⟨by simpa [isZero, magnitude_negate] using za, by simpa [isZero, magnitude_negate] using zb⟩⟩

private theorem of_zero_substitutions {β : Type} (op : Scalar f → Scalar f → β)
    (left : ∀ {z w y}, isZero z = true → isZero w = true → isNaN y = false → op z y = op w y)
    (right : ∀ {x z w}, isNaN x = false → isZero z = true → isZero w = true → op x z = op x w)
    {a a' b b' : Scalar f} (ha : RelatedInputs a a') (hb : RelatedInputs b b') :
    op a b = op a' b' := by
  refine Eq.trans (b := op a' b) ?_ ?_
  · rcases ha.2.2 with rfl | ⟨za, za'⟩
    · rfl
    · exact left za za' hb.1
  · rcases hb.2.2 with rfl | ⟨zb, zb'⟩
    · rfl
    · exact right ha.2.1 zb zb'

theorem add_one_step {a a' b b' : Scalar f} (ha : RelatedInputs a a') (hb : RelatedInputs b b') :
    observeLocal (add a b) = observeLocal (add a' b') :=
  of_zero_substitutions (fun x y => observeLocal (add x y)) add_zero_left add_zero_right ha hb

theorem sub_one_step {a a' b b' : Scalar f} (ha : RelatedInputs a a') (hb : RelatedInputs b b') :
    observeLocal (sub a b) = observeLocal (sub a' b') := by
  simpa [sub, noNaN ha.1 hb.1, noNaN ha.2.1 hb.2.1] using add_one_step ha (negate_related hb)

theorem mul_one_step {a a' b b' : Scalar f} (ha : RelatedInputs a a') (hb : RelatedInputs b b') :
    observeLocal (mul a b) = observeLocal (mul a' b') :=
  of_zero_substitutions (fun x y => observeLocal (mul x y)) mul_zero_left mul_zero_right ha hb

theorem realDiv_one_step {a a' b b' : Scalar f} (ha : RelatedInputs a a') (hb : RelatedInputs b b') :
    observeLocal (realDiv a b) = observeLocal (realDiv a' b') :=
  of_zero_substitutions (fun x y => observeLocal (realDiv x y)) div_zero_left div_zero_right ha hb

private theorem eq_zero_left {z y : Scalar f} (hz : isZero z = true) (hy : isNaN y = false) :
    eqIEEE z y = isZero y := by
  have zn := (zero_facts hz).1
  cases h : isZero y with
  | true => simp [eqIEEE, zn, hy, hz, h]
  | false =>
    have ne : z.bits ≠ y.bits := by
      intro e
      have same : z = y := by cases z; cases y; congr
      simp_all
    simp [eqIEEE, zn, hy, hz, h, ne]

private theorem eq_zero_right {x z : Scalar f} (hx : isNaN x = false) (hz : isZero z = true) :
    eqIEEE x z = isZero x := by
  rw [← eq_zero_left hz hx]
  simp [eqIEEE, Bool.and_comm, Bool.or_comm, BEq.comm]

private theorem lt_zero_left {z y : Scalar f} (hz : isZero z = true) (hy : isNaN y = false) :
    ltIEEE z y = (!isZero y && !negative y) := by
  have zn := (zero_facts hz).1
  rcases h : isZero y with _ | _
  · have pos : 0 < magnitude y := Nat.pos_of_ne_zero (by simpa [isZero] using h)
    cases sz : negative z <;> cases sy : negative y <;>
      simp [ltIEEE, zn, hy, eq_zero_left hz hy, h, sz, sy, magnitude_of_zero hz, pos]
  · simp [ltIEEE, zn, hy, eq_zero_left hz hy, h]

private theorem lt_zero_right {x z : Scalar f} (hx : isNaN x = false) (hz : isZero z = true) :
    ltIEEE x z = (!isZero x && negative x) := by
  have zn := (zero_facts hz).1
  rcases h : isZero x with _ | _
  · have pos : 0 < magnitude x := Nat.pos_of_ne_zero (by simpa [isZero] using h)
    cases sx : negative x <;> cases sz : negative z <;>
      simp [ltIEEE, hx, zn, eq_zero_right hx hz, h, sz, sx, magnitude_of_zero hz, pos]
  · simp [ltIEEE, hx, zn, eq_zero_right hx hz, h]

theorem comparisons_one_step {a a' b b' : Scalar f} (ha : RelatedInputs a a') (hb : RelatedInputs b b') :
    eqIEEE a b = eqIEEE a' b' ∧ ltIEEE a b = ltIEEE a' b' := by
  constructor
  · exact of_zero_substitutions eqIEEE (fun hz hw hy => (eq_zero_left hz hy).trans (eq_zero_left hw hy).symm)
      (fun hx hz hw => (eq_zero_right hx hz).trans (eq_zero_right hx hw).symm) ha hb
  · exact of_zero_substitutions ltIEEE (fun hz hw hy => (lt_zero_left hz hy).trans (lt_zero_left hw hy).symm)
      (fun hx hz hw => (lt_zero_right hx hz).trans (lt_zero_right hx hw).symm) ha hb

/-- The observation compares ordinary nonzero values by all their bits. It
identifies the two zero signs and observes arithmetic NaNs by class. -/
theorem observe_eq_iff (a b : Scalar f) : observe a = observe b ↔
    a = b ∨ (isZero a = true ∧ isZero b = true) ∨ (isNaN a = true ∧ isNaN b = true) := by
  have bits : a.bits = b.bits ↔ a = b := by cases a; cases b; simp
  by_cases eq : a = b
  · simp [eq]
  · cases za : isZero a <;> cases zb : isZero b <;> cases na : isNaN a <;> cases nb : isNaN b <;>
      simp_all [observe, zero_facts]

private theorem zero_test (f : Format) (s : Bool) : isZero (zero f s) = true := by
  cases f <;> cases s <;> decide

theorem denote_zero (f : Format) (s : Bool) : denote? (zero f s) = some 0 := by
  obtain ⟨hn, hi, hv⟩ := zero_facts (zero_test f s)
  simp [denote?, hn, hi, hv]

private theorem zero_sign (f : Format) (s : Bool) : negative (zero f s) = s := by
  cases f <;> cases s <;> decide

private theorem signed_zero_of_test {z : Scalar f} (hz : isZero z = true) :
    z = zero f (negative z) := by
  have hm := magnitude_of_zero hz
  obtain ⟨bits⟩ := z
  congr 1
  apply BitVec.eq_of_toNat_eq
  have limit := bits.isLt
  by_cases high : bits.toNat ≥ signBit f <;>
    simp [negative, high] <;> cases f <;>
    simp [magnitude, signBit, Format.width] at * <;> omega

private theorem abs_zero (f : Format) (s : Bool) : absolute (zero f s) = zero f := by
  cases f <;> cases s <;> decide

private theorem add_zeros (f : Format) (s t : Bool) :
    add (zero f s) (zero f t) = ⟨zero f (s && t), {}⟩ := by
  obtain ⟨sn, si, sv⟩ := zero_facts (zero_test f s)
  obtain ⟨tn, ti, tv⟩ := zero_facts (zero_test f t)
  simp [add, noNaN sn tn, si, ti, sv, tv, Rat.zero_add, zero_sign, roundRNE, pure, Id.run]

private theorem sub_zeros (f : Format) (s t : Bool) :
    sub (zero f s) (zero f t) = ⟨zero f (s && !t), {}⟩ := by
  have neg : negate (zero f t) = zero f (!t) := by cases f <;> cases t <;> decide
  simp [sub, noNaN (zero_facts (zero_test f s)).1 (zero_facts (zero_test f t)).1,
    neg, add_zeros]

private theorem finite_mul_zero (a : Scalar f) (s : Bool)
    (hn : isNaN a = false) (hi : isInf a = false) :
    mul a (zero f s) = ⟨zero f (negative a != s), {}⟩ := by
  simpa [realDiv_zero (zero_test f s), zero_sign] using finite_realDiv_zero hn hi (zero_test f s)

private theorem mul_zeros (f : Format) (s t : Bool) :
    mul (zero f s) (zero f t) = ⟨zero f (s != t), {}⟩ := by
  obtain ⟨hn, hi, _⟩ := zero_facts (zero_test f s)
  simpa [zero_sign] using finite_mul_zero (zero f s) t hn hi

private theorem one_div_zero (f : Format) :
    realDiv (one f) (zero f) = ⟨zero f, {}⟩ := by
  have hn : isNaN (one f) = false := by cases f <;> decide
  have hi : isInf (one f) = false := by cases f <;> decide
  have pos : negative (one f) = false := by cases f <;> decide
  simpa [zero_sign, pos] using finite_realDiv_zero hn hi (zero_test f false)

private theorem bind_empty {α β : Type} (a : α) (k : α → Local β) :
    (⟨a, {}⟩ : Local α) >>= k = k a := by
  cases h : k a with
  | mk b flags => simp [Bind.bind, h, Flags.merge]

/-- Exact signed-zero components and all five reference flags for the ordered
quotient of any finite binary32 or binary64 numerator by any complex zero. -/
theorem Complex.div_signed_zero (x : Complex f) (c d : Bool)
    (reNotNaN : isNaN x.re = false) (reNotInf : isInf x.re = false)
    (imNotNaN : isNaN x.im = false) (imNotInf : isInf x.im = false) :
    Complex.div x ⟨zero f c, zero f d⟩ =
      ⟨⟨zero f ((negative x.re != c) && (negative x.im != d)),
        zero f ((negative x.im != c) && (negative x.re == d))⟩, {}⟩ := by
  simp only [Complex.div, abs_zero, add_zeros, one_div_zero, mul_zeros, sub_zeros,
    finite_mul_zero x.re false reNotNaN reNotInf, finite_mul_zero x.im false imNotNaN imNotInf,
    bind_empty, Bool.false_and, bne_self_eq_false, Bool.bne_false]
  cases negative x.re <;> cases negative x.im <;> cases c <;> cases d <;> rfl

/-- Inversion uses the numerator (1,+0), including when either component of
the divisor is negative zero. -/
theorem Complex.inverse_signed_zero (f : Format) (c d : Bool) :
    Complex.inverse ⟨zero f c, zero f d⟩ =
      ⟨⟨zero f (c && d), zero f (c && !d)⟩, {}⟩ := by
  have hn : isNaN (one f) = false := by cases f <;> decide
  have hi : isInf (one f) = false := by cases f <;> decide
  have pos : negative (one f) = false := by cases f <;> decide
  obtain ⟨zn, zi, _⟩ := zero_facts (zero_test f false)
  simpa [Complex.inverse, pos, zero_sign] using
    Complex.div_signed_zero (⟨one f, zero f⟩ : Complex f) c d hn hi zn zi

/-- Both zero tests in the chosen representation suffice to recover the full
result of the reference graph, including the signs of the returned zeros. -/
theorem Complex.div_zero_components (x y : Complex f)
    (reNotNaN : isNaN x.re = false) (reNotInf : isInf x.re = false)
    (imNotNaN : isNaN x.im = false) (imNotInf : isInf x.im = false)
    (reZero : isZero y.re = true) (imZero : isZero y.im = true) :
    div x y = ⟨⟨zero f ((negative x.re != negative y.re) && (negative x.im != negative y.im)),
      zero f ((negative x.im != negative y.re) && (negative x.re == negative y.im))⟩, {}⟩ := by
  have h := div_signed_zero x (negative y.re) (negative y.im) reNotNaN reNotInf imNotNaN imNotInf
  rwa [← signed_zero_of_test reZero, ← signed_zero_of_test imZero] at h

end VastitasOracle.BinaryFloat
