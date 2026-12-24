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

/-- `n / d` rounded to the nearest natural, ties to even. -/
private def rne (n d : Nat) : Nat :=
  if 2 * (n % d) > d || (2 * (n % d) == d && n / d % 2 == 1) then n / d + 1 else n / d

/-- Encode a significand rounded at spacing `2^spacing`. A significand that
rounded up to the next binade carries into it. Test tininess after rounding,
including the boundary where a subnormal input rounds to the smallest normal. -/
private def roundTail (f : Format) (negative inexact : Bool) (spacing : Int) (mantissa : Nat) :
    Local (Scalar f) :=
  let carry := mantissa == 2 * hidden f
  let mantissa := if carry then hidden f else mantissa
  let spacing := if carry then spacing + 1 else spacing
  let unbiased := spacing + (f.fractionBits : Int)
  if unbiased > (f.bias : Int) then ⟨infinity f negative, { overflow := true, inexact := true }⟩
  else if mantissa < hidden f then ⟨signed f negative mantissa, { underflow := inexact, inexact }⟩
  else ⟨signed f negative ((unbiased + (f.bias : Int)).toNat * hidden f + (mantissa - hidden f)),
    { inexact }⟩

/-- Quantize on adjacent representable values: select the binade of the
magnitude, round its significand by `rne`, and encode it by `roundTail`. -/
def roundRNE (f : Format) (q : Rat) (negativeZero := false) : Local (Scalar f) :=
  if q == 0 then pure (zero f negativeZero) else
  let mag : Rat := if q < 0 then -q else q
  let top : Int := (mag.num.natAbs.log2 : Int) - (mag.den.log2 : Int)
  let exponent := if mag < pow2 top then top - 1 else top
  let spacing := max (exponent - (f.fractionBits : Int)) (1 - (f.bias : Int) - (f.fractionBits : Int))
  let scaled := mag / pow2 spacing
  roundTail f (decide (q < 0)) (scaled.num.natAbs % scaled.den != 0) spacing
    (rne scaled.num.natAbs scaled.den)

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
  · simp [roundRNE, h, observeLocal, pure, observe_zero]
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

/-! ### Relations closed under the operations

A NaN operand gives a NaN result, so one observation of all NaNs closes the
one-step relation without a domain hypothesis. Flags are outside both relations:
a signaling operand raises invalid and a quiet one does not. Neither relation
permits a rewrite of a program. -/

private theorem magnitude_fromBits (n : Nat) : magnitude (fromBits f n) = n % signBit f := by
  cases f <;> simp only [magnitude, fromBits, signBit, Format.width, BitVec.toNat_ofNat] <;>
    exact Nat.mod_mod_of_dvd _ (by decide)

private theorem quieted_isNaN {a : Scalar f} (h : isNaN a = true) :
    isNaN (fromBits f (a.bits.toNat ||| quietBit f)) = true := by
  simp only [isNaN, decide_eq_true_eq, magnitude_fromBits] at h ⊢
  refine Nat.lt_of_lt_of_le h ?_
  simp only [magnitude, signBit]
  rw [Nat.or_mod_two_pow]
  exact Nat.left_le_or

private theorem propagated {a b : Scalar f} (h : isNaN a = true ∨ isNaN b = true) :
    ∃ r, propagateNaN a b = some r ∧ isNaN r.value = true := by
  by_cases ha : isNaN a = true
  · exact ⟨_, by simp [propagateNaN, guard, ha]; rfl, quieted_isNaN ha⟩
  · have hb : isNaN b = true := h.resolve_left ha
    exact ⟨_, by simp [propagateNaN, guard, ha, hb]; rfl, quieted_isNaN hb⟩

theorem add_nan {a b : Scalar f} (h : isNaN a = true ∨ isNaN b = true) :
    isNaN (add a b).value = true := by
  obtain ⟨r, e, n⟩ := propagated h
  simpa [add, e, Id.run, pure] using n

theorem sub_nan {a b : Scalar f} (h : isNaN a = true ∨ isNaN b = true) :
    isNaN (sub a b).value = true := by
  obtain ⟨r, e, n⟩ := propagated h
  simpa [sub, e] using n

theorem mul_nan {a b : Scalar f} (h : isNaN a = true ∨ isNaN b = true) :
    isNaN (mul a b).value = true := by
  obtain ⟨r, e, n⟩ := propagated h
  simpa [mul, e, Id.run, pure] using n

theorem ieeeDiv_nan {a b : Scalar f} (h : isNaN a = true ∨ isNaN b = true) :
    isNaN (ieeeDiv a b).value = true := by
  obtain ⟨r, e, n⟩ := propagated h
  simpa [ieeeDiv, e, Id.run, pure] using n

theorem realDiv_nan {a b : Scalar f} (h : isNaN a = true ∨ isNaN b = true) :
    isNaN (realDiv a b).value = true := by
  unfold realDiv
  split
  · exact mul_nan h
  · exact ieeeDiv_nan h

/-- Equal bits, or two NaNs. An execution that leaves the sign, the payload and
the quiet bit of a NaN open returns a value that agrees with the reference. -/
def Agree (a b : Scalar f) : Prop := a = b ∨ (isNaN a = true ∧ isNaN b = true)

theorem Agree.refl (a : Scalar f) : Agree a a := .inl rfl

theorem Agree.symm {a b : Scalar f} : Agree a b → Agree b a
  | .inl h => .inl h.symm
  | .inr h => .inr ⟨h.2, h.1⟩

theorem Agree.trans {a b c : Scalar f} : Agree a b → Agree b c → Agree a c
  | .inl rfl, h => h
  | h, .inl rfl => h
  | .inr h, .inr g => .inr ⟨h.1, g.2⟩

/-- Agreement is the finer relation: it keeps the sign of a zero. -/
theorem Agree.observe {a b : Scalar f} (h : Agree a b) : observe a = observe b :=
  (observe_eq_iff a b).mpr (h.imp_right .inr)

private theorem agree_of_nan {op : Scalar f → Scalar f → Local (Scalar f)}
    (nan : ∀ {a b}, (isNaN a = true ∨ isNaN b = true) → isNaN (op a b).value = true)
    {a a' b b' : Scalar f} (ha : Agree a a') (hb : Agree b b') :
    Agree (op a b).value (op a' b').value := by
  rcases ha with rfl | ⟨h, h'⟩
  · rcases hb with rfl | ⟨g, g'⟩
    · exact .refl _
    · exact .inr ⟨nan (.inr g), nan (.inr g')⟩
  · exact .inr ⟨nan (.inl h), nan (.inl h')⟩

theorem add_agree {a a' b b' : Scalar f} (ha : Agree a a') (hb : Agree b b') :
    Agree (add a b).value (add a' b').value := agree_of_nan add_nan ha hb

theorem sub_agree {a a' b b' : Scalar f} (ha : Agree a a') (hb : Agree b b') :
    Agree (sub a b).value (sub a' b').value := agree_of_nan sub_nan ha hb

theorem mul_agree {a a' b b' : Scalar f} (ha : Agree a a') (hb : Agree b b') :
    Agree (mul a b).value (mul a' b').value := agree_of_nan mul_nan ha hb

theorem ieeeDiv_agree {a a' b b' : Scalar f} (ha : Agree a a') (hb : Agree b b') :
    Agree (ieeeDiv a b).value (ieeeDiv a' b').value := agree_of_nan ieeeDiv_nan ha hb

theorem realDiv_agree {a a' b b' : Scalar f} (ha : Agree a a') (hb : Agree b b') :
    Agree (realDiv a b).value (realDiv a' b').value := agree_of_nan realDiv_nan ha hb

private theorem observed_cases {a b : Scalar f} (h : observe a = observe b) :
    (isNaN a = true ∧ isNaN b = true) ∨ RelatedInputs a b := by
  rcases (observe_eq_iff a b).mp h with rfl | z | n
  · cases n : isNaN a
    · exact .inr ⟨n, n, .inl rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨(zero_facts z.1).1, (zero_facts z.2).1, .inr z⟩
  · exact .inl n

private theorem observe_of_nan {op : Scalar f → Scalar f → Local (Scalar f)}
    (nan : ∀ {a b}, (isNaN a = true ∨ isNaN b = true) → isNaN (op a b).value = true)
    (step : ∀ {a a' b b'}, RelatedInputs a a' → RelatedInputs b b' →
      observeLocal (op a b) = observeLocal (op a' b'))
    {a a' b b' : Scalar f} (ha : observe a = observe a') (hb : observe b = observe b') :
    observe (op a b).value = observe (op a' b').value := by
  rcases observed_cases ha with ⟨h, h'⟩ | ra
  · exact Agree.observe (.inr ⟨nan (.inl h), nan (.inl h')⟩)
  · rcases observed_cases hb with ⟨g, g'⟩ | rb
    · exact Agree.observe (.inr ⟨nan (.inr g), nan (.inr g')⟩)
    · exact congrArg Prod.fst (step ra rb)

theorem add_observe {a a' b b' : Scalar f} (ha : observe a = observe a') (hb : observe b = observe b') :
    observe (add a b).value = observe (add a' b').value := observe_of_nan add_nan add_one_step ha hb

theorem sub_observe {a a' b b' : Scalar f} (ha : observe a = observe a') (hb : observe b = observe b') :
    observe (sub a b).value = observe (sub a' b').value := observe_of_nan sub_nan sub_one_step ha hb

theorem mul_observe {a a' b b' : Scalar f} (ha : observe a = observe a') (hb : observe b = observe b') :
    observe (mul a b).value = observe (mul a' b').value := observe_of_nan mul_nan mul_one_step ha hb

/-- Raw IEEE division has no such theorem, by `raw_division_separates_zeros`. -/
theorem realDiv_observe {a a' b b' : Scalar f} (ha : observe a = observe a')
    (hb : observe b = observe b') : observe (realDiv a b).value = observe (realDiv a' b').value :=
  observe_of_nan realDiv_nan realDiv_one_step ha hb

/-- Both comparisons return the same Booleans on observed operands, so also on
operands that agree. -/
theorem comparisons_observe {a a' b b' : Scalar f} (ha : observe a = observe a')
    (hb : observe b = observe b') : eqIEEE a b = eqIEEE a' b' ∧ ltIEEE a b = ltIEEE a' b' := by
  rcases observed_cases ha with ⟨h, h'⟩ | ra
  · simp [eqIEEE, ltIEEE, h, h']
  · rcases observed_cases hb with ⟨g, g'⟩ | rb
    · simp [eqIEEE, ltIEEE, g, g']
    · exact comparisons_one_step ra rb

/-- The zero guard of totalized division does not separate observed divisors. -/
theorem isZero_observe {a b : Scalar f} (h : observe a = observe b) : isZero a = isZero b := by
  have nonzero {c : Scalar f} (n : isNaN c = true) : isZero c = false := by
    cases z : isZero c
    · rfl
    · simp [(zero_facts z).1] at n
  rcases observed_cases h with ⟨n, n'⟩ | ⟨-, -, rfl | ⟨z, z'⟩⟩
  · rw [nonzero n, nonzero n']
  · rfl
  · rw [z, z']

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

/-! ## Correct rounding (#758)

`roundRNE` returns a finite value nearest to its argument and an even encoding
on a tie. It overflows exactly from the IEEE threshold and raises inexact exactly
when its result differs from the argument. On finite operands the four
arithmetic primitives round the exact result, and the comparisons decide the
order of the denoted values. -/

section Rounding

private theorem pow2_eq (e : Int) : pow2 e = (2 : Rat) ^ e := by
  unfold pow2
  split <;> rename_i h
  · have : e = -((e.natAbs : Nat) : Int) := by omega
    rw [this, Rat.zpow_neg, Rat.zpow_natCast, Rat.divInt_eq_div]
    simp [Rat.div_def]
  · have h' : (2 : Rat) ^ e = (2 : Rat) ^ ((e.toNat : Nat) : Int) := by
      rw [Int.toNat_of_nonneg (by omega)]
    rw [h', Rat.zpow_natCast, Rat.natCast_pow]; rfl

private theorem pow2_add (a b : Int) : pow2 (a + b) = pow2 a * pow2 b := by
  simp only [pow2_eq]; exact Rat.zpow_add (by decide) a b

private theorem pow2_pos (e : Int) : 0 < pow2 e := by
  rw [pow2_eq]; exact Rat.zpow_pos (by decide)

private theorem pow2_natCast (n : Nat) : pow2 (n : Int) = ((2 ^ n : Nat) : Rat) := by
  rw [pow2_eq, Rat.zpow_natCast]; simp


private theorem nonneg_eq_div {x : Rat} (h : 0 ≤ x) :
    x = (x.num.natAbs : Rat) / (x.den : Rat) := by
  have hn : 0 ≤ x.num := Rat.num_nonneg.mpr h
  have cast : ((x.num.natAbs : Int) : Rat) = (x.num : Rat) := by rw [Int.natAbs_of_nonneg hn]
  have e := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div, ← cast] at e
  exact e.symm

/-- One comparison selects the binade between two adjacent candidates. -/
private theorem binade_select {mag : Rat} {t : Int} (lo : pow2 (t - 1) < mag)
    (hi : mag < pow2 (t + 1)) :
    pow2 (if mag < pow2 t then t - 1 else t) ≤ mag ∧
      mag < pow2 ((if mag < pow2 t then t - 1 else t) + 1) := by
  by_cases h : mag < pow2 t
  · rw [ite_eq_left h, Int.sub_add_cancel]
    exact ⟨Rat.le_of_lt lo, h⟩
  · rw [ite_eq_right h]
    exact ⟨Rat.not_lt.mp h, hi⟩

/-- The binary logarithms of a numerator and denominator bracket their ratio
within two binades. -/
private theorem ratio_bracket {N D : Nat} (hn : N ≠ 0) (hd : D ≠ 0) :
    pow2 ((N.log2 : Int) - (D.log2 : Int) - 1) < (N : Rat) / (D : Rat) ∧
      (N : Rat) / (D : Rat) < pow2 ((N.log2 : Int) - (D.log2 : Int) + 1) := by
  have na := Nat.log2_self_le hn
  have nb := Nat.lt_log2_self (n := N)
  have da := Nat.log2_self_le hd
  have db := Nat.lt_log2_self (n := D)
  generalize N.log2 = a at *
  generalize D.log2 = b at *
  have dpos : (0 : Rat) < (D : Rat) := by
    have : 0 < D := by omega
    exact_mod_cast this
  have cast {x y : Nat} (h : x ≤ y) : (x : Rat) ≤ (y : Rat) := Rat.natCast_le_natCast.mpr h
  have castlt {x y : Nat} (h : x < y) : (x : Rat) < (y : Rat) := Rat.natCast_lt_natCast.mpr h
  constructor
  · rw [Rat.lt_div_iff dpos]
    have split : pow2 (a : Int) = pow2 ((a : Int) - (b : Int) - 1) * pow2 ((b + 1 : Nat) : Int) := by
      rw [← pow2_add]; congr 1; omega
    rw [pow2_natCast, pow2_natCast] at split
    have : pow2 ((a : Int) - (b : Int) - 1) * (D : Rat) <
        pow2 ((a : Int) - (b : Int) - 1) * ((2 ^ (b + 1) : Nat) : Rat) :=
      Rat.mul_lt_mul_of_pos_left (castlt db) (pow2_pos _)
    have := cast na
    grind
  · rw [Rat.div_lt_iff dpos]
    have split : pow2 ((a + 1 : Nat) : Int) = pow2 ((a : Int) - (b : Int) + 1) * pow2 (b : Int) := by
      rw [← pow2_add]; congr 1; omega
    rw [pow2_natCast, pow2_natCast] at split
    have : pow2 ((a : Int) - (b : Int) + 1) * ((2 ^ b : Nat) : Rat) ≤
        pow2 ((a : Int) - (b : Int) + 1) * (D : Rat) :=
      Rat.mul_le_mul_of_nonneg_left (cast da) (Rat.le_of_lt (pow2_pos _))
    have := castlt nb
    grind

/-- The exponent that `roundRNE` selects brackets the magnitude. -/
private theorem exponent_bracket {mag : Rat} (h : 0 < mag) :
    let top : Int := (mag.num.natAbs.log2 : Int) - (mag.den.log2 : Int)
    let e := if mag < pow2 top then top - 1 else top
    pow2 e ≤ mag ∧ mag < pow2 (e + 1) := by
  intro top e
  have hn : mag.num.natAbs ≠ 0 := by
    have : mag.num ≠ 0 := fun z => by
      have := Rat.num_eq_zero.mp z
      grind
    omega
  have b := ratio_bracket hn mag.den_nz
  rw [← nonneg_eq_div (Rat.le_of_lt h)] at b
  exact binade_select b.1 b.2

private theorem natCast_pos {d : Nat} (hd : 0 < d) : (0 : Rat) < (d : Rat) := by
  exact_mod_cast hd

/-- Comparisons survive scaling by a positive rational. -/
private theorem scaled_lt {a b d : Rat} (hd : 0 < d) : a * d < b * d ↔ a < b :=
  Rat.mul_lt_mul_right hd

private theorem scaled_eq {a b d : Rat} (hd : 0 < d) : a * d = b * d ↔ a = b := by
  constructor
  · intro h
    have l := mt (scaled_lt (a := a) (b := b) hd).mpr
    have r := mt (scaled_lt (a := b) (b := a) hd).mpr
    have : a ≤ b ∨ b ≤ a := Rat.le_total
    grind
  · intro h; rw [h]

/-- The quotient and remainder of `n / d` as rationals, and the rounding
decision against the half. -/
private theorem rne_cases {n d : Nat} (hd : 0 < d) :
    ((n / d : Nat) : Rat) ≤ (n : Rat) / d ∧ (n : Rat) / d < ((n / d : Nat) : Rat) + 1 ∧
    ((rne n d = n / d + 1 ∧ (1 < 2 * ((n : Rat) / d - (n / d : Nat)) ∨
        (2 * ((n : Rat) / d - (n / d : Nat)) = 1 ∧ n / d % 2 = 1))) ∨
     (rne n d = n / d ∧ (2 * ((n : Rat) / d - (n / d : Nat)) < 1 ∨
        (2 * ((n : Rat) / d - (n / d : Nat)) = 1 ∧ n / d % 2 = 0)))) ∧
    ((n : Rat) / d = ((n / d : Nat) : Rat) ↔ n % d = 0) := by
  have dpos := natCast_pos hd
  have hX : (n : Rat) / d * d = n := Rat.div_mul_cancel (Rat.ne_of_gt dpos)
  have split : (n : Rat) = ((n / d : Nat) : Rat) * d + ((n % d : Nat) : Rat) := by
    have := Nat.div_add_mod n d
    have : ((d * (n / d) + n % d : Nat) : Rat) = (n : Rat) := by rw [this]
    rw [← this]; push_cast; grind
  have rlt : ((n % d : Nat) : Rat) < (d : Rat) := Rat.natCast_lt_natCast.mpr (Nat.mod_lt _ hd)
  have rnn : (0 : Rat) ≤ ((n % d : Nat) : Rat) := Rat.natCast_nonneg
  unfold rne
  generalize (n : Rat) / d = X at *
  generalize n / d = m at *
  generalize n % d = r at *
  have frac : (X - m) * d = r := by grind
  have lo : 0 ≤ X - m := by
    apply Rat.not_lt.mp; intro h
    have := (scaled_lt (a := X - m) (b := 0) dpos).mpr h
    grind
  have hi : X - m < 1 := (scaled_lt dpos).mp (by grind)
  have twice : (2 * (X - m)) * d = ((2 * r : Nat) : Rat) := by push_cast; grind
  have up : d < 2 * r ↔ 1 < 2 * (X - m) := by
    rw [← scaled_lt dpos, twice, Rat.one_mul]; exact Rat.natCast_lt_natCast.symm
  have down : 2 * r < d ↔ 2 * (X - m) < 1 := by
    rw [← scaled_lt dpos, twice, Rat.one_mul]; exact Rat.natCast_lt_natCast.symm
  have tie : 2 * r = d ↔ 2 * (X - m) = 1 := by
    rw [← scaled_eq dpos, twice, Rat.one_mul]; exact Rat.natCast_inj.symm
  refine ⟨by grind, by grind, ?_, ?_⟩
  · by_cases u : d < 2 * r
    · left; simp only [gt_iff_lt, u, decide_true, Bool.true_or, ite_true]; grind
    · by_cases e : 2 * r = d
      · rcases Nat.mod_two_eq_zero_or_one m with even | odd
        · right; simp [e, even]; grind
        · left; simp [e, odd]; grind
      · right; simp [u, e]; grind
  · constructor
    · intro z
      have : ((r : Nat) : Rat) = 0 := by rw [← frac, z]; grind
      exact_mod_cast this
    · intro z; subst z; simp at frac
      have := (scaled_eq (a := X - m) (b := 0) dpos).mp (by grind)
      grind

/-- `rne n d` is nearest to `n / d` among the naturals. -/
private theorem rne_nearest {n d : Nat} (hd : 0 < d) (j : Nat) :
    (((rne n d : Nat) : Rat) - (n : Rat) / d).abs ≤ (((j : Nat) : Rat) - (n : Rat) / d).abs := by
  obtain ⟨lo, hi, cases, -⟩ := rne_cases (n := n) hd
  generalize (n : Rat) / d = X at *
  generalize n / d = m at *
  generalize rne n d = k at *
  have jc : ((j : Nat) : Rat) ≤ (m : Rat) ∨ (m : Rat) + 1 ≤ ((j : Nat) : Rat) := by
    rcases Nat.lt_or_ge m j with h | h
    · right
      have : ((m + 1 : Nat) : Rat) ≤ ((j : Nat) : Rat) := Rat.natCast_le_natCast.mpr h
      push_cast at this; exact this
    · left; exact Rat.natCast_le_natCast.mpr h
  rcases cases with ⟨rfl, c⟩ | ⟨rfl, c⟩ <;> push_cast <;> simp only [Rat.abs] <;> grind

/-- On a tie with another natural, `rne n d` is even. -/
private theorem rne_tie {n d : Nat} (hd : 0 < d) {j : Nat} (ne : j ≠ rne n d)
    (tie : (((j : Nat) : Rat) - (n : Rat) / d).abs = (((rne n d : Nat) : Rat) - (n : Rat) / d).abs) :
    rne n d % 2 = 0 := by
  obtain ⟨lo, hi, cases, -⟩ := rne_cases (n := n) hd
  generalize (n : Rat) / d = X at *
  generalize n / d = m at *
  generalize rne n d = k at *
  have jc : j + 1 ≤ m ∨ j = m ∨ j = m + 1 ∨ m + 2 ≤ j := by omega
  have cast {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := Rat.natCast_le_natCast.mpr h
  rcases cases with ⟨rfl, c⟩ | ⟨rfl, c⟩
  · rcases jc with h | rfl | rfl | h
    · have := cast h; push_cast at this tie; simp only [Rat.abs] at tie; grind
    · push_cast at tie; simp only [Rat.abs] at tie; grind
    · omega
    · have := cast h; push_cast at this tie; simp only [Rat.abs] at tie; grind
  · rcases jc with h | rfl | rfl | h
    · have := cast h; push_cast at this tie; simp only [Rat.abs] at tie; grind
    · omega
    · push_cast at tie; simp only [Rat.abs] at tie; grind
    · have := cast h; push_cast at this tie; simp only [Rat.abs] at tie; grind

/-- `rne n d` equals `n / d` exactly when `d` divides `n`. -/
private theorem rne_exact {n d : Nat} (hd : 0 < d) :
    ((rne n d : Nat) : Rat) = (n : Rat) / d ↔ n % d = 0 := by
  obtain ⟨lo, hi, cases, exact⟩ := rne_cases (n := n) hd
  rw [← exact]
  generalize (n : Rat) / d = X at *
  generalize n / d = m at *
  generalize rne n d = k at *
  rcases cases with ⟨rfl, c⟩ | ⟨rfl, c⟩ <;> push_cast <;> grind

/-! ### Decoding -/

private theorem hidden_even : hidden f % 2 = 0 := by cases f <;> decide
private theorem hidden_pos : 0 < hidden f := by cases f <;> decide
private theorem signBit_even : signBit f % 2 = 0 := by cases f <;> decide
private theorem infinity_lt_sign : infinityBits f < signBit f := by cases f <;> decide

/-- The significand of a magnitude: its fraction, with the hidden bit when normal. -/
private def sig (f : Format) (m : Nat) : Nat := m % hidden f + if m / hidden f == 0 then 0 else hidden f

/-- The exponent of the last significand bit of a magnitude. -/
private def lsb (f : Format) (m : Nat) : Int :=
  (max 1 (m / hidden f) : Int) - (f.bias : Int) - (f.fractionBits : Int)

private theorem signed_facts {neg : Bool} {m : Nat} (h : m < signBit f) :
    magnitude (signed f neg m) = m ∧ negative (signed f neg m) = neg ∧
      (signed f neg m).bits.toNat = m + if neg then signBit f else 0 := by
  cases f <;> cases neg <;>
    simp [magnitude, negative, signed, fromBits, signBit, Format.width] at * <;> omega

private theorem finiteValue_eq (a : Scalar f) :
    finiteValue a = if negative a then -((sig f (magnitude a) : Rat) * pow2 (lsb f (magnitude a)))
      else (sig f (magnitude a) : Rat) * pow2 (lsb f (magnitude a)) := by
  unfold finiteValue sig lsb
  cases negative a <;> simp

private theorem denote_signed {neg : Bool} {m : Nat} (h : m < infinityBits f) :
    denote? (signed f neg m) = some (if neg then -((sig f m : Rat) * pow2 (lsb f m))
      else (sig f m : Rat) * pow2 (lsb f m)) := by
  obtain ⟨mag, sign, -⟩ := signed_facts (neg := neg) (Nat.lt_trans h infinity_lt_sign)
  have ni : isInf (signed f neg m) = false := by simp [isInf, mag]; omega
  have nn : isNaN (signed f neg m) = false := by simp [isNaN, mag]; omega
  simp [denote?, ni, nn, finiteValue_eq, mag, sign]

/-- Every finite scalar has a significand below two hidden bits at an exponent
from the subnormal one up to the largest normal one, with the hidden bit above
the subnormal exponent. -/
private theorem finite_shape {a : Scalar f} (hn : isNaN a = false) (hi : isInf a = false) :
    magnitude a < infinityBits f ∧ sig f (magnitude a) < 2 * hidden f ∧
    1 - (f.bias : Int) - f.fractionBits ≤ lsb f (magnitude a) ∧
    lsb f (magnitude a) ≤ (f.bias : Int) - f.fractionBits ∧
    (1 - (f.bias : Int) - f.fractionBits < lsb f (magnitude a) → hidden f ≤ sig f (magnitude a)) := by
  have lt : magnitude a < infinityBits f := by
    simp [isNaN, isInf] at hn hi; omega
  refine ⟨lt, ?_⟩
  generalize magnitude a = m at *
  cases f <;> simp [sig, lsb, hidden, infinityBits, Format.bias, Format.fractionBits] at * <;>
    (repeat' split) <;> omega

private theorem hidden32 : hidden .binary32 = 8388608 := rfl
private theorem hidden64 : hidden .binary64 = 4503599627370496 := rfl
private theorem infinity32 : infinityBits .binary32 = 2139095040 := rfl
private theorem infinity64 : infinityBits .binary64 = 9218868437227405312 := rfl
private theorem bias32 : Format.binary32.bias = 127 := rfl
private theorem bias64 : Format.binary64.bias = 1023 := rfl
private theorem bits32 : Format.binary32.fractionBits = 23 := rfl
private theorem bits64 : Format.binary64.fractionBits = 52 := rfl

/-- Rewrite the format constants to numerals and decide the Nat and Int goal. -/
local macro "format_omega" : tactic =>
  `(tactic| (cases f <;> (try unfold sig at *) <;> (try unfold lsb at *) <;>
    (try rw [hidden32] at *) <;> (try rw [hidden64] at *) <;>
    (try rw [infinity32] at *) <;> (try rw [infinity64] at *) <;>
    (try rw [bias32] at *) <;> (try rw [bias64] at *) <;>
    (try rw [bits32] at *) <;> (try rw [bits64] at *) <;>
    (try simp only [beq_iff_eq]) <;> (repeat' split) <;> omega))

private theorem isInf_infinity (neg : Bool) : isInf (infinity f neg) = true ∧ isNaN (infinity f neg) = false := by
  cases f <;> cases neg <;> decide

private theorem roundTail_infinite {neg inexact : Bool} {σ : Int} {k : Nat}
    (over : (f.bias : Int) < (if k = 2 * hidden f then σ + 1 else σ) + f.fractionBits) :
    roundTail f neg inexact σ k = ⟨infinity f neg, { overflow := true, inexact := true }⟩ := by
  unfold roundTail
  by_cases c : k = 2 * hidden f
  · simp only [c, beq_self_eq_true, ite_true] at over ⊢
    simp [show (f.bias : Int) < σ + 1 + f.fractionBits from over]
  · simp only [c, ite_false] at over
    simp [c, show (f.bias : Int) < σ + f.fractionBits from over]

private theorem pow2_succ (σ : Int) : pow2 (σ + 1) = pow2 σ * 2 := by
  rw [pow2_add]; rfl

/-- Below the overflow limit, `roundTail` encodes the significand `k` at
spacing `2^σ` with sign `neg`. Its last bit is that of `k`, or zero after a
carry into the next binade, and an exact significand raises no flag. -/
private theorem roundTail_finite {neg inexact : Bool} {σ : Int} {k : Nat}
    (lo : 1 - (f.bias : Int) - f.fractionBits ≤ σ) (kb : k ≤ 2 * hidden f)
    (normal : 1 - (f.bias : Int) - f.fractionBits < σ → hidden f ≤ k)
    (fin : (if k = 2 * hidden f then σ + 1 else σ) + f.fractionBits ≤ f.bias) :
    denote? (roundTail f neg inexact σ k).value =
        some (if neg then -((k : Rat) * pow2 σ) else (k : Rat) * pow2 σ) ∧
      negative (roundTail f neg inexact σ k).value = neg ∧
      (roundTail f neg inexact σ k).value.bits.toNat % 2 = (if k = 2 * hidden f then 0 else k % 2) ∧
      (roundTail f neg inexact σ k).flags.inexact = inexact ∧
      (inexact = false → (roundTail f neg inexact σ k).flags = {}) := by
  unfold roundTail
  by_cases c : k = 2 * hidden f
  · simp only [c, ite_true] at fin
    have nover : ¬ ((f.bias : Int) < σ + 1 + f.fractionBits) := by omega
    simp only [c, beq_self_eq_true, ite_true, gt_iff_lt, nover, ite_false, Nat.lt_irrefl, Nat.sub_self,
      Nat.add_zero]
    generalize hm : (σ + 1 + (f.fractionBits : Int) + (f.bias : Int)).toNat * hidden f = m
    have bound : m < infinityBits f := by
      subst hm; format_omega
    have sm : sig f m = hidden f := by
      subst hm; format_omega
    have lm : lsb f m = σ + 1 := by
      subst hm; format_omega
    obtain ⟨-, sign, bits⟩ := signed_facts (neg := neg) (Nat.lt_trans bound infinity_lt_sign)
    refine ⟨?_, sign, ?_, by simp, fun h => by subst h; rfl⟩
    · rw [denote_signed bound, sm, lm, pow2_succ]
      have : ((2 * hidden f : Nat) : Rat) = 2 * (hidden f : Rat) := by push_cast; rfl
      rw [this]; congr 1 <;> grind
    · rw [bits]
      have he := hidden_even (f := f); have se := signBit_even (f := f)
      subst hm; split <;> simp [Nat.add_mod, Nat.mul_mod, he, se]
  · simp only [c, ite_false] at fin
    have nover : ¬ ((f.bias : Int) < σ + f.fractionBits) := by omega
    simp only [c, beq_iff_eq, ite_false, gt_iff_lt, nover]
    by_cases sub : k < hidden f
    · simp only [sub, ite_true]
      have σe : σ = 1 - (f.bias : Int) - f.fractionBits := by
        rcases Int.lt_or_eq_of_le lo with h | h
        · exact absurd (normal h) (by omega)
        · exact h.symm
      have bound : k < infinityBits f := by
        format_omega
      have sm : sig f k = k := by
        format_omega
      have lm : lsb f k = σ := by
        format_omega
      obtain ⟨-, sign, bits⟩ := signed_facts (neg := neg) (Nat.lt_trans bound infinity_lt_sign)
      refine ⟨by rw [denote_signed bound, sm, lm], sign, ?_, by simp, fun h => by subst h; rfl⟩
      rw [bits]; have se := signBit_even (f := f)
      split <;> simp [Nat.add_mod, se]
    · simp only [sub, ite_false]
      generalize hm : (σ + (f.fractionBits : Int) + (f.bias : Int)).toNat * hidden f + (k - hidden f) = m
      have bound : m < infinityBits f := by
        subst hm; format_omega
      have sm : sig f m = k := by
        subst hm; format_omega
      have lm : lsb f m = σ := by
        subst hm; format_omega
      obtain ⟨-, sign, bits⟩ := signed_facts (neg := neg) (Nat.lt_trans bound infinity_lt_sign)
      refine ⟨by rw [denote_signed bound, sm, lm], sign, ?_, by simp, fun h => by subst h; rfl⟩
      rw [bits]
      have : m % 2 = k % 2 := by
        subst hm; format_omega
      have se := signBit_even (f := f)
      split <;> simp [Nat.add_mod, se, this]

/-! ### The rounded significand -/

/-- `roundRNE` on a nonzero argument: the binade `e` of its magnitude, the
spacing `σ` and the scaled magnitude `n / d` that `rne` rounds. -/
private theorem roundRNE_shape {q : Rat} (hq : q ≠ 0) (z : Bool) :
    ∃ (mag : Rat) (e σ : Int) (n d : Nat),
      mag = (if q < 0 then -q else q) ∧ 0 < mag ∧ pow2 e ≤ mag ∧ mag < pow2 (e + 1) ∧
      σ = max (e - (f.fractionBits : Int)) (1 - (f.bias : Int) - (f.fractionBits : Int)) ∧
      0 < d ∧ (n : Rat) / d = mag / pow2 σ ∧
      roundRNE f q z = roundTail f (decide (q < 0)) (n % d != 0) σ (rne n d) := by
  have mpos : 0 < (if q < 0 then -q else q) := by
    split
    · grind
    · have := Rat.not_lt.mp ‹¬q < 0›
      grind
  obtain ⟨lo, hi⟩ := exponent_bracket mpos
  have snn : 0 ≤ (if q < 0 then -q else q) / pow2 (max ((if (if q < 0 then -q else q) <
      pow2 ((if q < 0 then -q else q).num.natAbs.log2 - (if q < 0 then -q else q).den.log2) then
      ((if q < 0 then -q else q).num.natAbs.log2 : Int) - (if q < 0 then -q else q).den.log2 - 1
      else ((if q < 0 then -q else q).num.natAbs.log2 : Int) - (if q < 0 then -q else q).den.log2) -
      (f.fractionBits : Int)) (1 - (f.bias : Int) - (f.fractionBits : Int))) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.le_of_lt mpos) (Rat.le_of_lt (Rat.inv_pos.mpr (pow2_pos _)))
  refine ⟨_, _, _, _, _, rfl, mpos, lo, hi, rfl, Rat.den_pos _, (nonneg_eq_div snn).symm, ?_⟩
  have hq' : (q == 0) = false := by simpa using hq
  simp only [roundRNE, hq', Bool.false_eq_true, ite_false]

private theorem pow2_le {a b : Int} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  have split : pow2 b = pow2 a * pow2 ((b - a).toNat : Nat) := by
    rw [← pow2_add]; congr 1; omega
  rw [split, pow2_natCast]
  have one : (1 : Rat) ≤ ((2 ^ (b - a).toNat : Nat) : Rat) := by
    have : 1 ≤ 2 ^ (b - a).toNat := Nat.one_le_two_pow
    exact_mod_cast this
  have := pow2_pos a
  have := Rat.mul_le_mul_of_nonneg_left one (Rat.le_of_lt this)
  grind

private theorem pow2_one : pow2 1 = 2 := by
  rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, pow2_natCast]; rfl

private theorem pow2_hidden : pow2 (f.fractionBits : Int) = (hidden f : Rat) := by
  rw [pow2_natCast]; rfl

/-- The scaled magnitude lies below two hidden bits, and above one hidden bit
outside the subnormal binade. -/
private theorem scaled_bounds {mag : Rat} {e σ : Int} {n d : Nat}
    (lo : pow2 e ≤ mag) (hi : mag < pow2 (e + 1))
    (hσ : σ = max (e - (f.fractionBits : Int)) (1 - (f.bias : Int) - (f.fractionBits : Int)))
    (hX : (n : Rat) / d = mag / pow2 σ) :
    (n : Rat) / d < 2 * (hidden f : Rat) ∧
      (1 - (f.bias : Int) - f.fractionBits < σ → (hidden f : Rat) ≤ (n : Rat) / d) := by
  have sp := pow2_pos σ
  have back : (n : Rat) / d * pow2 σ = mag := by rw [hX, Rat.div_mul_cancel (Rat.ne_of_gt sp)]
  generalize (n : Rat) / d = X at *
  constructor
  · apply (scaled_lt sp).mp
    have : 2 * (hidden f : Rat) * pow2 σ = pow2 ((f.fractionBits : Int) + 1 + σ) := by
      rw [pow2_add, pow2_add, pow2_hidden, pow2_one]; grind
    rw [this, back]
    have := pow2_le (show e + 1 ≤ (f.fractionBits : Int) + 1 + σ by omega)
    grind
  · intro normal
    have σe : σ = e - f.fractionBits := by omega
    apply Rat.le_of_mul_le_mul_right _ sp
    rw [back, ← pow2_hidden, ← pow2_add]
    rw [show (f.fractionBits : Int) + σ = e by omega]
    exact lo

/-- The rounded significand fits two hidden bits and, outside the subnormal
binade, keeps its hidden bit. -/
private theorem rne_bounds {mag : Rat} {e σ : Int} {n d : Nat}
    (lo : pow2 e ≤ mag) (hi : mag < pow2 (e + 1))
    (hσ : σ = max (e - (f.fractionBits : Int)) (1 - (f.bias : Int) - (f.fractionBits : Int)))
    (hd : 0 < d) (hX : (n : Rat) / d = mag / pow2 σ) :
    rne n d ≤ 2 * hidden f ∧ (1 - (f.bias : Int) - f.fractionBits < σ → hidden f ≤ rne n d) := by
  obtain ⟨below, above⟩ := scaled_bounds lo hi hσ hX
  obtain ⟨mlo, mhi, cases, -⟩ := rne_cases (n := n) hd
  generalize (n : Rat) / d = X at *
  generalize n / d = m at *
  have m2 : m < 2 * hidden f := by
    have : (m : Rat) < ((2 * hidden f : Nat) : Rat) := by push_cast; grind
    exact Rat.natCast_lt_natCast.mp this
  constructor
  · rcases cases with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · intro normal
    have : ((hidden f : Nat) : Rat) < ((m + 1 : Nat) : Rat) := by push_cast; grind
    have := Rat.natCast_lt_natCast.mp this
    rcases cases with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

private theorem abs_mul_pos {a c : Rat} (hc : 0 < c) : (a * c).abs = a.abs * c := by
  by_cases ha : 0 ≤ a
  · have : 0 ≤ a * c := Rat.mul_nonneg ha (Rat.le_of_lt hc)
    simp [Rat.abs, ha, this]
  · have : ¬ 0 ≤ a * c := by
      intro h; apply ha
      exact Rat.le_of_mul_le_mul_right (by grind) hc
    simp only [Rat.abs, ha, this, ite_false]; grind

/-- A finite magnitude either lies on the grid of the spacing, or lies below
the binade, farther from the magnitude than the binade's lower end. -/
private theorem mag_grid {mag : Rat} {e σ : Int} (lo : pow2 e ≤ mag)
    (hσ : σ = max (e - (f.fractionBits : Int)) (1 - (f.bias : Int) - (f.fractionBits : Int)))
    {S : Nat} {l : Int} (Sb : S < 2 * hidden f) (lb : 1 - (f.bias : Int) - f.fractionBits ≤ l) :
    (∃ j : Nat, (S : Rat) * pow2 l = (j : Rat) * pow2 σ) ∨
      (((hidden f : Nat) : Rat) * pow2 σ - mag).abs < ((S : Rat) * pow2 l - mag).abs := by
  by_cases h : σ ≤ l
  · left
    refine ⟨S * 2 ^ (l - σ).toNat, ?_⟩
    have : pow2 l = pow2 σ * pow2 (((l - σ).toNat : Nat) : Int) := by
      rw [← pow2_add]; congr 1; omega
    rw [this, pow2_natCast]; push_cast; grind
  · right
    have he : ((hidden f : Nat) : Rat) * pow2 σ = pow2 e := by
      rw [← pow2_hidden, ← pow2_add]; congr 1; omega
    have W : (S : Rat) * pow2 l < pow2 e := by
      have b2 : ((S : Nat) : Rat) < ((2 * hidden f : Nat) : Rat) := Rat.natCast_lt_natCast.mpr Sb
      have up : ((2 * hidden f : Nat) : Rat) * pow2 l = pow2 ((f.fractionBits : Int) + 1 + l) := by
        rw [pow2_add, pow2_add, pow2_hidden, pow2_one]; push_cast; grind
      have le := pow2_le (show (f.fractionBits : Int) + 1 + l ≤ e by omega)
      have := (scaled_lt (pow2_pos l)).mpr b2
      grind
    have Wnn : 0 ≤ (S : Rat) * pow2 l :=
      Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.le_of_lt (pow2_pos l))
    rw [he]; simp only [Rat.abs]; grind

/-- The rounded significand at its spacing is nearest to the magnitude among
the finite magnitudes, and it is even on a tie with another of them. -/
private theorem mag_nearest {mag : Rat} {e σ : Int} {n d : Nat} (lo : pow2 e ≤ mag)
    (hσ : σ = max (e - (f.fractionBits : Int)) (1 - (f.bias : Int) - (f.fractionBits : Int)))
    (hd : 0 < d) (hX : (n : Rat) / d = mag / pow2 σ) {S : Nat} {l : Int}
    (Sb : S < 2 * hidden f) (lb : 1 - (f.bias : Int) - f.fractionBits ≤ l) :
    ((rne n d : Rat) * pow2 σ - mag).abs ≤ ((S : Rat) * pow2 l - mag).abs ∧
    (((S : Rat) * pow2 l - mag).abs = ((rne n d : Rat) * pow2 σ - mag).abs →
      (S : Rat) * pow2 l ≠ (rne n d : Rat) * pow2 σ → rne n d % 2 = 0) := by
  have sp := pow2_pos σ
  have back : mag = (n : Rat) / d * pow2 σ := by rw [hX, Rat.div_mul_cancel (Rat.ne_of_gt sp)]
  have dist (j : Nat) :
      ((j : Rat) * pow2 σ - mag).abs = ((j : Rat) - (n : Rat) / d).abs * pow2 σ := by
    rw [back, ← abs_mul_pos sp]; congr 1; grind
  have near (j : Nat) := rne_nearest (n := n) hd j
  rcases mag_grid lo hσ Sb lb with ⟨j, hj⟩ | far
  · rw [hj, dist, dist]
    refine ⟨Rat.mul_le_mul_of_nonneg_right (near j) (Rat.le_of_lt sp), fun tie ne => ?_⟩
    apply rne_tie hd (j := j)
    · intro c; apply ne; rw [c]
    · exact (scaled_eq sp).mp tie
  · have hn : ((rne n d : Rat) * pow2 σ - mag).abs ≤ (((hidden f : Nat) : Rat) * pow2 σ - mag).abs := by
      rw [dist, dist]; exact Rat.mul_le_mul_of_nonneg_right (near _) (Rat.le_of_lt sp)
    exact ⟨by grind, fun tie => by grind⟩

/-! ### Sign and overflow -/

private theorem scaled_le {a b d : Rat} (hd : 0 < d) : a * d ≤ b * d ↔ a ≤ b := by
  rw [← Rat.not_lt, scaled_lt hd, Rat.not_lt]

private theorem pow2_two : pow2 2 = 4 := by
  rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, pow2_natCast]; rfl

/-- `roundRNE` on a nonzero argument overflows to the infinity of its sign, or
returns a magnitude `A` with that sign. `A` is nearest to the argument's
magnitude among the finite magnitudes, its encoding is even on a tie with
another one, and the inexact flag tells whether `A` differs from it. -/
private theorem round_nonzero {q : Rat} (hq : q ≠ 0) (z : Bool) :
    roundRNE f q z = ⟨infinity f (decide (q < 0)), { overflow := true, inexact := true }⟩ ∨
    ∃ A : Rat, 0 ≤ A ∧
      denote? (roundRNE f q z).value = some (if q < 0 then -A else A) ∧
      ((roundRNE f q z).flags.inexact = false ↔ A = (if q < 0 then -q else q)) ∧
      (A = (if q < 0 then -q else q) → (roundRNE f q z).flags = {}) ∧
      ∀ {S : Nat} {l : Int}, S < 2 * hidden f → 1 - (f.bias : Int) - f.fractionBits ≤ l →
        (A - (if q < 0 then -q else q)).abs ≤ ((S : Rat) * pow2 l - (if q < 0 then -q else q)).abs ∧
        (((S : Rat) * pow2 l - (if q < 0 then -q else q)).abs = (A - (if q < 0 then -q else q)).abs →
          (S : Rat) * pow2 l ≠ A → (roundRNE f q z).value.bits.toNat % 2 = 0) := by
  obtain ⟨mag, e, σ, n, d, hm, mpos, lo, hi, hσ, hd, hX, eq⟩ := roundRNE_shape (f := f) hq z
  rw [← hm, eq]
  obtain ⟨kb, normal⟩ := rne_bounds lo hi hσ hd hX
  by_cases over : (f.bias : Int) < (if rne n d = 2 * hidden f then σ + 1 else σ) + f.fractionBits
  · exact Or.inl (roundTail_infinite over)
  · right
    obtain ⟨den, -, bits, inex, empty⟩ := roundTail_finite (neg := decide (q < 0))
      (inexact := n % d != 0) (by omega : 1 - (f.bias : Int) - f.fractionBits ≤ σ) kb normal
      (Int.not_lt.mp over)
    have sp := pow2_pos σ
    have back : mag = (n : Rat) / d * pow2 σ := by rw [hX, Rat.div_mul_cancel (Rat.ne_of_gt sp)]
    have exact : (rne n d : Rat) * pow2 σ = mag ↔ n % d = 0 := by
      rw [back, scaled_eq sp]; exact rne_exact hd
    refine ⟨(rne n d : Rat) * pow2 σ, Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt sp), ?_,
      ?_, fun h => empty (by simp [exact.mp h]), ?_⟩
    · rw [den]; simp
    · rw [inex, exact]; simp
    · intro S l Sb lb
      obtain ⟨near, tie⟩ := mag_nearest lo hσ hd hX Sb lb
      refine ⟨near, fun t ne => ?_⟩
      rw [bits]; have := tie t ne; split <;> simp [this]

/-- `rne n d` reaches an even bound `M` above `n / d` exactly from half below it. -/
private theorem rne_top {n d M : Nat} (hd : 0 < d) (hM : M % 2 = 0) (below : (n : Rat) / d < M) :
    rne n d = M ↔ 2 * (M : Rat) - 1 ≤ 2 * ((n : Rat) / d) := by
  obtain ⟨mlo, mhi, cases, -⟩ := rne_cases (n := n) hd
  generalize (n : Rat) / d = X at *
  generalize n / d = m at *
  have mM : m < M := Rat.natCast_lt_natCast.mp (by grind)
  constructor
  · intro h
    rcases cases with ⟨k, c⟩ | ⟨k, c⟩
    · have mv : m + 1 = M := by omega
      have cM : (M : Rat) = (m : Rat) + 1 := by rw [← mv]; push_cast; rfl
      rw [cM]; rcases c with c | ⟨c, -⟩ <;> grind
    · omega
  · intro h
    have : M < m + 2 := by
      have : ((M : Nat) : Rat) < ((m + 2 : Nat) : Rat) := by push_cast; grind
      exact Rat.natCast_lt_natCast.mp this
    have mv : m + 1 = M := by omega
    have cM : (M : Rat) = (m : Rat) + 1 := by rw [← mv]; push_cast; rfl
    rcases cases with ⟨k, c⟩ | ⟨k, c⟩
    · omega
    · exfalso; rw [cM] at h
      rcases c with c | ⟨-, ev⟩
      · grind
      · omega

/-- `roundRNE` on a nonzero argument overflows exactly from half a unit in the
last place above the largest finite magnitude. -/
private theorem round_over {q : Rat} (hq : q ≠ 0) (z : Bool) :
    isInf (roundRNE f q z).value = true ↔
      (4 * (hidden f : Rat) - 1) * pow2 ((f.bias : Int) - f.fractionBits - 1) ≤
        (if q < 0 then -q else q) := by
  obtain ⟨mag, e, σ, n, d, hm, mpos, lo, hi, hσ, hd, hX, eq⟩ := roundRNE_shape (f := f) hq z
  rw [← hm, eq]
  obtain ⟨kb, normal⟩ := rne_bounds lo hi hσ hd hX
  obtain ⟨below, -⟩ := scaled_bounds lo hi hσ hX
  have sp := pow2_pos σ
  have back : mag = (n : Rat) / d * pow2 σ := by rw [hX, Rat.div_mul_cancel (Rat.ne_of_gt sp)]
  have inf_iff : isInf (roundTail f (decide (q < 0)) (n % d != 0) σ (rne n d)).value = true ↔
      (f.bias : Int) < (if rne n d = 2 * hidden f then σ + 1 else σ) + f.fractionBits := by
    by_cases over : (f.bias : Int) < (if rne n d = 2 * hidden f then σ + 1 else σ) + f.fractionBits
    · simp [roundTail_infinite over, (isInf_infinity (f := f) _).1, over]
    · obtain ⟨den, -⟩ := roundTail_finite (neg := decide (q < 0)) (inexact := n % d != 0)
        (by omega : 1 - (f.bias : Int) - f.fractionBits ≤ σ) kb normal (Int.not_lt.mp over)
      simp [(finite_of_denote den).2, over]
  rw [inf_iff]
  have Hpos : (1 : Rat) ≤ (hidden f : Rat) := by
    have := hidden_pos (f := f)
    exact_mod_cast this
  have B1 : 1 ≤ f.bias := by cases f <;> decide
  have pB : f.fractionBits + 1 ≤ f.bias := by cases f <;> decide
  generalize hP : pow2 ((f.bias : Int) - f.fractionBits - 1) = P
  have Ppos : 0 < P := hP ▸ pow2_pos _
  have top : pow2 ((f.bias : Int) + 1) = 4 * (hidden f : Rat) * P := by
    rw [← hP, ← pow2_hidden, ← pow2_two, ← pow2_add, ← pow2_add]; congr 1; omega
  have base : pow2 (f.bias : Int) = 2 * (hidden f : Rat) * P := by
    rw [← hP, ← pow2_hidden, ← pow2_one, ← pow2_add, ← pow2_add]; congr 1; omega
  rcases Int.lt_trichotomy e (f.bias : Int) with lt | rfl | gt
  · have nover : ¬ ((f.bias : Int) < (if rne n d = 2 * hidden f then σ + 1 else σ) + f.fractionBits) := by
      split <;> omega
    simp only [nover, false_iff, Rat.not_le]
    have := pow2_le (show e + 1 ≤ (f.bias : Int) by omega)
    have : 2 * (hidden f : Rat) * P ≤ (4 * (hidden f : Rat) - 1) * P :=
      Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt Ppos)
    grind
  · have σe : σ = (f.bias : Int) - f.fractionBits := by omega
    have over : (f.bias : Int) < (if rne n d = 2 * hidden f then σ + 1 else σ) + f.fractionBits ↔
        rne n d = 2 * hidden f := by
      split <;> rename_i h <;> simp [h] <;> omega
    rw [over, rne_top hd (by have := hidden_even (f := f); omega) (by push_cast; exact below)]
    have split : pow2 σ = P * 2 := by
      rw [← hP, ← pow2_succ]; congr 1; omega
    rw [back, split, show (n : Rat) / d * (P * 2) = 2 * ((n : Rat) / d) * P by grind, scaled_le Ppos]
    push_cast; grind
  · have σe : σ = e - f.fractionBits := by omega
    have over : (f.bias : Int) < (if rne n d = 2 * hidden f then σ + 1 else σ) + f.fractionBits := by
      split <;> omega
    simp only [over, true_iff]
    have := pow2_le (show (f.bias : Int) + 1 ≤ e by omega)
    grind

/-! ### Correct rounding -/

/-- Half a unit in the last place above the largest finite magnitude: the least
magnitude that rounds to infinity. -/
def Format.overflowThreshold (f : Format) : Rat :=
  (4 * 2 ^ f.fractionBits - 1) * (2 : Rat) ^ ((f.bias : Int) - f.fractionBits - 1)

private theorem threshold_eq :
    f.overflowThreshold = (4 * (hidden f : Rat) - 1) * pow2 ((f.bias : Int) - f.fractionBits - 1) := by
  rw [Format.overflowThreshold, pow2_eq]; simp [hidden]

private theorem abs_eq (q : Rat) : (if q < 0 then -q else q) = q.abs := by
  simp only [Rat.abs]; split <;> split <;> grind

private theorem round_zero (z : Bool) : roundRNE f 0 z = ⟨zero f z, {}⟩ := by
  simp [roundRNE, pure]

private theorem infinity_none (neg : Bool) : denote? (infinity f neg) = none := by
  simp [denote?, (isInf_infinity (f := f) neg).1]

/-- The value of a finite scalar: a significand below two hidden bits at an
exponent from the subnormal one up to the largest normal one, with its sign. -/
private theorem finite_parts {s : Scalar f} {w : Rat} (hw : denote? s = some w) :
    ∃ (S : Nat) (l : Int), S < 2 * hidden f ∧ 1 - (f.bias : Int) - f.fractionBits ≤ l ∧
      l ≤ (f.bias : Int) - f.fractionBits ∧
      w = if negative s then -((S : Rat) * pow2 l) else (S : Rat) * pow2 l := by
  obtain ⟨hn, hi⟩ := finite_of_denote hw
  obtain ⟨-, Sb, lb, ub, -⟩ := finite_shape hn hi
  refine ⟨_, _, Sb, lb, ub, ?_⟩
  simp [denote?, hn, hi] at hw
  rw [← hw, finiteValue_eq]

private theorem emin_le : 1 - (f.bias : Int) - f.fractionBits ≤ 1 - (f.bias : Int) - f.fractionBits :=
  Int.le_refl _

/-- `roundRNE` returns a finite value nearest to its argument among the finite
values of the format. -/
theorem roundRNE_nearest {q v w : Rat} (z : Bool) {s : Scalar f}
    (hv : denote? (roundRNE f q z).value = some v) (hw : denote? s = some w) :
    (v - q).abs ≤ (w - q).abs := by
  by_cases hq : q = 0
  · subst hq
    simp only [round_zero, denote_zero, Option.some.injEq] at hv
    subst hv; simp only [Rat.abs]; grind
  · obtain ⟨S, l, Sb, lb, -, rfl⟩ := finite_parts hw
    rcases round_nonzero hq z with inf | ⟨A, Ann, den, -, -, near⟩
    · rw [inf] at hv; simp [infinity_none] at hv
    · rw [den, Option.some.injEq] at hv; subst hv
      obtain ⟨n1, -⟩ := near Sb lb
      obtain ⟨n0, -⟩ := near (S := 0) (by have := hidden_pos (f := f); omega) emin_le
      have Wnn : 0 ≤ (S : Rat) * pow2 l := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pow2_pos l))
      generalize (S : Rat) * pow2 l = W at *
      have z0 : ((0 : Nat) : Rat) = 0 := rfl
      simp only [z0, Rat.zero_mul] at n0
      by_cases qn : q < 0 <;> cases negative s <;>
        simp only [qn, ite_true, ite_false, Bool.false_eq_true] at n0 n1 ⊢ <;>
        simp only [Rat.abs] at n0 n1 ⊢ <;> grind

/-- On a tie between the result of `roundRNE` and another finite value, the
encoding of the result is even. -/
theorem roundRNE_tie_even {q v w : Rat} (z : Bool) {s : Scalar f}
    (hv : denote? (roundRNE f q z).value = some v) (hw : denote? s = some w) (ne : w ≠ v)
    (tie : (w - q).abs = (v - q).abs) : (roundRNE f q z).value.bits.toNat % 2 = 0 := by
  by_cases hq : q = 0
  · subst hq
    simp only [round_zero, denote_zero, Option.some.injEq] at hv
    subst hv
    exfalso; apply ne; simp only [Rat.abs] at tie; grind
  · obtain ⟨S, l, Sb, lb, -, rfl⟩ := finite_parts hw
    rcases round_nonzero hq z with inf | ⟨A, Ann, den, -, -, near⟩
    · rw [inf] at hv; simp [infinity_none] at hv
    · rw [den, Option.some.injEq] at hv; subst hv
      obtain ⟨n1, t1⟩ := near Sb lb
      obtain ⟨n0, t0⟩ := near (S := 0) (by have := hidden_pos (f := f); omega) emin_le
      have Wnn : 0 ≤ (S : Rat) * pow2 l := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pow2_pos l))
      generalize (S : Rat) * pow2 l = W at *
      have z0 : ((0 : Nat) : Rat) = 0 := rfl
      simp only [z0, Rat.zero_mul] at n0 t0
      by_cases qn : q < 0 <;> cases sgn : negative s <;>
        simp only [qn, sgn, ite_true, ite_false, Bool.false_eq_true] at n0 n1 t0 t1 tie ne <;>
        first
          | exact t1 (by simp only [Rat.abs] at n0 n1 tie ⊢; grind) (by grind)
          | exact t0 (by simp only [Rat.abs] at n0 n1 tie ⊢; grind)
              (by simp only [Rat.abs] at n0 n1 tie; grind)

/-- `roundRNE` returns an infinity exactly from the overflow threshold on. -/
theorem roundRNE_infinite_iff (q : Rat) (z : Bool) :
    isInf (roundRNE f q z).value = true ↔ f.overflowThreshold ≤ q.abs := by
  rw [threshold_eq]
  by_cases hq : q = 0
  · subst hq
    simp only [round_zero]
    obtain ⟨-, hi, -⟩ := zero_facts (zero_test f z)
    have Ppos := pow2_pos ((f.bias : Int) - f.fractionBits - 1)
    have Hpos : (1 : Rat) ≤ (hidden f : Rat) := by have := hidden_pos (f := f); exact_mod_cast this
    have : 1 * pow2 ((f.bias : Int) - f.fractionBits - 1) ≤
        (4 * (hidden f : Rat) - 1) * pow2 ((f.bias : Int) - f.fractionBits - 1) :=
      Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt Ppos)
    simp only [hi, Bool.false_eq_true, false_iff, Rat.not_le]
    simp only [Rat.abs]; grind
  · rw [round_over hq z, abs_eq]

/-- `roundRNE` raises inexact exactly when its result does not denote its argument. -/
theorem roundRNE_inexact_iff (q : Rat) (z : Bool) :
    (roundRNE f q z).flags.inexact = false ↔ denote? (roundRNE f q z).value = some q := by
  by_cases hq : q = 0
  · subst hq; simp [round_zero, denote_zero]
  · rcases round_nonzero hq z with inf | ⟨A, Ann, den, inex, -, -⟩
    · rw [inf]; simp [infinity_none]
    · rw [inex, den, Option.some.injEq]
      by_cases qn : q < 0 <;> simp only [qn, ite_true, ite_false] <;> grind

/-- A nonzero argument whose magnitude is a finite magnitude below the overflow
boundary rounds to itself without flags. -/
private theorem round_exact {q : Rat} (hq : q ≠ 0) (z : Bool) {S : Nat} {l : Int}
    (Sb : S < 2 * hidden f) (lb : 1 - (f.bias : Int) - f.fractionBits ≤ l)
    (mag : (if q < 0 then -q else q) = (S : Rat) * pow2 l)
    (small : (S : Rat) * pow2 l < (4 * (hidden f : Rat) - 1) * pow2 ((f.bias : Int) - f.fractionBits - 1)) :
    denote? (roundRNE f q z).value = some q ∧ (roundRNE f q z).flags = {} := by
  rcases round_nonzero hq z with inf | ⟨A, Ann, den, -, empty, near⟩
  · exfalso
    have hinf : isInf (roundRNE f q z).value = true := by rw [inf]; exact (isInf_infinity _).1
    rw [round_over hq z, mag] at hinf
    grind
  · obtain ⟨n1, -⟩ := near Sb lb
    rw [mag] at n1 empty
    have eqA : A = (S : Rat) * pow2 l := by simp only [Rat.abs] at n1; grind
    refine ⟨?_, empty eqA⟩
    rw [den]; congr 1
    by_cases qn : q < 0 <;> simp only [qn, ite_true, ite_false] at mag ⊢ <;> grind

/-- A value of the format rounds to itself and raises no flag. -/
theorem roundRNE_exact {q : Rat} (z : Bool) {s : Scalar f} (hs : denote? s = some q) :
    denote? (roundRNE f q z).value = some q ∧ (roundRNE f q z).flags = {} := by
  by_cases hq : q = 0
  · subst hq; simp [round_zero, denote_zero]
  · obtain ⟨S, l, Sb, lb, ub, hw⟩ := finite_parts hs
    have Wnn : 0 ≤ (S : Rat) * pow2 l := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pow2_pos l))
    have small : (S : Rat) * pow2 l <
        (4 * (hidden f : Rat) - 1) * pow2 ((f.bias : Int) - f.fractionBits - 1) := by
      have Pd : pow2 ((f.bias : Int) - f.fractionBits) = pow2 ((f.bias : Int) - f.fractionBits - 1) * 2 := by
        rw [← pow2_succ]; congr 1; omega
      have Ppos := pow2_pos ((f.bias : Int) - f.fractionBits - 1)
      have h1 : (S : Rat) * pow2 l ≤ (S : Rat) * pow2 ((f.bias : Int) - f.fractionBits) :=
        Rat.mul_le_mul_of_nonneg_left (pow2_le ub) Rat.natCast_nonneg
      have h2 : (S : Rat) ≤ 2 * (hidden f : Rat) - 1 := by
        have : ((S + 1 : Nat) : Rat) ≤ ((2 * hidden f : Nat) : Rat) := Rat.natCast_le_natCast.mpr Sb
        push_cast at this; grind
      have h3 : (S : Rat) * pow2 ((f.bias : Int) - f.fractionBits) ≤
          (2 * (hidden f : Rat) - 1) * pow2 ((f.bias : Int) - f.fractionBits) :=
        Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt (pow2_pos _))
      rw [Pd] at h1 h3
      grind
    have mag : (if q < 0 then -q else q) = (S : Rat) * pow2 l := by
      generalize (S : Rat) * pow2 l = W at *
      subst hw; cases negative s <;> simp only [ite_true, ite_false, Bool.false_eq_true] at hq ⊢ <;>
        split <;> grind
    exact round_exact hq z Sb lb mag small

/-! ### Primitives on finite operands -/

private theorem finite_value {a : Scalar f} {x : Rat} (ha : denote? a = some x) :
    isNaN a = false ∧ isInf a = false ∧ finiteValue a = x := by
  obtain ⟨an, ai⟩ := finite_of_denote ha
  refine ⟨an, ai, ?_⟩
  simpa [denote?, an, ai] using ha

/-- On finite operands, `add` rounds the exact sum. An exact zero sum is
negative only for two negative operands. -/
theorem add_finite {a b : Scalar f} {x y : Rat} (ha : denote? a = some x) (hb : denote? b = some y) :
    add a b = roundRNE f (x + y) (negative a && negative b) := by
  obtain ⟨an, ai, hx⟩ := finite_value ha
  obtain ⟨bn, bi, hy⟩ := finite_value hb
  simp [add, noNaN an bn, ai, bi, hx, hy, Id.run] <;> rfl

/-- On finite operands, `sub` rounds the exact difference. -/
theorem sub_finite {a b : Scalar f} {x y : Rat} (ha : denote? a = some x) (hb : denote? b = some y) :
    sub a b = roundRNE f (x - y) (negative a && !negative b) := by
  obtain ⟨an, -, -⟩ := finite_value ha
  obtain ⟨bn, -, -⟩ := finite_value hb
  have nb : denote? (negate b) = some (-y) := by rw [denote_negate, hb]; rfl
  have sb : negative (negate b) = !negative b :=
    (signed_facts (Nat.mod_lt _ (by cases f <;> decide))).2.1
  simp only [sub, noNaN an bn]
  rw [add_finite ha nb, sb, Rat.sub_eq_add_neg]

/-- On finite operands, `mul` rounds the exact product with the exclusive-or sign. -/
theorem mul_finite {a b : Scalar f} {x y : Rat} (ha : denote? a = some x) (hb : denote? b = some y) :
    mul a b = roundRNE f (x * y) (negative a != negative b) := by
  obtain ⟨an, ai, hx⟩ := finite_value ha
  obtain ⟨bn, bi, hy⟩ := finite_value hb
  simp [mul, noNaN an bn, ai, bi, hx, hy, Id.run] <;> rfl

/-- On a finite numerator and a finite nonzero divisor, `ieeeDiv` rounds the
exact quotient with the exclusive-or sign. -/
theorem ieeeDiv_finite {a b : Scalar f} {x y : Rat} (ha : denote? a = some x)
    (hb : denote? b = some y) (nz : isZero b = false) :
    ieeeDiv a b = roundRNE f (x / y) (negative a != negative b) := by
  obtain ⟨an, ai, hx⟩ := finite_value ha
  obtain ⟨bn, bi, hy⟩ := finite_value hb
  simp [ieeeDiv, noNaN an bn, ai, bi, nz, hx, hy, Id.run] <;> rfl

private theorem int_mag (i : Int) :
    (if (i : Rat) < 0 then -(i : Rat) else (i : Rat)) = ((i.natAbs : Nat) : Rat) := by
  rcases Int.natAbs_eq i with h | h
  · have c : (i : Rat) = ((i.natAbs : Nat) : Rat) := by
      conv => lhs; rw [h]
      rfl
    rw [c]; have := Rat.natCast_nonneg (a := i.natAbs); split <;> grind
  · have c : (i : Rat) = -((i.natAbs : Nat) : Rat) := by
      conv => lhs; rw [h]
      rw [Rat.intCast_neg]; rfl
    rw [c]; have := Rat.natCast_nonneg (a := i.natAbs); split <;> grind

/-- An admitted integer weight is a value of its format, so its scalar denotes
the integer exactly. -/
theorem Weight.scalar_exact (w : Weight f) : denote? w.scalar = some (w.integer : Rat) := by
  have hq : (w.integer : Rat) ≠ 0 := by
    intro h; apply w.nonzero; exact Rat.intCast_inj.mp (by rw [h]; rfl)
  have H := hidden_pos (f := f)
  have pB : f.fractionBits + 1 ≤ f.bias := by cases f <;> decide
  have P1 : (1 : Rat) ≤ pow2 ((f.bias : Int) - f.fractionBits - 1) := by
    have := pow2_le (show (0 : Int) ≤ (f.bias : Int) - f.fractionBits - 1 by omega)
    rwa [show (0 : Int) = ((0 : Nat) : Int) from rfl, pow2_natCast] at this
  have Hr : (1 : Rat) ≤ (hidden f : Rat) := by exact_mod_cast H
  have T : (4 * (hidden f : Rat) - 1) ≤
      (4 * (hidden f : Rat) - 1) * pow2 ((f.bias : Int) - f.fractionBits - 1) := by
    have := Rat.mul_le_mul_of_nonneg_left P1 (show (0 : Rat) ≤ 4 * (hidden f : Rat) - 1 by grind)
    grind
  have bound : ((w.integer.natAbs : Nat) : Rat) ≤ 2 * (hidden f : Rat) := by
    have := Rat.natCast_le_natCast.mpr w.bounded; push_cast at this; exact this
  unfold Weight.scalar
  rcases Nat.lt_or_ge w.integer.natAbs (2 * hidden f) with lt | ge
  · have mag : (if (w.integer : Rat) < 0 then -(w.integer : Rat) else (w.integer : Rat)) =
        ((w.integer.natAbs : Nat) : Rat) * pow2 ((0 : Nat) : Int) := by
      rw [int_mag, pow2_natCast]; simp
    exact (round_exact hq false lt (by omega) mag (by rw [← mag, int_mag]; grind)).1
  · have eq : w.integer.natAbs = 2 * hidden f := Nat.le_antisymm w.bounded ge
    have mag : (if (w.integer : Rat) < 0 then -(w.integer : Rat) else (w.integer : Rat)) =
        ((hidden f : Nat) : Rat) * pow2 1 := by
      rw [int_mag, eq, pow2_one]; push_cast; grind
    exact (round_exact hq false (by omega) (by omega) mag (by rw [← mag, int_mag]; grind)).1

/-! ### Comparisons on finite operands -/

/-- The magnitude a finite encoding denotes. -/
private def val (f : Format) (m : Nat) : Rat := (sig f m : Rat) * pow2 (lsb f m)

private theorem val_succ (m : Nat) : val f m < val f (m + 1) := by
  unfold val
  have H := hidden_pos (f := f)
  by_cases c : (m + 1) % hidden f = 0
  · have s1 : sig f (m + 1) = hidden f := by format_omega
    rw [s1]
    by_cases e0 : m / hidden f = 0
    · have s0 : sig f m + 1 = hidden f := by format_omega
      have l0 : lsb f (m + 1) = lsb f m := by format_omega
      rw [l0, ← s0]; push_cast
      have := pow2_pos (lsb f m); grind
    · have s0 : sig f m + 1 = 2 * hidden f := by format_omega
      have l0 : lsb f (m + 1) = lsb f m + 1 := by format_omega
      have cs : ((sig f m : Nat) : Rat) + 1 = 2 * (hidden f : Rat) := by
        have : ((sig f m + 1 : Nat) : Rat) = ((2 * hidden f : Nat) : Rat) := by rw [s0]
        push_cast at this; exact this
      rw [l0, pow2_succ, show ((sig f m : Nat) : Rat) = 2 * (hidden f : Rat) - 1 by grind]
      have := pow2_pos (lsb f m); grind
  · have s1 : sig f (m + 1) = sig f m + 1 := by format_omega
    have l1 : lsb f (m + 1) = lsb f m := by format_omega
    rw [s1, l1]; push_cast
    have := pow2_pos (lsb f m); grind

private theorem val_strict {m n : Nat} (h : m < n) : val f m < val f n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge m k with lt | ge
    · have := ih lt; have := val_succ (f := f) k; grind
    · have : m = k := by omega
      subst this; exact val_succ m

private theorem val_lt_iff {m n : Nat} : val f m < val f n ↔ m < n := by
  constructor
  · intro h
    rcases Nat.lt_or_ge m n with lt | ge
    · exact lt
    · rcases Nat.lt_or_eq_of_le ge with gt | eq
      · have := val_strict (f := f) gt; grind
      · subst eq; grind
  · exact val_strict

private theorem val_zero : val f 0 = 0 := by simp [val, sig]

private theorem bits_split (a : Scalar f) :
    a.bits.toNat = magnitude a + if negative a then signBit f else 0 := by
  have lt := a.bits.isLt
  cases f <;> simp only [magnitude, negative, signBit, Format.width, Nat.reducePow, Nat.reduceSub,
    ge_iff_le, decide_eq_true_eq] at * <;> split <;> omega

private theorem bits_eq_iff {a b : Scalar f} :
    a.bits = b.bits ↔ magnitude a = magnitude b ∧ negative a = negative b := by
  constructor
  · intro h; simp [magnitude, negative, h]
  · intro ⟨m, s⟩
    apply BitVec.eq_of_toNat_eq
    rw [bits_split a, bits_split b, m, s]

private theorem finite_val {a : Scalar f} {x : Rat} (ha : denote? a = some x) :
    isNaN a = false ∧ x = if negative a then -val f (magnitude a) else val f (magnitude a) := by
  obtain ⟨an, -, hx⟩ := finite_value ha
  exact ⟨an, by rw [← hx, finiteValue_eq]; rfl⟩

/-- On finite operands, IEEE equality is equality of the denoted values. -/
theorem eqIEEE_finite {a b : Scalar f} {x y : Rat} (ha : denote? a = some x)
    (hb : denote? b = some y) : eqIEEE a b = true ↔ x = y := by
  obtain ⟨an, rfl⟩ := finite_val ha
  obtain ⟨bn, rfl⟩ := finite_val hb
  have nn (m : Nat) : 0 ≤ val f m := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pow2_pos _))
  have z (m : Nat) : val f m = 0 ↔ m = 0 := by
    constructor
    · intro h; rcases Nat.eq_zero_or_pos m with e | p
      · exact e
      · have := val_strict (f := f) p; rw [val_zero] at this; grind
    · intro h; subst h; exact val_zero
  have inj : val f (magnitude a) = val f (magnitude b) ↔ magnitude a = magnitude b := by
    constructor
    · intro h; rcases Nat.lt_trichotomy (magnitude a) (magnitude b) with lt | eq | gt
      · have := val_strict (f := f) lt; grind
      · exact eq
      · have := val_strict (f := f) gt; grind
    · intro h; rw [h]
  have na := nn (magnitude a); have nb := nn (magnitude b)
  have za := z (magnitude a); have zb := z (magnitude b)
  simp only [eqIEEE, an, bn, Bool.or_false, Bool.not_false, Bool.true_and, Bool.or_eq_true,
    beq_iff_eq, bits_eq_iff, isZero, Bool.and_eq_true]
  generalize val f (magnitude a) = A at *
  generalize val f (magnitude b) = B at *
  cases negative a <;> cases negative b <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    grind

/-- On finite operands, IEEE strict order is the order of the denoted values. -/
theorem ltIEEE_finite {a b : Scalar f} {x y : Rat} (ha : denote? a = some x)
    (hb : denote? b = some y) : ltIEEE a b = true ↔ x < y := by
  have eq := eqIEEE_finite ha hb
  obtain ⟨an, rfl⟩ := finite_val ha
  obtain ⟨bn, rfl⟩ := finite_val hb
  have nn (m : Nat) : 0 ≤ val f m := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pow2_pos _))
  have na := nn (magnitude a); have nb := nn (magnitude b)
  have ab := val_lt_iff (f := f) (m := magnitude a) (n := magnitude b)
  have ba := val_lt_iff (f := f) (m := magnitude b) (n := magnitude a)
  simp only [ltIEEE, an, bn, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true']
  generalize eqIEEE a b = E at *
  generalize val f (magnitude a) = A at *
  generalize val f (magnitude b) = B at *
  cases sa : negative a <;> cases sb : negative b <;> cases E <;>
    simp only [sa, sb, ite_true, ite_false, Bool.false_eq_true, bne_self_eq_false, Bool.true_bne,
      Bool.false_bne, Bool.not_false] at * <;> grind

end Rounding
end VastitasOracle.BinaryFloat
