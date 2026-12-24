import Init.Data.Rat

set_option autoImplicit false

/-! Reference operations on binary32 and binary64 scalars. Bits, integer
division and exact rational arithmetic determine the answers. The evaluation of
accepted Core uses them for `F32<RR>` and `F64<RR>`. The oracle proves their
rounding, their relations and the monad laws of the flags. No host
floating-point operation takes part. -/
namespace VastitasKernel.BinaryFloat

inductive Format where
  | binary32 | binary64
  deriving Repr, Inhabited, DecidableEq, BEq, ReflBEq, LawfulBEq

/-- The width in a type name such as `F64<RR>`. -/
def Format.label : Format → String | .binary32 => "F32" | .binary64 => "F64"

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
def hidden (f : Format) := 2 ^ f.fractionBits
def signBit (f : Format) := 2 ^ (f.width - 1)
def infinityBits (f : Format) := (2 * f.bias + 1) * hidden f
def quietBit (f : Format) := 2 ^ (f.fractionBits - 1)

def negative (a : Scalar f) : Bool := a.bits.toNat ≥ signBit f
def magnitude (a : Scalar f) := a.bits.toNat % signBit f
def isZero (a : Scalar f) : Bool := magnitude a == 0
def isInf (a : Scalar f) : Bool := magnitude a == infinityBits f
def isNaN (a : Scalar f) : Bool := magnitude a > infinityBits f
def isSignaling (a : Scalar f) : Bool := isNaN a && magnitude a % hidden f < quietBit f

def signed (f : Format) (neg : Bool) (mag : Nat) : Scalar f :=
  fromBits f (mag + if neg then signBit f else 0)

def zero (f : Format) (neg := false) := signed f neg 0
def one (f : Format) := fromBits f (f.bias * hidden f)
def infinity (f : Format) (neg := false) := signed f neg (infinityBits f)
def negate (a : Scalar f) := signed f (!negative a) (magnitude a)
def absolute (a : Scalar f) := fromBits f (magnitude a)

def pow2 (e : Int) : Rat :=
  if e < 0 then Rat.divInt 1 (2 ^ e.natAbs : Nat) else (2 ^ e.toNat : Nat)

def finiteValue (a : Scalar f) : Rat :=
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
def rne (n d : Nat) : Nat :=
  if 2 * (n % d) > d || (2 * (n % d) == d && n / d % 2 == 1) then n / d + 1 else n / d

/-- Encode a significand rounded at spacing `2^spacing`. A significand that
rounded up to the next binade carries into it. Test tininess after rounding,
including the boundary where a subnormal input rounds to the smallest normal. -/
def roundTail (f : Format) (negative inexact : Bool) (spacing : Int) (mantissa : Nat) :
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

def invalid (f : Format) : Local (Scalar f) :=
  ⟨fromBits f (infinityBits f + quietBit f), { invalid := true }⟩

def propagateNaN (a b : Scalar f) : Option (Local (Scalar f)) := do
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

def leIEEE (a b : Scalar f) : Bool := ltIEEE a b || eqIEEE a b

/-- Negation as the subtraction from negative zero that LLVM executes. -/
def neg (a : Scalar f) : Local (Scalar f) := sub (zero f true) a

end VastitasKernel.BinaryFloat
