import VastitasKernel.BinaryFloat

/-! The bits of a floating-point literal. The wire carries the text of a
literal, because its format can depend on its context. The kernel evaluates the
text exactly and rounds it once, to nearest with ties to even. -/
namespace VastitasKernel.FloatLiteral
open BinaryFloat

/-- The longest literal, in bytes. It bounds the exact value. -/
def maxBytes : Nat := 4096

private def digitsValue (base : Nat) (digits : List Char) : Nat :=
  digits.foldl (init := 0) fun n c => base * n +
    (if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10)

private def cut (text : List Char) (mark : Char → Bool) : List Char × Option (List Char) :=
  let head := text.takeWhile (!mark ·)
  (head, match text.drop head.length with | [] => none | _ :: rest => some rest)

/-- The digits without the point, and the number of digits after it. -/
private def significand (text : List Char) (digit : Char → Bool) : Option (List Char × Nat) := do
  let (whole, fraction) := cut text (· == '.')
  let fraction := fraction.getD []
  guard (!whole.isEmpty && whole.all digit && fraction.all digit)
  return (whole ++ fraction, fraction.length)

private def exponent (text : List Char) : Option Int := do
  let (negative, digits) := match text with
    | '-' :: rest => (true, rest) | '+' :: rest => (false, rest) | _ => (false, text)
  guard (!digits.isEmpty && digits.all Char.isDigit)
  let size := digitsValue 10 digits
  return if negative then -size else size

/-- A literal as `significand * base ^ power`. -/
private def parse? (text : String) : Option (Nat × Nat × Int) := do
  match text.toList with
  | '0' :: 'x' :: rest | '0' :: 'X' :: rest =>
    let (head, power) := cut rest (fun c => c == 'p' || c == 'P')
    let (digits, places) ← significand head Char.isHexDigit
    return (digitsValue 16 digits, 2, (← exponent (← power)) - 4 * places)
  | text =>
    let (head, power) := cut text (fun c => c == 'e' || c == 'E')
    -- A text without a point or an exponent spells an integer.
    guard (head.contains '.' || power.isSome)
    let (digits, places) ← significand head Char.isDigit
    let power ← match power with | some power => exponent power | none => some 0
    return (digitsValue 10 digits, 10, power - places)

/-- The exact value of a literal. A value at least `2 ^ 6000` gives `true` and
one below `2 ^ -6000` gives `false`. Both lie far outside the range of each
format, so their size alone decides the rounded result. -/
private def exact (value base : Nat) (power : Int) : Except Bool Rat :=
  -- `2 ^ 3 ≤ 10`, which bounds a decimal power from the safe side.
  let binary : Int := (if base == 10 then 3 else 1) * power + value.log2
  if value == 0 then .ok 0
  else if power > 0 && binary > 6000 then .error true
  else if power < 0 && binary + 1 < -6000 then .error false
  else .ok (if power ≥ 0 then (value * base ^ power.toNat : Nat) else mkRat value (base ^ (-power).toNat))

/-- The bits of the literal `text`, which has no sign. -/
def round (format : Format) (text : String) : Except String Nat := do
  let invalid := "a floating-point literal is `1.5`, `1e-3` or `0x1.8p0`, without a type suffix; its type comes from its context"
  if text.utf8ByteSize > maxBytes then throw s!"a floating-point literal has at most {maxBytes} bytes"
  let some (value, base, power) := parse? text | throw invalid
  let scalar ← match exact value base power with
    | .ok value => pure (roundRNE format value).value
    | .error large => pure (if large then infinity format else zero format)
  if isInf scalar then throw s!"the literal is too large for {format.label}<RR>"
  return scalar.bits.toNat

theorem round_bound (format : Format) (text : String) {bits : Nat} (accepted : round format text = .ok bits) :
    bits < 2 ^ format.width := by
  unfold round at accepted
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at accepted
  repeat' split at accepted
  all_goals first
    | contradiction
    | (injection accepted with accepted; subst accepted; exact BitVec.isLt _)

private def bits (format : Format) (text : String) : Option Nat := (round format text).toOption

#guard bits .binary64 "1.5" == some 0x3ff8000000000000
#guard bits .binary64 "0.1" == some 0x3fb999999999999a
#guard bits .binary32 "0.1" == some 0x3dcccccd
#guard bits .binary64 "0x1.8p0" == some 0x3ff8000000000000
#guard bits .binary64 "1e23" == some 0x44b52d02c7e14af6
#guard bits .binary64 "9007199254740993.0" == some 0x4340000000000000
#guard bits .binary64 "5e-324" == some 1
#guard bits .binary64 "2e-324" == some 0
#guard bits .binary64 "1e-99999999999999999999" == some 0
#guard bits .binary64 "0e99999999999999999999" == some 0
#guard bits .binary64 "1.7976931348623157e308" == some 0x7fefffffffffffff
#guard bits .binary64 "1.8e308" == none && bits .binary64 "1e99999999999999999999" == none
#guard bits .binary32 "3.5e38" == none
#guard bits .binary64 ("0x" ++ "".pushn 'f' 4000 ++ "p-8000") == none
#guard bits .binary64 ("0x1" ++ "".pushn '0' 4000 ++ "p-16000") == some 0x3ff0000000000000
#guard bits .binary64 "1." == some 0x3ff0000000000000
#guard bits .binary64 "1e3" == bits .binary64 "1000." && (bits .binary64 "1e3").isSome
#guard ["", "0", "9007199254740993", ".5", "1.5f64", "1e", "0x1.8", "-1.0", "1.5.0", "nan", "inf", "1_0.0"].all (bits .binary64 · == none)

end VastitasKernel.FloatLiteral
