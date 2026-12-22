import cli.Frontend.Syntax

/-! Exact finite binary32 and binary64 literals. A decimal or hexadecimal value
is accepted only when it equals a payload, which exact integer arithmetic
decides. No rounding takes part. -/
namespace Vastitas.Frontend

/-- A format, with the words of its real and complex literals. The words with
`Bits` take explicit payloads. -/
structure Format where
  name : String
  fraction : Nat
  bias : Nat
  real : String
  realBits : String
  complex : String
  complexBits : String

def binary32 : Format := ⟨"binary32", 23, 127, "f32", "f32_bits", "complex32", "complex32_bits"⟩
def binary64 : Format := ⟨"binary64", 52, 1023, "f64", "f64_bits", "complex", "complex_bits"⟩

namespace Format

/-- The sign bit. -/
def sign (f : Format) : Nat := (2*f.bias + 2) <<< f.fraction

private def infinity (f : Format) : Nat := (2*f.bias + 1) <<< f.fraction

/-- The smallest positive number is `2^-scale`. Every finite number is a natural
multiple of it, called units below. -/
private def scale (f : Format) : Nat := f.bias + f.fraction - 1

private def units (f : Format) (payload : Nat) : Nat :=
  let exponent := payload >>> f.fraction
  let fraction := payload % 2^f.fraction
  if exponent == 0 then fraction else (2^f.fraction + fraction) <<< (exponent - 1)

/-- The payload of the largest number that is at most `units`. -/
private def floor (f : Format) (units : Nat) : Nat :=
  let shift := units.log2 - f.fraction
  (shift <<< f.fraction) + (units >>> shift)

private def tooLarge (f : Format) : String :=
  s!"literal exceeds finite {f.name}; infinity requires the explicit bits form"

/-- An exact spelling of a payload. Every number of a format is shown as the
binary64 number that it equals. Zero and infinity need explicit bits. -/
private def spelling (f : Format) (complex : Bool) (payload : Nat) : String := Id.run do
  let magnitude := payload % f.sign
  if magnitude == 0 || magnitude == f.infinity then
    return if complex then s!"component {payload} in {f.complexBits}" else s!"{f.realBits}({payload})"
  let wide := binary64.floor (f.units magnitude <<< (binary64.scale - f.scale))
  let exponent := wide >>> binary64.fraction
  let hex := String.ofList (Nat.toDigits 16 (wide % 2^binary64.fraction))
  let fraction := ("".pushn '0' (13 - hex.length) ++ hex).dropEndWhile '0' |>.toString
  let sign := if payload == magnitude then "" else "-"
  let lead := if exponent == 0 then "0" else "1"
  let point := if fraction.isEmpty then "" else "."
  let power : Int := (max exponent 1 : Nat) - (binary64.bias : Int)
  let number := s!"{sign}0x{lead}{point}{fraction}p{power}"
  return if complex then number else s!"{f.real}({number})"

private def ranged (n : Int) : Except String Int := do
  unless -2^63 ≤ n && n < 2^63 do throw "literal exponent is out of range"
  return n

private def stripZeros (digits : String) : String := (digits.dropWhile '0').toString

private def exponent (text : String) : Except String Int := do
  let digits := (if text.startsWith "+" || text.startsWith "-" then text.drop 1 else text.toSlice).toString
  if digits.isEmpty || !digits.all Char.isDigit then throw "expected a signed decimal exponent"
  let digits := stripZeros digits
  -- An exponent of 64 bits has at most 19 digits.
  let size := if digits.utf8ByteSize > 19 then 2^64 else digits.toNat?.getD 0
  let value : Int := if text.startsWith "-" then -size else size
  if let .ok value := ranged value then return value
  throw "literal exponent exceeds the supported signed 64-bit range"

/-- The digits without the point, and the number of digits after it. -/
private def mantissa (text : String) (digit : Char → Bool) : Except String (String × Nat) := do
  let (whole, fraction, single) := match text.splitOn "." with
    | [whole] => (whole, "", true)
    | [whole, fraction] => (whole, fraction, true)
    | _ => ("", "", false)
  let digits := whole ++ fraction
  unless single && !digits.isEmpty && digits.all digit do
    throw "expected a finite decimal or hexadecimal literal without suffixes or separators"
  return (digits, fraction.utf8ByteSize)

private def cut (text : String) (mark : Char → Bool) : Option (String × String) :=
  let head := (text.takeWhile (fun c => !mark c)).toString
  if head.utf8ByteSize == text.utf8ByteSize then none
  else some (head, String.Pos.Raw.extract text ⟨head.utf8ByteSize + 1⟩ text.rawEndPos)

private def hexadecimal (f : Format) (text : String) : Except String Nat := do
  let precision := f.fraction + 1
  let tooWide := s!"hexadecimal literal is not exactly representable in {f.name} (more than {precision} significant bits)"
  let some (significand, power) := cut text (fun c => c == 'p' || c == 'P')
    | throw "hexadecimal payloads require a binary exponent, for example 0x1.8p0"
  let power ← exponent power
  let (digits, fraction) ← mantissa significand Char.isHexDigit
  let nonzero := stripZeros digits
  let digits := (nonzero.dropEndWhile '0').toString
  if digits.isEmpty then return 0
  -- Without its zeros a long exact spelling needs no large number. Only three
  -- bits of the last digit can still be zero.
  if digits.utf8ByteSize > (precision + 6) / 4 then throw tooWide
  let mut value := digits.foldl (init := 0) fun n c =>
    16*n + (if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10)
  let mut shift : Int := 4 * ((nonzero.utf8ByteSize - digits.utf8ByteSize : Nat) - (fraction : Int))
  while value % 2 == 0 do
    value := value / 2
    shift := shift + 1
  let power ← ranged (power + shift)
  if value.log2 ≥ precision then throw tooWide
  if (← ranged (power + value.log2)) > f.bias then throw f.tooLarge
  let power := power + f.scale
  if power < 0 then
    throw s!"literal is not exactly representable in {f.name} (below the subnormal precision)"
  return f.floor (value <<< power.toNat)

/-- An exponent of any size is only compared, never raised to. -/
private def decimal (f : Format) (complex negative : Bool) (text : String) : Except String Nat := do
  let (significand, power) ← match cut text (fun c => c == 'e' || c == 'E') with
    | some (significand, power) => pure (significand, ← exponent power)
    | none => pure (text, 0)
  let (digits, fraction) ← mantissa significand Char.isDigit
  let power ← ranged (power - fraction)
  let nonzero := stripZeros digits
  let digits := (nonzero.dropEndWhile '0').toString
  if digits.isEmpty then return 0
  let power ← ranged (power + (nonzero.utf8ByteSize - digits.utf8ByteSize : Nat))
  let size := power + digits.utf8ByteSize
  if size > 400 then throw f.tooLarge
  -- No payload, and no midpoint of two, has more than 800 significant digits.
  -- So the digits after them only show that the value is not a payload.
  let kept := (digits.take 800).toString
  let power := size - kept.utf8ByteSize
  let (units, whole) := if size < -400 then (0, false) else
    let numerator := (kept.toNat?.getD 0 * 10^power.toNat) <<< f.scale
    let denominator := 10^(-power).toNat
    (numerator / denominator, numerator % denominator == 0 && kept.utf8ByteSize == digits.utf8ByteSize)
  -- From the midpoint above the largest number on, the nearest is infinity.
  if units ≥ (2^(f.fraction + 2) - 1) <<< (2*f.bias - 2) then throw f.tooLarge
  let lower := f.floor units
  if whole && f.units lower == units then return lower
  let (first, second) := if negative then (lower + 1 + f.sign, lower + f.sign) else (lower, lower + 1)
  throw s!"decimal literal is not exactly representable in {f.name}; adjacent values are {f.spelling complex first} and {f.spelling complex second}; choose an exact hex or explicit bits payload"

/-- The payload of a literal, whose sign is not part of `text`. -/
def payload (f : Format) (complex negative : Bool) (text : String) : Except String Nat := do
  let magnitude ← if text.startsWith "0x" || text.startsWith "0X" then
      f.hexadecimal (text.drop 2).toString
    else f.decimal complex negative text
  unless negative do return magnitude
  if magnitude == 0 then
    throw s!"signed zero requires explicit bits in {f.name}; use {f.spelling complex f.sign}"
  return magnitude + f.sign

end Format
end Vastitas.Frontend
