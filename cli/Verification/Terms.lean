import cli.Json
import Std.Data.HashMap.Basic

/-! The Lean text of JSON values, strings and characters, from which the
generated proof modules are made. A proof depends on the exact text of its
module, so each generator spells the text of its reference under
`experiments/compiler_validation/boxed_certificate`, byte for byte. -/
namespace Vastitas.Host

/-- A generator returns text or the reason why it has none. -/
abbrev Gen := Except String

namespace Json

/-- The value of a field that must exist. -/
def field (j : Json) (key : String) : Gen Json :=
  match j, j.get? key with
  | _, some value => .ok value
  | .obj _, none => .error s!"missing JSON field {quote key}"
  | _, none => .error s!"expected a JSON object with field {quote key}"

def strField (j : Json) (key : String) : Gen String := do
  let .str text ← j.field key | throw s!"expected a string in JSON field {quote key}"
  return text

def arrField (j : Json) (key : String) : Gen (Array Json) := do
  let .arr items ← j.field key | throw s!"expected an array in JSON field {quote key}"
  return items

def objFields (j : Json) (what : String) : Gen (Array (String × Json)) := do
  let .obj fields := j | throw s!"expected a JSON object for {what}"
  return fields

/-- The value of a number without a fraction or an exponent. -/
def int? : Json → Option Int
  | .nat n => some n
  | .number text => text.toInt?
  | _ => none

def nat? (j : Json) : Option Nat := j.int?.bind Int.toNat?

end Json

namespace Verification

def require (ok : Bool) (message : String) : Gen Unit := unless ok do throw message

/-- Whether a text has more than `chars` characters. -/
def longer (text : String) (chars : Nat) : Bool :=
  text.utf8ByteSize > chars && (text.utf8ByteSize > 4 * chars || text.length > chars)

def commas (items : Array String) : String := ", ".intercalate items.toList
def lines (items : Array String) : String := "\n".intercalate items.toList

/-- The numbered names from `prefix_0` on. -/
def numbered (prefix_ : String) (count : Nat) : Array String :=
  (Array.range count).map fun i => s!"{prefix_}{i}"

/-- Nests to the right: `before a middle (before b middle c after) after`. -/
def nested (items : Array String) (before middle after : String) : String := Id.run do
  let mut out := ""
  for h : i in [:items.size] do
    out := out ++ if i + 1 < items.size then before ++ items[i] ++ middle else items[i]
  for _ in [1:items.size] do out := out ++ after
  return out

/-- `a ++ (b ++ (c))`. -/
def appended (items : Array String) : String := nested items "" " ++ (" ")"

/-- `f (g (last))`. -/
def applied (functions : Array String) (last : String) : String :=
  nested (functions.push last) "" " (" ")"

/-- Runs of consecutive items, as bounds, whose sizes add up to at most
`budget`. A larger item is a run of its own. -/
def runs (sizes : Array Nat) (budget : Nat) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  let mut start := 0
  let mut used := 0
  for h : i in [:sizes.size] do
    if start < i && used + sizes[i] > budget then
      out := out.push (start,i)
      start := i
      used := 0
    used := used + sizes[i]
  return if start < sizes.size then out.push (start,sizes.size) else out

/-- Runs of `count` items, the last one shorter. -/
def blocks (size count : Nat) : Array (Nat × Nat) :=
  (Array.range ((size + count - 1) / count)).map fun i => (i * count, min size ((i + 1) * count))

/-! ## Strings and characters -/

/-- The hexadecimal digits of a number, with leading zeros up to `width`. -/
def hex (n : Nat) (width := 1) : String :=
  let digits := Nat.toDigits 16 n
  String.ofList (List.replicate (width - digits.length) '0' ++ digits)

private def putChar (out : String) (c : Char) : String :=
  if c.toNat < 32 || c.toNat == 127 then out ++ "\\u" ++ hex c.toNat 4
  else if c == '"' || c == '\\' then (out.push '\\').push c
  else out.push c

/-- A string literal. Control characters and DEL are `\uXXXX`, and quotes and
backslashes are escaped. -/
def leanString (text : String) : String := (text.foldl putChar "\"").push '"'

def charLiteral (c : Char) : String :=
  if c == '\'' then "'\\''" else (putChar "'" c).push '\''

def charsLiteral (chars : List Char) : String := s!"[{commas (chars.map charLiteral).toArray}]"

def stringsLiteral (items : Array String) : String := s!"[{commas (items.map leanString)}]"

/-- The characters as one numeral, the first one lowest: a byte each for an
ASCII text and 21 bits each otherwise. -/
def packedChars (text : String) : String :=
  let width := if text.toList.all (·.toNat < 128) then 8 else 21
  let bits := text.toList.foldr (fun c n => n <<< width ||| c.toNat) 0
  s!"(unpackChars {2 ^ width} {text.length} {bits})"

/-- The function that `packedChars` calls. Each character witness is one
numeral of the export. Lean checks that unpacking it spells the literal. -/
def unpackChars := "def unpackChars (radix : Nat) : Nat → Nat → List Char
  | 0, _ => []
  | n + 1, bits => Char.ofNat (bits % radix) :: unpackChars radix n (bits / radix)"

/-- The numeral of `slots chars 0`. Slot `p`, the 21 bits from bit `21 * p`,
holds one plus the code point of the character that starts at byte `p`. -/
def slotNumeral (text : String) : String :=
  "0x" ++ hex (text.toList.foldr (fun c n => n <<< (21 * c.utf8Size) ||| (c.toNat + 1)) 0)

/-! ## JSON values -/

/-- The strings that a module binds once, in the order of their first use. -/
structure Quoter where
  binds : Bool := true
  names : Std.HashMap String Nat := {}
  strings : Array String := #[]

abbrev Quote := StateT Quoter Gen

/-- A string of more characters has a binding. -/
def bindTextChars := 40

/-- A string literal, or the name of the binding of a long string. -/
def quoted (text : String) : Quote String := modifyGet fun q =>
  if !q.binds || !longer text bindTextChars then (leanString text, q)
  else match q.names[text]? with
    | some i => (s!"text{i}", q)
    | none =>
      let i := q.strings.size
      (s!"text{i}", { q with names := q.names.insert text i, strings := q.strings.push text })

/-- Append the `Json` term of a value to `out`. The keys of an object are
literals in sorted order. The fields in `terms` have closed terms. -/
partial def putJson (out : String) (value : Json) (terms : List (String × String) := []) :
    Quote String := do
  match value with
  | .null => return out ++ ".null"
  | .bool b => return out ++ s!".bool {b}"
  | .str text => return out ++ ".str " ++ (← quoted text)
  | .arr items =>
    let mut out := out ++ ".arr #["
    for h : i in [:items.size] do
      out ← putJson (if i > 0 then out ++ ", " else out) items[i]
    return out ++ "]"
  | .obj fields =>
    let mut out := out ++ "(Json.mkObj ["
    let mut first := true
    for (key,item) in fields.qsort (·.1 < ·.1) do
      out := (if first then out else out ++ ", ") ++ "(" ++ leanString key ++ ", "
      out ← match terms.lookup key with
        | some term => pure (out ++ term)
        | none => putJson out item
      out := out.push ')'
      first := false
    return out ++ "])"
  | number =>
    let some n := number.int? | throw "unsupported protocol-10 JSON type float"
    return out ++ s!"(toJson ({n} : Int))"

def jsonTerm (value : Json) (terms : List (String × String) := []) : Quote String :=
  putJson "" value terms

/-- The term with every string as a literal. -/
def jsonLiteral (value : Json) (terms : List (String × String) := []) : Gen String :=
  (·.1) <$> (jsonTerm value terms).run { binds := false }

/-! ## Numerals of a model -/

def natural (j : Json) : Gen String := do
  let some n := j.nat? | throw "invalid SSA index"
  return toString n

/-- A string that spells an integer without leading zeros. -/
def decimal (j : Json) : Gen String := do
  let .str text := j | throw "invalid integer literal"
  let digits := match text.toList with
    | '-' :: digits => digits
    | digits => digits
  unless text == "0" || (digits.head?.any (· != '0') && digits.all Char.isDigit) do
    throw "invalid integer literal"
  return text

/-- A generated module: its name and its text. -/
abbrev Module := String × String

end Verification
end Vastitas.Host
