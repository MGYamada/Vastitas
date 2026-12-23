/-! Strict JSON for the records of the proof tools and for receipts. A
repeated field is an error at every depth, and a number that is not natural
keeps its spelling. -/
namespace Vastitas.Host

inductive Json where
  | null
  | bool (value : Bool)
  | nat (value : Nat)
  /-- A negative number, or one with a fraction or an exponent, as spelled. -/
  | number (text : String)
  | str (text : String)
  | arr (items : Array Json)
  | obj (fields : Array (String × Json))
  deriving Inhabited, BEq

namespace Json

def get? (j : Json) (key : String) : Option Json :=
  match j with
  | .obj fields => (fields.find? (·.1 == key)).map (·.2)
  | _ => none

/-- The value of a field, `null` when it is absent. -/
def get (j : Json) (key : String) : Json := (j.get? key).getD .null

def str? : Json → Option String
  | .str text => some text
  | _ => none

/-- Whether an object has exactly these fields. The reader has rejected any
repeated one. -/
def hasFields (j : Json) (keys : List String) : Bool :=
  match j with
  | .obj fields => fields.size == keys.length && fields.all fun (key,_) => keys.contains key
  | _ => false

private def hexDigits := "0123456789abcdef".toUTF8

private def escaped (out : String) : Char → String
  | '"' => out ++ "\\\""
  | '\\' => out ++ "\\\\"
  | '\x08' => out ++ "\\b"
  | '\x0c' => out ++ "\\f"
  | '\n' => out ++ "\\n"
  | '\r' => out ++ "\\r"
  | '\t' => out ++ "\\t"
  | c =>
    if c.toNat < 32 then
      let digit := fun n => Char.ofNat hexDigits[n]!.toNat
      ((out ++ "\\u00").push (digit (c.toNat / 16))).push (digit (c.toNat % 16))
    else out.push c

/-- Append a string literal. Only quotes, backslashes and control characters
have an escape, and it is the shortest one. -/
private def appendQuoted (out text : String) : String :=
  let out := out.push '"'
  let plain := text.all fun c => c.toNat ≥ 32 && c != '"' && c != '\\'
  (if plain then out ++ text else text.foldl escaped out).push '"'

def quote (text : String) : String := appendQuoted "" text

/-- Append the items of an array or an object. A `pretty` document has each
item on a line of its own. -/
@[specialize] private def appendItems (pretty : Bool) (depth : Nat) (out : String)
    (first last : Char) (items : Array α) (item : String → α → String) : String := Id.run do
  let line := fun (out : String) (depth : Nat) =>
    if pretty then (out.push '\n').pushn ' ' (2 * depth) else out
  let mut out := out.push first
  if items.isEmpty then return out.push last
  for h : i in [:items.size] do
    if i > 0 then out := out.push ','
    out := item (line out (depth + 1)) items[i]
  return (line out depth).push last

/-- Append a document with the fields of each object in the order of their
names, so that a value has one spelling. -/
private partial def write (pretty : Bool) (depth : Nat) (out : String) : Json → String
  | .null => out ++ "null"
  | .bool b => out ++ if b then "true" else "false"
  | .nat n => out ++ toString n
  | .number text => out ++ text
  | .str text => appendQuoted out text
  | .arr items => appendItems pretty depth out '[' ']' items fun out item =>
    item.write pretty (depth + 1) out
  | .obj fields => appendItems pretty depth out '{' '}' (fields.qsort (·.1 < ·.1))
    fun out (key,value) =>
      value.write pretty (depth + 1) (appendQuoted out key ++ if pretty then ": " else ":")

/-- The document without spaces. The digest of a value is that of this text. -/
def render (j : Json) : String := j.write false 0 ""

/-- The document as a receipt shows it. -/
def pretty (j : Json) : String := j.write true 0 ""

/-- Nested arrays and objects that the reader accepts. -/
def maxDepth := 1024
/-- Digits of a natural number that the reader accepts. -/
def maxDigits := 4300

def duplicate := "duplicate JSON field"

end Json

namespace JsonReader
open Json (maxDepth maxDigits duplicate)

/-- The state is the position in the text. -/
abbrev Read := EStateM String Nat

section
variable (b : ByteArray) (stop : Nat)

-- A raw NUL is invalid everywhere in JSON, so it can stand for the end.
@[inline] private def at_ (i : Nat) : UInt8 :=
  if i < stop then (if h : i < b.size then b[i] else 0) else 0

private def bad (what : String) : Read α := do throw s!"invalid JSON at byte {← get}: {what}"

private partial def skip (i : Nat) : Nat :=
  let c := at_ b stop i
  if c == 32 || c == 10 || c == 13 || c == 9 then skip (i + 1) else i

@[inline] private def space : Read Unit := modify (skip b stop)

private partial def digits (i : Nat) (n : Nat) : Nat × Nat :=
  let c := at_ b stop i
  if 48 ≤ c && c ≤ 57 then digits (i + 1) (n * 10 + (c - 48).toNat) else (n,i)

private partial def digitsEnd (i : Nat) : Nat :=
  let c := at_ b stop i
  if 48 ≤ c && c ≤ 57 then digitsEnd (i + 1) else i

private def text (start end_ : Nat) : String := (String.fromUTF8? (b.extract start end_)).getD ""

private def number : Read Json := do
  let start ← get
  let first := if at_ b stop start == 45 then start + 1 else start
  let c := at_ b stop first
  let whole := if c == 48 then first + 1 else digitsEnd b stop first
  if whole == first then bad "expected a digit"
  let fraction := if at_ b stop whole == 46 then digitsEnd b stop (whole + 1) else whole
  if at_ b stop whole == 46 && fraction == whole + 1 then bad "expected a fraction"
  let mut last := fraction
  if at_ b stop fraction == 101 || at_ b stop fraction == 69 then
    let sign := at_ b stop (fraction + 1)
    let digit := if sign == 43 || sign == 45 then fraction + 2 else fraction + 1
    last := digitsEnd b stop digit
    if last == digit then bad "expected an exponent"
  if whole - first > maxDigits then bad s!"an integer of more than {maxDigits} digits"
  set last
  -- Minus zero is zero.
  if last == whole && (first == start || c == 48) then return .nat (digits b stop first 0).1
  return .number (text b start last)

private def hex4 (i : Nat) : Read Nat := do
  let mut n := 0
  for k in [:4] do
    let c := at_ b stop (i + k)
    let d ← if 48 ≤ c && c ≤ 57 then pure (c - 48)
      else if 97 ≤ c && c ≤ 102 then pure (c - 87)
      else if 65 ≤ c && c ≤ 70 then pure (c - 55)
      else bad "invalid unicode escape"
    n := 16 * n + d.toNat
  return n

/-- The character of the escape whose backslash is at `i`, and what follows. -/
private def escape (i : Nat) : Read (Char × Nat) := do
  match Char.ofNat (at_ b stop (i + 1)).toNat with
  | '"' => return ('"', i + 2)
  | '\\' => return ('\\', i + 2)
  | '/' => return ('/', i + 2)
  | 'b' => return ('\x08', i + 2)
  | 'f' => return ('\x0c', i + 2)
  | 'n' => return ('\n', i + 2)
  | 'r' => return ('\r', i + 2)
  | 't' => return ('\t', i + 2)
  | 'u' =>
    let n ← hex4 b stop (i + 2)
    if n < 0xd800 || 0xe000 ≤ n then return (Char.ofNat n, i + 6)
    -- Only a high surrogate that a low one follows names a character.
    unless n < 0xdc00 && at_ b stop (i + 6) == 92 && at_ b stop (i + 7) == 117 do
      bad "unpaired surrogate escape"
    let low ← hex4 b stop (i + 8)
    unless 0xdc00 ≤ low && low < 0xe000 do bad "unpaired surrogate escape"
    return (Char.ofNat (0x10000 + (n - 0xd800) * 0x400 + (low - 0xdc00)), i + 12)
  | _ => bad "invalid escape"

/-- The end of the bytes from `i` that stand for themselves. -/
private partial def plain (i : Nat) : Nat :=
  let c := at_ b stop i
  if c == 34 || c == 92 || c < 32 then i else plain (i + 1)

/-- The string whose opening quote is at the current position. -/
private partial def string : Read String := do
  unless at_ b stop (← get) == 34 do bad "expected a string"
  let start := (← get) + 1
  let i := plain b stop start
  if at_ b stop i == 34 then
    let some s := String.fromUTF8? (b.extract start i) | bad "a string is not UTF-8"
    set (i + 1)
    return s
  pieces start i ""
where
  pieces (start i : Nat) (out : String) : Read String := do
    let some s := String.fromUTF8? (b.extract start i) | bad "a string is not UTF-8"
    let out := out ++ s
    match at_ b stop i with
    | 34 =>
      set (i + 1)
      return out
    | 92 =>
      let (c,next) ← escape b stop i
      pieces next (plain b stop next) (out.push c)
    | _ =>
      set i
      bad "a control character or the end inside a string"

private def literal (word : String) (value : Json) : Read Json := do
  let i ← get
  unless b.extract i (min stop (i + word.utf8ByteSize)) == word.toUTF8 do bad "expected a value"
  set (i + word.utf8ByteSize)
  return value

/-- Small objects compare their names directly. -/
private def distinct (fields : Array (String × Json)) : Bool := Id.run do
  if fields.size ≤ 16 then
    for h : i in [:fields.size] do
      for k in [:i] do
        if fields[i].1 == fields[k]!.1 then return false
    return true
  let names := (fields.map (·.1)).qsort (· < ·)
  for i in [1:names.size] do
    if names[i-1]! == names[i]! then return false
  return true

mutual
  private partial def value (depth : Nat) : Read Json := do
    match at_ b stop (← get) with
    | 123 =>
      modify (· + 1)
      space b stop
      if at_ b stop (← get) == 125 then
        modify (· + 1)
        return .obj #[]
      if depth == 0 then bad "nesting limit exceeded"
      let fields ← members (depth - 1) #[]
      unless distinct fields do throw duplicate
      return .obj fields
    | 91 =>
      modify (· + 1)
      space b stop
      if at_ b stop (← get) == 93 then
        modify (· + 1)
        return .arr #[]
      if depth == 0 then bad "nesting limit exceeded"
      return .arr (← elements (depth - 1) #[])
    | 34 => return .str (← string b stop)
    | 116 => literal b stop "true" (.bool true)
    | 102 => literal b stop "false" (.bool false)
    | 110 => literal b stop "null" .null
    | c => if c == 45 || (48 ≤ c && c ≤ 57) then number b stop else bad "expected a value"

  private partial def members (depth : Nat) (fields : Array (String × Json)) :
      Read (Array (String × Json)) := do
    let key ← string b stop
    space b stop
    unless at_ b stop (← get) == 58 do bad "expected ':'"
    modify (· + 1)
    space b stop
    let fields := fields.push (key, ← value depth)
    space b stop
    let c := at_ b stop (← get)
    unless c == 44 || c == 125 do bad "expected ',' or '}'"
    modify (· + 1)
    if c == 125 then return fields
    space b stop
    members depth fields

  private partial def elements (depth : Nat) (items : Array Json) : Read (Array Json) := do
    let items := items.push (← value depth)
    space b stop
    let c := at_ b stop (← get)
    unless c == 44 || c == 93 do bad "expected ',' or ']'"
    modify (· + 1)
    if c == 93 then return items
    space b stop
    elements depth items
end

def document : Read Json := do
  space b stop
  let j ← value b stop maxDepth
  space b stop
  unless (← get) == min stop b.size do bad "trailing data"
  return j

end
end JsonReader

namespace Json

/-- The document in the bytes from `start` to `stop`. -/
def parseRange (b : ByteArray) (start stop : Nat) : Except String Json :=
  match (JsonReader.document b stop).run start with
  | .ok j _ => .ok j
  | .error e _ => .error e

def parse (text : String) : Except String Json :=
  let b := text.toUTF8
  parseRange b 0 b.size

/-- The first line feed from `i` on, or the size without one. Each line of a
record file is a document. -/
partial def lineFeed (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then (if b[i] == 10 then i else lineFeed b (i + 1)) else i

end Json
end Vastitas.Host
