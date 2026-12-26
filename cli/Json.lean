/-! Strict JSON for the records of the proof tools and for receipts. A
repeated field is an error at every depth, and a number that is not natural
keeps its spelling. -/
namespace Vastitas.Host

inductive Json where
  | null
  | bool (value : Bool)
  | nat (value : Nat)
  /-- A number with a sign, a fraction or an exponent, as spelled. -/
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

/-- Move past a number. The positions are those of its first digit and of the
end of its integer part. -/
private def numeral : Read (Nat × Nat) := do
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
  set last
  return (first,whole)

private def number : Read Json := do
  let start ← get
  let (first,whole) ← numeral b stop
  let last ← get
  if whole - first > maxDigits then
    set start
    bad s!"an integer of more than {maxDigits} digits"
  if last == whole && first == start then return .nat (digits b stop first 0).1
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

private def word (expected : String) : Read Unit := do
  let i ← get
  unless b.extract i (min stop (i + expected.utf8ByteSize)) == expected.toUTF8 do bad "expected a value"
  set (i + expected.utf8ByteSize)

private def literal (text : String) (value : Json) : Read Json := do
  word b stop text
  return value

/-- Small objects compare their names directly. -/
def distinct (fields : Array (String × α)) : Bool := Id.run do
  if fields.size ≤ 16 then
    for h : i in [:fields.size] do
      for g : k in [:i] do
        if fields[i].1 == (fields[k]'(Nat.lt_trans g.2.1 h.2.1)).1 then return false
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

/-- What `item` reads must be the whole text, apart from space. -/
private def whole (item : Read α) : Read α := do
  space b stop
  let read ← item
  space b stop
  unless (← get) == min stop b.size do bad "trailing data"
  return read

def document : Read Json := whole b stop (value b stop maxDepth)

private partial def passString (i : Nat) : Read Unit := do
  let i := plain b stop i
  match at_ b stop i with
  | 34 => set (i + 1)
  | 92 => passString (← escape b stop i).2
  | _ =>
    set i
    bad "a control character or the end inside a string"

/-- Move past the name of a field and its colon. -/
private def passName : Read Unit := do
  unless at_ b stop (← get) == 34 do bad "expected a string"
  passString b stop ((← get) + 1)
  space b stop
  unless at_ b stop (← get) == 58 do bad "expected ':'"
  modify (· + 1)

mutual
  /-- Move past a value without building it. `outer` holds the open arrays, and
  the open objects as `true`, so that the nesting has no limit. -/
  private partial def pass (outer : List Bool) : Read Unit := do
    space b stop
    match at_ b stop (← get) with
    | 123 =>
      modify (· + 1)
      space b stop
      if at_ b stop (← get) == 125 then
        modify (· + 1)
        close outer
      else
        passName b stop
        pass (true :: outer)
    | 91 =>
      modify (· + 1)
      space b stop
      if at_ b stop (← get) == 93 then
        modify (· + 1)
        close outer
      else pass (false :: outer)
    | 34 =>
      passString b stop ((← get) + 1)
      close outer
    | 116 =>
      word b stop "true"
      close outer
    | 102 =>
      word b stop "false"
      close outer
    | 110 =>
      word b stop "null"
      close outer
    | c =>
      unless c == 45 || (48 ≤ c && c ≤ 57) do bad "expected a value"
      discard <| numeral b stop
      close outer

  private partial def close : List Bool → Read Unit
    | [] => return
    | object :: outer => do
      space b stop
      let c := at_ b stop (← get)
      if c == 44 then
        modify (· + 1)
        if object then
          space b stop
          passName b stop
        pass (object :: outer)
      else if c == (if object then 125 else 93) then
        modify (· + 1)
        close outer
      else bad (if object then "expected ',' or '}'" else "expected ',' or ']'")
end

/-- The place of the next value. -/
def place : Read (Nat × Nat) := do
  space b stop
  let start ← get
  pass b stop []
  return (start, ← get)

private partial def moreFields (found : Array (String × Nat × Nat)) :
    Read (Array (String × Nat × Nat)) := do
  space b stop
  let name ← string b stop
  space b stop
  unless at_ b stop (← get) == 58 do bad "expected ':'"
  modify (· + 1)
  let found := found.push (name, ← place b stop)
  space b stop
  let c := at_ b stop (← get)
  unless c == 44 || c == 125 do bad "expected ',' or '}'"
  modify (· + 1)
  if c == 125 then return found
  moreFields found

/-- The fields of an object, with the places of their values. -/
def places : Read (Array (String × Nat × Nat)) := do
  unless at_ b stop (← get) == 123 do bad "expected an object"
  modify (· + 1)
  space b stop
  if at_ b stop (← get) == 125 then
    modify (· + 1)
    return #[]
  moreFields b stop #[]

def wholePlace : Read (Nat × Nat) := whole b stop (place b stop)
def wholeFields : Read (Array (String × Nat × Nat)) := whole b stop (places b stop)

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

/-- A value in its own spelling. The checker reads the bytes of a function
revision itself, and one can be nested deeper than `maxDepth`. -/
structure Raw where
  private mk ::
  private text : ByteArray
  private start : Nat
  private stop : Nat

namespace Raw

private def read (start : Nat) (item : JsonReader.Read α) : Except String α :=
  match item.run start with
  | .ok found _ => .ok found
  | .error e _ => .error e

private def named (b : ByteArray) (found : Array (String × Nat × Nat)) :
    Except String (Array (String × Raw)) := do
  unless JsonReader.distinct found do throw duplicate
  return found.map fun (name,start,stop) => (name,⟨b,start,stop⟩)

/-- The value that is the whole text. -/
def of (b : ByteArray) : Except String Raw := do
  unless b.validateUTF8 do throw "invalid UTF-8"
  let (start,stop) ← read 0 (JsonReader.wholePlace b b.size)
  return ⟨b,start,stop⟩

/-- The fields of the object that is the whole text. A repeated name is an
error. -/
def document (b : ByteArray) : Except String (Array (String × Raw)) := do
  unless b.validateUTF8 do throw "invalid UTF-8"
  named b (← read 0 (JsonReader.wholeFields b b.size))

def bytes (r : Raw) : ByteArray := r.text.extract r.start r.stop
def isObject (r : Raw) : Bool := r.text[r.start]? == some 123
def value (r : Raw) : Except String Json := parseRange r.text r.start r.stop

/-- The fields of an object. A repeated name is an error. -/
def fields (r : Raw) : Except String (Array (String × Raw)) := do
  named r.text (← read r.start (JsonReader.places r.text r.stop))

end Raw

/-- The first line feed from `i` on, or the size without one. Each line of a
record file is a document. -/
partial def lineFeed (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then (if b[i] == 10 then i else lineFeed b (i + 1)) else i

end Json
end Vastitas.Host
