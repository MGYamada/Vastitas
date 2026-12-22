import Std.Data.HashMap.Raw
import cli.Frontend.Syntax

/-! TOML 1.0 for package manifests. A manifest has no use for the value of a
number or of a list, so only strings, booleans and integers keep a value, for
the diagnostics. The messages and places of errors are those that the manifest
errors of earlier releases show. -/
namespace Vastitas.Frontend.Toml

/-- Half-open byte interval in the manifest. -/
structure Range where
  start : Nat
  stop : Nat
  deriving Inhabited

structure Error where
  message : String
  range : Range
  deriving Inhabited

mutual
  inductive Value where
    | string (text : String)
    | integer (value : Int)
    /-- As the manifest spells it. -/
    | float (text : String)
    | boolean (value : Bool)
    | datetime
    | array
    | tables (items : Array Table)
    | table (value : Table)

  structure Table where
    entries : Std.HashMap.Raw String Entry
    /-- Only a longer path names the table so far. -/
    implicit : Bool
    /-- A dotted key made the table, not a header. -/
    dotted : Bool
    /-- The table is a value between braces, or lies in one. -/
    inline : Bool

  /-- `order` counts the insertions. A table that a header closes after one
  of its children moves to the end. -/
  structure Entry where
    order : Nat
    key : Range
    value : Value
    /-- None for a table without a header of its own. -/
    range : Option Range
end

instance : Inhabited Table := ⟨⟨{}, false, false, false⟩⟩
instance : Inhabited Value := ⟨.array⟩

def Table.sorted (t : Table) : Array (String × Entry) :=
  t.entries.toArray.qsort fun a b => a.2.order < b.2.order

private def Value.kind : Value → String
  | .string _ => "string"
  | .integer _ => "integer"
  | .float _ => "float"
  | .boolean _ => "boolean"
  | .datetime => "datetime"
  | .array => "array"
  | .tables _ => "array of tables"
  | .table _ => "inline table"

/-! ### The tree -/

private structure Key where
  name : String
  range : Range
  deriving Inhabited

private def dottedName (path : List Key) : String := ".".intercalate (path.map (·.name))

/-- Change the table at `path`, and make the tables on the way to it. `next`
orders the new entries. A child leaves its parent during the change, so that
the change is in place. -/
private partial def Table.update (t : Table) (path : List Key) (dotted : Bool) (next : Nat)
    (change : Table → Except String (α × Table)) (above : List Key := []) :
    Except String (α × Table) := do
  let key :: rest := path | change t
  match t.entries[key.name]? with
  | none =>
    let (result, child) ← Table.update ⟨{}, true, dotted, t.inline⟩ rest dotted next change
    return (result, { t with entries := t.entries.insert key.name ⟨next, key.range, .table child, none⟩ })
  | some ⟨order, place, value, range⟩ =>
    let t := { t with entries := t.entries.erase key.name }
    let inline := t.inline
    let put := fun value => { t with entries := t.entries.insert key.name ⟨order, place, value, range⟩ }
    let above := above ++ [key]
    let refuse := fun kind : String =>
      throw s!"dotted key `{dottedName above}` attempted to extend non-table type ({kind})"
    match value with
    | .table child =>
      if child.inline && !inline then return ← refuse "inline table"
      if dotted && !child.implicit then throw s!"duplicate key `{key.name}`"
      let (result, child) ← child.update rest dotted next change above
      return (result, put (.table child))
    | .tables items =>
      let some last := items.back? | throw s!"duplicate key `{key.name}`"
      let (result, last) ← last.update rest dotted next change above
      return (result, put (.tables (items.pop.push last)))
    | other => refuse other.kind

private def bare (b : UInt8) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || (48 ≤ b && b ≤ 57) || b == 45 || b == 95

/-- Give the table at the path of a dotted key its last name. A table that a
header or a value defines takes no dotted key. -/
private def Table.assign (t : Table) (path : Array Key) (value : Value) (range : Range)
    (next : Nat) (within : String) : Except String Table := do
  let key := path.back!
  let dotted := path.size > 1
  let (_, t) ← t.update path.pop.toList true next fun t => do
    if t.dotted != dotted then throw s!"duplicate key `{key.name}`"
    if t.entries.contains key.name then throw s!"duplicate key `{key.name}`{within}"
    return ((), { t with entries := t.entries.insert key.name ⟨next, key.range, value, some range⟩ })
  return t

structure Document where
  root : Table := default
  /-- From the start to the last value ahead of the first header. -/
  range : Range := ⟨0, 0⟩
  deriving Inhabited

/-- The document, and the table of the last header outside of it. -/
private structure Builder extends Document where
  current : Table := default
  place : Range := ⟨0, 0⟩
  /-- Empty ahead of the first header. -/
  path : Array Key := #[]
  /-- The header has double brackets. -/
  listed : Bool := false
  next : Nat := 0

private def Builder.finish (b : Builder) : Except String Document := do
  if b.path.isEmpty then return { root := b.current, range := b.place }
  let key := b.path.back!
  let { current, place, listed, next, .. } := b
  let (_, root) ← b.root.update b.path.pop.toList false next fun t => do
    let entry := match t.entries[key.name]? with
      | some ⟨order, key, .tables items, range⟩ =>
        let start := (range.getD place).start
        ⟨order, key, .tables (items.push current), some ⟨start, place.stop⟩⟩
      | _ => ⟨next, key.range, if listed then .tables #[current] else .table current, some place⟩
    return ((), { t with entries := t.entries.insert key.name entry })
  return { b.toDocument with root }

private def Builder.header (b : Builder) (path : Array Key) (listed : Bool) (place : Range) :
    Except String Builder := do
  let next := b.next + 1
  let document ← b.finish
  let key := path.back!
  let above := path.pop.toList
  let duplicate := fun _ : Unit =>
    let name := if !key.name.isEmpty && key.name.toUTF8.toList.all bare then key.name
      else "\"" ++ key.name ++ "\""
    let within := if above.isEmpty then "document root" else s!"table `{dottedName above}`"
    s!"duplicate key `{name}` in {within}"
  let (current, root) ← document.root.update above false next fun t => do
    if listed then
      match t.entries[key.name]? with
      | none =>
        let entry := ⟨next, key.range, .tables #[], none⟩
        return (default, { t with entries := t.entries.insert key.name entry })
      | some ⟨_, _, .tables _, _⟩ => return (default, t)
      | _ => throw (duplicate ())
    match t.entries[key.name]? with
    | none => return (default, t)
    | some ⟨_, _, .table child, _⟩ =>
      unless child.implicit && !child.dotted do throw (duplicate ())
      return ({ child with implicit := false }, { t with entries := t.entries.erase key.name })
    | _ => throw (duplicate ())
  return { document with root, current, place, path, listed, next := next + 1 }

private def Builder.assign (b : Builder) (path : Array Key) (value : Value) (range : Range) :
    Except String Builder := do
  let within := if b.path.isEmpty then " in document root"
    else s!" in table `{dottedName b.path.toList}`"
  let { current, next, .. } := b
  let current ← current.assign path value range next within
  return { b with current, place := { b.place with stop := range.stop }, next := next + 1 }

/-! ### The grammar -/

/-- Why a rule does not hold at the current byte. Outer rules add what they
expect. The innermost label names the part that is invalid. -/
private structure Failure where
  /-- No other rule can hold. -/
  final : Bool := false
  label : String := ""
  expected : List String := []
  cause : String := ""

private def Failure.message (e : Failure) : String :=
  let label := if e.label.isEmpty then [] else [s!"invalid {e.label}"]
  let expected := if e.expected.isEmpty then [] else ["expected " ++ ", ".intercalate e.expected]
  let cause := if e.cause.isEmpty then [] else [e.cause]
  "\n".intercalate (label ++ expected ++ cause)

/-- The state is the position. It stays where a rule fails. -/
private abbrev Parser := ReaderT ByteArray (EStateM Failure Nat)

@[inline] private def fail : Parser α := throw {}

@[inline] private def final (p : Parser α) : Parser α :=
  tryCatch p fun e => throw { e with final := true }

@[inline] private def label (name : String) (p : Parser α) (expected : List String := []) :
    Parser α :=
  tryCatch p fun e => throw { e with
    label := if e.label.isEmpty then name else e.label
    expected := e.expected ++ expected }

@[inline] private def expecting (expected : List String) (p : Parser α) : Parser α :=
  label "" p expected

@[inline] private def optional (p : Parser α) : Parser (Option α) := do
  let start ← get
  tryCatch (some <$> p) fun e => do
    if e.final then throw e
    set start
    return none

@[inline] private def either (p q : Parser α) : Parser α := do
  if let some a ← optional p then return a
  q

/-- A value that has no meaning is an error at its start. -/
@[inline] private def checked (p : Parser α) (check : α → Except String β) : Parser β := do
  let start ← get
  match check (← p) with
  | .ok b => return b
  | .error cause =>
    set start
    throw { cause }

private def outOfRange := "value is out of range"
private def tooDeep := "recursion limit exceeded"
private def maxDepth := 80

@[inline] private def peek : Parser (Option UInt8) := return (← read)[← get]?
@[inline] private def skip (n : Nat := 1) : Parser Unit := modify (· + n)
@[inline] private def follows (c : Char) : Parser Bool := return (← peek) == some c.toUInt8

@[inline] private def symbol (c : Char) : Parser Unit := do
  unless ← follows c do fail
  skip

private def word (s : String) : Parser Unit := do
  let bytes := s.toUTF8
  let start ← get
  unless (← read).extract start (start + bytes.size) == bytes do fail
  skip bytes.size

@[inline] private def oneOf (cs : List Char) : Parser Char := do
  let some b ← peek | fail
  let c := Char.ofUInt8 b
  unless cs.contains c do fail
  skip
  return c

private def runEnd (bytes : ByteArray) (ok : UInt8 → Bool) (i : Nat) : Nat :=
  if h : i < bytes.size then
    if ok bytes[i] then runEnd bytes ok (i + 1) else i
  else i
termination_by bytes.size - i

private def run (ok : UInt8 → Bool) : Parser Unit := do set (runEnd (← read) ok (← get))

private def textFrom (start : Nat) : Parser String :=
  return (String.fromUTF8? ((← read).extract start (← get))).getD ""

private def blank (b : UInt8) : Bool := b == 32 || b == 9
/-- A character of a comment, by its bytes. -/
private def visible (b : UInt8) : Bool := b == 9 || (32 ≤ b && b != 127)
private def digit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
private def hexDigit (b : UInt8) : Bool :=
  digit b || (65 ≤ b && b ≤ 70) || (97 ≤ b && b ≤ 102)

private def spaces : Parser Unit := run blank

private def newline : Parser Unit := do
  let some b ← peek | fail
  skip
  if b == 13 then symbol '\n' else unless b == 10 do fail

private def comment : Parser Unit := do
  symbol '#'
  run visible

private def lineEnd : Parser Unit := do
  if (← optional newline).isNone then unless (← peek).isNone do fail

/-- The rest of a line after a value or a header. -/
private def lineRest : Parser Unit := do
  spaces
  discard (optional comment)
  expecting ["newline", "`#`"] lineEnd

/-- Spaces, comments and line ends in a list. -/
private def space : Parser Unit := do
  repeat
    spaces
    let some b ← peek | return
    if b == 35 then
      comment
      newline
    else if b == 10 || b == 13 then newline
    else return

private def hexValue (b : UInt8) : Nat :=
  if digit b then b.toNat - 48 else if b ≥ 97 then b.toNat - 87 else b.toNat - 55

private def hexCode (count : Nat) : Parser String := do
  let bytes ← read
  let start ← get
  let digits := bytes.extract start (min (start + count) (runEnd bytes hexDigit start))
  unless digits.size == count do fail
  let code := digits.foldl (fun n b => n * 16 + hexValue b) 0
  unless code.isValidChar do throw { cause := outOfRange }
  skip count
  return (Char.ofNat code).toString

private def escape : Parser String := do
  symbol '\\'
  let some b ← peek | fail
  skip
  match Char.ofUInt8 b with
  | 'b' => return "\x08"
  | 'f' => return "\x0c"
  | 'n' => return "\n"
  | 'r' => return "\r"
  | 't' => return "\t"
  | '\\' => return "\\"
  | '"' => return "\""
  | 'u' => final (label "unicode 4-digit hex code" (hexCode 4))
  | 'U' => final (label "unicode 8-digit hex code" (hexCode 8))
  | _ => throw { final := true, label := "escape sequence", expected :=
      ["`b`", "`f`", "`n`", "`r`", "`t`", "`u`", "`U`", "`\\`", "`\"`"] }

/-- A character between `quote`s that stands for itself, by its bytes. -/
private def plain (quote : UInt8) (b : UInt8) : Bool :=
  visible b && b != quote && (quote == 39 || b != 92)

private def basicString : Parser String := do
  symbol '"'
  let mut out := ""
  repeat
    let start ← get
    run (plain 34)
    out := out ++ (← textFrom start)
    let some s ← optional escape | break
    out := out ++ s
  final (label "basic string" (symbol '"'))
  return out

private def literalString : Parser String := label "literal string" do
  symbol '\''
  let start ← get
  run (plain 39)
  let out ← textFrom start
  final (symbol '\'')
  return out

/-- A backslash at the end of a line, and the space up to the next text. -/
private def continuation : Parser Unit := do
  symbol '\\'
  spaces
  newline
  repeat
    spaces
    if (← optional newline).isNone then return

/-- A string over several lines. Up to two quotes stand for themselves, also
right ahead of the closing three. -/
private def longString (quote : Char) : Parser String := do
  let basic := quote == '"'
  let delimiter := String.ofList [quote, quote, quote]
  word delimiter
  label (if basic then "multiline basic string" else "multiline literal string") do
    discard (optional newline)
    let mut out := ""
    repeat
      let start ← get
      run (plain quote.toUInt8)
      out := out ++ (← textFrom start)
      if (← optional newline).isSome then out := out ++ "\n"
      else if ← follows '\\' then
        if (← optional continuation).isNone then
          let some s ← optional escape | break
          out := out ++ s
      else if ← follows quote then
        let bytes ← read
        let start ← get
        let count := runEnd bytes (· == quote.toUInt8) start - start
        let kept := if count < 3 then count else min 2 (count - 3)
        if count < 3 && start + count == bytes.size then break
        skip kept
        if count < 3 && !basic then
          -- A literal string ends at its last quotes, also ahead of a
          -- character that it cannot hold.
          let next := bytes[start + count]!
          if !plain 39 next && (← optional newline).isNone then
            set start
            break
          set (start + count)
        out := out ++ String.ofList (List.replicate kept quote)
        if count ≥ 3 then break
      else break
    final (word delimiter)
    return out

/-- Digits with single `_` between them. The first digit is not optional. -/
private def digits (ok : UInt8 → Bool) : Parser Unit := do
  unless (← peek).any ok do fail
  repeat
    run ok
    unless ← follows '_' do return
    skip
    unless (← peek).any ok do throw { final := true, expected := ["digit"] }

/-- Integers of 64 bits, as other TOML readers take them. -/
private def integerValue (text : String) (base : Nat) : Except String Value := do
  let mut n := 0
  for b in text.toUTF8 do
    if hexDigit b && n < 2 ^ 64 then n := n * base + hexValue b
  let negative := text.startsWith "-"
  if n > (if negative then 2 ^ 63 else 2 ^ 63 - 1) then
    throw s!"number too {if negative then "small" else "large"} to fit in target type"
  return .integer (if negative then -n else n)

private def decimal : Parser String := label "integer" do
  let start ← get
  discard (optional (oneOf ['+', '-']))
  if ← follows '0' then skip else digits digit
  textFrom start

private def based (name : String) (base : Nat) (ok : UInt8 → Bool) : Parser Value :=
  final <| checked (do
    skip 2
    label name do
      let start ← get
      digits ok
      textFrom start) (integerValue · base)

private def integer : Parser Value := do
  let start ← get
  match (← read).extract start (start + 2) |> String.fromUTF8? with
  | some "0x" => based "hexadecimal integer" 16 hexDigit
  | some "0o" => based "octal integer" 8 fun b => 48 ≤ b && b ≤ 55
  | some "0b" => based "binary integer" 2 fun b => b == 48 || b == 49
  | _ =>
    let text ← decimal
    match integerValue text 10 with
    | .ok value => return value
    | .error cause =>
      set start
      throw { final := true, cause }

private def exponent : Parser Unit := do
  discard (oneOf ['e', 'E'])
  discard (optional (oneOf ['+', '-']))
  final (digits digit)

private def fraction : Parser Unit := do
  symbol '.'
  expecting ["digit"] (final (digits digit))

private def float : Parser Value := label "floating-point number" do
  let start ← get
  either
    (do discard decimal
        either exponent (do fraction; discard (optional exponent)))
    (do discard (optional (oneOf ['+', '-']))
        either (word "inf") (word "nan"))
  return .float (← textFrom start)

private def number (count low high : Nat) : Parser Nat := do
  let bytes ← read
  let start ← get
  unless runEnd bytes digit start ≥ start + count do fail
  let n := (bytes.extract start (start + count)).foldl (fun n b => n * 10 + hexValue b) 0
  unless low ≤ n && n ≤ high do throw { cause := outOfRange }
  skip count
  return n

private def date : Parser Unit := do
  let year ← number 4 0 9999
  symbol '-'
  final do
    let month ← number 2 1 12
    symbol '-'
    let start ← get
    let day ← number 2 1 31
    let leap := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
    let last := if month == 2 then (if leap then 29 else 28)
      else if [4, 6, 9, 11].contains month then 30 else 31
    if day > last then
      set start
      throw { cause := outOfRange }

private def time : Parser Unit := do
  discard (number 2 0 23)
  symbol ':'
  final do
    discard (number 2 0 59)
    symbol ':'
    discard (number 2 0 60)
    discard <| optional do
      symbol '.'
      unless (← peek).any digit do fail
      run digit

private def zone : Parser Unit := label "time offset" do
  let sign ← oneOf ['Z', 'z', '+', '-']
  if sign == '+' || sign == '-' then final do
    discard (number 2 0 23)
    symbol ':'
    discard (number 2 0 59)

private def datetime : Parser Value := do
  either
    (label "date-time" do
      date
      discard <| optional do
        discard (oneOf ['T', 't', ' '])
        time
        discard (optional zone))
    (label "time" time)
  return .datetime

/-- `p` and any number of further ones, each after `separator`. -/
@[specialize] private def separated (separator : Char) (p : Parser α) : Parser (Array α) := do
  let mut items := #[← p]
  repeat
    let some item ← optional (do symbol separator; p) | break
    items := items.push item
  return items

private def key : Parser (Array Key) := do
  let path := separated '.' do
    spaces
    let start ← get
    let name ← match ← peek with
      | some 34 => basicString
      | some 39 => literalString
      | _ =>
        run bare
        if (← get) == start then fail
        textFrom start
    let range := ⟨start, ← get⟩
    spaces
    return { name, range : Key }
  checked (label "key" path) fun path =>
    if path.size < maxDepth then .ok path else .error tooDeep

private def equals : Parser Unit := expecting ["`.`", "`=`"] (symbol '=')

private def quotes := ["`\"`", "`'`"]

/-- `depth` lists and tables between braces contain the value. -/
private partial def value (depth : Nat) : Parser (Value × Range) := do
  let start ← get
  let some b ← peek | fail
  let deeper := fun p : Parser Value => do
    if depth + 1 ≥ maxDepth then throw { final := true, cause := tooDeep }
    skip
    p
  let word := fun (s : String) (v : Value) => label "string" (final (do word s; return v)) quotes
  let special := fun s : String =>
    label "string" (do Toml.word s; return Value.float s) quotes
  let v ← match Char.ofUInt8 b with
    | '"' => .string <$> either (longString '"') basicString
    | '\'' => .string <$> either (longString '\'') literalString
    | '[' => deeper do
      final do
        unless ← follows ']' do
          let element := do
            space
            discard (value (depth + 1))
            space
          if (← optional (separated ',' element)).isSome then discard (optional (symbol ','))
          space
        label "array" (symbol ']') ["`]`"]
      return .array
    | '{' => deeper do
      let table ← final <| checked (do
        let pairs ← optional <| separated ',' do
          let path ← key
          final do
            equals
            spaces
            let v ← value (depth + 1)
            spaces
            return (path, v)
        spaces
        return pairs.getD #[]) fun pairs => do
          let mut t : Table := { (default : Table) with inline := true }
          for (path, v, range) in pairs, i in [:pairs.size] do
            t ← t.assign path v range i ""
          return t
      final (label "inline table" (symbol '}') ["`}`"])
      return .table table
    | '_' => expecting ["leading digit"] integer
    | '.' => expecting ["leading digit"] float
    | 't' => word "true" (.boolean true)
    | 'f' => word "false" (.boolean false)
    | 'i' => special "inf"
    | 'n' => special "nan"
    | c =>
      if c == '+' || c == '-' || digit b then either datetime (either float integer)
      else label "string" fail quotes
  return (v, ⟨start, ← get⟩)

private def header (b : Builder) : Parser Builder := label "table header" do
  let start ← get
  let bytes ← read
  if start + 1 == bytes.size then fail
  let listed := bytes[start + 1]? == some 91
  let close := if listed then "]]" else "]"
  checked (do
    skip close.length
    let path ← key
    label "" (word close) ["`.`", s!"`{close}`"]
    let stop ← get
    lineRest
    return (path, Range.mk start stop)) fun (path, place) => b.header path listed place

private def document : Parser Builder := do
  discard (optional (word "\uFEFF"))
  let mut b : Builder := {}
  repeat
    spaces
    let some c ← peek | break
    if c == 35 then
      comment
      lineEnd
    else if c == 91 then b ← header b
    else if c == 10 || c == 13 then
      if (← optional newline).isNone then fail
    else
      let builder := b
      b ← checked (do
        let path ← key
        equals
        spaces
        let (v, range) ← value 0
        lineRest
        return (path, v, range)) fun (path, v, range) => builder.assign path v range
  return b

/-- The character at an offset, or the empty range at the end. -/
private def character (bytes : ByteArray) (offset : Nat) : Range := Id.run do
  if offset ≥ bytes.size then return ⟨offset, offset⟩
  let mut start := offset
  while start > 0 && bytes[start]! &&& 0xc0 == 0x80 do start := start - 1
  let mut stop := offset + 1
  while stop < bytes.size && bytes[stop]! &&& 0xc0 == 0x80 do stop := stop + 1
  return ⟨start, stop⟩

def parse (source : String) : Except Error Document :=
  let bytes := source.toUTF8
  match (document.run bytes).run 0 with
  | .ok b _ => b.finish.mapError (⟨·, ⟨0, 0⟩⟩)
  | .error e position => .error ⟨e.message, character bytes position⟩

end Vastitas.Frontend.Toml
