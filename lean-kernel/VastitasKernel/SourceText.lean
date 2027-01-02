import VastitasKernel.Core
import VastitasKernel.ManifestMetadata

set_option autoImplicit false

/-! Streaming tokens for the independent physical source comparisons. Every
read of the text goes through a `ManifestMetadata.Reader`, the same interface the
manifest scanner uses, so a proof can replace the reader over the `String` with an
equal one over its certified characters. -/
namespace VastitasKernel.SourceText
open ManifestMetadata (Reader)

structure Cursor where
  pos : String.Pos.Raw := 0
  line : Nat := 1
  column : Nat := 1
  deriving Inhabited, DecidableEq

private def Cursor.advance (c : Cursor) (ch : Char) : Cursor :=
  ⟨⟨c.pos.byteIdx + ch.utf8Size⟩, if ch == '\n' then c.line + 1 else c.line,
    if ch == '\n' then 1 else c.column + 1⟩

def Cursor.ascii (c : Cursor) (n : Nat) : Cursor :=
  {c with pos := ⟨c.pos.byteIdx + n⟩, column := c.column + n}

private def white (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' ||
    [0xa0, 0x1680, 0x202f, 0x205f, 0x3000].contains c.toNat ||
    (0x2000 ≤ c.toNat && c.toNat ≤ 0x200a)

private def lineBreakOk (r : Reader) (p : String.Pos.Raw) (ch : Char) : Bool :=
  if ch == '\r' then r.peek (r.next p) == some '\n'
  else !([0xb, 0xc, 0x1c, 0x1d, 0x1e, 0x85, 0x2028, 0x2029].contains ch.toNat)

private def deceptiveComment (ch : Char) : Bool :=
  [0x61c, 0x200b, 0x200e, 0x200f, 0xfeff].contains ch.toNat ||
    (0x202a ≤ ch.toNat && ch.toNat ≤ 0x202e) || (0x2060 ≤ ch.toNat && ch.toNat ≤ 0x206f)

private def identStart (ch : Char) : Bool := ch.isAlpha || ch == '_'
private def identRest (ch : Char) : Bool := identStart ch || ch.isDigit

/-- The cursor advances by Unicode scalars for columns and by UTF-8 bytes
for offsets. LF resets the column, including when preceded by CR. -/
private def trivia (r : Reader) : Nat → Cursor → Bool → Except String Cursor
  | 0, _, _ => .error "source scan exceeded its byte extent"
  | fuel + 1, c, comment =>
    match r.peek c.pos with
    | none => .ok c
    | some ch =>
      if comment && ' ' ≤ ch && ch ≤ '~' then
        let stop := r.skip (fun c => ' ' ≤ c && c ≤ '~') c.pos
        trivia r fuel (c.ascii (stop.byteIdx - c.pos.byteIdx)) true
      else if !lineBreakOk r c.pos ch then .error "unsupported source line separator"
      else if comment then
        if deceptiveComment ch then .error "invalid source comment character"
        else trivia r fuel (c.advance ch) (ch != '\n')
      else if white ch then trivia r fuel (c.advance ch) false
      else if ch == '/' && r.peek (r.next c.pos) == some '/' then trivia r fuel (c.ascii 2) true
      else .ok c

private def quoted (r : Reader) : Nat → Cursor → Bool → Except String Cursor
  | 0, _, _ => .error "unterminated source string"
  | fuel + 1, c, escaped => do
    let some ch := r.peek c.pos | throw "unterminated source string"
    unless lineBreakOk r c.pos ch do throw "unsupported source line separator"
    if !escaped && ch == '"' then return c.advance ch
    quoted r fuel (c.advance ch) (!escaped && ch == '\\')

/-- The value of a string literal from its text with the two quotes. An
escape is `\0`, `\n`, `\t`, `\r`, `\"` or `\\`. The error is the message of
the diagnostic. -/
def stringValue (text : String) : Except String String := do
  let mut value := ""
  let mut escape := false
  for c in (text.drop 1).dropEnd 1 do
    if escape then
      let ch ← match c with
        | '0' => pure (Char.ofNat 0)
        | 'n' => pure '\n'
        | 't' => pure '\t'
        | 'r' => pure '\r'
        | '"' | '\\' => pure c
        | _ => throw "unknown string escape"
      value := value.push ch
      escape := false
    else if c == '\\' then escape := true
    else value := value.push c
  if escape then throw "unterminated escape"
  return value

inductive Kind where
  | word (name : String)
  | symbol (ch : Char)
  | separator
  | opaque
  | eof
  deriving Inhabited

structure Token where
  kind : Kind
  span : Span
  after : Cursor
  deriving Inhabited

/-- One physical file, read through `input`, whose first byte has layout offset `base`. -/
structure File where
  input : Reader
  base : Nat

/-- Read a physical text directly. -/
@[inline] def File.ofText (text : String) (base : Nat) : File := ⟨.ofString text, base⟩

def File.remaining (f : File) (c : Cursor) : Nat :=
  f.input.utf8ByteSize - c.pos.byteIdx + 1

def File.next (f : File) (before : Cursor) : Except String Token := do
  let c ← trivia f.input (f.remaining before) before false
  let make (kind : Kind) (after : Cursor) : Token :=
    ⟨kind, ⟨f.base + c.pos.byteIdx, f.base + after.pos.byteIdx, c.line, c.column⟩, after⟩
  let some ch := f.input.peek c.pos | return make .eof c
  if identStart ch then
    let stop := f.input.skip identRest c.pos
    return make (.word (f.input.extract c.pos stop)) (c.ascii (stop.byteIdx - c.pos.byteIdx))
  if ch == '"' then
    let cursor ← quoted f.input (f.remaining c) (c.ascii 1) false
    return make .opaque cursor
  if ch == ':' && f.input.peek (f.input.next c.pos) == some ':' then
    return make .separator (c.ascii 2)
  if ch == '/' && f.input.peek (f.input.next c.pos) == some '*' then
    throw "block comments are outside the source grammar"
  if ch == '\uFEFF' then throw "unexpected byte order mark"
  return make (.symbol ch) (c.advance ch)

/-- Compare decimal integers as digits, before converting any input to a bignum.
The frontend accepts redundant leading zeros in unsigned integer spellings. -/
def File.expectNat (f : File) (c : Cursor) (expected : Nat) (mismatch : String) : Except String Cursor := do
  let t ← f.next c
  let start : String.Pos.Raw := ⟨t.span.start - f.base⟩
  let stop := f.input.skip Char.isDigit start
  let raw := f.input.extract start stop
  let significant := raw.dropWhile '0'
  unless !raw.isEmpty && (if significant.isEmpty then expected == 0
      else significant == (toString expected).toSlice) do
    throw mismatch
  return t.after.ascii (stop.byteIdx - t.after.pos.byteIdx)

end VastitasKernel.SourceText
