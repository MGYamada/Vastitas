import cli.Frontend.Syntax
import cli.Platform

/-! Scan on demand. A cursor points at a UTF-8 boundary in one original
file. Only the token spelling and its span survive a scan. -/
namespace Vastitas.Frontend

inductive TokenKind where
  | name | number | floating | text | symbol | eof
  deriving BEq, Inhabited

structure Token where
  kind : TokenKind
  value : String
  span : Span
  deriving Inhabited

def Token.description (t : Token) : String :=
  match t.kind with
  | .text => "a string literal"
  | .eof => "end of file"
  | _ => s!"`{t.value}`"

structure Position where
  byte : Nat := 0
  line : Nat := 1
  column : Nat := 1
  deriving Inhabited

def Position.span (p : Position) (file : Source) (stop : Nat) : Span :=
  ⟨file.offset + p.byte, file.offset + stop, p.line, p.column⟩

private def Position.step (p : Position) (c : Char) : Position :=
  if c == '\n' then ⟨p.byte + 1, p.line + 1, 1⟩
  else ⟨p.byte + c.utf8Size, p.line, p.column + 1⟩

/-- Unicode White_Space, including the line separators the lexer rejects. -/
def whitespace (c : Char) : Bool :=
  let n := c.toNat
  if n ≤ 127 then n == 32 || (9 ≤ n && n ≤ 13)
  else (0x2000 ≤ n && n ≤ 0x200a) ||
    [0x85, 0xa0, 0x1680, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000].contains n

private def deceptive (n : Nat) : Bool :=
  n == 0x061c || n == 0x200b || n == 0x200e || n == 0x200f ||
  (0x202a ≤ n && n ≤ 0x202e) || (0x2060 ≤ n && n ≤ 0x206f) || n == 0xfeff

@[inline] private def charAt (s : String) (i : Nat) : Char :=
  (String.Pos.Raw.get? s ⟨i⟩).getD '\x00'

private def checkBreak (file : Source) (p : Position) (ch : Char) : Except Diagnostic Unit := do
  let n := ch.toNat
  if (ch == '\r' && charAt file.text (p.byte + 1) != '\n') ||
      n == 11 || n == 12 || (28 ≤ n && n ≤ 30) || n == 0x85 || n == 0x2028 || n == 0x2029 then
    throw ⟨"E_LEX", s!"unsupported line separator {Host.codePoint ch}; use LF or CRLF line endings, including in comments",
      p.span file (p.byte + ch.utf8Size)⟩

@[inline] private def nameStart (c : Char) := c.isAlpha || c == '_'
@[inline] private def nameChar (c : Char) := c.isAlphanum || c == '_'

-- These loops only advance on ASCII characters.
@[inline] private def scan (s : String) (start : Nat) (accept : Char → Bool) : Nat := Id.run do
  let mut i := start
  while accept (charAt s i) do i := i + 1
  return i

private def floatSuffix (s : String) (i : Nat) : Bool :=
  charAt s i == 'f' && ((charAt s (i+1) == '3' && charAt s (i+2) == '2') ||
                        (charAt s (i+1) == '6' && charAt s (i+2) == '4'))

private def skipSign (s : String) (i : Nat) : Nat :=
  if charAt s i == '+' || charAt s i == '-' then i+1 else i

private def numeric (file : Source) (p : Position) : Except Diagnostic (TokenKind × Nat) := do
  let s := file.text
  let mut i := p.byte
  if charAt s i == '0' && (charAt s (i+1) == 'x' || charAt s (i+1) == 'X') then
    i := scan s (i+2) (fun c => c.isHexDigit || c == '.')
    unless charAt s i == 'p' || charAt s i == 'P' do
      throw ⟨"E_LEX", "hexadecimal payloads require a binary exponent (for example f64(0x1.8p0)); integer literals use decimal digits without radix prefixes",
        p.span file i⟩
    return (.floating, scan s (skipSign s (i+1)) nameChar)
  i := scan s i Char.isDigit
  let tail := charAt s i
  if (tail == '.' && charAt s (i+1) != '.') || tail == 'e' || tail == 'E' || floatSuffix s i then
    if tail == '.' then i := scan s (i+1) Char.isDigit
    if charAt s i == 'e' || charAt s i == 'E' then
      i := scan s (skipSign s (i+1)) Char.isDigit
    return (.floating, if floatSuffix s i then i+3 else i)
  if nameStart tail then
    throw ⟨"E_LEX", "integer literals use decimal digits without separators, radix prefixes or type suffixes",
      p.span file (scan s i nameChar)⟩
  return (.number, i)

/-- The symbols of two characters. `scripts/check_book.py` reads this list and
`punctuation`, and compares the grammar of the Reference with them. -/
private def operators : List (Char × Char) :=
  [('-', '>'), ('=', '>'), ('=', '='), ('!', '='), ('<', '='), ('>', '='), ('&', '&'), ('|', '|'),
   (':', ':'), ('<', ':'), ('.', '.')]

/-- The only symbol of three characters. -/
private def inclusiveRange := ('.', '.', '=')

private def punctuation := "(){}[]<>,:;=+-*/!.^&"

/-- A string literal with its spelling, from the first quote through the
last. The kernel decodes the escapes. A diagnostic does not echo a literal:
it can contain newlines. A literal without a closing quote is the error of
the lexer in a file with macros or IO (`quoted`). In every other file it is a
token without a spelling to the end of the file, and the parser of its place
gives the error: a recorded text and an expression have their own. -/
private def literal (file : Source) (start : Position) (quoted : Bool) :
    Except Diagnostic (Token × Position) := do
  let mut p := start.step '"'
  let mut escaped := false
  while p.byte < file.text.utf8ByteSize do
    let c := charAt file.text p.byte
    checkBreak file p c
    p := p.step c
    if !escaped && c == '"' then
      return (⟨.text, String.Pos.Raw.extract file.text ⟨start.byte⟩ ⟨p.byte⟩, start.span file p.byte⟩, p)
    escaped := !escaped && c == '\\'
  if quoted then throw ⟨"E_LEX", "unterminated string literal", start.span file p.byte⟩
  return (⟨.text, "", start.span file p.byte⟩, p)

/-- ASCII space and tab advance one column. In comments the same holds
for printable ASCII. Stop before all line breaks and non-ASCII scalars
so the ordinary scanner still validates separators and invisible text. -/
private def skipAscii (s : String) (i : Nat) (comment : Bool) : Nat :=
  if h : i < s.utf8ByteSize then
    let b := s.getUTF8Byte ⟨i⟩ h
    if b == 9 || b == 32 || (comment && b ≥ 32 && b < 127) then
      skipAscii s (i+1) comment
    else i
  else i
termination_by s.utf8ByteSize - i

def closureError := "closures `|x| …` are not supported; write a function value as `fn(x: Int) -> Int { … }`"

private def scanToken (file : Source) (start : Position) (quoted afterColon : Bool) :
    Except Diagnostic (Token × Position) := do
  let s := file.text
  let mut p := start
  let mut comment := false
  while p.byte < s.utf8ByteSize do
    let endByte := skipAscii s p.byte comment
    if endByte != p.byte then
      p := { p with byte := endByte, column := p.column + (endByte - p.byte) }
      if endByte == s.utf8ByteSize then break
    let c := charAt s p.byte
    checkBreak file p c
    if comment then
      if deceptive c.toNat then
        throw ⟨"E_LEX", s!"comments cannot contain the bidirectional control or invisible character {Host.codePoint c}; it can make source display differently from how it is parsed",
          p.span file (p.byte + c.utf8Size)⟩
      comment := c != '\n'
    else if c == '/' && charAt s (p.byte+1) == '/' then
      comment := true
    else if !whitespace c then
      break
    p := p.step c
  let i := p.byte
  if i == s.utf8ByteSize then return (⟨.eof, "", p.span file i⟩, p)
  let c := charAt s i
  if c == '"' then return ← literal file p quoted
  let mut kind := TokenKind.symbol
  let mut j := i+1
  if nameStart c then
    kind := .name
    j := scan s j nameChar
  else if c.isDigit || (c == '.' && (charAt s j).isDigit) then
    let (k, stop) ← numeric file p
    kind := k
    j := stop
  else if c.toNat == 0xfeff then
    throw ⟨"E_LEX", "UTF-8 byte order mark (BOM) is not supported; save the source as UTF-8 without BOM",
      p.span file (i + c.utf8Size)⟩
  else if c == '/' && charAt s j == '*' then
    throw ⟨"E_UNSUPPORTED", "block comments are not supported; use // line comments", p.span file (i+2)⟩
  else if c == '%' then
    throw ⟨"E_UNSUPPORTED", "remainder is not supported", p.span file j⟩
  else if c == '/' && charAt s j == '=' then
    throw ⟨"E_UNSUPPORTED", "division assignment is not supported", p.span file (i+2)⟩
  else if operators.any fun (a, b) => a == c && b == charAt s j then
    j := j+1
    if (c, charAt s (i+1), charAt s j) == inclusiveRange then j := j+1
  else if c == '|' then
    throw ⟨"E_UNSUPPORTED", s!"{closureError}; logical or is `||`", p.span file j⟩
  else if quoted && "$?".contains c then
    pure ()
  else if c == '?' then
    throw ⟨"E_UNSUPPORTED", "the operator `?` is not supported; choose between values with `if … { … } else { … }`",
      p.span file j⟩
  else unless punctuation.contains c && (c != '&' || quoted || afterColon) do
    let stop := if nameStart (charAt s j) then scan s j nameChar else j
    if c == '\'' && stop > j && charAt s stop != '\'' then
      throw ⟨"E_UNSUPPORTED", "loop labels are not supported; leave the inner loop with `break;` and test after it " ++
        "whether to leave the outer loop too", p.span file stop⟩
    let code := Host.codePoint c
    let description := if Host.hidden c.toNat then code else s!"`{c}` ({code})"
    let advice := if c.toNat < 128 then "" else "; use ASCII identifiers and integer literals"
    throw ⟨"E_LEX", s!"unsupported character {description}{advice}", p.span file (i + c.utf8Size)⟩
  let value := String.Pos.Raw.extract s ⟨i⟩ ⟨j⟩
  return (⟨kind, value, p.span file j⟩, ⟨j, p.line, p.column + (j-i)⟩)

/-- A single ampersand introduces a borrow after a colon. In particular it
is still a lexical error between operands. The lexer matches && first. -/
def lex (file : Source) (start : Position) (afterColon := false) : Except Diagnostic (Token × Position) :=
  scanToken file start false afterColon

/-- Pre-expansion syntax retains the literal spelling and recognizes
interpolation and propagation punctuation. -/
def lexQuoted (file : Source) (start : Position) : Except Diagnostic (Token × Position) :=
  scanToken file start true false

end Vastitas.Frontend
