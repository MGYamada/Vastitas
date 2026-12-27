import cli.Frontend.Lexer

/-! Syntax before macro expansion. No type inference, runtime values, IO
authority or wire constructors. All spans are in the original source. -/
namespace Vastitas.Frontend.Macro

/-- Independent of package assembly and runtime dispatch budgets. -/
structure Budget where
  tokens : Nat := 65536
  work : Nat := 1000000
  width : Nat := 1000000

/-- Flat preorder. For an opening delimiter, next skips the whole group
including its closer. Rendering visits all entries, including both ends. -/
structure Entry where
  token : Token
  next : Nat
  deriving Inhabited

structure Capture where
  entries : Array Entry
  eof : Span

private def closing : String → Option String
  | "(" => some ")"
  | "[" => some "]"
  | "{" => some "}"
  | _ => none

def capture (file : Source) (lim := limits) (budget : Budget := {}) :
    Except Diagnostic Capture := do
  let size := file.text.utf8ByteSize
  if size > lim.bytes || file.offset + size ≥ UInt64.size then
    throw ⟨"E_LIMIT", "macro input exceeds the source byte limit", { start := file.offset, stop := file.offset }⟩
  let mut entries : Array Entry := #[]
  let mut stack : Array (Nat × String) := #[]
  let mut p : Position := {}
  repeat
    let (t, next) ← lexQuoted file p
    if t.kind == .eof then
      if let some (i, expected) := stack.back? then
        throw ⟨"E_PARSE", s!"unclosed group, expected '{expected}'", entries[i]!.token.span⟩
      return ⟨entries, t.span⟩
    if entries.size ≥ budget.tokens then
      throw ⟨"E_LIMIT", "too many tokens in macro input", t.span⟩
    if let some expected := closing t.value then
      if stack.size ≥ lim.nesting then
        throw ⟨"E_LIMIT", "macro delimiter nesting limit exceeded", t.span⟩
      stack := stack.push (entries.size, expected)
    else if [")", "]", "}"].contains t.value then
      let some (i, expected) := stack.back?
        | throw ⟨"E_PARSE", "unexpected closing delimiter", t.span⟩
      if expected != t.value then
        throw ⟨"E_PARSE", s!"mismatched delimiter, expected '{expected}'", t.span⟩
      stack := stack.pop
      let after := entries.size + 1
      entries := entries.modify i fun e => { e with next := after }
    entries := entries.push ⟨t, entries.size + 1⟩
    p := next

/-- Lexical gaps are whitespace and line comments. Do not re-lex a
literal, expand an inner invocation or insert spaces at adjacent tokens. -/
def Capture.stringify (c : Capture) : String := Id.run do
  let mut output := ""
  let mut last := none
  for e in c.entries do
    if let some stop := last then
      if stop < e.token.span.start then output := output.push ' '
    output := output ++ e.token.value
    last := some e.token.span.stop
  return output

end Vastitas.Frontend.Macro
