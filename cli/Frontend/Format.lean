import cli.Frontend.Macro

/-! The initial println format grammar. Parsing produces references to
arguments and caller names. It neither evaluates them nor grants stdout. -/
namespace Vastitas.Frontend.Macro

inductive Reference where
  | positional (index : Nat)
  | named (name : String)
  deriving BEq, Repr

structure Field where
  arg : Reference
  binary : Bool
  width : Nat
  span : Span
  deriving BEq, Repr

inductive Part where
  | text (s : String)
  | field (f : Field)
  deriving BEq, Repr

private def formatField (s : String) (pos : Nat) (span : Span) (budget : Budget) :
    Except Diagnostic Field := do
  let (name, spec) ← match s.splitOn ":" with
    | [name] => pure (name, "")
    | [name, spec] => pure (name, spec)
    | _ => throw ⟨"E_FORMAT", "expected a single format specifier", span⟩
  let arg : Reference ← if name.isEmpty then pure (.positional pos) else do
    unless formatName name do
      throw ⟨"E_FORMAT", "expected a caller variable name or an empty placeholder", span⟩
    pure (.named name)
  let binary := spec.endsWith "b"
  let digits := if binary then (spec.dropEnd 1).copy else spec
  let mut width := 0
  if !digits.isEmpty then
    unless digits.startsWith "0" && digits.length ≥ 2 && digits.all Char.isDigit do
      throw ⟨"E_FORMAT", "expected zero padding and a decimal width, optionally followed by b", span⟩
    for c in digits do
      width := width * 10 + (c.toNat - '0'.toNat)
      if width > budget.width then
        throw ⟨"E_LIMIT", "format width exceeds the output limit", span⟩
  return ⟨arg, binary, width, span⟩

private inductive Scan where
  | text | escape | left (start : Span) | right | field (start : Span) (content : String)

/-- Track both byte offsets and scalar columns, including in multiline
literals. Never allocate the requested padding during expansion. -/
private def parseFormat (t : Token) (values : Nat) (budget : Budget) :
    Except Diagnostic (Array Part) := do
  let mut pos := 0
  let mut parts := #[]
  let mut text := ""
  let mut mode := Scan.text
  let mut line := t.span.line
  let mut col := t.span.column+1
  let mut offset := t.span.start+1
  for ch in (t.value.drop 1).dropEnd 1 do
    let span : Span := ⟨offset, offset + ch.utf8Size, line, col⟩
    offset := span.stop
    if ch == '\n' then
      line := line+1
      col := 1
    else col := col+1
    match mode with
    | .text =>
      match ch with
      | '{' => mode := .left span
      | '}' => mode := .right
      | '\\' => mode := .escape
      | c => text := text.push c
    | .escape =>
      let c ← match ch with
        | 'n' => pure '\n'
        | 't' => pure '\t'
        | 'r' => pure '\r'
        | '\\' | '"' => pure ch
        | _ => throw ⟨"E_FORMAT", "unknown escape in format string", span⟩
      text := text.push c
      mode := .text
    | .right =>
      if ch != '}' then throw ⟨"E_FORMAT", "unmatched closing brace", span⟩
      text := text.push '}'
      mode := .text
    | .left start | .field start _ =>
      let left := match mode with | .left _ => true | _ => false
      if left && ch == '{' then
        text := text.push '{'
        mode := .text
      else
        let content := match mode with | .field _ s => s | _ => ""
        if ch == '}' then
          if !text.isEmpty then
            parts := parts.push (Part.text text)
            text := ""
          let f ← formatField content pos (start.through span) budget
          if let .positional _ := f.arg then
            if pos ≥ values then throw ⟨"E_FORMAT", "missing positional argument", f.span⟩
            pos := pos+1
          parts := parts.push (.field f)
          if parts.size > budget.tokens then throw ⟨"E_LIMIT", "too many format parts", f.span⟩
          mode := .text
        else
          if span.stop - start.start > budget.work then
            throw ⟨"E_LIMIT", "format field exceeds parsing budget", start.through span⟩
          mode := .field start (content.push ch)
  let .text := mode | throw ⟨"E_FORMAT", "incomplete format string", t.span⟩
  if pos != values then throw ⟨"E_FORMAT", "unused positional argument", t.span⟩
  if parts.size ≥ budget.tokens then throw ⟨"E_LIMIT", "too many format parts", t.span⟩
  return parts.push (.text (text.push '\n'))

/-- Position i in the format refers to values[i]. Keep each original
argument exactly once, in source order, for later elaboration. -/
structure PrintCall where
  parts : Array Part
  values : Array Argument

def Invocation.println (call : Invocation) (budget : Budget := {}) :
    Except Diagnostic PrintCall := do
  let args ← call.arguments
  let some first := args[0]? | return ⟨#[.text "\n"], #[]⟩
  unless first.atom == some .stringLiteral do
    throw ⟨"E_FORMAT", "expected a format literal, use println!(\"{}\", value)", call.site⟩
  for a in args[1...*] do
    unless Fragment.expr.accepts a do
      throw ⟨"E_FORMAT", "expected a value expression", a.syntaxTree.entries[0]!.token.span⟩
  let parts ← parseFormat first.syntaxTree.entries[0]!.token (args.size-1) budget
  return ⟨parts, args.extract 1 args.size⟩

end Vastitas.Frontend.Macro
