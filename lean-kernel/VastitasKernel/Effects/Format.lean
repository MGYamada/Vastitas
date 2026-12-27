import VastitasKernel.Effects.Parser

set_option autoImplicit false

namespace VastitasKernel.Effects.Format

private def spec (text : String) (site : Span) : Check (String × Nat × Bool) := do
  let bad := problem "E_FORMAT" "expected a variable or an empty field with optional zero padding and binary b" site
  let (name, suffix) ← match text.splitOn ":" with
    | [name] => pure (name, "")
    | [name, suffix] => pure (name, suffix)
    | _ => throw bad
  unless name.isEmpty || binding name do throw bad
  let binary := suffix.endsWith "b"
  let digits := if binary then (suffix.dropEnd 1).copy else suffix
  let mut width := 0
  if !digits.isEmpty then
    unless digits.startsWith "0" && digits.length ≥ 2 && digits.all Char.isDigit do throw bad
    for c in digits do
      width := width*10 + c.toNat - 48
      if width > 1000000 then throw (problem "E_LIMIT" "format width exceeds 1000000" site)
  return (name, width, binary)

private inductive Mode where
  | text | escape | right | left (start : Span) (field : String)

/-- The explicit expressions precede any named reads. Explicit expressions
are evaluated once in argument order before the first byte is sent. The
hygiene mark of a named read comes from the actual format literal. -/
def line (name : Tok) (raw : Tokens) : Check Expr := do
  if raw.isEmpty then return .line name #[] #[]
  let args ← raw.comma
  let some head := args[0]? | throw (problem "E_FORMAT" "expected a format string" name.span)
  let t := head.token 0
  requireAt (head.size == 1 && t.string && t.decoded.isNone) t.span
    "expected a format literal, use println!(\"{}\", value)" "E_FORMAT"
  let mut values ← (args.extract 1 args.size).mapM (Parse.expr maxDepth)
  let explicit := values.size
  let mut position := 0
  let mut parts := #[]
  let mut literal := ""
  let mut state := Mode.text
  let mut span := { t.span with start := t.span.start+1, column := t.span.column+1 }
  let chars : String.Slice := (t.text.drop 1).dropEnd 1
  for ch in chars do
    let c : Char := ch
    let site := { span with «end» := span.start+c.utf8Size }
    span := { site with
      start := site.end
      line := if c == '\n' then site.line+1 else site.line
      column := if c == '\n' then 1 else site.column+1 }
    match state with
    | .text =>
      match c with
      | '{' => state := .left site ""
      | '}' => state := .right
      | '\\' => state := .escape
      | _ => literal := literal.push c
    | .escape =>
      let escaped ← match c with
        | 'n' => pure '\n'
        | 'r' => pure '\r'
        | 't' => pure '\t'
        | '"' | '\\' => pure c
        | _ => throw (problem "E_FORMAT" "invalid escape in format string" site)
      literal := literal.push escaped
      state := .text
    | .right =>
      requireAt (c == '}') site "unmatched closing brace" "E_FORMAT"
      literal := literal.push '}'
      state := .text
    | .left start field =>
      if field.isEmpty && c == '{' then
        literal := literal.push '{'
        state := .text
      else if c != '}' then state := .left start (field.push c)
      else
        let here := { start with «end» := site.end }
        let (key, width, binary) ← spec field here
        if !literal.isEmpty then
          parts := parts.push (Piece.text literal)
          literal := ""
        let index := if key.isEmpty then position else values.size
        if key.isEmpty then
          requireAt (position < explicit) here "missing positional argument" "E_FORMAT"
          position := position+1
        else values := values.push (.atom { t with text := key, span := here })
        parts := parts.push (.field index width binary here)
        requireAt (parts.size ≤ tokenLimit) here "too many format fields" "E_LIMIT"
        state := .text
  let .text := state | throw (problem "E_FORMAT" "incomplete format string" t.span)
  requireAt (position == explicit) t.span "unused positional argument" "E_FORMAT"
  if !literal.isEmpty then parts := parts.push (.text literal)
  return .line name parts values

end VastitasKernel.Effects.Format
