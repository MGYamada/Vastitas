import cli.Frontend.Macro

/-! One expansion step for fixed-arity expression templates. Keep marked
tokens until resolution. No printing and reparsing of generated names. -/
namespace Vastitas.Frontend.Macro

structure Owner where
  package : String
  path : Array String
  deriving BEq, Inhabited

inductive Piece where
  | fixed (token : Token)
  | splice (index : Nat)

structure Declaration where
  owner : Owner
  name : String
  site : Span
  pattern : Pattern
  body : Array Piece
  deriving Inhabited

private def fragment (t : Token) : Except Diagnostic Fragment := do
  match t.value with
  | "expr" => return .expr
  | "ident" => return .ident
  | "literal" => return .literal
  | "string_literal" => return .stringLiteral
  | "tt" => return .tt
  | _ => throw ⟨"E_MACRO", "unknown macro fragment", t.span⟩

private def Capture.getToken (c : Capture) (i : Nat) : Token :=
  match c.entries[i]? with
  | some e => e.token
  | none => ⟨.eof, "", c.eof⟩

private def Capture.expect (c : Capture) (i : Nat) (s : String) : Except Diagnostic Unit := do
  let t := c.getToken i
  if t.value != s then throw ⟨"E_PARSE", s!"expected '{s}', found {t.description}", t.span⟩

private def Capture.name (c : Capture) (i : Nat) : Except Diagnostic Token := do
  let t := c.getToken i
  if t.kind != .name then throw ⟨"E_PARSE", "expected an identifier", t.span⟩
  Parser.checkBinding t.value t.span
  return t

/-- Parse one complete declaration. Check all placeholders here, including
those in definitions that lose dispatch or have no callers. -/
def declare (owner : Owner) (file : Source) (lim := limits) (budget : Budget := {}) :
    Except Diagnostic Declaration := do
  let c ← capture file lim budget
  c.expect 0 "macro"
  let name ← c.name 1
  c.expect 2 "("
  let mut names : Std.HashMap String Nat := {}
  let mut required := #[]
  let mut i := 3
  while (c.getToken i).value != ")" do
    c.expect i "$"
    let param ← c.name (i+1)
    if names.contains param.value then
      throw ⟨"E_MACRO", "duplicate macro parameter", param.span⟩
    c.expect (i+2) ":"
    names := names.insert param.value required.size
    required := required.push (← fragment (c.getToken (i+3)))
    i := i+4
    if (c.getToken i).value != ")" then
      c.expect i ","
      i := i+1
  c.expect (i+1) "->"
  c.expect (i+2) "expr"
  c.expect (i+3) "{"
  c.expect (i+4) "quote"
  c.expect (i+5) "{"
  let stop := c.entries[i+5]!.next - 1
  c.expect (stop+1) "}"
  if stop+2 != c.entries.size then
    throw ⟨"E_PARSE", "unexpected tokens after macro declaration", (c.getToken (stop+2)).span⟩
  i := i+6
  if i == stop then throw ⟨"E_PARSE", "empty expression template", (c.getToken i).span⟩
  let mut body := #[]
  while i < stop do
    let t := c.getToken i
    if t.value == "$" then
      let param ← c.name (i+1)
      let some index := names[param.value]?
        | throw ⟨"E_MACRO", "undeclared macro parameter", param.span⟩
      body := body.push (.splice index)
      i := i+2
    else
      body := body.push (.fixed t)
      i := i+1
  return ⟨owner, name.value, name.span, { required }, body⟩

/-- A template mark belongs to a particular definition and invocation.
It must be fresh for every expansion, even when two calls share a span. -/
inductive Origin where
  | caller (argument : Nat)
  | template (owner : Owner) (definition : Span) (expansion : Nat)
  deriving BEq

structure Marked where
  token : Token
  origin : Origin

/-- The caller supplies the resolved definition owner and the fresh
expansion identity. Neither an import nor an expected type selects a key. -/
def expand (decls : Array Declaration) (owner : Owner) (name : String)
    (site : Span) (fresh : Nat) (args : Array Argument) (lim := limits)
    (budget : Budget := {}) : Except Diagnostic (Array Marked) := do
  if decls.size > budget.work then throw ⟨"E_LIMIT", "macro lookup budget exceeded", site⟩
  let candidates := decls.filter fun d => d.owner == owner && d.name == name
  let i ← select (candidates.map (·.pattern)) args site budget
  let d := candidates[i]!
  let origin := Origin.template owner d.site fresh
  let mut out : Array Marked := #[]
  let mut bytes := 0
  for part in d.body do
    match part with
    | .fixed t =>
      bytes := bytes + t.value.utf8ByteSize
      if bytes > lim.bytes || out.size ≥ budget.tokens then
        throw ⟨"E_LIMIT", "macro expansion exceeds output budget", site⟩
      out := out.push ⟨t, origin⟩
    | .splice j =>
      let some arg := args[j]?
        | throw ⟨"E_MACRO", "missing macro argument", site⟩
      for e in arg.syntaxTree.entries do
        bytes := bytes + e.token.value.utf8ByteSize
        if bytes > lim.bytes || out.size ≥ budget.tokens then
          throw ⟨"E_LIMIT", "macro expansion exceeds output budget", site⟩
        out := out.push ⟨e.token, .caller j⟩
  return out

end Vastitas.Frontend.Macro
