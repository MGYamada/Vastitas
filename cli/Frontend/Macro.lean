import cli.Frontend.Expressions

namespace Vastitas.Frontend.Macro

/-- A tt is a single leaf or group. An expression can span many trees.
The unconstrained sequence accepted by stringify needs no classification. -/
inductive Fragment where
  | tt | expr | ident | literal | stringLiteral
  deriving BEq, Repr

structure Argument where
  syntaxTree : Capture
  singleTree : Bool
  expression : Option Expr
  atom : Option Fragment

/-- A string token is recognized syntactically before String is admitted
as a general value. Only the ordinary parser can produce an Expr. -/
private def classifyCaptured (file : Source) (c : Capture) (lim : Limits) :
    Except Diagnostic Argument := do
  let some first := c.entries[0]?
    | throw ⟨"E_PARSE", "expected a macro argument", c.eof⟩
  let single := first.next == c.entries.size
  if first.token.kind == .text && c.entries.size == 1 then
    return ⟨c, true, none, some .stringLiteral⟩
  let parsed : Except Diagnostic Expr := do
    let span := first.token.span
    let (token, next) ← lex file ⟨span.start - file.offset, span.line, span.column⟩
    let cursor : Cursor := { file, token, next, limits := lim, package := true }
    match Parser.expressionFragment.run cursor with
    | .error d _ => throw d
    | .ok e rest =>
      if rest.token.span.start != c.eof.start then
        throw ⟨"E_PARSE", "expected one complete expression", rest.token.span⟩
      return e
  match parsed with
  | .error d =>
    if !single || d.code == "E_LIMIT" then throw d
    return ⟨c, true, none, none⟩
  | .ok e =>
    let atom := if c.entries.size != 1 then none
      else if first.token.kind == .number || first.token.kind == .floating ||
          ["true", "false"].contains first.token.value then some Fragment.literal
      else if first.token.kind == .name then some Fragment.ident
      else none
    return ⟨c, single, some e, atom⟩

def classify (file : Source) (lim := limits) (budget : Budget := {}) :
    Except Diagnostic Argument := do
  classifyCaptured file (← capture file lim budget) lim

private def Capture.range (c : Capture) (i j : Nat) : Capture :=
  let entries := (c.entries.extract i j).map fun e => { e with next := e.next - i }
  ⟨entries, c.entries[j]?.map (·.token.span) |>.getD c.eof⟩

/-- Keep the complete interior for stringify. Only comma-list declarations
request argument splitting and expression parsing. -/
structure Invocation where
  private mk ::
  file : Source
  lim : Limits
  name : String
  site : Span
  interior : Capture

def invocation (file : Source) (lim := limits) (budget : Budget := {}) :
    Except Diagnostic Invocation := do
  let c ← capture file lim budget
  let es := c.entries
  unless es.size ≥ 4 && es[0]!.token.kind == .name && es[1]!.token.value == "!" &&
      es[2]!.token.value == "(" && es[2]!.next == es.size do
    throw ⟨"E_PARSE", "expected one macro invocation", c.eof⟩
  return ⟨file, lim, es[0]!.token.value, es[0]!.token.span.through es.back!.token.span,
    c.range 3 (es.size-1)⟩

def Invocation.arguments (call : Invocation) : Except Diagnostic (Array Argument) := do
  let c := call.interior
  let mut args := #[]
  let mut start := 0
  let mut i := 0
  while i < c.entries.size do
    let e := c.entries[i]!
    if e.token.value == "," then
      args := args.push (← classifyCaptured call.file (c.range start i) call.lim)
      start := i+1
    i := e.next
  if start < i then args := args.push (← classifyCaptured call.file (c.range start i) call.lim)
  return args

def Fragment.subset (a b : Fragment) : Bool :=
  a == b || match a, b with
    | .stringLiteral, .literal => true
    | .stringLiteral, .expr | .literal, .expr | .ident, .expr => true
    | .stringLiteral, .tt | .literal, .tt | .ident, .tt => true
    | _, _ => false

def Fragment.accepts (f : Fragment) (arg : Argument) : Bool :=
  (f == .tt && arg.singleTree) || (f == .expr && arg.expression.isSome) ||
    arg.atom.any (·.subset f)

/-- A comma list with a required prefix and an optional zero-or-more
tail. One-or-more has one required instance followed by the same tail. -/
structure Pattern where
  required : Array Fragment
  repeated : Option Fragment := none
  deriving BEq, Repr, Inhabited

private def Pattern.atIndex (p : Pattern) (i : Nat) : Option Fragment :=
  p.required[i]?.or p.repeated

def Pattern.accepts (p : Pattern) (args : Array Argument) : Bool := Id.run do
  if args.size < p.required.size then return false
  for arg in args, i in [:args.size] do
    unless (p.atIndex i).any (·.accepts arg) do return false
  return true

/-- Inclusion for every accepted arity, not just the observed call. -/
def Pattern.subset (p q : Pattern) : Bool := Id.run do
  if p.required.size < q.required.size then return false
  for f in p.required, i in [:p.required.size] do
    unless (q.atIndex i).any (f.subset ·) do return false
  if let some f := p.repeated then return q.repeated.any (f.subset ·)
  return true

/-- Candidates have already been grouped by definition owner and name.
Find a possible least element in one pass and verify strictness in a second.
Equal and incomparable winners are ambiguous, even for identical bodies. -/
def select (patterns : Array Pattern) (args : Array Argument) (site : Span)
    (budget : Budget := {}) : Except Diagnostic Nat := do
  if patterns.size * (args.size + 1) > budget.work then
    throw ⟨"E_LIMIT", "macro pattern comparison budget exceeded", site⟩
  let mut matchesAt := #[]
  let mut best := none
  for p in patterns, i in [:patterns.size] do
    if p.accepts args then
      matchesAt := matchesAt.push i
      if let some j := best then
        if p.subset patterns[j]! then best := some i
      else best := some i
  let some winner := best
    | throw ⟨"E_MACRO", "no matching macro declaration", site⟩
  for j in matchesAt do
    if j != winner && (!patterns[winner]!.subset patterns[j]! || patterns[j]!.subset patterns[winner]!) then
      throw ⟨"E_MACRO", "ambiguous macro declarations", site⟩
  return winner

end Vastitas.Frontend.Macro
