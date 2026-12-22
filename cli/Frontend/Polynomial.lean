import cli.Frontend.Parser

/-! The small grammars inside `indexed` declarations: words with a fixed set of
choices, explicitly named fields, literals and unexpanded polynomials. The
kernel evaluates and bounds every one of them again. -/
namespace Vastitas.Frontend

abbrev Fields := Array (String × Node)

namespace Parser

/-- The source text of a token or an expression as written. -/
def written (span : Span) : Parser String := do
  let file := (← get).file
  return String.Pos.Raw.extract file.text ⟨span.start - file.offset⟩ ⟨span.stop - file.offset⟩

def word : Parser String := do
  let t ← advance
  unless t.kind == .name do throw ⟨"E_PARSE", "expected an indexed contract kind", t.span⟩
  return t.value

def choice (options : List String) (message : String) (code := "E_TYPE") : Parser String := do
  let span := (← peek).span
  let value ← word
  unless options.contains value do throw ⟨code, message, span⟩
  return value

/-- One path for each key, with no comma after the last one. -/
def pathsFor (keys : List String) : Parser Fields := do
  let mut fields := #[]
  for key in keys do
    unless fields.isEmpty do discard (expect ",")
    fields := fields.push (key, .path (← typePath))
  return fields

def pathList : Parser Node := return .list ((← parens typePath).map .path)

def enclosed (item : Parser α) : Parser α := do
  discard (expect "(")
  let value ← item
  discard (expect ")")
  return value

/-- The value of decimal digits below a bound of at most 64 bits. A longer
number is refused by its length, since reading it takes quadratic time. -/
def below (bound : Nat) (digits : String) : Option Nat := do
  let digits := (digits.dropWhile '0').toString
  guard (digits.utf8ByteSize ≤ 20)
  let n := digits.toNat?.getD 0
  guard (n < bound)
  return n

/-- Digits as written, at most as many as the kernel's decoder admits. -/
def digits (code missing : String) (limit : Nat → String) : Parser String := do
  let t ← advance
  unless t.kind == .number do throw ⟨code, missing, t.span⟩
  let bound := (← get).limits.digits
  if t.value.utf8ByteSize > bound then throw ⟨"E_LIMIT", limit bound, t.span⟩
  return t.value

def naturalLiteral (op field : String) : Parser String :=
  digits "E_PARSE" s!"the {field} of `{op}` is a natural literal, written as an unsigned integer"
    fun n => s!"the {field} of `{op}` has at most {n} decimal digits"

def basisWord (op what : String) : Parser String := do
  let t ← peek
  unless t.kind == .name do
    throw ⟨"E_PARSE", s!"the {what} of `{op}` is a basis name, as in `e1`", t.span⟩
  return (← identifier).value

private def needs (op keyword what : String) (span : Span) : Diagnostic :=
  ⟨"E_PARSE", s!"`{op}` needs {what}: write `{keyword} = …`", span⟩

/-- `keyword =`: the first field of `op`. -/
def firstKeyword (op keyword what : String) : Parser Unit := do
  let t ← peek
  unless t.value == keyword && (← secondIs "=") do throw (needs op keyword what t.span)
  discard advance
  discard advance

/-- `, keyword =`: a field that `op` names explicitly. No default is ever
selected. The diagnostic distinguishes a missing comma, and a keyword that was
read as the positional argument before it. -/
def keyword (op keyword what : String) : Parser Unit := do
  let t ← peek
  if t.value == keyword then
    if ← secondIs "=" then
      throw ⟨"E_PARSE", s!"expected `,` before `{keyword}` in `{op}`", t.span⟩
  if t.value == "=" then
    let last ← previous
    if (← written last) == keyword then
      throw ⟨"E_PARSE", s!"`{op}` is missing an argument before `{keyword} = …`; `{keyword}` was read in its place", last⟩
  unless ← consume "," do throw (needs op keyword what t.span)
  unless ← consume keyword do throw (needs op keyword what t.span)
  discard (expect "=")

def selection (op key what : String) : Parser Node := do
  keyword op key what
  return .path (← typePath)

/-- A string literal is allowed only in the text fields of the model and data
records. The wire carries it as written, and no escape is ever decoded, so none
reaches a diagnostic or a terminal. -/
def recordText (op what : String) : Parser Node := do
  let t ← peek
  unless t.kind == .text do
    throw ⟨"E_PARSE", s!"the {what} of `{op}` is a string literal, as in \"…\"", t.span⟩
  discard advance
  let raw ← written t.span
  let closed := raw.utf8ByteSize ≥ 2 && raw.endsWith "\""
  let inner := String.Pos.Raw.extract raw ⟨1⟩ ⟨raw.utf8ByteSize - 1⟩
  unless closed && inner.all (fun c => ' ' ≤ c && c ≤ '~' && c != '\\' && c != '"') do
    throw ⟨"E_PARSE", s!"the {what} of `{op}` holds printable ASCII characters other than `\\` between double quotes", t.span⟩
  let limit := (← get).limits.recordText
  if inner.utf8ByteSize > limit then
    throw ⟨"E_LIMIT", s!"the {what} of `{op}` has at most {limit} bytes (`recordTextBytes`), but this one has {inner.utf8ByteSize}", t.span⟩
  return .text inner

/-- A coordinate, qualified by its fiber factors: `x`, `X::x` or `Fiber::X::x`. -/
def coordinateName : Parser String := do
  let mut parts := #[(← identifier).value]
  while ← consume "::" do parts := parts.push (← identifier).value
  return joined parts

/-- Literals stay decimal strings, and sums and products are n-ary, so a long
polynomial stays shallow. `levels` counts the nodes on the longest path to a
leaf, as the kernel's decoder does. Parentheses are not nodes. -/
private structure Poly where
  node : Node
  levels : Nat := 1
  deriving Inhabited

private def op (name : String) (fields : Fields) : Node := .tagged name fields "op"

private def Poly.neg (p : Poly) : Poly := ⟨op "neg" #[("operand", p.node)], p.levels + 1⟩

private def Poly.nary (name key : String) (items : Array Poly) : Poly :=
  if h : items.size = 1 then items[0]
  else ⟨op name #[(key, .list (items.map (·.node)))],
    1 + items.foldl (fun n p => max n p.levels) 0⟩

private def tooDeep (span : Span) : Diagnostic :=
  ⟨"E_LIMIT", "polynomial expression is nested too deeply", span⟩

private def polyLiteral : Parser String :=
  digits "E_PARSE" "expected an unsigned decimal literal"
    fun n => s!"polynomial literals have at most {n} decimal digits"

private def polyNatural : Parser Poly :=
  return ⟨op "natural" #[("value", .text (← polyLiteral))], 1⟩

/-- `frac(` starts a fraction literal. Any other `frac` is a coordinate. -/
private def atFraction : Parser Bool := do
  if ← atToken "frac" then secondIs "(" else return false

private def signed (negative : Bool) (digits : String) : Node :=
  .text (if negative then "-" ++ digits else digits)

private def fraction : Parser Poly := do
  discard (expect "frac")
  discard (expect "(")
  let negative ← consume "-"
  let numerator ← polyLiteral
  discard (expect ",")
  let denominator ← polyLiteral
  discard (expect ")")
  return ⟨op "fraction" #[("numerator", signed negative numerator), ("denominator", .text denominator)], 1⟩

mutual
  -- `depth` counts the enclosing parentheses and prefix `-`. It bounds the
  -- recursion of this parser, not the levels of the tree.
  private partial def poly (depth : Nat) : Parser Poly := do
    checkDepth depth
    let mut terms := #[← term depth]
    repeat
      if ← consume "+" then terms := terms.push (← term depth)
      else if ← consume "-" then terms := terms.push (← term depth).neg
      else break
    return .nary "sum" "terms" terms

  private partial def checkDepth (depth : Nat) : Parser Unit := do
    if depth ≥ (← get).limits.algebraNesting then throw (tooDeep (← peek).span)

  private partial def term (depth : Nat) : Parser Poly := do
    let mut factors := #[← unary depth]
    while ← consume "*" do factors := factors.push (← unary depth)
    return .nary "product" "factors" factors

  private partial def unary (depth : Nat) : Parser Poly := do
    if ← consume "-" then
      checkDepth (depth+1)
      return (← unary (depth+1)).neg
    let base ← atom depth
    unless ← consume "^" do return base
    let exponent ← polyLiteral
    return ⟨op "pow" #[("base", base.node), ("exponent", .text exponent)], base.levels + 1⟩

  private partial def atom (depth : Nat) : Parser Poly := do
    if (← peek).kind == .number then return ← polyNatural
    if ← consume "(" then
      let inner ← poly (depth+1)
      discard (expect ")")
      return inner
    if ← atFraction then return ← fraction
    return ⟨op "coordinate" #[("name", .text (← coordinateName))], 1⟩
end

def polynomial : Parser Node := do
  let start := (← peek).span
  let p ← poly 0
  if p.levels > (← get).limits.algebraNesting then throw (tooDeep (← through start))
  return p.node

/-- `name -> polynomial`, where the name may be qualified. -/
def binding : Parser Node := do
  let name ← coordinateName
  discard (expect "->")
  return .record #[("name", .text name), ("image", ← polynomial)]

/-- An integer literal or `frac(i, n)`, with an optional `-` before it. -/
def rational : Parser Node := do
  let negative ← consume "-"
  let value ← if ← atFraction then fraction
    else if (← peek).kind == .number then polyNatural
    else throw ⟨"E_PARSE", "a rational number is an integer literal or `frac(i, n)`, with an optional `-`", (← peek).span⟩
  return (if negative then value.neg else value).node

/-- The integer after `^`: `n` or `-n`. -/
def exponent : Parser Node := do
  let negative ← consume "-"
  let value ← digits "E_PARSE"
    "an exponent is an integer, written `^n` or `^-n`; rational exponents are not supported"
    fun n => s!"an exponent has at most {n} decimal digits"
  return signed negative value

private def exponentOrOne : Parser Node := do
  if ← consume "^" then exponent else return .text "1"

/-- `1`, or base dimensions with integer exponents, as in `L * T^-1`. There is
no division in a dimension. -/
def dimension : Parser Node := do
  let t ← peek
  if t.kind == .number then
    if t.value != "1" then
      throw ⟨"E_PARSE", "a dimension is `1` or a product of base dimensions with integer exponents, as in `L * T^-1`", t.span⟩
    discard advance
    return .list #[]
  let mut factors := #[]
  repeat
    let base ← typePath
    factors := factors.push (.record #[("base", .path base), ("exponent", ← exponentOrOne)])
    unless ← consume "*" do break
  return .list factors

/-- One entry of a physical Gram matrix, in a grammar of its own: `['-'] factor
('*' factor)*`. A factor is a coefficient, or a scale with an integer exponent.
A leading `-` negates the product of the coefficients. -/
def scaleMonomial : Parser Node := do
  let negative ← consume "-"
  let mut coefficients := #[]
  let mut factors := #[]
  repeat
    if (← peek).kind == .number then coefficients := coefficients.push (← polyNatural)
    else if ← atFraction then coefficients := coefficients.push (← fraction)
    else
      let scale ← typePath
      factors := factors.push (Node.record #[("scale", .path scale), ("exponent", ← exponentOrOne)])
    unless ← consume "*" do break
  let one : Poly := ⟨op "natural" #[("value", .text "1")], 1⟩
  let value := if coefficients.isEmpty then one else .nary "product" "factors" coefficients
  let value := if negative then value.neg else value
  return .record #[("coefficient", value.node), ("factors", .list factors)]

end Parser
end Vastitas.Frontend
