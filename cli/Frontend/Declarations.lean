import cli.Frontend.StdIO

/-! File-local declaration syntax. Keep headers, contracts and bodies in
source order until all files have been parsed successfully. -/
namespace Vastitas.Frontend

def resultError := "method results require Nat, Int, Bool, Unit, Pair<Nat>, or Pair<Int>"

/-- The signature of a method or of a contract. `fixed` tells whether a name
is an integer type of a fixed width in the module: such a type is no
selector. The parser does not know the declarations of the module, so it
passes the default and `group` asks again. -/
def checkSignature (params : Array Param) (result : Ty) (span : Span)
    (fixed : String → Bool := fun _ => false) : Except Diagnostic Unit := do
  for p in params do
    if let .named name := p.ty then
      unless setting name || fixed name do continue
    throw ⟨"E_TYPE", "dispatch parameters require scalar or abstract selectors", p.span⟩
  match result with
  | .pair .. => return
  | .named name => if scalar name then return
  | _ => pure ()
  throw ⟨"E_TYPE", resultError, span⟩

namespace Parser

private def binder : Parser Binder := do
  let t ← bindingName
  let name := t.value
  discard (expect ":")
  if ← atToken "Obj" then
    if ← secondIs "<" then
      discard advance
      discard (expect "<")
      let owner := (← bindingName).value
      if ← consume "::" then
        discard (expect "category")
        return .monadObject name owner (t.span.through (← closeType))
      return .object name owner (t.span.through (← closeType))
  let schema ← typePath
  if ← consume "<" then
    if schema.parts == #["Canonical"] then
      let domain ← typePath
      return .canonical name domain (t.span.through (← closeType))
    let object := (← bindingName).value
    if schema.parts == #["Nondegenerate"] then
      discard (expect ",")
      let cotangent ← typePath
      discard (expect ",")
      let tangent ← typePath
      return .nondegenerate name object cotangent tangent (t.span.through (← closeType))
    if schema.parts != #["MetricOn"] then
      throw ⟨"E_TYPE", "expected Canonical, MetricOn or Nondegenerate in a static binder", schema.span⟩
    return .metricOn name object (t.span.through (← closeType))
  if schema.parts == #["Type"] then
    throw ⟨"E_TYPE", "fn model binders require a finite category or Monad schema", schema.span⟩
  return .category name schema (t.span.through schema.span)

private def binders : Parser (Array Binder) := do
  unless ← consume "<" do return #[]
  usesIndexed
  if ← atToken ">" then
    throw ⟨"E_PARSE", "expected a finite category or object binder", (← peek).span⟩
  commaList ">" binder

def domainType : Parser String := do
  let t ← identifier
  unless scalar t.value do
    throw ⟨"E_TYPE", "dispatch domains require a concrete scalar type: Nat, Int, Bool, or Unit", t.span⟩
  return t.value

/-- Look past the whole prospective path once. A lone abstract selector
ends at a parameter delimiter, unlike a constructed type. A type name begins
its own type, except as the first segment of a path. -/
private def isSelector : Parser Bool := do
  if concreteType (← peek).value && !(← secondIs "::") then return false
  let c ← get
  let mut p := c.next
  repeat
    let (t, next) ← ofExcept (lex c.file p)
    if t.value != "::" then return t.value == ")" || t.value == ","
    p := (← ofExcept (lex c.file next)).2
  return false

private def parameterTy : Parser Ty := do
  unless ← isSelector do return ← ty
  let path ← typePath
  let name := joined path.parts
  if scalar name || abstractSelector name || !reserved name then return .named name
  throw ⟨"E_TYPE", "a method selector must be Nat, Int, Bool, Unit, Number, or Any", path.span⟩

private def parameter : Parser (Token × Option (Ty × Span)) := do
  let t ← parameterName
  unless ← consume ":" do return (t, none)
  let start := (← peek).span
  let ty ← parameterTy
  return (t, some (ty, ← through start))

private def requirements (finite : Bool) : Parser (Array String) := do
  if finite then
    throw ⟨"E_TYPE", "a finite-indexed fn cannot have dispatch requirements", ← previous⟩
  parens (do return (← identifier).value)

/-- Only a package can name a family in another module, or the operation
`compose` of a finite category. -/
private def functionName : Parser String := do
  let mut parts := #[]
  if (← get).package then
    while ← secondIs "::" do
      parts := parts.push (← pathComponent).value
      discard (expect "::")
    if ← atToken "compose" then
      if ← secondIs "<" then return joined (parts.push (← advance).value)
  return joined (parts.push (← bindingName).value)

def functionDecl (isPublic := true) : Parser Decl := do
  let start ← expect "fn"
  let name ← functionName
  let staticArgs ← binders
  let finite := !staticArgs.isEmpty
  let borrowed := (← atToken "(") && (← lookahead 2).value == ":" && (← lookahead 3).value == "&"
  if borrowed then
    if finite || name == "main" || name.contains "::" then
      throw ⟨"E_MAIN", "a stream callback must be an ordinary named function other than main", start⟩
    let streams ← streamParameters true
    discard (expect "->")
    let first ← peek
    let result ← ty
    let resultSpan ← through first.span
    unless ioData result do throw ⟨"E_TYPE", "expected a standard IO result type", resultSpan⟩
    let body ← streamBody streams
    let observations := (← get).observations
    modify fun c => { c with observations := #[] }
    return .body {
      name, params := streams.params, result, body, observations, span := ← through start,
      entry := .callback streams.out streams.err, isPublic, binders := #[], requires := #[] } resultSpan
  let entries ← parens parameter
  let needsBody : Diagnostic := ⟨"E_TYPE", "a finite-indexed fn requires a body", start⟩
  if ← consume "domain" then
    if finite then throw needsBody
    if name.contains "::" then
      throw ⟨"E_OWNER", "a function domain header must name a family in its defining module", start⟩
    let mut names := #[]
    for (t, ty) in entries do
      if ty.isSome then
        throw ⟨"E_PARSE", "typed domain contracts require a result type after `->`", t.span⟩
      names := names.push (t.value, t.span)
    let domain ← parens (parens (Ty.named <$> domainType))
    let stop ← expect ";"
    return .header { name, params := names, domain, span := start.through stop, isPublic }
  let mut params := #[]
  let mut selectors := #[]
  for (t, ty) in entries do
    let some (ty, span) := ty
      | throw ⟨"E_PARSE", "expected a parameter type or an untyped family domain header", t.span⟩
    if let .named n := ty then selectors := selectors.push (Path.mk (n.splitOn "::").toArray span)
    params := params.push (Param.mk t.value ty (t.span.through span))
  let early ← consume "requires"
  let mut requires ← if early then requirements finite else pure #[]
  let entry := name == "main" && (← get).entry
  if entry && (← atToken "{") then
    throw ⟨"E_PARSE", "expected `->`, found `{`; help: write `fn main() -> Int`; the result of `main` is the exit status of the program", (← peek).span⟩
  discard (expect "->")
  let first ← peek
  if abstractSelector first.value then throw ⟨"E_TYPE", resultError, first.span⟩
  let stdio := first.value == "StdIO" && (← secondIs "<")
  if stdio then
    if finite || early || name.contains "::" || (name == "main" && (!entry || !params.isEmpty)) then
      throw ⟨"E_MAIN", "StdIO requires a concrete function and a parameterless root main", first.span⟩
    unless params.size ≤ 1 && params.all (ioData ·.ty) do
      throw ⟨"E_TYPE", "a StdIO function accepts at most one data parameter", first.span⟩
    let result ← actionResult entry
    let resultSpan ← through first.span
    unless (← atToken "{") || (← atToken "!") do
      throw ⟨"E_MAIN", "expected a concrete StdIO body", (← peek).span⟩
    let (mode, body, plan) ← stdioBody
    let observations := (← get).observations
    modify fun c => { c with observations := #[] }
    return .body {
      name, params, result, body, observations, isPublic, span := ← through start,
      entry := mode, plan, binders := #[], requires := #[] } resultSpan
  let result ← ty
  let resultSpan ← through first.span
  if ← consume "requires" then
    if early then throw ⟨"E_PARSE", "a method has only one `requires` clause", ← previous⟩
    requires ← requirements finite
  if (← atToken "domain") || (← atToken ";") then
    if finite then throw needsBody
    ofExcept (checkSignature params result resultSpan)
    let domain ← if ← consume "domain" then parens (parens typePath) else pure #[selectors]
    let stop ← expect ";"
    let span := start.through stop
    return .contract { name, params, result, requires, domain, span, isPublic }
  let body ← block .none
  let observations := (← get).observations
  modify fun c => { c with observations := #[] }
  let span ← through start
  let fn := { name, params, result, requires, binders := staticArgs, body, observations, span, isPublic }
  return .body fn resultSpan

def abstractDecl (isPublic := true) : Parser AbstractType := do
  let start ← expect "abstract"
  discard (expect "type")
  let name := (← bindingName).value
  let mut parents := #[]
  if ← consume "<:" then
    if ← consume "(" then
      repeat
        parents := parents.push (← typePath)
        if ← consume ")" then break
        discard (expect ",")
    else parents := #[← typePath]
  let stop ← expect ";"
  return { name, parents, span := start.through stop, isPublic }

def subtypeDecl : Parser SubtypeDecl := do
  let start ← expect "subtype"
  let scalar := (← identifier).value
  discard (expect "<:")
  let target ← typePath
  let stop ← expect ";"
  return ⟨scalar, target, start.through stop⟩

-- The hints concern only three short ASCII keywords. Reject long input
-- before computing a row of Levenshtein distances.
private def closeTo (name keyword : String) : Bool := Id.run do
  let bound := 1 + keyword.length / 4
  if name.utf8ByteSize > keyword.length + bound then return false
  let mut row := Array.range (keyword.length + 1)
  for c in name do
    let mut diagonal := row[0]!
    row := row.set! 0 (diagonal+1)
    for b in keyword, j in [:keyword.length] do
      let replacement := diagonal + (if c == b then 0 else 1)
      diagonal := row[j+1]!
      row := row.set! (j+1) (min replacement (1 + min diagonal row[j]!))
  return row.back! ≤ bound

def retiredAssembly := "flat `assembly` was removed; use `assemble family { ... }` with scoped loans"

private def unexpectedDecl (t : Token) : Parser Diagnostic := do
  if t.value == "assembly" then return ⟨"E_UNSUPPORTED", retiredAssembly, t.span⟩
  let subject ← match t.value with
    | "resource" => do pure (if ← secondIs "fn" then "`resource fn` declarations require" else "")
    | "mod" => pure "`mod` declarations require"
    | "use" => pure "`use` imports require"
    | "pub" => pure "`pub` visibility requires"
    | "indexed" => pure "`indexed` declarations require"
    | "grant" | "delegation" | "transfer" | "contribution" | "assemble" =>
      pure "edit-authority declarations require"
    | _ => pure ""
  unless subject.isEmpty do
    return ⟨"E_UNSUPPORTED",
      s!"{subject} manifest mode; put the source in a package and run `vastitas check --manifest-path Vastitas.toml`", t.span⟩
  let hint := if t.kind == .name then
      match ["fn", "abstract", "subtype"].find? (closeTo t.value) with
      | some keyword => s!"; help: did you mean `{keyword}`?"
      | none => ""
    else ""
  return ⟨"E_PARSE",
    s!"expected a top-level `fn`, `abstract type` or `subtype` declaration, found {t.description}{hint}", t.span⟩

def refuseRetired : Parser Unit := do
  let t ← peek
  if t.value == "generic" || t.value == "method" ||
      (t.value == "abstract" && (← secondIs "method")) then
    throw ⟨"E_PARSE", "edition 2026 uses `fn` for function families, method bodies and bodyless contracts", t.span⟩

private def declarations (initial : Declarations) : Parser Declarations := do
  let mut items := initial
  while (← peek).kind != .eof do
    let t ← peek
    refuseRetired
    match t.value with
    | "fn" => items := { items with functions := items.functions.push (← functionDecl) }
    | "abstract" => items := { items with abstracts := items.abstracts.push (← abstractDecl) }
    | "subtype" => items := { items with subtypes := items.subtypes.push (← subtypeDecl) }
    | _ => throw (← unexpectedDecl t)
  return items

/-- Lexical errors take priority over syntax errors within one file. On
failure, check just the unscanned suffix without retaining its tokens. -/
def whole (limits : Limits) (file : Source) (package : Bool) (parse : Parser α) (macros := false) :
    Except Diagnostic α := do
  if file.offset + file.text.utf8ByteSize > UInt64.size - 1 then
    throw ⟨"E_LIMIT", "source byte positions exceed the supported range",
      { start := file.offset, stop := file.offset }⟩
  let (token, next) ← lex file {}
  match parse.run { limits, file, token, next, package, macros } with
  | .ok result _ => return result
  | .error e c =>
    let mut p := c.next
    let mut afterColon := c.token.value == ":"
    while p.byte < file.text.utf8ByteSize do
      let (t, next) ← lex file p afterColon
      afterColon := t.value == ":"
      p := next
    throw e

def parseFile (limits : Limits) (file : Source) (initial : Declarations) (macros := false) :
    Except Diagnostic Declarations := whole limits file false (declarations initial) macros

end Parser
end Vastitas.Frontend
