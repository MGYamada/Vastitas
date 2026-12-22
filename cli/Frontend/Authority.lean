import cli.Frontend.Declarations
import Std.Data.HashSet.Basic

/-! Edit-authority declarations: grants, delegations, transfers, contributions
and assemblies. Only the kernel decides what they permit. -/
namespace Vastitas.Frontend
namespace Parser

private def editPath : Parser (Array String) := return (← typePath).parts

private def recipient : Parser (String × Array String) := do
  if ← atToken "module" then
    if ← secondIs "(" then
      throw ⟨"E_UNSUPPORTED", "manifest-path edit recipients were removed; use `to package_name::module` (or `to package_name` for its root), with the recipient's manifest name, not a dependency alias", (← peek).span⟩
  let path ← editPath
  return (path[0]!, path.extract 1 path.size)

/-- A `grant` or a `delegation`. -/
def grant (keyword : String) (isPublic : Bool) : Parser Permission := do
  let start ← expect keyword
  let name := (← bindingName).value
  discard (expect ":")
  let target ← editPath
  discard (expect "to")
  let (package, recipient) ← recipient
  let delegable ← consume "delegable"
  discard (expect "{")
  discard (expect "domain")
  let region ← commaList ";" (parens domainType)
  let stop ← expect "}"
  let span := start.through stop
  return { name, target, package, recipient, region := some region, delegable, isPublic, span }

def transfer (isPublic : Bool) : Parser Permission := do
  let start ← expect "transfer"
  let name := (← bindingName).value
  discard (expect ":")
  let target ← editPath
  discard (expect "to")
  let (package, recipient) ← recipient
  let stop ← expect ";"
  return { name, target, package, recipient, isPublic, span := start.through stop }

private def method : Parser Function := do
  refuseRetired
  match ← functionDecl with
  | .header h => throw (concrete h.span)
  | .contract c => throw (concrete c.span)
  | .body f resultSpan =>
    if let some o := f.observations[0]? then
      throw (macroError (if o.label.isSome then "show" else "println") o.span)
    unless f.binders.isEmpty do
      throw ⟨"E_TYPE", "a contribution cannot define a finite-indexed fn", f.span⟩
    ofExcept (checkSignature f.params f.result resultSpan)
    return f
where
  concrete (span : Span) : Diagnostic :=
    ⟨"E_PARSE", "a contribution requires concrete fn bodies", span⟩

def contribution (isPublic : Bool) : Parser Contribution := do
  let start ← expect "contribution"
  let name := (← bindingName).value
  discard (expect ":")
  let target ← editPath
  discard (expect "{")
  let mut methods := #[]
  while !(← atToken "}") do methods := methods.push (← method)
  let stop ← expect "}"
  return { name, target, methods, isPublic, span := start.through stop }

/-- The items of one block join those of the earlier blocks of the module. All
of them share one budget of events, including the implicit returns and seals.
A scalar depth admits the whole budget without recursion. -/
def assemble (earlier : Option Assembly) : Parser Assembly := do
  let start ← expect "assemble"
  let target ← editPath
  let header := start.through (← expect "{")
  let mut a := earlier.getD { span := start }
  a := { a with source := a.source.push (.family target header) }
  let limit := (← get).limits.events
  let overflow := fun (s : Span) => (⟨"E_LIMIT",
    s!"assembly exceeds the limit of {limit} events (first excess event at line {s.line}, column {s.column})",
    start⟩ : Diagnostic)
  let mut depth := 0
  repeat
    let command ← advance
    let refuse := fun message => (⟨"E_PARSE", message, command.span⟩ : Diagnostic)
    let mut count := 1
    let mut item := AssemblyItem.close command.span
    match command.value with
    | "}" => pure ()
    | "borrow" | "delegate" =>
      let borrow := command.value == "borrow"
      if borrow && depth != 0 then
        throw (refuse "`borrow` cannot be nested; use `delegate` inside a loan")
      if !borrow && depth == 0 then
        throw (refuse "`delegate` must be inside a `borrow` or `delegate` block")
      let path ← editPath
      let label ← if ← consume "as" then pure (some (← bindingName).value) else pure none
      let span := command.span.through (← expect "{")
      depth := depth + 1
      item := if borrow then .borrow path label span else .delegate path label span
    | "apply" =>
      let mut paths := #[← editPath]
      while ← consume "," do
        if a.count + paths.size ≥ limit then throw (overflow (← peek).span)
        paths := paths.push (← editPath)
      if ← atToken "using" then
        throw ⟨"E_PARSE", "`using` was removed; `apply` uses its innermost `assemble` loan", (← peek).span⟩
      count := paths.size
      item := .apply paths (command.span.through (← expect ";"))
    | "transfer" =>
      if depth != 0 then throw (refuse "`transfer` cannot occur while an edit loan is active")
      let declaration ← editPath
      item := .transfer declaration (command.span.through (← expect ";"))
    | _ => throw (refuse "expected a scoped `borrow`, `delegate`, `apply`, `transfer` or closing `}` in `assemble`; returns and seals are implicit")
    a := { a with count := a.count + count }
    if a.count > limit then throw (overflow command.span)
    a := { a with source := a.source.push item }
    if item matches .close .. then
      if depth == 0 then return { a with span := a.span.through command.span }
      depth := depth - 1
  return a

end Parser

private def AssemblyItem.label : AssemblyItem → Option String
  | .borrow _ label _ | .delegate _ label _ => label
  | _ => none

/-- Expand the scoped items to the ordered trace. A loan without a label gets
the first name `loan_n_base` that no label of the module uses. -/
def Assembly.lower (a : Assembly) : Assembly := Id.run do
  let labels := Std.HashSet.ofArray (a.source.filterMap (·.label))
  let event := fun op (fields : Array (String × Node)) span =>
    Node.tagged op (fields.push ("span", .span span)) "op"
  let mut next := 0
  let mut loans : Array String := #[]
  let mut family := #[]
  let mut events := Array.emptyWithCapacity a.count
  for item in a.source do
    match item with
    | .family target _ => family := target
    | .borrow path label span | .delegate path label span =>
      let mut loan := label.getD ""
      if label.isNone then
        repeat
          loan := s!"loan_{next}_{path.back!}"
          next := next + 1
          unless labels.contains loan do break
      let named := ("loan", Node.text loan)
      events := events.push <| match item with
        | .borrow .. => event "borrow" #[("grant", .names path), named] span
        | _ => event "reborrow"
          #[("parent", .text loans.back!), ("delegation", .names path), named] span
      loans := loans.push loan
    | .apply contributions span =>
      let loan := (loans.back?.map Node.text).getD .null
      for path in contributions do
        events := events.push (event "apply" #[("contribution", .names path), ("loan", loan)] span)
    | .transfer declaration span =>
      events := events.push (event "transfer" #[("declaration", .names declaration)] span)
    | .close span =>
      if let some loan := loans.back? then
        events := events.push (event "return" #[("loan", .text loan)] span)
        loans := loans.pop
      else events := events.push (event "seal" #[("target", .names family)] span)
  return { a with events }

end Vastitas.Frontend
