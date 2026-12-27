import cli.Frontend.Expressions

/-! A StdIO function has one starting computation, followed by zero or
more continuations. The groups preserve the spelling of each transfer.
Ordinary expressions, including arguments, use the regular parser. -/
namespace Vastitas.Frontend.Parser

def ioData (t : Ty) : Bool :=
  match t with
  | .named name => scalar name
  | .pair element => element == "Nat" || element == "Int"
  | _ => false

private def ioType : Parser Ty := do
  let start ← peek
  let t ← ty
  unless ioData t do
    throw ⟨"E_TYPE", "expected Int, Nat, Bool, Unit, Pair<Int> or Pair<Nat> in StdIO", start.span⟩
  return t

structure Streams where
  out : Option String := none
  err : Option String := none
  params : Array Param := #[]
  deriving Inhabited

/-- A callback takes the host's stream borrows first, followed by an
optional value supplied explicitly at construction. -/
def streamParameters (named : Bool) : Parser Streams := do
  discard (expect "(")
  let mut s : Streams := {}
  if !(← atToken ")") then
    repeat
      let param ← bindingName
      let id := some param.value
      if param.value == "_" || s.out == id || s.err == id then
        throw ⟨"E_EFFECT", "expected a distinct stream parameter name", param.span⟩
      discard (expect ":")
      if named && !(← atToken "&") then
        let t ← ioType
        s := { s with params := #[⟨param.value, t, ← through param.span⟩] }
        break
      discard (expect "&")
      discard (expect "mut")
      let t ← identifier
      match t.value with
      | "StdOut" =>
        if s.out.isSome then throw ⟨"E_EFFECT", "duplicate StdOut parameter", t.span⟩
        s := { s with out := id }
      | "StdErr" =>
        if s.err.isSome then throw ⟨"E_EFFECT", "duplicate StdErr parameter", t.span⟩
        s := { s with err := id }
      | _ => throw ⟨"E_TYPE", "expected StdOut or StdErr", t.span⟩
      unless ← consume "," do break
  discard (expect ")")
  return s

def streamBody (s : Streams) : Parser Block := do
  unless ← consume "!" do
    throw ⟨"E_EFFECT", "bind each stream parameter in an effect declaration", (← peek).span⟩
  discard (expect "{")
  let mut remaining := s
  if !(← atToken "}") then
    repeat
      discard (expect "io")
      discard (expect ".")
      let effect ← identifier
      discard (expect "(")
      let arg ← identifier
      discard (expect ")")
      if effect.value == "stdout" && remaining.out == some arg.value then
        remaining := { remaining with out := none }
      else if effect.value == "stderr" && remaining.err == some arg.value then
        remaining := { remaining with err := none }
      else throw ⟨"E_EFFECT", "expected a unique effect bound to its stream parameter", effect.span⟩
      unless ← consume "," do break
  let close ← expect "}"
  if remaining.out.isSome || remaining.err.isSome then
    throw ⟨"E_EFFECT", "bind each stream parameter to its effect", close⟩
  let outer := (← get).action
  modify fun c => { c with action := .fromFn s.out s.err }
  let body ← block .entry
  modify fun c => { c with action := outer }
  return body

def actionResult (main : Bool) : Parser Ty := do
  discard (expect "StdIO")
  discard (expect "<")
  if main && !(← atToken "Int") then
    throw ⟨"E_MAIN", "the StdIO entry must return StdIO<Int>", (← peek).span⟩
  let result ← ioType
  discard closeType
  return result

private def resultEffects : Parser (Option (Array String)) := do
  unless ← consume "!" do return none
  for t in ["{", "result", "("] do discard (expect t)
  let mut streams := #[]
  if !(← atToken ")") then
    repeat
      discard (expect "io")
      discard (expect ".")
      let name ← identifier
      if !["stdout", "stderr"].contains name.value || streams.contains name.value then
        throw ⟨"E_EFFECT", "expected a distinct standard output effect", name.span⟩
      streams := streams.push name.value
      unless ← consume "," do break
  discard (expect ")")
  discard (expect "}")
  return some streams

private def beginBind : Parser Bool := do
  if ← atToken "StdIO" then
    if (← lookahead).value != "::" || (← lookahead 2).value != "bind" then return false
    discard advance
    discard advance
  unless (← atToken "bind") && (← secondIs "(") do return false
  discard advance
  discard (expect "(")
  return true

private def continuation : Parser Path := do
  if (← atToken "StdIO") && (← secondIs "::") && (← lookahead 2).value == "pure" then
    let start ← expect "StdIO"
    discard (expect "::")
    discard (expect "pure")
    return ⟨#["StdIO", "pure"], ← through start⟩
  typePath

private def initialAction (start : Span) (statements : Array Statement) (deepest : Nat) :
    Parser (Entry × Block × Option Ty) := do
  let atStart ← peek
  let qualified ← consume "StdIO"
  if qualified then discard (expect "::")
  let mut mode := Entry.pure
  let mut value := none
  if ← consume "pure" then
    discard (expect "(")
    value := some (← expressionFragment)
    discard (expect ")")
  else if qualified then
    discard (expect "from_fn")
    discard (expect "(")
    if ← consume "fn" then
      unless statements.isEmpty do
        throw ⟨"E_CAPTURE", "an inline StdIO function must be closed; pass data to a named callback", atStart.span⟩
      let streams ← streamParameters false
      discard (expect "->")
      let result ← ioType
      let body ← nested (streamBody streams)
      discard (expect ")")
      let callbackResult := if result matches .named "Int" then none else some result
      return (.fromFn streams.out streams.err, body, callbackResult)
    let callee ← typePath
    let args ← if ← consume "," then do pure #[← expressionFragment] else pure #[]
    let close ← expect ")"
    let depth := 1 + ((args[0]?).map (·.depth)).getD 0
    value := some ⟨.call (joined callee.parts) args, callee.span.through close, depth⟩
    mode := .named
  else if atStart.kind == .name then
    let callee ← typePath
    unless ← consume "(" do
      throw ⟨"E_TYPE", "expected a StdIO computation", atStart.span⟩
    let args ← if ← atToken ")" then pure #[] else do pure #[← expressionFragment]
    let close ← expect ")"
    let depth := 1 + ((args[0]?).map (·.depth)).getD 0
    value := some ⟨.call (joined callee.parts) args, callee.span.through close, depth⟩
    mode := .factory
  let some e := value
    | throw ⟨"E_TYPE", "expected a StdIO computation; use pure(...) or StdIO::from_fn", atStart.span⟩
  return (mode, ⟨statements, e, start, 1 + max deepest e.depth⟩, none)

/-- Before seeing a use in an action position, `let m = start();`
has exactly the syntax of a data binding. Move that final call (and
any successive moves) into the plan once, leaving its arguments in
the original lexical scope. -/
private def savedCall (start : Span) (statements : Array Statement) (last : String) :
    Option (Block × Array ActionGroup) := do
  let mut rest := statements
  let mut name := last
  let mut groups := #[]
  for _ in [:statements.size] do
    let .bind (.localName localName none false) e := (← rest.back?).kind | none
    guard (localName == name)
    rest := rest.pop
    groups := groups.push (ActionGroup.mk (some name) #[])
    match e.kind with
    | .call _ args =>
      guard (args.size ≤ 1)
      let deepest := rest.foldl (fun n s => max n (s.depth + 1)) e.depth
      return (⟨rest, e, start, 1 + deepest⟩, groups.reverse)
    | .variable source => name := source
    | _ => return ← none
  none

/-- Bind is left-associated after reading the closing arguments. The
parser keeps no recursive tree or duplicate copy of a callback body. -/
def stdioBody : Parser (Entry × Block × ActionPlan) := do
  let effects ← resultEffects
  let start ← expect "{"
  modify fun c => { c with action := .pure }
  let (statements, trailing, deepest) ← statementsBeforeResult .none true
  if let some e := trailing then
    throw ⟨"E_TYPE", "expected a StdIO computation", e.span⟩
  let mut initial := none
  let mut groups := #[]
  let mut work := 0
  let mut pending := none
  let mut used : Std.HashSet String := {}
  repeat
    let mut save := none
    if ← consume "let" then
      let t ← bindingName
      if t.value == "_" then throw ⟨"E_MOVE", "an unexecuted StdIO computation cannot be discarded", t.span⟩
      if used.contains t.value then throw ⟨"E_DUPLICATE", "duplicate StdIO binding", t.span⟩
      used := used.insert t.value
      save := some t.value
      discard (expect "=")
    let mut count := 0
    while ← beginBind do
      count := count + 1
      if count > (← get).limits.nesting then
        throw ⟨"E_LIMIT", "too many nested StdIO binds", (← peek).span⟩
    if pending.isNone && !statements.isEmpty && [",", ";", "}"].contains (← lookahead).value then
      let t ← peek
      if let some (base, moved) := savedCall start statements t.value then
        for g in moved do
          if let some n := g.save then
            if n == "_" then throw ⟨"E_MOVE", "a StdIO computation cannot be discarded", t.span⟩
            if used.contains n then throw ⟨"E_DUPLICATE", "duplicate StdIO binding", t.span⟩
            used := used.insert n
        initial := some (.factory, base, none)
        groups := moved
        work := moved.size
        pending := some t.value
    if let some name := pending then
      unless ← consume name do
        throw ⟨"E_MOVE", s!"consume the pending StdIO computation '{name}' exactly once", (← peek).span⟩
    else initial := some (← initialAction start statements deepest)
    let mut steps := #[]
    for _ in [:count] do
      discard (expect ",")
      let k ← continuation
      if k.parts.size == 1 && used.contains k.parts[0]! then
        throw ⟨"E_MOVE", "a StdIO computation cannot serve as its own continuation", k.span⟩
      steps := steps.push k
      discard (expect ")")
    if save.isSome || pending.isSome || !steps.isEmpty then
      work := work + 1 + steps.size
      if work > (← get).limits.bodyChecking then
        throw ⟨"E_LIMIT", "too many StdIO bindings and continuations", (← peek).span⟩
      groups := groups.push (ActionGroup.mk save steps)
    if save.isNone then break
    discard (expect ";")
    pending := save
  let last ← expect "}"
  let some (mode, body, callbackResult) := initial | throw ⟨"E_TYPE", "missing StdIO computation", last⟩
  let body := if mode matches .fromFn .. then body else { body with span := start.through last }
  modify fun c => { c with action := .direct }
  return (mode, body, { groups, effects, callbackResult })

end Vastitas.Frontend.Parser
