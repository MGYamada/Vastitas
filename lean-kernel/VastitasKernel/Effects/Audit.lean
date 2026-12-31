import VastitasKernel.Effects.IR

set_option autoImplicit false

namespace VastitasKernel.Effects.Audit

structure Local where
  name : Tok
  slot : Nat
  ty : Ty
  mutable : Bool := false
  spent : Bool := false
  effects : EffectBound := {}
  loan : Option Loan := none
  deriving Inhabited

structure State where
  locals : Array Local := #[]
  versions : Std.HashMap Origin Nat := {}
  /-- Last access to a local loan, measured by the monotone work counter. -/
  loanUses : Std.HashMap Nat Nat := {}
  exclusive : Std.HashSet Origin := {}
  independent : Std.HashSet Nat := {}
  next : Nat := 0
  work : Nat := 0
  /-- Values already moved into arguments of an enclosing call. -/
  pending : Option Ty := none
  /-- Mutable borrows reserved by earlier explicit call arguments. -/
  reserved : List Origin := []
  streams : List Stream := []

structure Context where
  decl : Function
  program : Program
  prior : Array (Option Procedure)
  native : Bool := false
  loopEntry : Option State := none

abbrev M := StateT State Check
abbrev Infer := Expr → Option Ty → M Value

def charge (amount : Nat) (site : Span) : M Unit := do
  let work := (← get).work + amount
  requireAt (work ≤ Limits.elaborationWork) site "body checking work exceeded" "E_LIMIT"
  modify fun s => { s with work }

def fresh (site : Span) : M Nat := do
  let n := (← get).next
  requireAt (n < Limits.generatedLets) site "local slot limit exceeded" "E_LIMIT"
  modify fun s => { s with next := n+1 }
  return n

def expect (ty : Ty) (expected : Option Ty) (site : Span) : Check Unit := do
  if let some t := expected then
    requireAt (ty == t) site s!"expected {t.display}, found {ty.display}" "E_TYPE"

def typed (ty : Ty) (v : Value) (site : Span) : Check Value := do
  expect v.ty (some ty) site
  return v

def emit (ty : Ty) (code : Operation) (args : Array Term := #[]) : Value :=
  value ty (.op code args)

def sameName (a b : Tok) : Bool := a.text == b.text && a.mark == b.mark

def find (name : Tok) : M Local := do
  let locals := (← get).locals
  charge locals.size name.span
  let some l := locals.findRev? (sameName name ·.name)
    | throw (problem "E_NAME" s!"unknown binding '{name.text}'" name.span)
  if l.spent then throw (problem "E_MOVE" s!"'{name.text}' was already consumed" name.span)
  return l

def loan (origin : Origin) : M Loan := do
  return ⟨origin, (← get).versions.getD origin 0⟩

def valid (v : Value) (site : Span) : M Unit := do
  if let some held := v.loan then
    unless held == (← loan held.origin) do
      throw (problem "E_BORROW" "a read or mutation invalidated this loan" site)

def invalidate (origin : Origin) : M Unit := do
  modify fun s => {s with versions := s.versions.insert origin (s.versions.getD origin 0 + 1),
                          exclusive := s.exclusive.erase origin}

/-- The most recent mutable view suspends the owner. Reusing the owner
ends that view. Every derivative retains its source generation. -/
def beginEdit (origin : Origin) : M Loan := do
  invalidate origin
  modify fun s => {s with exclusive := s.exclusive.insert origin}
  loan origin

/-- All still-live exclusive views of one generation form a chain in
declaration order. Access through an earlier view ends its descendants.
Only that view and its ancestors can follow a new generation. -/
def renewSlice (l : Local) : M Loan := do
  let some held := l.loan | throw (problem "E_BORROW" "missing slice owner" l.name.span)
  requireAt (held == (← loan held.origin)) l.name.span "the byte owner has changed" "E_BORROW"
  charge (← get).locals.size l.name.span
  let fresh ← beginEdit held.origin
  modify fun s => {s with locals := s.locals.map fun x =>
    if x.slot ≤ l.slot && x.ty == .mutBytes && x.loan == some held then
      {x with loan := some fresh}
    else x}
  return fresh

private def unused (ty : Ty) (site : Span) : Diagnostic :=
  problem "E_UNUSED" s!"{ty.display} must be consumed on every path" site

def dropAllowed (ty : Ty) (site : Span) : Check Unit := do
  if ty.obligation then throw (unused ty site)

def finishScope (start : Nat) (v : Value) (site : Span) : M Unit := do
  let locals := (← get).locals
  charge (locals.size-start) site
  let mut live ← get
  for i in [start:locals.size] do
    let l := locals[i]!
    unless l.spent do dropAllowed l.ty l.name.span
    if v.loan.any (·.origin == .cell l.slot) then
      throw (problem "E_BORROW" "a local loan cannot escape its owner" site)
    -- No escaping view can refer to this slot. Keep later branch joins
    -- proportional to live bindings, even after many short reborrows.
    live := {live with versions := live.versions.erase (.cell l.slot),
                       exclusive := live.exclusive.erase (.cell l.slot),
                       loanUses := live.loanUses.erase l.slot}
  valid v site
  set {live with locals := locals.extract 0 start}

/-- The failure edge of ? returns immediately. No outstanding obligation
may be abandoned on that edge. -/
def propagation (ctx : Context) (v : Value) (site : Span) : M Value := do
  let .result ok err := v.ty | throw (problem "E_TYPE" "the operand of ? must be a Result" site)
  let convert := err == .intoInnerError && ctx.decl.result.failure? == some .ioError
  unless convert || ctx.decl.result.failure? == some err do
    throw (problem "E_RESULT" s!"? needs a Result return with error type {err.display}" site)
  if let some ty := (← get).pending then throw (unused ty site)
  requireAt (!err.computation && !err.borrowed) site
    "match explicitly to return a loan or a computation on the failure edge" "E_RESULT"
  let locals := (← get).locals
  charge locals.size site
  for l in locals do
    unless l.spent do dropAllowed l.ty l.name.span
  return { v with ty := ok, term := .propagate v.term convert, loan := if ok.borrowed || ok.computation then v.loan else none }

def add (l : Local) : M Unit := do
  let locals := (← get).locals
  charge locals.size l.name.span
  if locals.any (sameName l.name ·.name) then
    throw (problem "E_DUPLICATE" s!"binding '{l.name.text}' shadows another binding" l.name.span)
  modify fun s => {s with locals := s.locals.push l}

def introduce (name : Tok) (v : Value) (mutable := false) : M (Option Nat × Term) := do
  requireAt (!v.ty.capability || v.ty == .mutBytes) name.span "capabilities cannot be copied into locals" "E_EFFECT"
  if name.text == "_" then
    dropAllowed v.ty name.span
    requireAt (!mutable) name.span "a wildcard cannot be mutable"
    return (none, v.term)
  requireAt (!mutable || v.ty == .string || v.ty == .vec .u8 || v.ty.handleKind?.isSome || v.ty == .options ||
      v.ty.integer || v.ty == .bool || (v.ty matches .real _ | .complex _))
    name.span "expected a mutable scalar, destination, builder or handle" "E_TYPE"
  let slot ← fresh name.span
  add { name, slot, ty := v.ty, mutable, loan := v.loan, effects := v.effects }
  return (some slot, if mutable || v.ty.ownsFile then .op (.box 0) #[v.term] else v.term)

def lookup (name : Tok) (move := true) : M Value := do
  let l ← find name
  requireAt (!move || l.ty != .mutVec) name.span "cannot move a vector out of a mutable borrow" "E_BORROW"
  requireAt (!(l.ty matches .stream _ | .handle _ true))
    name.span "use a stream or file reference only as an explicit capability argument" "E_EFFECT"
  requireAt (!(← get).reserved.contains (.cell l.slot)) name.span
    "an earlier argument holds this mutable borrow" "E_BORROW"
  if let some source := l.loan then
    requireAt (!(← get).reserved.contains source.origin) name.span
      "a previous argument holds the owner" "E_BORROW"
    modify fun s => {s with loanUses := s.loanUses.insert l.slot s.work}
  if (← get).exclusive.contains (.cell l.slot) then invalidate (.cell l.slot)
  let mut held := l.loan
  if l.ty == .mutBytes && (move || (← get).locals.any (fun x =>
      x.slot > l.slot && x.ty == .mutBytes && !x.spent && x.loan == l.loan)) then
    held := some (← renewSlice l)
  let readCell := l.mutable || l.ty.ownsFile || l.ty == .mutString || l.ty == .mutVec
  let term := Term.localVar l.slot
  let consume := l.ty.obligation || (move && l.ty.affine)
  let getCell := if consume && l.ty.ownsFile then Operation.takeCell else .unbox
  let v : Value := { ty := if l.ty == .mutString then .string else if l.ty == .mutVec then .vec .u8 else l.ty
                     term := if readCell then .op getCell #[term] else term
                     effects := l.effects, loan := held }
  valid v name.span
  if consume then
    if l.ty.affine then invalidate (.cell l.slot)
    modify fun s => {s with locals := s.locals.map fun x =>
      if x.slot == l.slot then { x with spent := true } else x}
  return v

/-- A projection reads a local without moving the owner. -/
def inspectValue (infer : Infer) (e : Expr) : M Value := do
  if let .atom t := e then
    if identifier t.text && !t.literal && t.text != "None" then
      return ← lookup t false
  infer e none

def sourceLoan (e : Expr) (v : Value) : M (Option Loan) := do
  if v.loan.isSome then return v.loan
  if let .atom t := e then
    if t.string then return none
    return some (← loan (.cell (← find t).slot))
  return none

/-- A Path or OsStr view, including one borrowed from a standard-input
token, keeps the source generation until the last use. -/
def pathArg (infer : Infer) (e : Expr) (byValue := false) : M Value := do
  let v ← if byValue then infer e none else inspectValue infer e
  requireAt v.ty.pathLike e.head.span "expected a path, OS string or text" "E_TYPE"
  -- The public filesystem calls take an AsRef argument by value. Passing
  -- a PathBuf or OsString transfers it. An explicit view retains its loan.
  if byValue && v.ty.affine then return {v with ty := .path}
  return {v with ty := .path, loan := ← sourceLoan e v}

/-- The whole-file write helper borrows a byte sequence or text for
AsRef<[u8]>. A by-value Vec or String cannot become a writable slice. -/
def contentsArg (infer : Infer) (e : Expr) : M Value := do
  let v ← if e.head.text == "@vec" then infer e (some (.vec .u8)) else infer e none
  requireAt (v.ty.byteSequence || v.ty.text) e.head.span "expected bytes or text" "E_TYPE"
  return {v with ty := .bytes}

/-- Mutable slice operands retain the original owner across subslices.
The caller needs its write effect only when `write` holds: an operation
that writes, or a callee whose contract writes through this parameter. -/
def byteDestination (ctx : Context) (infer : Infer) (arg : Expr) (write := true) : M Value := do
  let v ← match arg with
    | .atom name => do
      let l ← find name
      requireAt (l.ty == .mutBytes) name.span "expected &mut [U8]" "E_BORROW"
      let view ← lookup name false
      pure {view with loan := some (← renewSlice (← find name))}
    | _ => infer arg (some .mutBytes)
  let some held := v.loan | throw (problem "E_BORROW" "expected a byte destination" arg.head.span)
  unless write do return v
  if let .parameter i := held.origin then
    requireAt (ctx.decl.params[i]?.any (fun p => ctx.decl.contract.writes.contains p.name.text))
      arg.head.span "missing mutation::write effect for the destination" "E_EFFECT"
  if let .cell slot := held.origin then
    if let some p := ctx.decl.params[slot]? then
      if p.ty == .mutVec then
        requireAt (ctx.decl.contract.writes.contains p.name.text)
          arg.head.span "missing mutation::write effect for the destination" "E_EFFECT"
  return v

def receiver (ctx : Context) (kind : Stream) (site : Span) : M Param := do
  requireAt (!(← get).streams.contains kind) site
    "an earlier argument has already borrowed this stream" "E_BORROW"
  let some p := ctx.decl.params.find? (·.ty == .stream kind)
    | throw (problem "E_EFFECT" s!"missing bound io.{kind.name} capability" site)
  requireAt (ctx.decl.contract.streams.contains kind) site "missing declared stream effect" "E_EFFECT"
  return p

def argumentName : Expr → Check Tok
  | .atom name | .call { text := "&mut", .. } #[.atom name] _ => .ok name
  | other => .error (problem "E_EFFECT" "expected an explicit mutable capability argument" other.head.span)

def requireFs (ctx : Context) (site : Span) : Check Unit :=
  requireAt ctx.decl.contract.fs site "opening a path requires io.fs" "E_EFFECT"

/-- The same owner is reserved for a method receiver and for a mutable
argument. Forwarded parameters remain tied to their source ordinal. -/
def fileReceiver (ctx : Context) (e : Expr) (argument := false) (shared := false) : M (HandleKind × Origin × Term) := do
  let name ← argumentName e
  let l ← find name
  let .handle kind byRef := l.ty | throw (problem "E_TYPE" "expected a file or file buffer" name.span)
  let explicit := e matches .call ..
  if byRef then
    requireAt (ctx.decl.contract.files.contains name.text) name.span "missing io.file effect" "E_EFFECT"
  else
    requireAt ((shared || l.mutable) && (!argument || explicit)) name.span "expected a mutable file borrow" "E_BORROW"
  let origin := if byRef then Origin.parameter l.slot else .cell l.slot
  requireAt (!(← get).reserved.contains origin) name.span "file is already borrowed" "E_BORROW"
  unless shared do invalidate origin
  modify fun s => {s with reserved := origin :: s.reserved}
  let term := Term.localVar l.slot
  return (kind, origin, if byRef then term else .op .unbox #[term])

def streamArg (ctx : Context) (e : Expr) (kind : Stream) : M Unit := do
  let name ← argumentName e
  let expected ← receiver ctx kind name.span
  let l ← find name
  requireAt (sameName l.name expected.name && l.ty == .stream kind)
    name.span s!"expected the bound io.{kind.name} parameter" "E_EFFECT"

def destination (ctx : Context) (e : Expr) (write : Bool) (ty := Ty.mutString) : M Local := do
  let name ← argumentName e
  let l ← find name
  requireAt (!(← get).reserved.contains (.cell l.slot)) name.span
    "an earlier argument holds this mutable borrow" "E_BORROW"
  let explicit := match e with | .call .. => true | _ => false
  let owner := if ty == .mutVec then Ty.vec .u8 else .string
  requireAt ((l.mutable && l.ty == owner && explicit) || l.ty == ty) name.span
    s!"expected {ty.display}" "E_BORROW"
  if write && !l.mutable then
    requireAt (ctx.decl.contract.writes.contains name.text)
      name.span "missing mutation::write effect for the destination" "E_EFFECT"
  return l

def signature (ctx : Context) (n : Nat) (site : Span) : Check (Function × Procedure) := do
  let some body := ctx.program.bodies[n]? | throw (problem "E_FUNCTION" "unknown function target" site)
  let some (some proc) := ctx.prior[n]? | throw (problem "E_RECURSION" "function has not been audited" site)
  return (body.decl, proc)

/-- A source parameter may still be a token borrowed from an earlier
action. Propagate the obligation through helpers until the origin is
known at the call or bind site. A caller-owned cell is independent. -/
def independentOfInput (held : Option Loan) (site : Span) : M Unit := do
  match held.map Loan.origin with
  | some .stdin => throw (problem "E_BORROW" "a callback cannot retain a token across another read" site)
  | some (.parameter slot) => modify fun s => { s with independent := s.independent.insert slot }
  | _ => pure ()

/-- Retain cumulative counters and lifetime constraints across arms. -/
def restart (base : State) : M Unit := do
  modify fun s => {base with work := s.work, next := s.next, independent := s.independent,
                              loanUses := s.loanUses}

def currentLoan (s : State) (l : Local) : Bool :=
  l.loan.any fun held => held.version == s.versions.getD held.origin 0

def join (x y : State) (site : Span) : M State := do
  charge x.locals.size site
  for a in x.locals, b in y.locals do
    unless a.slot == b.slot && a.spent == b.spent do
      -- `site` is the path that `y` ends. Name the value and say which path keeps it.
      let (here, other) := if b.spent then ("moved", "kept") else ("kept", "moved")
      let rule := if a.ty.obligation then
          "all branches must transfer the same outstanding Result and StdIO values"
        else "a value must move on every path or on none"
      throw (problem "E_MOVE" (if a.slot != b.slot then rule else
        s!"{rule}: `{a.name.text}` of type {a.ty.display} is {here} here and {other} on another path") site)
  let mut versions := x.versions
  for (origin, n) in y.versions do versions := versions.insert origin (max n (versions.getD origin 0))
  -- Keep an exclusive view live after a branch only if both arms
  -- returned it to the same owner. Shared views keep their old version.
  let locals := x.locals.zipWith (fun a b =>
    if a.ty != .mutBytes || !currentLoan x a then a
    else if !currentLoan y b then b
    else {a with loan := a.loan.map fun held =>
      {held with version := versions.getD held.origin 0}}) y.locals
  return { x with locals, versions, exclusive := x.exclusive.union y.exclusive }

def mergeValue (left right : Value) (site : Span) : Check Value := do
  expect right.ty left.ty site
  if let some a := left.loan then
    if let some b := right.loan then
      requireAt (a.origin == b.origin) site "branches return loans from different owners" "E_BORROW"
  return { left with effects := left.effects.union right.effects, loan := left.loan.or right.loan }

def resumed (merged : State) (v : Value) : M Value := do
  restart merged
  let loan ← v.loan.mapM (loan ·.origin)
  return {v with loan}

end VastitasKernel.Effects.Audit
