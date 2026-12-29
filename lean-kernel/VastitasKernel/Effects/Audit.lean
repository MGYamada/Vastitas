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
  modify fun s => {s with versions := s.versions.insert origin (s.versions.getD origin 0 + 1)}

private def unused (ty : Ty) (site : Span) : Diagnostic :=
  problem "E_UNUSED" s!"{ty.display} must be consumed on every path" site

def dropAllowed (ty : Ty) (site : Span) : Check Unit := do
  if ty.obligation then throw (unused ty site)

def finishScope (start : Nat) (v : Value) (site : Span) : M Unit := do
  let locals := (← get).locals
  charge (locals.size-start) site
  for i in [start:locals.size] do
    let l := locals[i]!
    unless l.spent do dropAllowed l.ty l.name.span
    if v.loan.any (·.origin == .cell l.slot) then
      throw (problem "E_BORROW" "a local string loan cannot escape its owner" site)
  valid v site
  modify fun s => {s with locals := s.locals.extract 0 start}

/-- The failure edge of ? returns immediately. No outstanding obligation
may be abandoned on that edge. -/
def propagation (ctx : Context) (v : Value) (site : Span) : M Value := do
  let .result ok err := v.ty | throw (problem "E_TYPE" "the operand of ? must be a Result" site)
  unless ctx.decl.result.failure? == some err do
    throw (problem "E_RESULT" s!"? needs a Result return with error type {err.display}" site)
  if let some ty := (← get).pending then throw (unused ty site)
  requireAt (!err.computation && !err.borrowed) site
    "match explicitly to return a loan or a computation on the failure edge" "E_RESULT"
  let locals := (← get).locals
  charge locals.size site
  for l in locals do
    unless l.spent do dropAllowed l.ty l.name.span
  return { v with ty := ok, term := .propagate v.term, loan := if ok.borrowed || ok.computation then v.loan else none }

def add (l : Local) : M Unit := do
  let locals := (← get).locals
  charge locals.size l.name.span
  if locals.any (sameName l.name ·.name) then
    throw (problem "E_DUPLICATE" s!"binding '{l.name.text}' shadows another binding" l.name.span)
  modify fun s => {s with locals := s.locals.push l}

def introduce (name : Tok) (v : Value) (mutable := false) : M (Option Nat × Term) := do
  requireAt (!v.ty.capability) name.span "capabilities cannot be copied into locals" "E_EFFECT"
  if name.text == "_" then
    dropAllowed v.ty name.span
    requireAt (!mutable) name.span "a wildcard cannot be mutable"
    return (none, v.term)
  requireAt (!mutable || v.ty == .string || v.ty.integer || v.ty == .bool || (v.ty matches .real _ | .complex _))
    name.span "only scalar variables and String destinations can be mutable" "E_TYPE"
  let slot ← fresh name.span
  add { name, slot, ty := v.ty, mutable, loan := v.loan, effects := v.effects }
  return (some slot, if mutable then .op (.box 0) #[v.term] else v.term)

def lookup (name : Tok) : M Value := do
  let l ← find name
  requireAt (!(match l.ty with | .stream _ => true | _ => false))
    name.span "use a stream only as an explicit capability argument" "E_EFFECT"
  requireAt (!(← get).reserved.contains (.cell l.slot)) name.span
    "an earlier argument holds this mutable borrow" "E_BORROW"
  let readCell := l.mutable || l.ty == .mutString
  let term := Term.localVar l.slot
  let v : Value := { ty := if l.ty == .mutString then .string else l.ty
                     term := if readCell then .op .unbox #[term] else term
                     effects := l.effects, loan := l.loan }
  valid v name.span
  if l.ty.obligation then
    modify fun s => {s with locals := s.locals.map fun x =>
      if x.slot == l.slot then { x with spent := true } else x}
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

def streamArg (ctx : Context) (e : Expr) (kind : Stream) : M Unit := do
  let name ← argumentName e
  let expected ← receiver ctx kind name.span
  let l ← find name
  requireAt (sameName l.name expected.name && l.ty == .stream kind)
    name.span s!"expected the bound io.{kind.name} parameter" "E_EFFECT"

def destination (ctx : Context) (e : Expr) (write : Bool) : M Local := do
  let name ← argumentName e
  let l ← find name
  requireAt (!(← get).reserved.contains (.cell l.slot)) name.span
    "an earlier argument holds this mutable borrow" "E_BORROW"
  let explicit := match e with | .call .. => true | _ => false
  requireAt ((l.mutable && l.ty == .string && explicit) || l.ty == .mutString) name.span "expected &mut String" "E_BORROW"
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
  modify fun s => {base with work := s.work, next := s.next, independent := s.independent}

def join (x y : State) (site : Span) : M State := do
  charge x.locals.size site
  for a in x.locals, b in y.locals do
    requireAt (a.slot == b.slot && a.spent == b.spent) site
      "all branches must transfer the same outstanding Result and StdIO values" "E_MOVE"
  let mut versions := x.versions
  for (origin, n) in y.versions do versions := versions.insert origin (max n (versions.getD origin 0))
  return { x with versions }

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
