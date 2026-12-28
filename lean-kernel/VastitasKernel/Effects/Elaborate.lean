import VastitasKernel.Effects.Values

set_option autoImplicit false

namespace VastitasKernel.Effects.Audit

private def block (infer : Infer) (site : Span) (items : Array (Option Binder × Expr))
    (tail : Expr) (expected : Option Ty) : M Value := do
  let base := (← get).locals.size
  let mut terms := #[]
  for (item, rhs) in items do
    let v ← infer rhs (item.bind (·.annotation))
    match item with
    | some b => terms := terms.push (← introduce b.name v b.mutable)
    | none =>
      requireAt (v.ty == .unit) rhs.head.span "only Unit is a statement; use let _ = for ordinary values" "E_STATEMENT"
      terms := terms.push (none, v.term)
  let v ← infer tail expected
  finishScope base v site
  return { v with term := .block terms v.term }

private def cases (infer : Infer) (site : Span) (scrutinee : Value) (arms : Array (Pattern × Expr))
    (expected : Option Ty) : M Value := do
  let base ← get
  let mut result : Option (State × Value) := none
  let mut coverage := Coverage.empty
  let mut terms := #[]
  for (pat, body) in arms do
    restart base
    let found ← pat.elaborate scrutinee.ty
    coverage ← coverage.insert body.head.span found.tags scrutinee.ty
    let mut slot := none
    if let some (name, ty) := found.var then
      let id ← fresh name.span
      slot := some id
      let loan := if ty.borrowed || ty.computation then scrutinee.loan else none
      add { name, slot := id, ty, loan, effects := if ty.computation then scrutinee.effects else {} }
    let hint := expected.or (result.map (·.2.ty))
    let branch ← infer body hint
    finishScope base.locals.size branch body.head.span
    terms := terms.push (Alternative.mk found.tags slot, branch.term)
    match result with
    | none => result := some (← get, branch)
    | some (prior, v) =>
      result := some (← join prior (← get) body.head.span, ← mergeValue v branch body.head.span)
  let some (state, v) := result | throw (problem "E_MATCH" "empty match" site)
  requireAt coverage.full site "nonexhaustive match" "E_MATCH"
  resumed state {v with term := .cases scrutinee.term terms}

private def choose (infer : Infer) (t : Tok) (args : Array Expr) (expected : Option Ty) : M Value := do
  let short := t.text != "if"
  arity args (if short then 2 else 3) t
  let condition ← infer args[0]! (some .bool)
  let yes := { t with text := "true" }
  let no := { t with text := "false" }
  let left := if t.text == "||" then Expr.atom yes else args[1]!
  let right := if t.text == "&&" then Expr.atom no else if short then args[1]! else args[2]!
  cases infer t.span condition #[(.alt yes none, left), (.alt no none, right)]
    (if short then some .bool else expected)

/-- The two monad::error combinators are ordinary exhaustive case splits.
The recovery function receives only the error payload. -/
private def recover (ctx : Context) (infer : Infer) (t : Tok) (args : Array Expr) (expected : Option Ty) :
    M Value := do
  arity args 2 t
  let v ← infer args[0]! none
  let .result ty err := v.ty | throw (problem "E_TYPE" "expected a Result" t.span)
  let unwrap := t.text == "unwrap_or"
  let result := if unwrap then ty else v.ty
  expect result expected t.span
  let yes := { t with text := "Ok" }
  let no := { t with text := "Err" }
  let x := { t with text := "__vastitas_value" }
  let e := { t with text := "__vastitas_error" }
  let ok := if unwrap then Expr.atom x else .call yes #[.atom x]
  let fallback ← if unwrap then pure args[1]! else do
    let handler := args[1]!.head
    let some n := handler.callee | throw (problem "E_FUNCTION" "expected a recovery function" handler.span)
    let (decl, _) ← signature ctx n handler.span
    requireAt (decl.params.size == 1 && decl.params[0]!.ty == err && decl.result == result)
      handler.span "expected a function from the error to the same Result" "E_FUNCTION"
    pure (Expr.call handler #[.atom e])
  let binding := if unwrap then {e with text := "_"} else e
  cases infer t.span v #[(.alt yes (some (.var x)), ok), (.alt no (some (.var binding)), fallback)] result

private def application (ctx : Context) (infer : Infer) (t : Tok) (args : Array Expr) (types : Array Ty)
    (expected : Option Ty) : M Value := do
  requireAt (types.isEmpty || (t.callee.isNone && ["read", "read_vec"].contains t.text))
    t.span "unexpected type arguments" "E_TYPE"
  if let some i := t.callee then return ← call ctx infer t.span i args
  match t.text with
  | "if" | "||" | "&&" => choose infer t args expected
  | "recover" | "unwrap_or" => recover ctx infer t args expected
  | "?" =>
    arity args 1 t
    let hint := match expected, ctx.decl.result.failure? with
      | some ty, some err => some (.result ty err)
      | _, _ => none
    propagation ctx (← infer args[0]! hint) t.span
  | _ =>
    if let some v ← io ctx infer t args types expected then return v
    operation ctx infer t args expected

/-- A range may take no iterations, or repeat. Both edges must retain the
same linear values. A previously borrowed token cannot be used on the
next iteration after its owner has been changed. -/
private def loopEdge (base : State) (site : Span) : M Unit := do
  let current ← get
  discard (join base current site)
  for l in base.locals do
    if let some held := l.loan then
      if !l.spent && base.versions.getD held.origin 0 != current.versions.getD held.origin 0 then
        throw (problem "E_BORROW" "a loop cannot invalidate an outer loan" site)

private def leave (ctx : Context) (t : Tok) : M Value := do
  let some base := ctx.loopEntry | throw (problem "E_LOOP" "loop transfer outside a loop" t.span)
  if let some ty := (← get).pending then dropAllowed ty t.span
  loopEdge base t.span
  let locals := (← get).locals
  charge (locals.size - base.locals.size) t.span
  for i in [base.locals.size:locals.size] do
    let l := locals[i]!
    unless l.spent do dropAllowed l.ty l.name.span
  return value .unit (.leave (t.text == "@continue"))

private def range (go : Infer) (body : State → Infer) (t : Tok) (args : Array Expr) : M Value := do
  let name := args[0]!.head
  let low ← go args[1]! none
  requireAt (low.ty == .int || low.ty == .nat) t.span "a range needs Int or Nat bounds" "E_TYPE"
  let high ← go args[2]! low.ty
  let base ← get
  let slot ← fresh name.span
  if name.text != "_" then add {name, slot, ty := low.ty}
  let v ← body base args[3]! (some .unit)
  finishScope base.locals.size v t.span
  loopEdge base t.span
  return value .unit (.range slot (low.ty == .nat) (t.text == "@rangeClosed") low.term high.term v.term)

def infer (ctx : Context) : Nat → Infer
  | 0, expr, _ => throw (problem "E_LIMIT" "type checking depth exceeded" expr.head.span)
  | fuel+1, expr, expected => do
    let go := infer ctx fuel
    charge 1 expr.head.span
    let v ← match expr with
      | .atom t => atom t expected
      | .call t args types =>
        match t.text with
        | "@float" => infer {ctx with native := true} fuel args[0]! expected
        | "@range" | "@rangeClosed" => range go (fun base => infer {ctx with loopEntry := some base} fuel) t args
        | "@break" | "@continue" => leave ctx t
        | _ => application ctx go t args types expected
      | .line t pieces args => output ctx go t pieces args
      | .callback t .. => throw (problem "E_FUNCTION" "unresolved callback" t.span)
      | .invoke t _ => throw (problem "E_MACRO" "unexpanded invocation" t.span)
      | .block t items tail => block go t.span items tail expected
      | .cases t value arms => do cases go t.span (← go value none) arms expected
    expect v.ty expected expr.head.span
    return v

private def procedure (ctx : Context) : M Procedure := do
  let f := ctx.decl
  let mut slots := #[]
  for p in f.params do
    let slot ← fresh p.name.span
    let held ← if p.ty.borrowed then some <$> loan (.parameter slot) else pure none
    let effects := if p.ty.computation then EffectBound.parameter slot else {}
    add { name := p.name, slot, ty := p.ty, loan := held, effects }
    if !p.ty.capability || p.ty == .mutString then slots := slots.push slot
  let v ← infer ctx maxDepth f.body (some f.result)
  finishScope 0 v f.name.span
  let effects := f.contract.result.getD v.effects
  requireAt (effects.covers v.effects) f.name.span "returned StdIO exceeds its result effect contract" "E_EFFECT"
  let origin := v.loan.map (·.origin)
  if let some written := f.contract.borrow then
    if let some actual := origin then
      let matchesContract := match actual with
        | .stdin => (written == "stdin" && f.result.computation) ||
            f.params.any (fun p => p.name.text == written && p.ty == .stream .input)
        | .parameter i => f.params[i]?.any (·.name.text == written)
        | .cell _ => false
      requireAt matchesContract f.name.span "borrow origin differs from the published contract" "E_BORROW"
  return ⟨slots, v.term, effects, origin, (← get).independent, (← get).work, f.name.span⟩

def elaborate (program : Program) (requireMain : Bool) : Check Module := do
  let mut prior := Array.replicate program.bodies.size none
  let mut cost := 0
  for i in program.order do
    let ctx : Context := {decl := program.bodies[i]!.decl, program, prior}
    let (proc, _) ← (procedure ctx).run {}
    cost := cost + proc.cost
    requireAt (cost ≤ Limits.elaborationWork) proc.span "program checking work exceeded" "E_LIMIT"
    prior := prior.set! i (some proc)
  requireAt (prior.all (·.isSome)) {} "missing procedure audit" "E_FUNCTION"
  if requireMain && program.main.isNone then throw (problem "E_MAIN" "missing main function")
  let delayed := program.main.any (fun i => program.bodies[i]!.decl.result == .action .int)
  return ⟨prior.filterMap id, program.main, delayed⟩

end VastitasKernel.Effects.Audit

namespace VastitasKernel.ResourceSource.Wire

def elaborateEffects (project : Effects.Project) (requireMain : Bool) : Effects.Check Effects.Module := do
  Effects.Audit.elaborate (← Effects.Expand.program project) requireMain

structure CheckedEffects (j : Lean.Json) (requireMain : Bool) where
  source : SurfaceChecked j
  admitted : checkSurface j = .ok source
  module : Effects.Module
  elaborated : elaborateEffects source.input.project requireMain = .ok module

def checkEffects (j : Lean.Json) (requireMain : Bool) : Effects.Check (CheckedEffects j requireMain) :=
  match h : checkSurface j with
  | .error e => .error e
  | .ok source =>
    match k : elaborateEffects source.input.project requireMain with
    | .error e => .error e
    | .ok m => .ok ⟨source, h, m, k⟩

/-- For an ordinary entry the source certificate reads every physical
byte, including the original dependency bodies. Only the redundant token
rows are absent in its decoder input. The emitter separately consumes the
checked header projection. This witness keeps those two inputs distinct. -/
structure DependencySource (j : Lean.Json) where
  checked : CheckedEffects j false
  ordinary : checked.source.input.entry = false
  wire : Lean.Json
  original : without j "effects" = .ok wire
  raw : Program
  decoded : program wire = .ok raw

def dependencySource {j : Lean.Json} (checked : CheckedEffects j false) :
    Effects.Check (DependencySource j) := do
  if h : checked.source.input.entry = false then
    match stripped : without j "effects" with
    | .error msg => throw {code := "E_PROTOCOL", message := msg}
    | .ok wire =>
      match parsed : program wire with
      | .ok raw => return ⟨checked, h, wire, stripped, raw, parsed⟩
      | .error msg => throw {code := "E_UNSUPPORTED", message :=
          "the original dependency sources are outside the certified fragment: " ++ msg}
  else throw {code := "E_UNSUPPORTED", message := "cannot certify an effect entry as an indexed entry"}

end VastitasKernel.ResourceSource.Wire
