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
      requireAt (v.ty == .unit || v.ty == .optionsRef) rhs.head.span "only Unit is a statement; use let _ = for ordinary values" "E_STATEMENT"
      terms := terms.push (none, v.term)
  let v ← infer tail expected
  finishScope base v site
  return { v with term := .block terms v.term }

private def cases (infer : Infer) (site : Span) (scrutinee : Value) (arms : Array (Pattern × Expr))
    (expected : Option Ty) : M Value := do
  let base ← get
  let mut result : Option (State × Value) := none
  let mut coverage := Coverage.empty
  -- An owner bound by a wildcard needs an outer cell too. Nested
  -- patterns use the innermost constructor itself as the move cell.
  let outer := scrutinee.ty.ownsFile && arms.any (fun (p,_) => p matches .var _)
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
    let tags := if outer then 0 :: found.tags else found.tags
    let owner := found.var.any (·.2.ownsFile)
    terms := terms.push (Alternative.mk tags slot owner, branch.term)
    match result with
    | none => result := some (← get, branch)
    | some (prior, v) =>
      result := some (← join prior (← get) body.head.span, ← mergeValue v branch body.head.span)
  let some (state, v) := result | throw (problem "E_MATCH" "empty match" site)
  requireAt coverage.full site "nonexhaustive match" "E_MATCH"
  let term := if outer then Term.op (.box 0) #[scrutinee.term] else scrutinee.term
  resumed state {v with term := .cases term terms}

/-- The result of a branch as the ordinary checker reads it: the last
expression of its block, and no block or conditional nested in it. -/
private def literalBranch : Expr → Bool
  | .block _ _ tail => literalLike maxDepth false tail
  | _ => false

private def choose (infer : Infer) (t : Tok) (args : Array Expr) (expected : Option Ty) : M Value := do
  let short := t.text != "if"
  arity args (if short then 2 else 3) t
  let condition ← infer args[0]! (some .bool)
  let yes := { t with text := "true" }
  let no := { t with text := "false" }
  let left := if t.text == "||" then Expr.atom yes else args[1]!
  let right := if t.text == "&&" then Expr.atom no else if short then args[1]! else args[2]!
  let arms := #[(Pattern.alt yes none, left), (Pattern.alt no none, right)]
  -- As for the operands of an operator, a first branch whose result is a
  -- literal expression takes its type from the other branch. The arms
  -- exclude each other, so the order of checking changes no state.
  let fromElse := !short && expected.isNone && literalBranch left && !literalBranch right
  cases infer t.span condition (if fromElse then arms.reverse else arms)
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

/-- Only a constructor needs a result hint to type its missing side.
A known Result keeps its own error type until propagation. Conditional
and match expressions infer the subsequent arms from the first one. -/
private def needsResultHint : Nat → Expr → Bool
  | 0, _ => false
  | n+1, .block _ _ body => needsResultHint n body
  | n+1, .cases _ _ arms => arms[0]?.any fun arm => needsResultHint n arm.2
  | n+1, .call t args _ =>
    if t.text == "if" then args[1]?.any (needsResultHint n)
    else t.text == "Ok" || t.text == "Err"
  | _, _ => false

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
    let hint := if needsResultHint maxDepth args[0]! then hint else none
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
  for l in base.locals, after in current.locals do
    -- Only a use inside the loop can observe an invalid loan on its
    -- next iteration. A later use outside still checks the merged version.
    if current.loanUses.getD l.slot 0 ≤ base.work then continue
    if l.ty == .mutBytes && currentLoan current after then continue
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
  -- As for the operands of an operator, only a literal bound takes its type
  -- from the bound on the right. The run evaluates both in source order.
  let (low, high) ← if literalLike maxDepth false args[1]! && !literalLike maxDepth false args[2]! then do
      let high ← go args[2]! none
      pure (← go args[1]! high.ty, high)
    else do
      let low ← go args[1]! none
      pure (low, ← go args[2]! low.ty)
  requireAt (low.ty == .int || low.ty == .nat) t.span "a range needs Int or Nat bounds" "E_TYPE"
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
      | .atom t => do
        if expected == some .bytes && identifier t.text && !t.literal && t.text != "None" then
          if (← find t).ty == .mutBytes then return ← lookup t false
        atom t expected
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
    if expected == some .bytes && v.ty == .mutBytes then return {v with ty := .bytes}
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
    unless p.ty matches .stream _ do slots := slots.push slot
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
  let boxed := f.params.size == 1 && f.params[0]!.ty.ownsFile
  return ⟨slots, boxed, v.term, effects, origin, (← get).independent, (← get).work, f.name.span⟩

/-- A function of an ordinary module is one call of the code that the ordinary
emitter made. The procedure converts the arguments and the result. -/
private def external (f : Function) (index : Nat) : Check (Procedure × External) := do
  let bad := problem "E_INTERNAL" "an ordinary function has a type that cannot cross" f.name.span
  let some params := f.params.mapM (Passing.ofTy ·.ty) | throw bad
  let some result := Passing.ofTy f.result | throw bad
  let slots := Array.range f.params.size
  return ({ params := slots, boxedContinuation := false, body := .op (.external index) (slots.map .localVar),
            effects := {}, origin := none, independent := {}, cost := 1, span := f.name.span },
    ⟨f.name.scope.owner, f.home.getD f.name.scope.path, f.name.text, params, result⟩)

def elaborate (program : Program) (requireMain : Bool) : Check Module := do
  let mut prior := Array.replicate program.bodies.size none
  let mut cost := 0
  let mut externals := #[]
  for i in program.order do
    if program.bodies[i]!.decl.external then
      let (proc, callee) ← external program.bodies[i]!.decl externals.size
      externals := externals.push callee
      prior := prior.set! i (some proc)
      continue
    let ctx : Context := {decl := program.bodies[i]!.decl, program, prior}
    let (proc, _) ← (procedure ctx).run {}
    cost := cost + proc.cost
    requireAt (cost ≤ Limits.elaborationWork) proc.span "program checking work exceeded" "E_LIMIT"
    prior := prior.set! i (some proc)
  for body in program.bodies, proc in prior do
    requireAt (proc.isSome == body.used) {} "missing procedure audit" "E_FUNCTION"
  if requireMain && program.main.isNone then throw (problem "E_MAIN" "missing main function")
  let delayed := program.main.any (fun i => program.bodies[i]!.decl.result == .action .int)
  return ⟨prior, program.main, delayed, externals⟩

end VastitasKernel.Effects.Audit

namespace VastitasKernel.ResourceSource.Wire

def elaborateEffects (project : Effects.Project) (requireMain : Bool) : Effects.Check Effects.Module := do
  Effects.Audit.elaborate (← Effects.Expand.program project) requireMain

end VastitasKernel.ResourceSource.Wire
