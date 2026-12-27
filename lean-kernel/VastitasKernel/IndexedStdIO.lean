import VastitasKernel.IndexedFunctionBodies
import VastitasKernel.EnvelopeProtocol

/-! Elaboration of closed standard IO computations. The host is the sole
runner. Each application gets fresh symbols in the callee's defining scope.
Ordinary calls, including calls made by a callback, still go through the
ordinary specialization worklist. -/
namespace VastitasKernel.Indexed.FunctionSource.Compiler
namespace StdIO

private def Effects.union (a b : Effects) : Effects := ⟨a.out || b.out, a.err || b.err⟩

private def declaredEffects (plan : ActionPlan) (inferred : Effects) : Effects :=
  match plan.effects with
  | some names => ⟨names.contains "stdout", names.contains "stderr"⟩
  | none => inferred

private def checkEffects (input : Input) (p : Prepared) (e : Effects) : M Unit := do
  let f := p.definition.function
  if !f.entry.computation then return
  if let some names := f.plan.effects then
    if (e.out && !names.contains "stdout") || (e.err && !names.contains "stderr") then
      error f.span "E_EFFECT" "the returned computation exceeds its declared result effects"
  else if (e.out || e.err) && f.isPublic && input.entry != some p.definition.id &&
      input.source.root != flatPackageId.source then
    error f.span "E_EFFECT" "declare the effects of a public StdIO result with !{result(...)}"

/-- Resolve through the same package index as an ordinary call. No guessed
definition ID or data signature can turn a function into a continuation. -/
private def select (input : Input) (scope : Namespace.Scope) (path : Source.Path)
    (callback : Bool) (arity : Nat) : M Prepared := do
  let target ← body (Source.Bodies.lookupPath input.body.index scope path)
  checkOperatorOwner path target.owner
  let id ← resolveNamedId input scope path target
  let p ← prepared input id path.span
  let f := p.definition.function
  if input.entry == some id then error path.span "E_MAIN" "only the host can run the entry point"
  if p.definition.isLambda || !input.executable p.definition || !f.finiteBinders.isEmpty then
    error path.span "E_TYPE" "expected a concrete named function"
  if callback == f.entry.computation then
    if callback then error path.span "E_TYPE" "StdIO::from_fn expects a data result, not another computation"
    error path.span "E_TYPE" "expected a function returning StdIO"
  unless f.result.ioData && f.params.all (·.type.ioData) do
    error path.span "E_TYPE" "a StdIO stage requires scalar or pair data"
  unless f.params.length == arity do
    error path.span "E_ARITY" s!"expected a StdIO stage with {arity} data argument(s)"
  return p

private def checkedBlock (input : Input) (p : Prepared) (ctx : Context)
    (b : Block) (expected : Core.DataType) (streams : Bool := false) : M Core.Term := do
  let value ← block Limits.bodyChecking { input with tail := true, prints := streams }
    p.definition.bodyScope ctx b (some expected)
  let .mk _ last _ := b
  let term ← data value last.span
  body (Source.Bodies.expect input.body (some expected) term last.span)

/-- Make the previous value available only under the formal parameter.
Binding it to a fresh symbol keeps effects even when the parameter is
unused and evaluates a repeated reference just once. -/
private def transfer (input : Input) (p : Prepared) (value : Option Core.Term)
    (span : Span) (run : Context → M (Core.Term × Effects)) : M (Core.Term × Effects) := do
  match value, p.context with
  | none, [] => run []
  | some v, [formal] =>
    let arg ← body (Source.Bodies.expect input.body (some formal.parameter.result.type) v span)
    let symbol ← fresh
    let localBinding := { formal with parameter := ⟨symbol, arg.result⟩ }
    let (term, e) ← run [{ source := localBinding, access := .parameter }]
    return (.letE symbol arg term, e)
  | _, _ => error span "E_ARITY" "wrong number of standard IO arguments"

private def charge (p : Prepared) : M Unit := do
  let f := p.definition.function
  let state ← get
  if state.expandedActions ≥ Limits.specializations then
    error f.span "E_LIMIT" s!"StdIO expansion exceeds {Limits.specializations} stages"
  let work ← result (WorkBudget.charge state.elaborationWork (WorkBudget.function f) f.span)
  modify fun s => { s with elaborationWork := work, expandedActions := s.expandedActions + 1 }

/-- A closed inline callback has no data parameter of its own. Neither
a free occurrence nor a new binding can use its builder's parameter. -/
private def checkClosed (f : Function) : M Unit := do
  let [param] := f.params | return
  for (name, site) in blockBindings f.body do
    if name == param.name then error site "E_SHADOW" "an inline callback shadows an enclosing parameter"
  for path in freeBlock [] f.body do
    if path.path == [param.name] then
      error path.span "E_CAPTURE" "a StdIO callback cannot capture a value; pass it to a named callback"

/-- The argument of a named seed is evaluated in the caller's block.
The stream borrow begins only in the target. -/
private def seedArgument (input : Input) (p : Prepared) (ctx : Context)
    (target : Prepared) (args : List Expr) : M (Option Core.Term × Option Core.Term) := do
  let .mk statements _ span := p.definition.function.body
  match args, target.parameters with
  | [], [] =>
    if statements.isEmpty then return (none, none)
    let pre ← checkedBlock input p ctx (.mk statements (.unit span) span) (.pure .unit)
    return (some pre, none)
  | [arg], [param] =>
    let term ← checkedBlock input p ctx (.mk statements arg span) param.result.type
    return (none, some term)
  | _, _ => error span "E_ARITY" "expected at most one StdIO argument"

private def applyStage (input : Input) (live : Bool) (p : Prepared) (value : Option Core.Term)
    (span : Span) (expand : Context → M (Core.Term × Effects)) : M (Core.Term × Effects) := do
  let f := p.definition.function
  -- Only the host needs unique output symbols. Checking each builder
  -- independently by expanding its entire suffix would take quadratic
  -- work for a linear chain. Share checked callees via the worklist.
  if !live || f.entry == .direct || (f.entry == .pure && f.plan.groups.isEmpty) then
    let args ← match value, p.parameters with
      | none, [] => pure []
      | some term, [param] => do
        let arg ← body (Source.Bodies.expect input.body (some param.result.type) term span)
        pure [Value.mk arg none none]
      | _, _ => error span "E_ARITY" "wrong number of StdIO arguments"
    let result ← emitCall input p.definition.id [] args [] span
    let term ← data result span
    if f.entry == .direct then return (term, {})
    let some effects := (← get).actionEffects[p.definition.id]?
      | error span "E_INTERNAL_FUNCTION" "missing contract of a checked StdIO instance"
    return (term, effects)
  charge p
  transfer input p value span expand

private def elaborate (input : Input) (live : Bool) :
    Nat → List Nat → Prepared → Context → M (Core.Term × Effects)
  | 0, _, p, _ => error p.definition.function.span "E_LIMIT" "StdIO composition is too deep"
  | fuel + 1, stack, p, ctx => do
    let f := p.definition.function
    let scope := p.definition.bodyScope
    let id := p.definition.id
    if stack.contains id then error f.span "E_RECURSION" "recursive StdIO composition is not supported"
    let stack := id :: stack
    -- The right identity still consumes its input. It needs no machine
    -- call and leaves the result type and effects of the input intact.
    let paths := f.plan.steps.filter fun k => k.path != ["pure"] && k.path != ["StdIO", "pure"]
    let steps ← paths.mapM fun path => do
      let next ← select input scope path false 1
      return (next, path.span)
    let hint := (steps.head?.bind fun step => step.1.parameters.head?.map (·.result.type)).getD p.result
    let (seed, ports) ← match f.entry with
      | .direct => error f.span "E_TYPE" "expected a computation"
      | .pure => do
        let term ← checkedBlock input p ctx f.body hint
        pure (term, ({} : Effects))
      | .fromFn out err | .callback out err => do
        let inlineFn := f.entry matches .fromFn ..
        if inlineFn then checkClosed f
        let term ← checkedBlock input p (if inlineFn then [] else ctx) f.body
          (if inlineFn then .pure (f.plan.callbackResult.getD .int) else p.result) true
        modify fun s => { s with streamBlocks := ⟨p.definition.owner, live, term⟩ :: s.streamBlocks }
        pure (term, ⟨out.isSome, err.isSome⟩)
      | .named | .factory => do
        let .mk _ (.call path args span) _ := f.body | error f.span "E_TYPE" "missing action target"
        let target ← select input scope path (f.entry == .named) args.length
        let (pre, value) ← seedArgument input p ctx target args
        let (term, effects) ← applyStage input live target value span
          (elaborate input live fuel stack target)
        match pre with
        | some before => pure (.letE (← fresh) before term, effects)
        | none => pure (term, effects)
    let mut current := seed
    let mut effects := ports
    for (next, site) in steps do
      let (term, more) ← applyStage input live next (some current) site (elaborate input live fuel stack next)
      current := term
      effects := effects.union more
    checkEffects input p effects
    let term ← body (Source.Bodies.expect input.body (some p.result) current f.span)
    return (term, declaredEffects f.plan effects)

/-- A saved computation shares the enclosing scope with the preceding
data statements. Inner callback locals are in their own function. -/
private def checkBindings (input : Input) (p : Prepared) (ctx : Context) : M Unit := do
  let f := p.definition.function
  match f.entry with
  | .fromFn out err | .callback out err =>
    for name in [out, err].filterMap id do
      body (Source.Bodies.bindName input.body p.definition.bodyScope ctx.data name f.span)
  | _ => pure ()
  if f.plan.groups.isEmpty then return
  let mut locals : Std.HashSet String := {}
  unless f.entry matches .fromFn .. do
    let .mk statements _ _ := f.body
    for stmt in statements do
      match stmt with
      | .letE name .. | .mutE name .. => locals := locals.insert name
      | .unpack _ witness fields _ =>
        locals := locals.insert witness
        for name in fields do locals := locals.insert name
      | _ => pure ()
  for group in f.plan.groups do
    if let some name := group.save then
      body (Source.Bodies.bindName input.body p.definition.bodyScope ctx.data name f.span)
      if locals.contains name then error f.span "E_DUPLICATE" s!"binding '{name}' is already in scope"
      locals := locals.insert name

def compile (input : Input) (p : Prepared) (ctx : Context) : M Value := do
  checkBindings input p ctx
  let (term, effects) ← elaborate input (input.entry == some p.definition.id) Limits.sourceNesting [] p ctx
  modify fun s => { s with actionEffects := s.actionEffects.insert p.definition.id effects }
  return ⟨term, none, none⟩

end StdIO
end VastitasKernel.Indexed.FunctionSource.Compiler
