import VastitasKernel.IndexedFunctionState

/-! The early returns of a function body. The body checker gives `operand?` the
term of a `let` with a mark: `let s = operand; value of s`. This file makes
control flow from such terms. Each marked `let` becomes a step that tests `s`
and jumps to the label of the body with the error.

A term has no jump to a label outside it, so a term with a mark inside becomes
steps and a remaining term without a mark. The steps run in the order in which
the term evaluates its parts, and a step in an arm of a conditional or in the
right operand of `&&` or `||` runs only where the program reaches it. A part
without a mark stays in the remaining term, so it runs after the steps of the
parts behind it. No program observes that, because a term of Core is pure and
total. A
condition keeps its comparisons in the branches, where the check that a loop
ends reads them.

The body checker calls `flow` for the steps of each loop before it looks for the
rank of the loop, and `complete` for the whole body. A call visits each node a
fixed number of times, so the passes visit a node inside `n` loops in the order
of `n` times. -/
namespace VastitasKernel.Indexed.FunctionSource.Compiler.EarlyReturn

/-- What runs before the rest of a term. -/
private inductive Step where
  | binding (symbol : Nat) (value : Core.Term)
  /-- Bind the operand of a `?` and return its error, if it has one. -/
  | propagate (symbol : Nat) (operand : Core.Term)
  | join (label : Nat) (parameters : List Core.Parameter) (flow : Core.Flow)

/-- A condition without a mark, with the steps of its parts. -/
private inductive Condition where
  | plain (value : Core.Term)
  | after (steps : Array Step) (value : Core.Term)
  | both (left right : Condition)
  | either (left right : Condition)
  | no (operand : Condition)

/-- The steps so far, and the symbols and labels of the body. -/
private structure Pass where
  steps : Array Step := #[]
  /-- The place of the first `?` that the pass reads. -/
  first : Option Span := none
  next : Nat

private structure Target where
  marks : Std.HashMap Nat Span
  exit : Exit

private abbrev P := ReaderT Target (StateT Pass (Except Diagnostic))

private def fresh : P Nat := modifyGet fun pass => (pass.next, { pass with next := pass.next + 1 })

private def emit (step : Step) : P Unit := modify fun pass => { pass with steps := pass.steps.push step }

private def mark? (symbol : Nat) : P (Option Span) := do
  let some place := (← read).marks[symbol]? | return none
  modify fun pass => { pass with first := pass.first.or (some place) }
  return some place

private def truth : Core.Result := ⟨.pure .bool, none⟩

/-- The steps in front of `rest`. -/
private def build (exit : Exit) (steps : Array Step) (rest : Core.Flow) : Core.Flow :=
  steps.foldr (init := rest) fun step rest => match step with
    | .binding symbol value => .letE symbol value rest
    | .join label parameters flow => .join label parameters rest flow
    | .propagate symbol operand =>
      let read := Core.Term.variable symbol operand.result
      -- A result of the type of the function is the value that it returns.
      let returned := if operand.result == exit.result then read else
        match operand.result.type with
        | .pure (.result value failure) =>
          .unary (.failure exit.value) (.unary (.failureValue value failure) read ⟨.pure failure, none⟩) exit.result
        | _ => read
      .letE symbol operand (.branch (.unary .isSuccess read truth) rest (.jump exit.label [returned]))

/-- The result of `part` with its own steps. -/
private def apart (part : P α) : P (Array Step × α) := do
  let outer := (← get).steps
  modify fun pass => { pass with steps := #[] }
  let value ← part
  let steps := (← get).steps
  modify fun pass => { pass with steps := outer }
  return (steps, value)

/-- Steps of a part, which run here. -/
private def after (part : Array Step × Core.Term) : P Core.Term := do
  modify fun pass => { pass with steps := pass.steps ++ part.1 }
  return part.2

/-- A piece in front of a body: a step where the body has one, and a part of
the term elsewhere. -/
private def before (step : Step) (whole : Core.Term → Core.Term) (body : Array Step × Core.Term) : P Core.Term := do
  if body.1.isEmpty then return whole body.2
  emit step
  after body

private def problem (message : String) : P α := do
  throw { code := "E_UNSUPPORTED", message, span := (← get).first.getD {} }

/-- The value of arms that meet: each arm jumps to a new label with it. -/
private def meeting (result : Core.Result) (flow : (Core.Term → Core.Flow) → P Core.Flow) : P Core.Term := do
  unless decide (Core.Typing.Result.Plain result) do
    problem "`?` is not available inside a conditional whose value is a geometric object; write the `?` before it"
  let label ← fresh
  let symbol ← fresh
  emit (.join label [⟨symbol, result⟩] (← flow fun value => .jump label [value]))
  return .variable symbol result

private def both (operator : BinaryOp) (left right : Condition) : Condition :=
  match left, right with
  | .plain left, .plain right => .plain (.binary operator left right truth)
  | .after steps left, .plain right => .after steps (.binary operator left right truth)
  | left, right => if operator == .and then .both left right else .either left right

/-- Go to `yes` or to `no`. Where two parts of the condition lead to one of
them, both jump to it. -/
private def choose (exit : Exit) : Condition → Core.Flow → Core.Flow → P Core.Flow
  | .plain value, yes, no => return .branch value yes no
  | .after steps value, yes, no => return build exit steps (.branch value yes no)
  | .no operand, yes, no => choose exit operand no yes
  | .both left right, yes, no => do
      let label ← fresh
      let leave := Core.Flow.jump label []
      return .join label [] no (← choose exit left (← choose exit right yes leave) leave)
  | .either left right, yes, no => do
      let label ← fresh
      let leave := Core.Flow.jump label []
      return .join label [] yes (← choose exit left leave (← choose exit right leave no))

mutual
  /-- Emit the steps of a term. The result is the remaining term, which is the
  term itself where no mark is inside. -/
  private def term : Core.Term → P Core.Term
    | .letE symbol value body => do
        let value ← term value
        if (← mark? symbol).isSome then
          emit (.propagate symbol value)
          return ← term body
        before (.binding symbol value) (.letE symbol value) (← apart (term body))
    | .region label parameters flow body => do
        let (changed, flow) ← control flow
        let rest ← apart (term body)
        if changed then
          emit (.join label parameters flow)
          return ← after rest
        before (.join label parameters flow) (.region label parameters flow) rest
    | .scope body => do
        let (steps, rest) ← apart (term body)
        if steps.isEmpty then return .scope rest
        after (steps, rest)
    | .branch test yes no result => do
        let test ← condition test
        let (first, yes) ← apart (term yes)
        let (second, no) ← apart (term no)
        match first.isEmpty && second.isEmpty, test with
        | true, .plain test => return .branch test yes no result
        | true, .after steps test => return .branch (← after (steps, test)) yes no result
        | _, _ =>
          let exit := (← read).exit
          meeting result fun leave => choose exit test (build exit first (leave yes)) (build exit second (leave no))
    | .binary .and left right result => do
        value result (both .and (← condition left) (← condition right))
    | .binary .or left right result => do
        value result (both .or (← condition left) (← condition right))
    | .binary operator left right result => return .binary operator (← term left) (← term right) result
    | .unpack witness fields package body => do
        let package ← term package
        let (steps, body) ← apart (term body)
        unless steps.isEmpty do
          problem "`?` is not available after this `unpack`; write the `unpack` before the first `?`, at the top level of the function"
        return .unpack witness fields package body
    | .unary operator operand result => return .unary operator (← term operand) result
    | .pair element first second => return .pair element (← term first) (← term second)
    | .project element first value => return .project element first (← term value)
    | .natToInt value => return .natToInt (← term value)
    | .ascribe annotation value => return .ascribe annotation (← term value)
    | .primitive declaration arguments result => return .primitive declaration (← terms arguments) result
    | .call function arguments substitution result =>
        return .call function (← terms arguments) substitution result
    | .pack application witness fields => return .pack application (← term witness) (← terms fields)
    | .finiteTag carrier tag => return .finiteTag carrier tag
    | .finiteLookup site symbols => return .finiteLookup site symbols
    | .natural value => return .natural value
    | .integer value => return .integer value
    | .boolean value => return .boolean value
    | .unit => return .unit
    | .real format bits => return .real format bits
    | .variable symbol result => return .variable symbol result

  private def terms : List Core.Term → P (List Core.Term)
    | [] => return []
    | head :: rest => return (← term head) :: (← terms rest)

  /-- The steps of a condition, each in its part. -/
  private def condition : Core.Term → P Condition
    | .binary .and left right _ => return both .and (← condition left) (← condition right)
    | .binary .or left right _ => return both .or (← condition left) (← condition right)
    | .unary .not operand result => do
        match ← condition operand with
        | .plain operand => return .plain (.unary .not operand result)
        | .after steps operand => return .after steps (.unary .not operand result)
        | operand => return .no operand
    | other => do
        let (steps, value) ← apart (term other)
        return if steps.isEmpty then .plain value else .after steps value

  /-- Control flow with its steps in place, and whether it has one. -/
  private def control : Core.Flow → P (Bool × Core.Flow)
    | .jump label arguments => do
        let (steps, arguments) ← apart (terms arguments)
        return (!steps.isEmpty, build (← read).exit steps (.jump label arguments))
    | .branch test yes no => do
        let test ← condition test
        let (first, yes) ← control yes
        let (second, no) ← control no
        return (first || second || !(test matches .plain _), ← choose (← read).exit test yes no)
    | .letE symbol value body => do
        -- An earlier pass made the early return of a marked symbol here.
        let made := (← mark? symbol).isSome
        let (steps, value) ← apart (term value)
        let (changed, body) ← control body
        return (made || !steps.isEmpty || changed, build (← read).exit steps (.letE symbol value body))
    | .join label parameters body rest => do
        let (first, rest) ← control rest
        let (second, body) ← control body
        return (first || second, .join label parameters body rest)
    | .loop label parameters initial rank body => do
        let (steps, initial) ← apart (terms initial)
        let (changed, body) ← control body
        return (!steps.isEmpty || changed, build (← read).exit steps (.loop label parameters initial rank body))

  /-- The value of a condition. -/
  private def value (result : Core.Result) (test : Condition) : P Core.Term := do
    match test with
    | .plain value => return value
    | .after steps value => after (steps, value)
    | test =>
      let exit := (← read).exit
      meeting result fun leave => choose exit test (leave (.boolean true)) (leave (.boolean false))
end

/-- The region of the rest of the body, which the first step begins. Each early
return and the end of the body jump to its label. -/
private def enter (rest : P Core.Term) : P Core.Term := do
  let (steps, value) ← apart rest
  if steps.isEmpty then return value
  let exit := (← read).exit
  let symbol ← fresh
  return .region exit.label [⟨symbol, exit.result⟩] (build exit steps (.jump exit.label [value]))
    (.variable symbol exit.result)

/-- The body of a function. What runs before the first step stays in front of
the region, so it can create geometric objects and open packages. -/
private def whole : Core.Term → P Core.Term
  | .scope body => return .scope (← whole body)
  | .letE symbol value body => do
      let part ← apart (term value)
      if (← mark? symbol).isSome then
        return ← enter do
          emit (.propagate symbol (← after part))
          term body
      if part.1.isEmpty then return .letE symbol part.2 (← whole body)
      enter do
        emit (.binding symbol (← after part))
        term body
  | .region label parameters flow body => do
      let (changed, flow) ← control flow
      if !changed then return .region label parameters flow (← whole body)
      enter do
        emit (.join label parameters flow)
        term body
  | .unpack witness fields package body => do
      let part ← apart (term package)
      if part.1.isEmpty then return .unpack witness fields part.2 (← whole body)
      enter do term (.unpack witness fields (← after part) body)
  | other => enter (term other)

/-- Does the control flow of a body create a geometric object? -/
private def allocates (declarations : Core.Declarations) : Core.Term → Bool
  | .scope body | .letE _ _ body | .unpack _ _ _ body => allocates declarations body
  | .region _ _ flow body => !(Core.Typing.flowSerials declarations flow).isEmpty || allocates declarations body
  | _ => false

/-- Run a pass where the function has a `?`. The result has the place of the
first one that the pass reads. -/
private def run (input : Input) (unchanged : α) (pass : P α) : M (α × Option Span) := do
  let state ← get
  let some exit := input.returns | return (unchanged, none)
  if state.propagated.isEmpty then return (unchanged, none)
  match (pass.run ⟨state.propagated, exit⟩).run { next := state.body.nextSymbol } with
  | .error diagnostic => error diagnostic.span diagnostic.code diagnostic.message
  | .ok (value, pass) =>
    if pass.first.isNone then return (unchanged, none)
    modify fun state => { state with body := { state.body with nextSymbol := pass.next } }
    return (value, pass.first)

/-- Control flow with the early returns of its terms. -/
def flow (input : Input) (steps : Core.Flow) : M Core.Flow :=
  return (← run input steps (return (← control steps).2)).1

/-- The body of a function with its early returns. A body without a `?` stays
as it is. -/
def complete (input : Input) (body : Core.Term) : M Core.Term := do
  let (body, some place) ← run input body (whole body) | return body
  if allocates input.body.declarations body then
    error place "E_UNSUPPORTED" "a function cannot create or unpack geometric objects after a `?`; write these steps before it"
  return body

end VastitasKernel.Indexed.FunctionSource.Compiler.EarlyReturn
