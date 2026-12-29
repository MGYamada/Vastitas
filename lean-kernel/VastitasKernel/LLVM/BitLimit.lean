import VastitasKernel.LLVM.WorkLimit
import VastitasKernel.LLVM.FiniteCost
import VastitasKernel.IndexedObservation
import VastitasKernel.IndexedFunctionSource

set_option autoImplicit false

/-! Presentation only: the source place where a closed exact entry first
computes an integer above `ExactFlow.maxBits` or runs out of
`ExactFlow.maxWork`, and the call that expands to the most Core work. The boxed
evaluator decides the refusal; it sees slots without source places. This trace
runs the checked Core of the same entry, where one `letE` or `unpack` stands for
each statement of a function body. A trace that finds nothing leaves the
diagnostic without a place. -/
namespace VastitasKernel.LLVM.BitLimit
open Indexed Indexed.Core Indexed.Core.Semantics WorkLimit

/-- A position of an activation: a top-level statement of the function with
this Core symbol, or its result expression. -/
structure Frame where
  function : Nat
  statement : Option Nat

inductive Stop where
  | invalid
  /-- The length of the integer, and the frames from the innermost outwards. -/
  | exceeded (bits : Nat) (frames : List Frame)
  /-- The frames of the event that the trace looks for. -/
  | reached (frames : List Frame)

/-- What the trace has run. -/
private structure Progress where
  calls : Nat := 0
  /-- The open activations. The entry is the only one at depth one. -/
  depth : Nat := 0
  /-- How often a loop of the entry itself began again. -/
  repeats : Nat := 0
  /-- Bound all repeated paths, including loops inside callees. -/
  iterations : Nat := 0
  primitiveWork : Nat := 0

private abbrev Trace := StateT Progress (Except Stop)

/-- What a trace looks for. -/
inductive Event where
  | call (call : Call)
  /-- The repeat of that number among those of the loops of the entry itself. -/
  | «repeat» (number : Nat)

private def bounded (v : Value) : Trace Value :=
  let bits := match v with
    | .natural n => n.log2 + 1
    | .integer n => n.natAbs.log2 + 1
    | _ => 0
  if bits ≤ ExactFlow.maxBits then return v else throw (.exceeded bits [])

private def known {α : Type} : Option α → Trace α
  | some v => return v
  | none => throw .invalid

private def within {α : Type} (function : Nat) (statement : Option Nat) (part : Trace α) : Trace α :=
  tryCatch part fun
    | .exceeded bits frames => throw (.exceeded bits (frames ++ [⟨function, statement⟩]))
    | .reached frames => throw (.reached (frames ++ [⟨function, statement⟩]))
    | .invalid => throw .invalid

/-- Count a call, and stop at the one that the trace looks for. -/
private def start (wanted : Option Event) (id : Nat) : Trace Unit := do
  modify fun progress => { progress with calls := progress.calls + 1 }
  if let some (.call call) := wanted then
    if call.number == (← get).calls then throw (if call.function == id then .reached [] else .invalid)

/-- Count a repeat of a loop of the entry, and stop at the one that the trace
looks for. -/
private def again (wanted : Option Event) : Trace Unit := do
  if (← get).iterations ≥ ExactFlow.maxWork then throw .invalid
  modify fun p => { p with iterations := p.iterations + 1 }
  if (← get).depth == 1 then
    modify fun progress => { progress with repeats := progress.repeats + 1 }
    if let some (.repeat number) := wanted then
      if number == (← get).repeats then throw (.reached [])

/-- `Semantics.iterate` with a check of each computed integer. -/
private def iterate (wanted : Option Event) (step : Values → Trace Exit) (label : Nat)
    (parameters : List Core.Parameter) (values : Values) :
    Nat → List Value → Trace Exit
  | 0, _ => throw .invalid
  | fuel + 1, state => do
    let exit ← step (← known (bindParameters values parameters state))
    if exit.label = label then
      again wanted
      iterate wanted step label parameters values fuel exit.values
    else return exit

/-- `Semantics.execFlow` with a check of each computed integer. -/
private def flow (wanted : Option Event) (run : Values → Core.Term → Trace Value) :
    Nat → Values → Core.Flow → Trace Exit
  | 0, _, _ => throw .invalid
  | fuel + 1, values, node => match node with
    | .jump label arguments => return ⟨label, ← arguments.mapM (run values)⟩
    | .branch condition yes no => do
      let .boolean choice ← run values condition | throw .invalid
      flow wanted run fuel values (if choice then yes else no)
    | .letE symbol value body => do flow wanted run fuel (bindValue values symbol (← run values value)) body
    | .join label parameters body rest => do
      let exit ← flow wanted run fuel values rest
      if exit.label = label then flow wanted run fuel (← known (bindParameters values parameters exit.values)) body
      else return exit
    | .loop label parameters initial _ body => do
      iterate wanted (fun values => flow wanted run fuel values body) label parameters values fuel (← initial.mapM (run values))

/-- `count` statements of a function body, and the term after them. -/
private def body (wanted : Option Event) (run : Values → Core.Term → Trace Value) (fuel function : Nat) :
    Nat → Nat → Values → Core.Term → Trace Value
  | count + 1, i, values, .letE symbol value rest => do
    let value ← within function (some i) (run values value)
    body wanted run fuel function count (i+1) (bindValue values symbol value) rest
  | count + 1, i, values, .unpack witness fields package rest => do
    let .package object members ← within function (some i) (run values package) | throw .invalid
    let opened ← known (bindFields (bindValue values witness (.object object)) fields members)
    body wanted run fuel function count (i+1) opened rest
  | count + 1, i, values, .region _ parameters control rest => do
    let exit ← within function (some i) (flow wanted run fuel values control)
    body wanted run fuel function count (i+1) (← known (bindParameters values parameters exit.values)) rest
  | _, _, values, rest => within function none (run values rest)

/-- `Semantics.eval` with a check of each computed integer. Count calls even
inside the arguments of primitives and packages. The order must match the
model's, or a loop can lose one or more calls on each iteration. -/
private def run (m : Core.Module) (functions : Std.HashMap Nat Core.Function) (statements : Std.HashMap Nat Nat)
    (wanted : Option Event) :
    Nat → Values → Core.Term → Trace Value
  | 0, _, _ => throw .invalid
  | fuel + 1, values, term => match term with
    | .natural n => bounded (.natural n)
    | .integer n => bounded (.integer n)
    | .unary op operand _ => do bounded (← known (evalUnary op (← run m functions statements wanted fuel values operand)))
    | .binary op left right _ => do
      let left ← run m functions statements wanted fuel values left
      bounded (← known (evalBinary op left (← run m functions statements wanted fuel values right)))
    | .pair element first second => do
      let first ← run m functions statements wanted fuel values first
      known (evalPair element first (← run m functions statements wanted fuel values second))
    | .project element first value => do
      known (evalProject element first (← run m functions statements wanted fuel values value))
    | .natToInt value => do
      let .natural n ← run m functions statements wanted fuel values value | throw .invalid
      return .integer (Int.ofNat n)
    | .ascribe _ value | .scope value => run m functions statements wanted fuel values value
    | .primitive id arguments _ => do
      let binding ← known (m.declarations.primitive? id)
      let args ← arguments.mapM (run m functions statements wanted fuel values)
      let call ← known binding.erasedCall?
      let work ← known (PrimitiveCost.work? call (← known (args.mapM erasePrimitiveValue)))
      let spent := (← get).primitiveWork + work / ExactFlow.primitiveUnit
      if spent > ExactFlow.maxWork then throw .invalid
      modify fun p => { p with primitiveWork := spent }
      bounded (← known (evalPrimitive m.declarations.indexed binding args))
    | .pack _ witness fields => do
      let .object object ← run m functions statements wanted fuel values witness | throw .invalid
      let fields ← fields.mapM fun field => do
        let .indexed value ← run m functions statements wanted fuel values field | throw .invalid
        return value
      return .package object fields
    | .unpack witness fields package rest => do
      let .package object members ← run m functions statements wanted fuel values package | throw .invalid
      let opened ← known (bindFields (bindValue values witness (.object object)) fields members)
      run m functions statements wanted fuel opened rest
    | .call id arguments _ _ => do
      let f ← known functions[id]?
      let arguments ← arguments.mapM (run m functions statements wanted fuel values)
      start wanted id
      let activation ← known (bindArguments f.parameters arguments)
      let inner := match f.body with | .scope inner => inner | term => term
      modify fun progress => { progress with depth := progress.depth + 1 }
      let value ← body wanted (run m functions statements wanted fuel) fuel id (statements.getD id 0) 0 activation inner
      modify fun progress => { progress with depth := progress.depth - 1 }
      return value
    | .branch condition yes no _ => do
      let .boolean choice ← run m functions statements wanted fuel values condition | throw .invalid
      run m functions statements wanted fuel values (if choice then yes else no)
    | .letE symbol value rest => do
      let value ← run m functions statements wanted fuel values value
      run m functions statements wanted fuel (bindValue values symbol value) rest
    | .region _ parameters control rest => do
      let exit ← flow wanted (run m functions statements wanted fuel) fuel values control
      run m functions statements wanted fuel (← known (bindParameters values parameters exit.values)) rest
    | term => known (eval m (fuel + 1) values term)

/-- The source of a Core function: its statements and its result expression.
A lambda or a specialized method has the span of its own definition only. -/
private def sourceBody (source : FunctionSource.Program) (f : Core.Function) : Option (List FunctionSource.Stmt × FunctionSource.Expr) := do
  let (_, original) ← source.functions.find? fun (owner, original) => owner == f.definition && original.span == f.span
  let .mk statements result _ := original.body
  return (statements, result)

private def place (source : FunctionSource.Program) (functions : Std.HashMap Nat Core.Function) (frame : Frame) : Option (String × Span) := do
  let f ← functions[frame.function]?
  match sourceBody source f, frame.statement with
  | some (_, result), none => return ("expression", result.span)
  | some (statements, _), some i => return ("statement", (← statements[i]?).span)
  | none, _ => return ("function", f.span)

/-- Callers shown after the innermost place; `main` always appears. -/
private def shownCallers := 8

/-- Add a place and its callers to a diagnostic. `what` describes the place,
a "statement", an "expression" or a "function". -/
private def attach (source : FunctionSource.Program) (functions : Std.HashMap Nat Core.Function)
    (diagnostic : Diagnostic) (frames : List Frame) (what : String → String) : Diagnostic := Id.run do
  let some ((kind, span) :: callers) := frames.mapM (place source functions) | return diagnostic
  let callers := if callers.length ≤ shownCallers then callers else
    callers.take (shownCallers - 1) ++ callers.getLast?.toList
  return { diagnostic with
    span, message := s!"{diagnostic.message}; {what kind}"
    notes := diagnostic.notes ++ callers.map fun (kind, span) =>
      { span, message := s!"called from this {kind}" } }

private def table (m : Core.Module) : Std.HashMap Nat Core.Function :=
  Std.HashMap.ofList (m.functions.map fun f => (f.id, f))

private def statementCount (source : FunctionSource.Program) (f : Core.Function) : Nat :=
  ((sourceBody source f).map (·.1.length)).getD 0

private def trace (source : FunctionSource.Program) (m : Core.Module) (wanted : Option Event) : Option Stop := do
  let statements := Std.HashMap.ofList (m.functions.map fun f => (f.id, statementCount source f))
  let fuel ← FiniteCost.entryWith true m
  match (run m (table m) statements wanted (fuel + 1) (fun _ => none)
      (.call (← m.main) [] [] ⟨Core.DataType.pure .int, none⟩)).run {} with
  | .error stop => some stop
  | .ok _ => none

/-- Add the place of the first integer above the limit, and its callers, to the
refusal of a closed entry. -/
def locate (source : FunctionSource.Program) (m : Core.Module) (diagnostic : Diagnostic) : Diagnostic :=
  match trace source m none with
  | some (.exceeded bits frames) => attach source (table m) diagnostic frames fun what =>
      s!"this {what} computes an integer of {bits} bits"
  | _ => diagnostic

/-- Add the call that uses up the execution work, and its callers, to the
refusal of a closed entry. The call of the entry itself has no place in the
source, so the last loop of the entry that began again stands for it, and
without such a loop the refusal gets no place. `symbols` are the Core symbols of
the boxed functions. A trace whose call of that number has another function
finds nothing. -/
def locateWork (source : FunctionSource.Program) (m : Core.Module) (code : ExactFlow.Code) (symbols : Array Nat)
    (diagnostic : Diagnostic) : Diagnostic := Id.run do
  let cap := if code.primitives.isEmpty then meterLimit else ExactFlow.maxWork
  let (result, used) := measure code cap
  let diagnostic := if !code.primitives.isEmpty then diagnostic else
    let amount := if result.isOk then s!"{used.spent}" else s!"more than {min used.spent cap}"
    { diagnostic with message := s!"{diagnostic.message}; this program needs {amount}" }
  let some crossing := used.crossing | return diagnostic
  let some symbol := symbols[crossing.function]? | return diagnostic
  let some callee := (table m)[symbol]? | return diagnostic
  if crossing.number == 1 then
    -- Without such a loop nothing would stop a trace before the crossing.
    if used.repeats == 0 then return diagnostic
    let some (.reached frames) := trace source m (some (.repeat used.repeats)) | return diagnostic
    return attach source (table m) diagnostic frames fun what =>
      s!"the limit is reached in `{callee.definition.name}` itself, in or after the loop of this {what}"
  let some (.reached frames) := trace source m (some (.call ⟨crossing.number, symbol⟩)) | return diagnostic
  if callee.definition.name.startsWith "__vastitas_rf" then
    return attach source (table m) diagnostic frames fun what =>
      s!"the limit is reached in the call of the generated pullback in this {what}"
  return attach source (table m) diagnostic frames fun what =>
    s!"the limit is reached in the call of `{callee.definition.name}` in this {what}"

/-- The terms of the first `count` statements of a function body and of its
result expression. -/
private def parts : Nat → Nat → Core.Term → List (Option Nat × List Core.Term)
  | count, i, .scope inner => if i == 0 then parts count i inner else [(none, [.scope inner])]
  | count + 1, i, .letE _ value rest => (some i, [value]) :: parts count (i+1) rest
  | count + 1, i, .unpack _ _ package rest => (some i, [package]) :: parts count (i+1) rest
  | count + 1, i, .region _ _ control rest => (some i, control.terms) :: parts count (i+1) rest
  | _, _, rest => [(none, [rest])]

/-- Add the place that expands to the most Core work to the refusal of a closed
entry. From `main`, follow each call that needs more than half of the work of
its function. -/
def locateExpansion (source : FunctionSource.Program) (m : Core.Module) (exact : Bool)
    (diagnostic : Diagnostic) : Diagnostic := Id.run do
  let functions := table m
  let some (units, cost) := FiniteCost.expansion exact m | return diagnostic
  let some main := m.main | return diagnostic
  let shown (n : Nat) := if n < FiniteCost.shownUnits then s!"{n}" else s!"more than {FiniteCost.shownUnits}"
  let needed := units.getD main 0
  if needed ≤ Limits.elaborationWork then return diagnostic
  let diagnostic := { diagnostic with message := s!"{diagnostic.message}; this program needs {shown needed}" }
  let mut id := main
  let mut frames : List Frame := []
  for _ in m.functions do
    let some f := functions[id]? | return diagnostic
    let costs := (parts (statementCount source f) 0 f.body).map fun (statement, terms) =>
      (statement, terms, (terms.map cost).sum)
    let some largest := costs.foldl (fun best part => match best with
      | some known => if known.2.2 < part.2.2 then some part else best
      | none => some part) none | return diagnostic
    let callee := (largest.2.1.flatMap (·.callIds)).find? fun callee => 2 * units.getD callee 0 > units.getD id 0
    match callee with
    | some callee =>
      frames := ⟨id, largest.1⟩ :: frames
      id := callee
    | none =>
      if frames.isEmpty then
        return attach source functions diagnostic [⟨id, largest.1⟩] fun what =>
          s!"this {what} needs the most, {shown largest.2.2}"
      return attach source functions diagnostic frames fun what =>
        s!"the call of `{f.definition.name}` in this {what} needs {shown (units.getD id 0)}"
  return diagnostic

end VastitasKernel.LLVM.BitLimit
