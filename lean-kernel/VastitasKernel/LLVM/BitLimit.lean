import VastitasKernel.LLVM.ExactFlowExecution
import VastitasKernel.LLVM.FiniteCost
import VastitasKernel.IndexedObservation
import VastitasKernel.IndexedFunctionSource

set_option autoImplicit false

/-! Presentation only: the source place where a closed exact entry first
computes an integer above `ExactFlow.maxBits`. The boxed evaluator decides the
refusal; it sees slots without source places. This trace runs the checked Core
of the same entry, where one `letE` or `unpack` stands for each statement of a
function body. A trace that finds nothing leaves the diagnostic without a place. -/
namespace VastitasKernel.LLVM.BitLimit
open Indexed Indexed.Core Indexed.Core.Semantics

/-- A position of an activation: a top-level statement of the function with
this Core symbol, or its result expression. -/
structure Frame where
  function : Nat
  statement : Option Nat

inductive Stop where
  | invalid
  /-- The length of the integer, and the frames from the innermost outwards. -/
  | exceeded (bits : Nat) (frames : List Frame)

private def bounded (v : Value) : Except Stop Value :=
  let bits := match v with
    | .natural n => n.log2 + 1
    | .integer n => n.natAbs.log2 + 1
    | _ => 0
  if bits ≤ ExactFlow.maxBits then .ok v else .error (.exceeded bits [])

private def known {α : Type} : Option α → Except Stop α
  | some v => .ok v
  | none => .error .invalid

private def within {α : Type} (function : Nat) (statement : Option Nat) : Except Stop α → Except Stop α
  | .error (.exceeded bits frames) => .error (.exceeded bits (frames ++ [⟨function, statement⟩]))
  | other => other

/-- `Semantics.iterate` with a check of each computed integer. -/
private def iterate (step : Values → Except Stop Exit) (label : Nat) (parameters : List Core.Parameter) (values : Values) :
    Nat → List Value → Except Stop Exit
  | 0, _ => .error .invalid
  | fuel + 1, state => do
    let exit ← step (← known (bindParameters values parameters state))
    if exit.label = label then iterate step label parameters values fuel exit.values else return exit

/-- `Semantics.execFlow` with a check of each computed integer. -/
private def flow (run : Values → Core.Term → Except Stop Value) : Nat → Values → Core.Flow → Except Stop Exit
  | 0, _, _ => .error .invalid
  | fuel + 1, values, node => match node with
    | .jump label arguments => return ⟨label, ← arguments.mapM (run values)⟩
    | .branch condition yes no => do
      let .boolean choice ← run values condition | throw .invalid
      flow run fuel values (if choice then yes else no)
    | .letE symbol value body => do flow run fuel (bindValue values symbol (← run values value)) body
    | .join label parameters body rest => do
      let exit ← flow run fuel values rest
      if exit.label = label then flow run fuel (← known (bindParameters values parameters exit.values)) body
      else return exit
    | .loop label parameters initial _ body => do
      iterate (fun values => flow run fuel values body) label parameters values fuel (← initial.mapM (run values))

/-- `count` statements of a function body, and the term after them. -/
private def body (run : Values → Core.Term → Except Stop Value) (fuel function : Nat) :
    Nat → Nat → Values → Core.Term → Except Stop Value
  | count + 1, i, values, .letE symbol value rest => do
    let value ← within function (some i) (run values value)
    body run fuel function count (i+1) (bindValue values symbol value) rest
  | count + 1, i, values, .unpack witness fields package rest => do
    let .package object members ← within function (some i) (run values package) | throw .invalid
    let opened ← known (bindFields (bindValue values witness (.object object)) fields members)
    body run fuel function count (i+1) opened rest
  | count + 1, i, values, .region _ parameters control rest => do
    let exit ← within function (some i) (flow run fuel values control)
    body run fuel function count (i+1) (← known (bindParameters values parameters exit.values)) rest
  | _, _, values, rest => within function none (run values rest)

/-- `Semantics.eval` with a check of each computed integer. A term outside
the exact fragment runs unobserved. -/
private def run (m : Core.Module) (functions : Std.HashMap Nat Core.Function) (statements : Std.HashMap Nat Nat) :
    Nat → Values → Core.Term → Except Stop Value
  | 0, _, _ => .error .invalid
  | fuel + 1, values, term => match term with
    | .natural n => bounded (.natural n)
    | .integer n => bounded (.integer n)
    | .unary op operand _ => do bounded (← known (evalUnary op (← run m functions statements fuel values operand)))
    | .binary op left right _ => do
      let left ← run m functions statements fuel values left
      bounded (← known (evalBinary op left (← run m functions statements fuel values right)))
    | .pair element first second => do
      let first ← run m functions statements fuel values first
      known (evalPair element first (← run m functions statements fuel values second))
    | .project element first value => do
      known (evalProject element first (← run m functions statements fuel values value))
    | .natToInt value => do
      let .natural n ← run m functions statements fuel values value | throw .invalid
      return .integer (Int.ofNat n)
    | .ascribe _ value | .scope value => run m functions statements fuel values value
    | .call id arguments _ _ => do
      let f ← known functions[id]?
      let arguments ← arguments.mapM (run m functions statements fuel values)
      let activation ← known (bindArguments f.parameters arguments)
      let inner := match f.body with | .scope inner => inner | term => term
      body (run m functions statements fuel) fuel id (statements.getD id 0) 0 activation inner
    | .branch condition yes no _ => do
      let .boolean choice ← run m functions statements fuel values condition | throw .invalid
      run m functions statements fuel values (if choice then yes else no)
    | .letE symbol value rest => do
      let value ← run m functions statements fuel values value
      run m functions statements fuel (bindValue values symbol value) rest
    | .region _ parameters control rest => do
      let exit ← flow (run m functions statements fuel) fuel values control
      run m functions statements fuel (← known (bindParameters values parameters exit.values)) rest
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
  | some (statements, _), some i =>
    match ← statements[i]? with | .letE _ _ _ span | .unpack _ _ _ span => return ("statement", span)
  | none, _ => return ("function", f.span)

/-- Callers shown after the innermost place; `main` always appears. -/
private def shownCallers := 8

/-- Add the place of the first integer above the limit, and its callers, to the
refusal of a closed entry. -/
def locate (source : FunctionSource.Program) (m : Core.Module) (diagnostic : Diagnostic) : Diagnostic := Id.run do
  let functions := Std.HashMap.ofList (m.functions.map fun f => (f.id, f))
  let some id := m.main | return diagnostic
  let some fuel := FiniteCost.entryWith true m | return diagnostic
  let statements := Std.HashMap.ofList (m.functions.map fun f =>
    (f.id, ((sourceBody source f).map (·.1.length)).getD 0))
  let .error (.exceeded bits frames) := run m functions statements (fuel + 1) (fun _ => none)
      (.call id [] [] ⟨Core.DataType.pure .int, none⟩)
    | return diagnostic
  let some ((what, span) :: callers) := frames.mapM (place source functions) | return diagnostic
  let callers := if callers.length ≤ shownCallers then callers else
    callers.take (shownCallers - 1) ++ callers.getLast?.toList
  return { diagnostic with
    span, message := s!"{diagnostic.message}; this {what} computes an integer of {bits} bits"
    notes := diagnostic.notes ++ callers.map fun (what, span) =>
      { span, message := s!"called from this {what}" } }

end VastitasKernel.LLVM.BitLimit
