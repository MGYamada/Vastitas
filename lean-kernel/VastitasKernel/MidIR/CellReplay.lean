import VastitasKernel.MidIR.StorageEntry

set_option autoImplicit false

/-! Replay of synchronous exchanges between a scalar value and a cell.

The storage checker has already checked both arms, including ownership and
byte initialization. For the chosen arm, read only the requested addresses,
tracing copies back through earlier writes. The log is linear in the checked
schedule (at most 4096 steps), even for a fill of a very large view. Looking
up a cell never enumerates an allocation, a row or a tensor dimension. -/
namespace VastitasKernel.MidIR.StorageEntry.CellReplay
open Storage StorageEffects Indexed.Core.Semantics
open PackageLink (Request Linked certify takeChecked)

def literal : Value → Option Storage.Literal
  | .real .binary32 x => if x < 2^32 then some (.f32 x.toUInt32) else none
  | .real .binary64 x => if x < 2^64 then some (.f64 x.toUInt64) else none
  | .complex .binary32 r i =>
    if r < 2^32 && i < 2^32 then some (.complexF32 r.toUInt32 i.toUInt32) else none
  | .complex .binary64 r i =>
    if r < 2^64 && i < 2^64 then some (.complexF64 r.toUInt64 i.toUInt64) else none
  | _ => none

/-- Invert the byte address only on the actual rectangle, excluding padding.
Transposition changes the logical indices of a copy. -/
def coordinate (v : Layout) (s : Scalar) (byte : Nat) : Option (Nat × Nat) := do
  guard (v.offset ≤ byte && v.leading != 0)
  let k := (byte - v.offset) / s.width
  let (r,c) := v.logicalCell (k % v.leading) (k / v.leading)
  guard (v.InDomain r c ∧ v.address s r c = byte)
  return (r,c)

private def digits (dims : List Nat) (n : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | i :: is =>
    let d := dims[i]?.getD 0
    (i, n % d) :: digits dims (n / d) is

def original (dims : List Nat) (src dst : Tensor.Grouping) (r c : Nat) : Nat × Nat :=
  let axes := digits dims r (dst.order.take dst.split) ++ digits dims c (dst.order.drop dst.split)
  src.coordinate dims ((List.range dims.length).map fun a => (axes.lookup a).getD 0)

/-- A numerical runtime has its own floating-point contract. A result whose
last writer was such a call remains a host input to the entry replay.
The distance in the log identifies this write even after a later overwrite. -/
structure Input where
  writer : Nat
  allocation : Nat
  byte : Nat
  scalar : Scalar
  deriving DecidableEq, Repr

inductive Origin
  | stored (value : Storage.Literal)
  | numerical (input : Input)
  deriving DecidableEq

/-- The newest preceding write wins. Copy and packing translate one address
and continue strictly earlier in the log, including for disjoint views of
the same allocation. -/
def lookupCell (s : Scalar) (id byte : Nat) : List Native.Instruction → Option Origin
  | [] => none
  | op :: earlier => do
    let inside := fun a v => id == a && (coordinate v s byte).isSome
    match op with
    | .allocate a .. | .drop a =>
      -- A reused numeric handle cannot refer to the preceding allocation.
      if id == a then return ← none
    | .fill a v value =>
      if inside a v then return .stored value
    | .store a v r c value =>
      if id == a && v.address s r c == byte then return .stored value
    | .copy a src b dst =>
      if id == b then
        if let some (r,c) := coordinate dst s byte then
          return ← lookupCell s a (src.address s r c) earlier
    | .pack3 a src b dst i k _ =>
      if id == b then
        if let some (r,c) := coordinate dst s byte then
          return ← lookupCell s a (src.address s (r % i) (c + k * (r / i))) earlier
    | .regroup3 a src b dst dims input output =>
      if id == b then
        if let some (r,c) := coordinate dst s byte then
          let (x,y) := original dims input output r c
          return ← lookupCell s a (src.address s x y) earlier
    | .gemm _ _ _ _ _ _ a dst .. | .diagonalScale _ _ a dst .. | .diagonalAdjoint _ _ a dst .. =>
      if inside a dst then return .numerical ⟨earlier.length, id, byte, s⟩
    | .diagonalPair _ _ _ _ a dst b scratch .. =>
      if inside a dst || inside b scratch then return .numerical ⟨earlier.length, id, byte, s⟩
    | _ => pure ()
    lookupCell s id byte earlier

structure Log where
  pending : List Native.Instruction
  remaining : Nat := 0
  history : List Native.Instruction := []
  values : Std.HashMap Symbol Storage.Literal := {}
  inputs : List (Input × Storage.Literal) := []

def Log.cells (log : Log) : Evaluation.Cells := fun slot => log.values[slot]?

/-- This is a reference run with a specified response for foreign numerical
outputs. No particular response is assumed in the generated executable. -/
abbrev Host := Input → Storage.Literal

def zeroInput (input : Input) : Storage.Literal :=
  match input.scalar with
  | .f32 => .f32 0 | .f64 => .f64 0 | .complexF32 => .complexF32 0 0 | .complexF64 => .complexF64 0 0

abbrev Values := List (Symbol × Value)

private def applyAction (host : Host) (slots : Values) (log : Log) (action : Action) :
    Option (Values × Log) := do
  if (callee? action).isNone then return (slots, log)
  let op :: pending := log.pending | none
  let log := {log with pending}
  match action, op with
  | .exchange _ access s slot, .exchange id v mode scalar key =>
    guard (access == mode && s == scalar && slot == key && !log.values.contains slot)
    match access with
    | .load r c =>
      let origin ← lookupCell s id (v.address s r c) log.history
      let (value, inputs) := match origin with
        | .stored x => (x, log.inputs)
        | .numerical input =>
          let x := host input
          (x, (input,x) :: log.inputs)
      guard (value.scalar == s)
      return ((slot, Evaluation.payload value) :: slots, {log with values := log.values.insert slot value, inputs})
    | .fill | .store .. =>
      let value ← literal (← slots.lookup slot)
      guard (value.scalar == s)
      let write ← match access with
        | .fill => some (Native.Instruction.fill id v value)
        | .store r c => some (.store id v r c value)
        | .load .. => none
      return (slots, {log with values := log.values.insert slot value, history := write :: log.history})
  | .exchange .., _ | _, .exchange .. => none
  | _, _ => return (slots, {log with history := op :: log.history})

/-- Number of physical calls in an unchosen arm. A run-time extent cannot
occur there. Each skipped subtree is traversed once. -/
def count : List ValueFlow.Statement → Nat
  | [] => 0
  | .action a :: rest => (callee? a).isSome.toNat + count rest
  | .value .. :: rest | .runtime _ :: rest => count rest
  | .branch _ yes no :: rest => count yes + count no + count rest

/-- A preliminary walk uses a shared work budget across all fragments.
The independent walk of the returned Core then uses its certified fuel. -/
abbrev CallValue := Nat → Nat → List Value → Option (Value × Nat)

def run (host : Host) (call : CallValue) :
    Option Shapes.Frame → Values → Log → List ValueFlow.Statement → Option (Outcome × Log)
  | _, slots, log, [] => some (⟨some slots, []⟩, log)
  | none, _, _, .runtime _ :: _ => none
  | some frame, slots, log, .runtime e :: rest => do
    let (next, guards, actions) ← eventAt (valuation slots) frame e
    if admits slots e guards then
      let (after, log) ← run host call (some next) slots log rest
      return (⟨after.slots, actions ++ after.plan⟩, log)
    else return (⟨none, []⟩, log)
  | frame, slots, log, .action action :: rest => do
    let (slots, log) ← applyAction host slots log action
    let (after, log) ← run host call frame slots log rest
    return (⟨after.slots, .action action :: after.plan⟩, log)
  | frame, slots, log, .value name fragment arguments :: rest => do
    let (value, remaining) ← call log.remaining fragment (← arguments.mapM (List.lookup · slots))
    run host call frame ((name, value) :: slots) {log with remaining} rest
  | frame, slots, log, .branch condition yes no :: rest => do
    let .boolean takeYes ← (match condition with
      | .literal bit => some (Value.boolean bit)
      | .slot name => slots.lookup name) | none
    if takeYes then
      let (taken, log) ← run host call none slots log yes
      let (after, log) ← run host call frame slots {log with pending := log.pending.drop (count no)} rest
      return (⟨after.slots, .branch true taken.plan (ValueFlow.project no) :: after.plan⟩, log)
    else
      let (taken, log) ← run host call none slots {log with pending := log.pending.drop (count yes)} no
      let (after, log) ← run host call frame slots log rest
      return (⟨after.slots, .branch false (ValueFlow.project yes) taken.plan :: after.plan⟩, log)

variable {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req}

def execute (s : Checked linked) (call : CallValue) (budget : Nat) (host : Host) :
    Option (Option Value × List Statement × Log) := do
  let pending := s.physical.instructions.filter fun
    | .branch _ | .otherwise | .finish | .skip => false
    | _ => true
  let (after, log) ← run host call (some {}) [] {pending, remaining := budget}
    (context req s.entry s.selected).flow.toList
  match after.slots with
  | some slots =>
    guard log.pending.isEmpty
    return (some (← slots.lookup s.result), after.plan, log)
  | none => return (none, after.plan, log)

def source (s : Checked linked) (fuel : Nat) (host : Host) :=
  execute s (fun left frag args => (scalarValue req fuel frag args).map (·, left)) 0 host

def trace {p : Phase} (m : Module p) (cells : Evaluation.Cells) : Nat → Option Evaluation.Trace
  | 0 => none
  | depth + 1 => do
    let f ← m.functions[← m.entry]?
    Evaluation.traceCells m.env f ⟨Evaluation.invoke m depth, Evaluation.primitiveValue m⟩ cells

/-- The selected concrete or host-parameterized trace agrees at the three stages. -/
structure Performed (s : Checked linked) (fuel : Nat) (host : Host) (value : Option Int) where
  exchange : s.scheduled.any (·.target == .exchange) = true
  log : Log
  plan : List Statement
  ran : source s fuel host = some (value.map .integer, plan, log)
  state : State
  calls : List Call
  planned : planCalls plan = some (state, calls)
  settled : value.isSome = true → state.allocations = [] ∧ state.loans = []
  opt : Evaluation.Trace
  optRan : trace s.opt log.cells fuel = some opt
  optValue : opt.value = value.map .integer
  actions : visitedActions (function linked s.owner s.body) opt = selectedActions plan
  logical : plannedCalls (function linked s.owner s.body) s.places opt = some calls
  exe : Evaluation.Trace
  exeRan : trace s.exe log.cells fuel = some exe
  exeValue : exe.value = value.map .integer
  performed : exe.calls = calls

def Performed.check (s : Checked linked) (fuel : Nat) (host : Host) :
    Option ((value : Option Int) × Performed s fuel host value) := do
  let ⟨exchange⟩ ← certify (s.scheduled.any (·.target == .exchange) = true)
  let ⟨(result, plan, log), ran⟩ ← takeChecked (source s fuel host)
  let value : Option Int ← match result with
    | some (.integer n) => some (some n)
    | none => some none
    | _ => none
  let ⟨same⟩ ← certify (result = value.map Value.integer)
  let ⟨(state, calls), planned⟩ ← takeChecked (planCalls plan)
  let ⟨settled⟩ ← certify (value.isSome = true → state.allocations = [] ∧ state.loans = [])
  let ⟨opt, optRan⟩ ← takeChecked (trace s.opt log.cells fuel)
  let ⟨optValue⟩ ← certify (opt.value = value.map .integer)
  let ⟨actions⟩ ← certify (visitedActions (function linked s.owner s.body) opt = selectedActions plan)
  let ⟨logical⟩ ← certify (plannedCalls (function linked s.owner s.body) s.places opt = some calls)
  let ⟨exe, exeRan⟩ ← takeChecked (trace s.exe log.cells fuel)
  let ⟨exeValue⟩ ← certify (exe.value = value.map .integer)
  let ⟨performed⟩ ← certify (exe.calls = calls)
  return ⟨value, exchange, log, plan, same ▸ ran, state, calls, planned, settled, opt, optRan, optValue,
    actions, logical, exe, exeRan, exeValue, performed⟩

end VastitasKernel.MidIR.StorageEntry.CellReplay
