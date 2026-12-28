import VastitasKernel.MidIR.IR
import VastitasKernel.MidIR.StorageCall
import VastitasKernel.StorageShapeFlow

set_option autoImplicit false

/-! Ordered effects of a storage schedule. The optimization form retains logical
loans and owners. Only the existing storage checkers can resolve them to the
allocation IDs and physical views of the execution form. The extents of storage
with a run-time shape stay names of scalar slots in a call site. -/
namespace VastitasKernel.MidIR.StorageEffects
open Storage

private def layout (v : Layout) : List Nat :=
  [v.offset, v.rows, v.columns, v.leading, v.transposed.toNat]

private def literal (value : Literal) : List Nat :=
  NativeText.scalar value.scalar :: (match value with
    | .f32 x => [x.toNat, 0] | .f64 x => [x.toNat, 0]
    | .complexF32 r i => [r.toNat, i.toNat] | .complexF64 r i => [r.toNat, i.toNat])

private def coefficient : ResolvedCoefficient → List Nat
  | .default => [0, 0, 0, 0, 0, 0]
  | .literal x => [1] ++ literal x ++ [0, 0]
  | .view allocation offset => [2, 0, 0, 0, allocation, offset]

private def coefficientFits (live : Std.HashMap Nat Scalar) (s : Scalar) : ResolvedCoefficient → Bool
  | .default => true
  | .literal value => value.scalar == s
  | .view allocation _ => live[allocation]? == some s

private def diagonalCall (target : Callee) (live : Std.HashMap Nat Scalar)
    (first : Nat × Layout) (rest : List (Nat × Layout)) (flags : List Bool)
    (tables : List Diagonal) : Option Call := do
  let scalar ← live[first.1]?
  guard (rest.all fun (id,_) => decide (live[id]? = some scalar))
  let operands := (first :: rest).flatMap fun (id,v) => id :: layout v
  return ⟨target, NativeText.scalar scalar :: operands ++ flags.map Bool.toNat, tables⟩

theorem diagonalCall_operands {target live first rest flags tables call}
    (resolved : diagonalCall target live first rest flags tables = some call) :
    ∃ scalar, live[first.1]? = some scalar ∧
      rest.all (fun (id,_) => decide (live[id]? = some scalar)) = true ∧
      call.target = target ∧ call.diagonals = tables ∧
      call.arguments = NativeText.scalar scalar ::
        (first :: rest).flatMap (fun (id,v) => id :: layout v) ++ flags.map Bool.toNat := by
  cases found : live[first.1]? with
  | none => simp [diagonalCall, found] at resolved
  | some scalar =>
    by_cases same : rest.all (fun (id,_) => decide (live[id]? = some scalar)) = true
    · simp [diagonalCall, found, same, guard] at resolved
      subst call
      exact ⟨scalar, rfl, same, rfl, rfl, by simp [List.append_assoc]⟩
    · simp [diagonalCall, found, same, guard] at resolved
      contradiction

def resolveInstruction (live : Std.HashMap Nat Scalar) : Native.Instruction → Option Call
  | .allocate a s n => some ⟨.allocate, [a, NativeText.scalar s, n], []⟩
  | .drop a => some ⟨.drop, [a], []⟩
  | .fill a v x => some ⟨.fill, [a] ++ layout v ++ literal x, []⟩
  | .store a v r c x => some ⟨.store, [a] ++ layout v ++ [r,c] ++ literal x, []⟩
  | .expect a v r c x => some ⟨.expect, [a] ++ layout v ++ [r,c] ++ literal x, []⟩
  | .exchange a v access s _ =>
    let (r,c,mode) := match access with
      | .fill => (0,0,0) | .store r c => (r,c,1) | .load r c => (r,c,2)
    some ⟨.exchange, [a] ++ layout v ++ [r,c,NativeText.scalar s,mode], []⟩
  | .copy a v b w => some ⟨.copy, [a] ++ layout v ++ [b] ++ layout w, []⟩
  | .pack3 a v b w i k j => some ⟨.pack3, [a] ++ layout v ++ [b] ++ layout w ++ [i,k,j], []⟩
  | .regroup3 a v b w dims src dst => do
    guard (dims.length == 3 && decide (src.Valid 3) && decide (dst.Valid 3))
    return ⟨.regroup3, [a] ++ layout v ++ [b] ++ layout w ++ dims ++ [src.code, dst.code], []⟩
  | .gemm a va ca b vb cb out vo mode .nativeFast alpha beta => do
    let scalar ← live[out]?
    if live[a]? = some scalar ∧ live[b]? = some scalar ∧
        coefficientFits live scalar alpha ∧ coefficientFits live scalar beta then
      return ⟨.gemm, [NativeText.scalar scalar, a] ++ layout va ++ [ca.toNat, b] ++ layout vb ++
        [cb.toNat, out] ++ layout vo ++ [NativeText.gemmMode mode] ++ coefficient alpha ++ coefficient beta, []⟩
    else none
  | .diagonalScale a va b vb w conj .nativeFast =>
    diagonalCall .diagonalScale live (a,va) [(b,vb)] [conj] [w]
  | .diagonalAdjoint a va b vb source target conj .nativeFast =>
    diagonalCall .diagonalAdjoint live (a,va) [(b,vb)] [conj] [source,target]
  | .diagonalPair a va b vb out vo scratch vs w cl cr .nativeFast =>
    diagonalCall .diagonalPair live (a,va) [(b,vb),(out,vo),(scratch,vs)] [cl,cr] [w]
  | _ => none

/-- Recover the physical element type of a matrix call from the allocations in
the independently checked instruction sequence. Drop removes its handle. -/
def resolveCalls (instructions : List Native.Instruction) : Option (List Call) := do
  let mut live : Std.HashMap Nat Scalar := {}
  let mut calls := []
  for op in instructions do
    let call ← resolveInstruction live op
    calls := call :: calls
    match op with
    | .allocate a s _ => live := live.insert a s
    | .drop a => live := live.erase a
    | _ => pure ()
  return calls.reverse

/-- The calls of both arms of every branch, in the order of the instructions.
The second arm starts from the allocations that are live at the branch. Only
the storage checker decides whether the two arms join. -/
def resolveArms (instructions : List Native.Instruction) : Option (List Call) := do
  let mut live : Std.HashMap Nat Scalar := {}
  let mut entries : List (Std.HashMap Nat Scalar) := []
  let mut calls := []
  for op in instructions do
    match op with
    | .branch _ => entries := live :: entries
    | .otherwise =>
      let entry :: _ := entries | none
      live := entry
    | .finish =>
      let _ :: outer := entries | none
      entries := outer
    | .skip => pure ()
    | _ =>
      let call ← resolveInstruction live op
      guard call.valid
      calls := call :: calls
      match op with
      | .allocate a s _ => live := live.insert a s
      | .drop a => live := live.erase a
      | _ => pure ()
  guard entries.isEmpty
  return calls.reverse

/-- The instructions of the arms that the literal conditions select. This
interpretation reads the branch markers of the storage checker and uses no
block index. -/
def selectedInstructions (instructions : List Native.Instruction) : Option (List Native.Instruction) := do
  let mut enabled := true
  let mut scopes : List (Bool × Option Bool) := []
  let mut result := []
  for op in instructions do
    match op with
    | .branch condition =>
      scopes := (enabled,some condition) :: scopes
      enabled := enabled && condition
    | .otherwise =>
      let (parent,some condition) :: outer := scopes | none
      scopes := (parent,none) :: outer
      enabled := parent && !condition
    | .finish =>
      let (parent,none) :: outer := scopes | none
      scopes := outer
      enabled := parent
    | .skip => pure ()
    | _ => if enabled then result := op :: result
  guard scopes.isEmpty
  return result.reverse

/-- The physical calls of a checked plan. The checker audits the ownership of
both arms of every branch, and its lowering fixes the allocation and the view
of each operand. Reborrows, releases and other erased actions still take part
in its schedule and final state. -/
structure Physical (plan : List Statement) where
  ownership : CheckedPlan plan
  instructions : List Native.Instruction
  lowered : Native.lower 4096 {} plan = .ok (ownership.finalState, instructions)
  calls : List Call
  resolved : resolveArms instructions = some calls

def physical (plan : List Statement) : Option (Physical plan) := do
  let .ok ownership := checkPlan plan | none
  match lowered : Native.lower 4096 {} plan with
  | .error _ => none
  | .ok (after, instructions) =>
    if final : after = ownership.finalState then
      match resolved : resolveArms instructions with
      | none => none
      | some calls => return ⟨ownership, instructions, final ▸ lowered, calls, resolved⟩
    else none

/-! ## Storage with run-time extents -/

private def word : Shapes.Extent → Argument Symbol
  | .literal n => .constant n
  | .slot name => .extent name

private def viewOf (a : Shapes.Allocation) : List (Argument Symbol) :=
  [.constant a.identity, .constant 0, word a.layout.rows, word a.layout.columns, word a.layout.leading,
    .constant a.layout.transposed.toNat]

/-- The place of the physical call of an action in the frame before it. The other
actions change only the state of the symbolic checker. -/
def shapeSite (frame : Shapes.Frame) (action : Shapes.Action) : Option (Option (Site Symbol)) := do
  let constants (words : List Nat) : List (Argument Symbol) := words.map .constant
  let view (name : Symbol) (write : Bool) := do
    return viewOf (← (Shapes.usable frame name write).toOption).2
  let factor : Option Coefficient → Option (List (Argument Symbol))
    | none => some (constants (coefficient .default))
    | some (.literal value) => some (constants (coefficient (.literal value)))
    | some (.loan _) => none
  match action with
  | .allocate _ scalar elements _ =>
    return some ⟨.allocate, [.constant frame.nextAllocation, .constant (NativeText.scalar scalar), word elements], [], []⟩
  | .drop name => return some ⟨.drop, [.constant (← frame.owner? name).identity], [], []⟩
  | .fill name value => return some ⟨.fill, (← view name true) ++ constants (literal value), [], []⟩
  | .expect name row column value =>
    return some ⟨.expect, (← view name false) ++ constants ([row, column] ++ literal value), [], []⟩
  | .gemm request => do
    guard (request.policy == .nativeFast)
    let (_, output) ← (Shapes.usable frame request.output true).toOption
    return some ⟨.gemm, [.constant (NativeText.scalar output.scalar)] ++ (← view request.left false) ++
      [.constant request.conjugateLeft.toNat] ++ (← view request.right false) ++
      [.constant request.conjugateRight.toNat] ++ viewOf output ++ [.constant (NativeText.gemmMode request.mode)] ++
      (← factor request.alpha) ++ (← factor request.beta), [], []⟩
  | .move .. | .borrow .. | .release _ => return none

/-- One step of a lowered schedule: an instruction with constant extents, or the
place of a call that reads the extents of a run. -/
inductive Step where
  | native (instruction : Native.Instruction)
  | shaped (site : Site Symbol)

/-- Lower a schedule with run-time extents. The storage checker decides the
actions with constant extents and the symbolic checker decides the others. Each
allocation takes the next identity of both, so the identities are those of one
plan in the order of the schedule. -/
def lowerFlow (state : State) (frame : Shapes.Frame) : List ValueFlow.Statement → Option (List Step)
  | [] => some []
  | .value .. :: rest | .runtime (.guard _) :: rest => lowerFlow state frame rest
  | .runtime (.action action) :: rest => do
    let next ← (Shapes.checkStep frame action).toOption
    let site ← shapeSite frame action
    let steps ← lowerFlow {state with nextAllocation := next.after.nextAllocation} next.after rest
    return (site.map Step.shaped).toList ++ steps
  | statement :: rest => do
    let (after, instructions) ← (Native.lower 4096 state (ValueFlow.project [statement])).toOption
    let steps ← lowerFlow after {frame with nextAllocation := after.nextAllocation} rest
    return instructions.map Step.native ++ steps

/-- The places of the calls of lowered steps, where the instructions take the
resolved calls in order. -/
def weave : List Step → List Call → Option (List (Site Symbol))
  | [], [] => some []
  | .shaped site :: rest, calls => (weave rest calls).map (site :: ·)
  | .native (.branch _) :: rest, calls | .native .otherwise :: rest, calls | .native .finish :: rest, calls
  | .native .skip :: rest, calls => weave rest calls
  | .native _ :: rest, call :: calls => (weave rest calls).map (call.site :: ·)
  | _, _ => none

/-- The places of the calls of a schedule, with both arms of every branch. A
schedule without run-time extents has the calls of its checked plan. -/
def sites (flow : List ValueFlow.Statement) {plan : List Statement} (physical : Physical plan) :
    Option (List (Site Symbol)) :=
  if Shapes.Flow.contains flow then do
    let steps ← lowerFlow {} {} flow
    weave steps (← resolveArms (steps.filterMap fun | .native i => some i | .shaped _ => none))
  else some (physical.calls.map Call.site)

/-- The state after a plan, and the calls of the arms that its literal conditions
select. The storage checker replays every step of the plan. -/
def planCalls (plan : List Statement) : Option (State × List Call) := do
  let .ok (after, instructions) := Native.lower 4096 {} plan | none
  return (after, ← resolveCalls (← selectedInstructions instructions))

end VastitasKernel.MidIR.StorageEffects
