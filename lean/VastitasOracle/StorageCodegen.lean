import VastitasKernel.StorageCodegen
import VastitasKernel.NumericalCoverage
import VastitasOracle.StorageSafety

/-! Exact reconstruction at the resource code-generation boundary. These facts
do not model the C heap, IO failures, emitted Lean text or native execution. -/
namespace VastitasOracle.StorageCodegen
attribute [local simp] Except.bind Except.map Except.pure
attribute [local simp] bind pure Functor.map
open VastitasKernel.Storage

/-- Every successful lowering follows the actual checker state transitions,
including both branch arms and their distinct allocation counters. -/
theorem lowered_state {fuel : Nat} {state after : State} {input : List Statement}
    {instructions : List Native.Instruction}
    (accepted : Native.lower fuel state input = .ok (after, instructions)) :
    run fuel state input = .ok after := by
  induction fuel generalizing state after input instructions with
  | zero =>
    cases input with
    | nil => simpa [Native.lower, run] using congrArg (Except.map Prod.fst) accepted
    | cons first rest => simp [Native.lower] at accepted
  | succ fuel ih =>
    cases input with
    | nil => simpa [Native.lower, run] using congrArg (Except.map Prod.fst) accepted
    | cons first rest =>
      cases first with
      | action operation =>
        cases step : checkAction state operation with
        | error diagnostic => simp [Native.lower, step] at accepted
        | ok intermediate =>
          cases emitted : Native.action state operation with
          | error diagnostic => simp [Native.lower, step, emitted] at accepted
          | ok code =>
            cases tail : Native.lower fuel intermediate rest with
            | error diagnostic => simp [Native.lower, step, emitted, tail] at accepted
            | ok result =>
              rcases result with ⟨last, more⟩
              have equal : last = after := by
                simpa [Native.lower, step, emitted, tail] using
                  (congrArg (Except.map Prod.fst) accepted)
              simpa [run, step, equal] using ih tail
      | branch condition yes no =>
        cases left : Native.lower fuel state yes with
        | error diagnostic => simp [Native.lower, left] at accepted
        | ok leftResult =>
          rcases leftResult with ⟨leftState, leftCode⟩
          cases right : Native.lower fuel {state with nextAllocation := leftState.nextAllocation} no with
          | error diagnostic => simp [Native.lower, left, right] at accepted
          | ok rightResult =>
            rcases rightResult with ⟨rightState, rightCode⟩
            cases joined : join leftState rightState with
            | error diagnostic => simp [Native.lower, left, right, joined] at accepted
            | ok intermediate =>
              cases tail : Native.lower fuel intermediate rest with
              | error diagnostic => simp [Native.lower, left, right, joined, tail] at accepted
              | ok result =>
                rcases result with ⟨last, more⟩
                have equal : last = after := by
                  simpa [Native.lower, left, right, joined, tail] using
                    (congrArg (Except.map Prod.fst) accepted)
                simpa [run, ih left, ih right, joined, equal] using ih tail

theorem unique_instructions {first second : Native.Plan}
    (a : Native.Checked first) (b : Native.Checked second) (same : first.input = second.input) :
    first.instructions = second.instructions := by
  have equality := a.lowered.symm.trans ((congrArg (Native.lower 4096 {}) same).trans b.lowered)
  exact congrArg Prod.snd (Except.ok.inj equality)

/-- Lowering erases self-copy rather than relying on a native alias special
case. `lowered_state` connects the surrounding lowering to `checkAction`, where
the original loan permissions and initialization are still checked. -/
theorem self_copy_erased {state : State} {name : Symbol} {instructions : List Native.Instruction}
    (accepted : Native.action state (.copy name name) = .ok instructions) : instructions = [] := by
  cases found : state.loan? name with
  | none =>
    simp [Native.action, found] at accepted
    cases accepted
  | some loan => simpa [Native.action, found] using accepted.symm

/-- Even direct callers supplying an untrusted native plan must obtain the
actual source checker certificate and exact lowering before any text is returned. -/
theorem generated_checked {plan : Native.Plan} {report : Bool} {budget : Nat} {text : String}
    (generated : Native.generate plan report budget = .ok text) : Nonempty (Native.Checked plan) := by
  cases checked : Native.audit plan with
  | error diagnostic => simp [Native.generate, checked] at generated
  | ok certificate => exact ⟨certificate⟩

theorem checked_closed {plan : Native.Plan} (checked : Native.Checked plan) :
    run 4096 {} plan.input = .ok checked.source.finalState ∧
    auditState checked.source.finalState = true ∧
    checked.source.finalState.allocations = [] ∧ checked.source.finalState.loans = [] :=
  ⟨lowered_state checked.lowered, checked.source.valid, checked.source.closed⟩

/-- The entry used by public resource generation retains the exact original
schedule and succeeds only after the actual native-plan audit succeeds. -/
theorem compiled_checked {input : List Statement} {plan : Native.Plan}
    (compiled : Native.compile input = .ok plan) :
    plan.input = input ∧ ∃ checked : Native.Checked plan, Native.audit plan = .ok checked := by
  cases source : checkPlan input with
  | error diagnostic => simp [Native.compile, source] at compiled
  | ok sourceChecked =>
    cases lowered : Native.lower 4096 {} input with
    | error diagnostic => simp [Native.compile, source, lowered] at compiled
    | ok pair =>
      cases audited : Native.audit ⟨input, pair.2⟩ with
      | error diagnostic => simp [Native.compile, source, lowered, audited] at compiled
      | ok checked =>
        have same : (⟨input, pair.2⟩ : Native.Plan) = plan := by
          simpa [Native.compile, source, lowered, audited] using compiled
        subst plan
        exact ⟨rfl, checked, audited⟩

theorem compiled_closed {input : List Statement} {plan : Native.Plan}
    (compiled : Native.compile input = .ok plan) :
    ∃ checked : Native.Checked plan,
      plan.input = input ∧ Native.audit plan = .ok checked ∧
      run 4096 {} input = .ok checked.source.finalState ∧
      auditState checked.source.finalState = true ∧
      checked.source.finalState.allocations = [] ∧ checked.source.finalState.loans = [] := by
  obtain ⟨same, checked, audited⟩ := compiled_checked compiled
  exact ⟨checked, same, audited, same ▸ checked_closed checked⟩

/-- A native diagonal scale. -/
def scales : Native.Instruction → Bool
  | .diagonalScale .. => true
  | _ => false

/-- The code generator emits a native diagonal scale only for a diagonal-scale
action. -/
theorem action_scales {state : State} {operation : Action} {code : List Native.Instruction}
    (lowered : Native.action state operation = .ok code)
    (other : NumericalCoverage.scales operation = false) :
    ∀ i ∈ code, scales i = false := by
  cases operation <;> simp [NumericalCoverage.scales] at other <;>
    simp [Native.action] at lowered <;>
    (repeat' split at lowered) <;> (try simp_all) <;> (try (cases lowered; simp [scales]))
  all_goals (first | (nomatch lowered) | (cases lowered))

/-- Lowered code holds a native diagonal scale only where its source, in some
arm of some branch, holds a diagonal-scale action. -/
theorem lower_scales : ∀ {fuel : Nat} {state after : State} {code : List Statement}
    {instructions : List Native.Instruction} {block : Functions.ScheduleBlock} {start : Nat},
    Native.lower fuel state code = .ok (after, instructions) →
    NumericalCoverage.entries NumericalCoverage.scales block start code = [] →
    ∀ i ∈ instructions, scales i = false
  | 0, _, _, [], _, _, _, lowered, _ | _ + 1, _, _, [], _, _, _, lowered, _ => by
    cases lowered; simp
  | 0, _, _, _ :: _, _, _, _, lowered, _ => by cases lowered
  | fuel + 1, state, after, first :: rest, instructions, block, start, lowered, quiet => by
    cases first with
    | action operation =>
      simp only [NumericalCoverage.entries] at quiet
      split at quiet
      · cases quiet
      rename_i silent
      simp only [Native.lower] at lowered
      cases hc : checkAction state operation with
      | error _ => simp [hc] at lowered
      | ok checked =>
        cases ha : Native.action state operation with
        | error _ => simp [hc, ha] at lowered
        | ok firstCode =>
          cases hr : Native.lower fuel checked rest with
          | error _ => simp [hc, ha, hr] at lowered
          | ok result =>
            simp only [hc, ha, hr, Except.ok.injEq, Prod.mk.injEq, bind, Except.bind, pure,
              Except.pure] at lowered
            obtain ⟨-, rfl⟩ := lowered
            intro i member
            rcases List.mem_append.mp member with member | member
            · exact action_scales ha (by simpa using silent) i member
            · exact lower_scales hr quiet i member
    | branch condition yes no =>
      simp only [NumericalCoverage.entries, List.append_eq_nil_iff] at quiet
      obtain ⟨⟨yesQuiet, noQuiet⟩, restQuiet⟩ := quiet
      simp only [Native.lower] at lowered
      cases hy : Native.lower fuel state yes with
      | error _ => simp [hy] at lowered
      | ok left =>
        cases hn : Native.lower fuel {state with nextAllocation := left.1.nextAllocation} no with
        | error _ => simp [hy, hn] at lowered
        | ok right =>
          cases hj : join left.1 right.1 with
          | error _ => simp [hy, hn, hj] at lowered
          | ok joined =>
            cases hr : Native.lower fuel joined rest with
            | error _ => simp [hy, hn, hj, hr] at lowered
            | ok result =>
              simp only [hy, hn, hj, hr, Except.ok.injEq, Prod.mk.injEq, bind, Except.bind, pure,
                Except.pure] at lowered
              obtain ⟨-, rfl⟩ := lowered
              have yesOk := lower_scales hy yesQuiet
              have noOk := lower_scales hn noQuiet
              have restOk := lower_scales hr restQuiet
              simp only [List.forall_mem_append, List.forall_mem_cons]
              repeat' constructor
              all_goals first | exact yesOk | exact noOk | exact restOk | simp

end VastitasOracle.StorageCodegen
