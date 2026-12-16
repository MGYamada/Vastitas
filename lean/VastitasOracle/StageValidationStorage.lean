import VastitasOracle.StageValidation
import VastitasOracle.StorageProgram

set_option autoImplicit false

/-! Stage validation of storage programs (#752).

A storage program is observed through its ordered foreign calls and its exit
under a runtime. The runtime is a state and a response function that returns
the next state and whether a call succeeded. Each stage has a symbolic
observation: the calls on the path where every call succeeds and the returned
Int, or its status. The generic validator compares these observations with an
untrusted witness. For every runtime, the symbolic observation determines the
run: the calls in order up to the first failure, then the failed exit or the
status of the Int. So acceptance gives refinement under every sequence of
foreign responses.

The semantics of each stage:
- the checked resource program: the calls that the storage checker resolves
  for its plan, and the Core value of its terminal body;
- the optimization function: the same for its grouped plan and returned Int;
- the execution function: its blocks, interpreted here, where each `invoke`
  follows the normal or failure edge that the runtime selects;
- the modeled LLVM module: its model evaluator with an acquired arena;
- the bytes: the model of their parse.

A published storage program passes every stage with the checked call trace,
and a witness that drops one call fails each stage. -/
namespace VastitasOracle.StageValidation
open VastitasKernel VastitasKernel.Indexed VastitasKernel.LLVM VastitasKernel.MidIR
open LLVM.StorageModule (runCalls Exit)
open MidIR.StorageEffects (Call)

/-! ## The selected path of a physical graph -/

/-- The loop of `StorageEffects.path`: at most `k` steps from a trace, last call
first, and a program counter. It stops at an index outside the graph. -/
def pathLoop (ops : Array StorageEffects.Op) : Nat → List Call × Nat → List Call × Nat
  | 0, s => s
  | k + 1, (trace, pc) => match ops[pc]? with
    | none => (trace, pc)
    | some (.call c) => pathLoop ops k (c :: trace, pc + 1)
    | some (.branch condition target) => pathLoop ops k (trace, if condition then pc + 1 else target)
    | some (.jump target) => pathLoop ops k (trace, target)

private theorem forIn_pathLoop (ops : Array StorageEffects.Op)
    (f : Nat → List Call × Nat → Id (ForInStep (List Call × Nat)))
    (stop : ∀ x s, ops[s.2]? = none → f x s = .done s)
    (call : ∀ x s c, ops[s.2]? = some (.call c) → f x s = .yield (c :: s.1, s.2 + 1))
    (branch : ∀ x s b t, ops[s.2]? = some (.branch b t) → f x s = .yield (s.1, if b then s.2 + 1 else t))
    (jump : ∀ x s t, ops[s.2]? = some (.jump t) → f x s = .yield (s.1, t)) :
    ∀ (l : List Nat) (s : List Call × Nat), forIn (m := Id) l s f = pathLoop ops l.length s
  | [], _ => rfl
  | x :: l, (trace, pc) => by
    simp only [List.forIn_cons, List.length_cons, pathLoop]
    cases h : ops[pc]? with
    | none => rw [stop x _ h]; rfl
    | some op =>
      cases op with
      | call c => rw [call x _ c h]; exact forIn_pathLoop ops f stop call branch jump l _
      | branch b t => rw [branch x _ b t h]; exact forIn_pathLoop ops f stop call branch jump l _
      | jump t => rw [jump x _ t h]; exact forIn_pathLoop ops f stop call branch jump l _

/-- `path` runs its loop once per step and accepts only an exit at the end. -/
theorem path_loop (ops : Array StorageEffects.Op) : StorageEffects.path ops =
    (let s := pathLoop ops ops.size ([], 0); if s.2 = ops.size then some s.1.reverse else none) := by
  unfold StorageEffects.path
  simp only [Id.run]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_one_sub_one, Nat.div_one, beq_iff_eq, bind_pure_comp]
  rw [forIn_pathLoop ops _ (fun _ _ h => by simp [h]; rfl) (fun _ _ _ h => by simp [h]; rfl)
    (fun _ _ _ _ h => by simp [h]; rfl) (fun _ _ _ h => by simp [h]; rfl), List.length_range']
  rfl

/-! ## Execution functions under a foreign runtime -/

/-- The Boolean constant at a slot of the current block. -/
def boolAt (b : Block .execution) (pc : Nat) (r : Ref) : Option Bool :=
  if r.block = pc then
    match b.ops[r.slot]? with
    | some ⟨.boolean c, []⟩ => some c
    | _ => none
  else none

/-- The Int constant at a slot of the current block. -/
def intAt (b : Block .execution) (pc : Nat) (r : Ref) : Option Int :=
  if r.block = pc then
    match b.ops[r.slot]? with
    | some ⟨.integer n, []⟩ => some n
    | _ => none
  else none

/-- The block at an index ends in `fail`. -/
def failsAt (blocks : Array (Block .execution)) (n : Nat) : Bool :=
  match blocks[n]? with
  | some b => match b.term with
    | .fail _ => true
    | _ => false
  | none => false

/-- The path on which every call succeeds, with fuel as its budget. Each
failure edge must reach a `fail` block. The result is the ordered calls and
the returned Int. -/
def succeeding (blocks : Array (Block .execution)) : Nat → Nat → Option (List Call × Int)
  | 0, _ => none
  | fuel + 1, pc => match blocks[pc]? with
    | none => none
    | some b => match b.term with
      | .invoke c normal failure =>
        if failsAt blocks failure.dest then
          (succeeding blocks fuel normal.dest).map fun o => (c :: o.1, o.2)
        else none
      | .branch condition yes no =>
        (boolAt b pc condition).bind fun c => succeeding blocks fuel (if c then yes.dest else no.dest)
      | .jump e => succeeding blocks fuel e.dest
      | .ret _ v => (intAt b pc v).map fun n => ([], n)
      | .fail _ => none

/-- The blocks of an execution function under a foreign runtime, with fuel as
its budget. Each `invoke` asks the runtime, which returns the next state and
whether the call succeeded, and follows the normal or the failure edge. A
`ret` exits with the status of its Int and a `fail` exits as failed. -/
def runBlocks {σ : Type} (invoke : σ → Call → σ × Bool) (blocks : Array (Block .execution)) :
    Nat → Nat → σ → Option (List Call × Exit)
  | 0, _, _ => none
  | fuel + 1, pc, state => match blocks[pc]? with
    | none => none
    | some b => match b.term with
      | .invoke c normal failure =>
        let (next, ok) := invoke state c
        (runBlocks invoke blocks fuel (if ok then normal.dest else failure.dest) next).map
          fun o => (c :: o.1, o.2)
      | .branch condition yes no =>
        (boolAt b pc condition).bind fun c =>
          runBlocks invoke blocks fuel (if c then yes.dest else no.dest) state
      | .jump e => runBlocks invoke blocks fuel e.dest state
      | .ret _ v => (intAt b pc v).map fun n => ([], .success (ExitMain.statusOf n))
      | .fail _ => some ([], .failed)

theorem succeeding_extends (blocks : Array (Block .execution)) :
    ∀ fuel pc, Extends (succeeding blocks fuel pc) (succeeding blocks (fuel + 1) pc)
  | 0, _ => Extends.none _
  | fuel + 1, pc => by
    intro o h
    have ih := succeeding_extends blocks fuel
    rw [succeeding.eq_2] at h ⊢
    cases hb : blocks[pc]? with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h ⊢
      cases ht : b.term <;> simp only [ht] at h ⊢
      case invoke c normal failure =>
        by_cases hf : failsAt blocks failure.dest = true
        · simp only [hf, ite_true] at h ⊢
          obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp h
          rw [ih _ _ ho']
          rfl
        · simp [hf] at h
      case branch condition yes no =>
        obtain ⟨c, hc, ho⟩ := Option.bind_eq_some_iff.mp h
        rw [hc, Option.bind_some]
        exact ih _ _ ho
      case jump e => exact ih _ _ h
      all_goals exact h

theorem runBlocks_extends {σ : Type} (invoke : σ → Call → σ × Bool) (blocks : Array (Block .execution)) :
    ∀ fuel pc state, Extends (runBlocks invoke blocks fuel pc state) (runBlocks invoke blocks (fuel + 1) pc state)
  | 0, _, _ => Extends.none _
  | fuel + 1, pc, state => by
    intro o h
    have ih := runBlocks_extends invoke blocks fuel
    rw [runBlocks.eq_2] at h ⊢
    cases hb : blocks[pc]? with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h ⊢
      cases ht : b.term <;> simp only [ht] at h ⊢
      case invoke c normal failure =>
        obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp h
        rw [ih _ _ _ ho']
        rfl
      case branch condition yes no =>
        obtain ⟨c, hc, ho⟩ := Option.bind_eq_some_iff.mp h
        rw [hc, Option.bind_some]
        exact ih _ _ _ ho
      case jump e => exact ih _ _ _ h
      all_goals exact h

/-- Every runtime follows the succeeding path until its first failed call:
the run performs the calls of `runCalls` and exits as it does. -/
theorem succeeding_run {σ : Type} (invoke : σ → Call → σ × Bool) (blocks : Array (Block .execution)) :
    ∀ fuel pc state (o : List Call × Int), succeeding blocks fuel pc = some o →
      runBlocks invoke blocks fuel pc state = some (runCalls invoke (ExitMain.statusOf o.2) state o.1)
  | 0, _, _, _, h => by simp [succeeding] at h
  | fuel + 1, pc, state, o, h => by
    have ih := succeeding_run invoke blocks fuel
    rw [succeeding.eq_2] at h
    rw [runBlocks.eq_2]
    cases hb : blocks[pc]? with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h ⊢
      cases ht : b.term <;> simp only [ht] at h ⊢
      case invoke c normal failure =>
        by_cases hf : failsAt blocks failure.dest = true
        · simp only [hf, ite_true] at h
          obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp h
          cases hi : invoke state c with
          | mk next ok =>
            cases ok with
            | true =>
              simp only [ite_true, ih _ next o' ho', Option.map_some, runCalls, hi]
            | false =>
              have fuel1 : fuel ≠ 0 := by rintro rfl; simp [succeeding] at ho'
              obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero fuel1
              unfold failsAt at hf
              cases hd : blocks[failure.dest]? with
              | none => simp [hd] at hf
              | some d =>
                simp only [hd] at hf
                cases hdt : d.term <;> simp only [hdt] at hf <;> try contradiction
                simp [runBlocks, hd, hdt, runCalls, hi]
        · simp [hf] at h
      case branch condition yes no =>
        obtain ⟨c, hc, ho⟩ := Option.bind_eq_some_iff.mp h
        rw [hc, Option.bind_some]
        exact ih _ _ _ ho
      case jump e => exact ih _ _ _ h
      case ret tok v =>
        obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [hn, runCalls]
      case fail tok => cases h

/-! ## Canonical execution functions of storage programs -/

section Canonical
open StorageFunction

theorem blocks_step {steps : List StorageEffects.Op} (r : Int) {i : Nat} {op : StorageEffects.Op}
    (h : steps[i]? = some op) :
    (executionBlocks steps r)[i]? = some (blockOf (steps.length + 1) i op) := by
  have lt : i < steps.length := (List.getElem?_eq_some_iff.mp h).1
  simp only [executionBlocks, List.getElem?_toArray, List.append_assoc]
  rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map, List.getElem?_zipIdx, h]
  simp

theorem blocks_exit (steps : List StorageEffects.Op) (r : Int) :
    (executionBlocks steps r)[steps.length]? =
      some ⟨#[], #[⟨.integer r, []⟩], .ret ⟨steps.length⟩ ⟨steps.length, 0⟩⟩ := by
  simp only [executionBlocks, List.getElem?_toArray, List.append_assoc]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem blocks_fail {steps : List StorageEffects.Op} (r : Int) {i : Nat} {c : Call}
    (h : steps[i]? = some (.call c)) : failsAt (executionBlocks steps r) (steps.length + 1) = true := by
  have any : steps.any (·.call?.isSome) = true :=
    List.any_eq_true.mpr ⟨_, List.mem_of_getElem? h, rfl⟩
  simp only [failsAt, executionBlocks, List.getElem?_toArray, List.append_assoc, any, ite_true]
  rw [List.getElem?_append_right (by simp)]
  simp

private theorem loop_succeeding (steps : List StorageEffects.Op) (r : Int) :
    ∀ k (acc : List Call) (pc : Nat) (acc' : List Call),
      pathLoop steps.toArray k (acc, pc) = (acc', steps.length) →
      ∃ w, acc' = w.reverse ++ acc ∧ succeeding (executionBlocks steps r) (k + 1) pc = some (w, r) := by
  have exit : ∀ k, succeeding (executionBlocks steps r) (k + 1) steps.length = some ([], r) := by
    intro k
    rw [succeeding.eq_2, blocks_exit]
    simp [intAt]
  intro k
  induction k with
  | zero =>
    intro acc pc acc' h
    simp only [pathLoop, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, exit 0⟩
  | succ k ih =>
    intro acc pc acc' h
    simp only [pathLoop, List.getElem?_toArray] at h
    cases hs : steps[pc]? with
    | none =>
      simp only [hs, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simp, exit (k + 1)⟩
    | some op =>
      rw [succeeding.eq_2, blocks_step r hs]
      cases op with
      | call c =>
        simp only [hs] at h
        obtain ⟨w, hw, run⟩ := ih _ _ _ h
        refine ⟨c :: w, by simp [hw], ?_⟩
        simp [blockOf, blocks_fail r hs, run]
      | branch condition target =>
        simp only [hs] at h
        obtain ⟨w, hw, run⟩ := ih _ _ _ h
        refine ⟨w, hw, ?_⟩
        simpa [blockOf, boolAt] using run
      | jump target =>
        simp only [hs] at h
        obtain ⟨w, hw, run⟩ := ih _ _ _ h
        exact ⟨w, hw, by simpa [blockOf] using run⟩

/-- The canonical execution function of a selected path succeeds along it and
returns its Int. -/
theorem path_succeeding {steps : List StorageEffects.Op} {w : List Call} (r : Int)
    (h : StorageEffects.path steps.toArray = some w) :
    succeeding (executionBlocks steps r) (steps.length + 1) 0 = some (w, r) := by
  rw [path_loop] at h
  simp only [List.size_toArray] at h
  split at h
  · rename_i ends
    obtain ⟨w', hw, run⟩ := loop_succeeding steps r steps.length [] 0 _
      (Prod.ext rfl ends)
    cases Option.some.inj h
    simpa [hw] using run
  · cases h

end Canonical

/-! ## Observers of the storage stages -/

/-- The physical calls of a logical storage plan as the storage checker lowers
it, in order on the path its literal conditions select. -/
def planTrace (plan : List Storage.Statement) : Option (List Call) :=
  match Storage.Native.lower 4096 {} plan with
  | .ok (_, code) => (StorageEffects.selectedInstructions code).bind StorageEffects.resolveCalls
  | .error _ => none

/-- A checked resource program: the returned Core module, the Core body of its
terminal value and its checked storage plan. -/
structure StorageSource where
  module : Core.Module
  body : Core.Term
  plan : List Storage.Statement

/-- The calls of the plan and the Int of the terminal body, with Core fuel as
the budget. -/
def storageSource : Observer StorageSource (List Call × Int) where
  run s fuel := (Core.Semantics.eval s.module fuel (fun _ => none) s.body).bind fun
    | .integer n => (planTrace s.plan).map (·, n)
    | _ => none
  mono _ _ := Extends.bind (fun _ h => FiniteEntryEvaluation.eval_succ h) fun _ => Extends.refl _

/-- The calls of the grouped plan and the returned Int of the single
optimization function. -/
def logical : Observer (MidIR.Module .optimization) (List Call × Int) := total fun m =>
  match m.functions.toList with
  | [f] => (StorageFunction.statements f).bind fun (groups, n) =>
    (planTrace (groups.flatMap Prod.fst)).map (·, n)
  | _ => none

/-- The succeeding path of the single execution function, with fuel as the budget. -/
def physical : Observer (MidIR.Module .execution) (List Call × Int) where
  run m fuel := match m.functions.toList with
    | [f] => succeeding f.blocks fuel 0
    | _ => none
  mono m n := by
    split
    · exact succeeding_extends _ n 0
    · exact Extends.refl _

/-- The returned Int read as the process status. -/
def traceStatus (o : List Call × Int) : Option (List Call × UInt8) := some (o.1, ExitMain.statusOf o.2)

/-- The selected path and the status of a modeled LLVM module with a step. -/
def modelTrace : Observer StorageModule.Code (List Call × UInt8) := total fun c =>
  if c.steps.isEmpty then none else (StorageEffects.path c.steps.toArray).map (·, c.status)

/-- Core-to-Opt: the checked plan and terminal value against the optimization module. -/
def sourceToLogical : StorageSource → MidIR.Module .optimization → Witness (List Call × Int) → Bool :=
  validate storageSource logical

/-- Opt-to-Exec. -/
def logicalToPhysical :
    MidIR.Module .optimization → MidIR.Module .execution → Witness (List Call × Int) → Bool :=
  validate logical physical

/-- Exec-to-modeled LLVM, through the process status. -/
def physicalToModel : MidIR.Module .execution → StorageModule.Code → Witness (List Call × UInt8) → Bool :=
  validate (physical.map traceStatus) modelTrace

/-- Modeled LLVM to bytes. -/
def modelToBytes : StorageModule.Code → List UInt8 → Witness (List Call × UInt8) → Bool :=
  validate modelTrace (parsed StorageModule.parse modelTrace)

/-! ## Observations under a foreign runtime

A runtime is a state and a response function. It returns the next state and
whether a call succeeded, so a state that counts calls gives any sequence of
responses. -/

/-- The run of an ordered call trace that returns an Int: calls in order up to
the first failure, then the failed exit, or the status of the Int. -/
def outcome {σ : Type} (state : σ) (invoke : σ → Call → σ × Bool) (o : List Call × Int) :
    Option (List Call × Exit) :=
  some (runCalls invoke (ExitMain.statusOf o.2) state o.1)

/-- The checked plan performs its resolved calls and returns the terminal Int. -/
def sourceRun {σ : Type} (state : σ) (invoke : σ → Call → σ × Bool) :
    Observer StorageSource (List Call × Exit) :=
  storageSource.map (outcome state invoke)

/-- A logical plan performs the calls the storage checker resolves. -/
def logicalRun {σ : Type} (state : σ) (invoke : σ → Call → σ × Bool) :
    Observer (MidIR.Module .optimization) (List Call × Exit) :=
  logical.map (outcome state invoke)

/-- The blocks of the single execution function under the runtime. -/
def physicalRun {σ : Type} (state : σ) (invoke : σ → Call → σ × Bool) :
    Observer (MidIR.Module .execution) (List Call × Exit) where
  run m fuel := match m.functions.toList with
    | [f] => runBlocks invoke f.blocks fuel 0 state
    | _ => none
  mono m n := by
    split
    · exact runBlocks_extends invoke _ n 0 state
    · exact Extends.refl _

/-- The model evaluator of a modeled LLVM module with an acquired arena. -/
def modelRun {σ : Type} (state : σ) (invoke : σ → Call → σ × Bool) :
    Observer StorageModule.Code (List Call × Exit) :=
  total fun c => some (c.run (some state) invoke)

theorem physical_run {σ : Type} (state : σ) (invoke : σ → Call → σ × Bool) {m : MidIR.Module .execution}
    {o : List Call × Int} (h : physical.Behaves m o) :
    (physicalRun state invoke).Behaves m (runCalls invoke (ExitMain.statusOf o.2) state o.1) := by
  obtain ⟨b, hb⟩ := h
  have run := hb b (Nat.le_refl _)
  simp only [physical] at run
  refine (physicalRun state invoke).persists (n := b) ?_
  simp only [physicalRun]
  split
  · rename_i f hf
    simp only [hf] at run
    exact succeeding_run invoke f.blocks b 0 state o run
  · rename_i hf
    split at run
    · rename_i f' hf'
      exact absurd hf' (hf f')
    · cases run

theorem model_run {σ : Type} (state : σ) (invoke : σ → Call → σ × Bool) {c : StorageModule.Code}
    {o : List Call × UInt8} (h : modelTrace.Behaves c o) :
    (modelRun state invoke).Behaves c (runCalls invoke o.2 state o.1) := by
  rw [modelTrace, total_behaves] at h
  rw [modelRun, total_behaves]
  split at h
  · cases h
  · rename_i nonempty
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [StorageModule.Code.run, nonempty, hw]

private theorem refines_of {α β P : Type} {B : Observer α P} {A : Observer β P} {x : α} {y : β} {p : P}
    (hb : B.Behaves x p) (ha : A.Behaves y p) : Refines B.Behaves A.Behaves x y :=
  ⟨⟨p, ha⟩, fun _ h => A.unique ha h ▸ hb⟩

/-- Soundness of Core-to-Opt for every witness and every runtime. -/
theorem sourceToLogical_sound {s : StorageSource} {m : MidIR.Module .optimization} {w : Witness (List Call × Int)}
    (h : sourceToLogical s m w = true) {σ : Type} (state : σ) (invoke : σ → Call → σ × Bool) :
    Refines (sourceRun state invoke).Behaves (logicalRun state invoke).Behaves s m :=
  have v := validate_sound _ _ _ _ _ h
  refines_of (storageSource.map_behaves _ v.2.1 rfl) (logical.map_behaves _ v.2.2 rfl)

/-- Soundness of Opt-to-Exec for every witness and every runtime: the blocks of
the execution function perform the calls of the logical plan. -/
theorem logicalToPhysical_sound {m : MidIR.Module .optimization} {e : MidIR.Module .execution}
    {w : Witness (List Call × Int)} (h : logicalToPhysical m e w = true)
    {σ : Type} (state : σ) (invoke : σ → Call → σ × Bool) :
    Refines (logicalRun state invoke).Behaves (physicalRun state invoke).Behaves m e :=
  have v := validate_sound _ _ _ _ _ h
  refines_of (logical.map_behaves _ v.2.1 rfl) (physical_run state invoke v.2.2)

/-- Soundness of Exec-to-model for every witness and every runtime. -/
theorem physicalToModel_sound {e : MidIR.Module .execution} {c : StorageModule.Code}
    {w : Witness (List Call × UInt8)} (h : physicalToModel e c w = true)
    {σ : Type} (state : σ) (invoke : σ → Call → σ × Bool) :
    Refines (physicalRun state invoke).Behaves (modelRun state invoke).Behaves e c := by
  have v := validate_sound _ _ _ _ _ h
  obtain ⟨o, ho, fo⟩ := physical.behaves_of_map traceStatus v.2.1
  have same : (o.1, ExitMain.statusOf o.2) = w.observation := Option.some.inj fo
  have model := model_run state invoke (c := c) v.2.2
  rw [← same] at model
  exact refines_of (physical_run state invoke ho) model

/-- Soundness of model-to-bytes for every witness and every runtime. -/
theorem modelToBytes_sound {c : StorageModule.Code} {bytes : List UInt8} {w : Witness (List Call × UInt8)}
    (h : modelToBytes c bytes w = true) {σ : Type} (state : σ) (invoke : σ → Call → σ × Bool) :
    Refines (modelRun state invoke).Behaves (parsed StorageModule.parse (modelRun state invoke)).Behaves c bytes := by
  have v := validate_sound _ _ _ _ _ h
  obtain ⟨b, hb⟩ := v.2.2
  obtain ⟨c', read, _⟩ := Option.bind_eq_some_iff.mp (hb b (Nat.le_refl _))
  have after := model_run state invoke ((parsed_behaves modelTrace read _).mp v.2.2)
  exact refines_of (model_run state invoke v.2.1) ((parsed_behaves _ read _).mpr after)

/-! ## Published storage programs -/

section Published
open LLVM.StorageProgram (Artifact)

/-- The checked resource program behind a published storage artifact. -/
def sourceOf {json : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput json main}
    {header : TargetHeader} (a : Artifact req header) : StorageSource :=
  ⟨req.checked.values.compiled.core.module, a.core.body,
    (req.checked.execution a.entry a.selected).checked.statements⟩

theorem planTrace_lowered {plan : List Storage.Statement} (l : StorageEffects.Lowered plan) :
    planTrace plan = some l.checked.trace := by
  obtain ⟨opt, original, exe, checked⟩ := l
  subst original
  unfold planTrace
  rw [checked.lowered]
  exact checked.fromInstructions

private theorem execute_parts {m : MidIR.Module .optimization} {e : MidIR.Module .execution}
    (h : StorageFunction.Module.execute m = some e) :
    ∃ f groups n, ∃ lowered : StorageEffects.Lowered (groups.flatMap Prod.fst),
      m.functions.toList = [f] ∧ StorageFunction.statements f = some (groups, n) ∧
      e.functions.toList = [StorageFunction.execution (StorageFunction.Identity.of f)
        (StorageEffects.operations lowered.exe) n] := by
  unfold StorageFunction.Module.execute at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · rename_i f hf
    cases hg : StorageFunction.execute m.env f with
    | none => simp [hg] at h
    | some g =>
    have he : e.functions = #[g] := by
      simp only [hg, guard, Option.bind_some] at h
      split at h
      · cases Option.some.inj h
        rfl
      · simp [failure] at h
    unfold StorageFunction.execute at hg
    simp only [bind, Option.bind_eq_some_iff] at hg
    obtain ⟨_, _, ⟨groups, n⟩, hs, lowered, hl, _, _, hg⟩ := hg
    cases Option.some.inj hg
    exact ⟨f, groups, n, lowered, hf, hs, by rw [he]⟩
  · cases h

/-- The modeled module of a program that calls GEMM or a diagonal pair has a step. -/
theorem steps_of_calls {c : StorageModule.Code}
    (calls : (c.calls.any fun call => call.target == .gemm || call.target == .diagonalPair) = true) :
    c.steps.isEmpty = false := by
  cases h : c.steps with
  | nil => simp [StorageModule.Code.calls, h] at calls
  | cons _ _ => rfl

/-- Each stage observation of a published storage program: the checked call
trace and the terminal Int, or its status. -/
theorem published_observations {json : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput json main}
    {header : TargetHeader} (a : Artifact req header) (nonempty : a.model.steps.isEmpty = false) :
    storageSource.Behaves (sourceOf a) (a.effects.checked.trace, a.result) ∧
    logical.run a.optimized 0 = some (a.effects.checked.trace, a.result) ∧
    physical.run a.executed (a.model.steps.length + 1) = some (a.effects.checked.trace, a.result) ∧
    modelTrace.run a.model 0 = some (a.effects.checked.trace, ExitMain.statusOf a.result) := by
  obtain ⟨f, groups, n, lowered, hf, hs, he⟩ := execute_parts a.phase
  have exe : physical.Behaves a.executed (lowered.checked.trace, n) :=
    physical.persists (n := (StorageEffects.operations lowered.exe).length + 1) (by
      simp only [physical, he]
      exact path_succeeding n lowered.checked.fromGraph)
  have steps : a.model.steps = StorageEffects.operations a.effects.exe := a.model_steps
  have read : physical.run a.executed (a.model.steps.length + 1) = some (a.effects.checked.trace, a.result) := by
    have back := a.readBack
    simp only [StorageFunction.mainSteps, he] at back
    simp only [physical, he, StorageFunction.steps_blocks back, steps]
    exact path_succeeding a.result a.effects.checked.fromGraph
  have same := physical.unique exe (physical.persists read)
  simp only [Prod.mk.injEq] at same
  obtain ⟨trace, result⟩ := same
  obtain ⟨bound, evaluates⟩ := StorageProgram.terminal_evaluates a.terminal
  refine ⟨storageSource.persists (n := bound) ?_, ?_, read, ?_⟩
  · simp [storageSource, sourceOf, evaluates bound (Nat.le_refl _), planTrace_lowered a.effects]
  · have opt : a.optimized.functions.toList = [f] := hf
    simp [logical, total, opt, hs, planTrace_lowered lowered, trace, result]
  · have path : StorageEffects.path a.model.steps.toArray = some a.effects.checked.trace := by
      rw [steps]; exact a.effects.checked.fromGraph
    simp only [modelTrace, total, nonempty, path, Bool.false_eq_true, ite_false, Option.map_some]
    rfl

/-- The checked resource program behind any published storage program, with or
without steps, performs the checked call trace and returns its terminal Int. -/
theorem published_source {json : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput json main}
    {header : TargetHeader} (a : Artifact req header) :
    storageSource.Behaves (sourceOf a) (a.effects.checked.trace, a.result) := by
  obtain ⟨bound, evaluates⟩ := StorageProgram.terminal_evaluates a.terminal
  exact storageSource.persists (n := bound)
    (by simp [storageSource, sourceOf, evaluates bound (Nat.le_refl _), planTrace_lowered a.effects])

/-- A published storage program with steps passes every stage with the
checked call trace and terminal Int. For every runtime, each stage refines the
previous one, and the bytes refine the checked resource program: they perform
its calls in order up to the first failure and exit with the status of its
terminal Int. -/
theorem published_validated {json : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput json main}
    {header : TargetHeader} (a : Artifact req header) (bytes : List UInt8)
    (read : StorageModule.parse bytes = some a.model) (nonempty : a.model.steps.isEmpty = false) :
    ∃ fuel, sourceToLogical (sourceOf a) a.optimized ⟨fuel, 0, (a.effects.checked.trace, a.result)⟩ = true ∧
      logicalToPhysical a.optimized a.executed
        ⟨0, a.model.steps.length + 1, (a.effects.checked.trace, a.result)⟩ = true ∧
      physicalToModel a.executed a.model
        ⟨a.model.steps.length + 1, 0, (a.effects.checked.trace, ExitMain.statusOf a.result)⟩ = true ∧
      modelToBytes a.model bytes ⟨0, 0, (a.effects.checked.trace, ExitMain.statusOf a.result)⟩ = true ∧
      ∀ {σ : Type} (state : σ) (invoke : σ → Call → σ × Bool),
        Refines (sourceRun state invoke).Behaves (logicalRun state invoke).Behaves (sourceOf a) a.optimized ∧
        Refines (logicalRun state invoke).Behaves (physicalRun state invoke).Behaves a.optimized a.executed ∧
        Refines (physicalRun state invoke).Behaves (modelRun state invoke).Behaves a.executed a.model ∧
        Refines (modelRun state invoke).Behaves (parsed StorageModule.parse (modelRun state invoke)).Behaves
          a.model bytes ∧
        Refines (sourceRun state invoke).Behaves (parsed StorageModule.parse (modelRun state invoke)).Behaves
          (sourceOf a) bytes ∧
        (sourceRun state invoke).Behaves (sourceOf a)
          (runCalls invoke (ExitMain.statusOf a.result) state a.effects.checked.trace) := by
  obtain ⟨⟨bound, src⟩, opt, exe, model⟩ := published_observations a nonempty
  have v1 : sourceToLogical (sourceOf a) a.optimized ⟨bound, 0, (a.effects.checked.trace, a.result)⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨src bound (Nat.le_refl _), opt⟩
  have v2 : logicalToPhysical a.optimized a.executed
      ⟨0, a.model.steps.length + 1, (a.effects.checked.trace, a.result)⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨opt, exe⟩
  have v3 : physicalToModel a.executed a.model
      ⟨a.model.steps.length + 1, 0, (a.effects.checked.trace, ExitMain.statusOf a.result)⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨by simp [Observer.map, exe, traceStatus], model⟩
  have v4 : modelToBytes a.model bytes ⟨0, 0, (a.effects.checked.trace, ExitMain.statusOf a.result)⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨model, by simp [parsed, read, model]⟩
  refine ⟨bound, v1, v2, v3, v4, fun state invoke => ?_⟩
  have r1 := sourceToLogical_sound v1 state invoke
  have r2 := logicalToPhysical_sound v2 state invoke
  have r3 := physicalToModel_sound v3 state invoke
  have r4 := modelToBytes_sound v4 state invoke
  exact ⟨r1, r2, r3, r4, ((r1.trans r2).trans r3).trans r4,
    storageSource.map_behaves _ ⟨bound, src⟩ rfl⟩

/-- A published storage program passes every stage with the checked call trace
and terminal Int. For every runtime, each stage refines the previous one, and
the bytes refine the checked resource program: they perform its calls in order
up to the first failure and exit with the status of its terminal Int. -/
theorem storage_validated {json : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput json main}
    {header : TargetHeader} (a : Artifact req header) (bytes : List UInt8)
    (read : StorageModule.parse bytes = some a.model)
    (calls : (a.model.calls.any fun c => c.target == .gemm || c.target == .diagonalPair) = true) :
    ∃ fuel, sourceToLogical (sourceOf a) a.optimized ⟨fuel, 0, (a.effects.checked.trace, a.result)⟩ = true ∧
      logicalToPhysical a.optimized a.executed
        ⟨0, a.model.steps.length + 1, (a.effects.checked.trace, a.result)⟩ = true ∧
      physicalToModel a.executed a.model
        ⟨a.model.steps.length + 1, 0, (a.effects.checked.trace, ExitMain.statusOf a.result)⟩ = true ∧
      modelToBytes a.model bytes ⟨0, 0, (a.effects.checked.trace, ExitMain.statusOf a.result)⟩ = true ∧
      ∀ {σ : Type} (state : σ) (invoke : σ → Call → σ × Bool),
        Refines (sourceRun state invoke).Behaves (logicalRun state invoke).Behaves (sourceOf a) a.optimized ∧
        Refines (logicalRun state invoke).Behaves (physicalRun state invoke).Behaves a.optimized a.executed ∧
        Refines (physicalRun state invoke).Behaves (modelRun state invoke).Behaves a.executed a.model ∧
        Refines (modelRun state invoke).Behaves (parsed StorageModule.parse (modelRun state invoke)).Behaves
          a.model bytes ∧
        Refines (sourceRun state invoke).Behaves (parsed StorageModule.parse (modelRun state invoke)).Behaves
          (sourceOf a) bytes ∧
        (sourceRun state invoke).Behaves (sourceOf a)
          (runCalls invoke (ExitMain.statusOf a.result) state a.effects.checked.trace) :=
  published_validated a bytes read (steps_of_calls calls)

/-- At each stage of a published storage program, a witness that claims another
call trace fails, whatever its budgets and its claimed result. -/
theorem storage_rejects {json : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput json main}
    {header : TargetHeader} (a : Artifact req header) (bytes : List UInt8)
    (read : StorageModule.parse bytes = some a.model)
    (calls : (a.model.calls.any fun c => c.target == .gemm || c.target == .diagonalPair) = true)
    (w : Witness (List Call × Int)) (w' : Witness (List Call × UInt8))
    (other : w.observation.1 ≠ a.effects.checked.trace) (other' : w'.observation.1 ≠ a.effects.checked.trace) :
    sourceToLogical (sourceOf a) a.optimized w = false ∧ logicalToPhysical a.optimized a.executed w = false ∧
      physicalToModel a.executed a.model w' = false ∧ modelToBytes a.model bytes w' = false := by
  obtain ⟨_, v1, v2, v3, v4, _⟩ := storage_validated a bytes read calls
  have ne : w.observation ≠ (a.effects.checked.trace, a.result) := fun h => other (by rw [h])
  have ne' : w'.observation ≠ (a.effects.checked.trace, ExitMain.statusOf a.result) :=
    fun h => other' (by rw [h])
  exact ⟨validate_rejects _ _ _ _ _ _ v1 ne, validate_rejects _ _ _ _ _ _ v2 ne,
    validate_rejects _ _ _ _ _ _ v3 ne', validate_rejects _ _ _ _ _ _ v4 ne'⟩

/-- The example of `compiler-ir.stage-validation`: a witness that keeps the
returned Int and status but drops one ordered call fails every stage. -/
theorem dropped_effect_rejects {json : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput json main}
    {header : TargetHeader} (a : Artifact req header) (bytes : List UInt8)
    (read : StorageModule.parse bytes = some a.model)
    (calls : (a.model.calls.any fun c => c.target == .gemm || c.target == .diagonalPair) = true)
    {i : Nat} (lt : i < a.effects.checked.trace.length) (before after : Nat) :
    let dropped := a.effects.checked.trace.eraseIdx i
    sourceToLogical (sourceOf a) a.optimized ⟨before, after, (dropped, a.result)⟩ = false ∧
      logicalToPhysical a.optimized a.executed ⟨before, after, (dropped, a.result)⟩ = false ∧
      physicalToModel a.executed a.model ⟨before, after, (dropped, ExitMain.statusOf a.result)⟩ = false ∧
      modelToBytes a.model bytes ⟨before, after, (dropped, ExitMain.statusOf a.result)⟩ = false := by
  have shorter : a.effects.checked.trace.eraseIdx i ≠ a.effects.checked.trace := fun h => by
    have := congrArg List.length h
    rw [List.length_eraseIdx_of_lt lt] at this
    omega
  exact storage_rejects a bytes read calls _ _ shorter shorter

end Published
