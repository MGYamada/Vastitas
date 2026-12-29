import VastitasOracle.StageValidation
import VastitasOracle.ResourceProgram

set_option autoImplicit false

/-! Stage validation of resource programs (#752).

A resource program is observed through its ordered foreign calls and its exit
under a runtime. The runtime is a state and a response function that returns
the next state and whether a call succeeded. Each stage has a symbolic
observation: the calls of the run in which every call succeeds, and the returned
Int or its status. A run that stops at a guard of storage with run-time extents
has no Int. The generic validator compares these observations with an untrusted
witness. For every runtime, the symbolic observation determines the run: the
calls in order up to the first failure, then the failed exit or the status of
the Int. So acceptance gives refinement under every sequence of foreign
responses.

The semantics of each stage:
- the checked resource entry: a run of its schedule with the Core values of its
  scalar bodies, and the calls that the storage checker resolves for the plan
  with the arms and the extents of this run;
- the optimization module: the run of its entry, whose actions take the places
  of the calls that the storage checker resolved for them;
- the execution module: its blocks, where each `invoke` follows the normal or
  failure edge that the runtime selects;
- the modeled LLVM module: its process with an acquired arena;
- the bytes: the model of their parse.

A published resource program passes every stage with the checked call trace,
and a witness that drops one call fails each stage. -/
namespace VastitasOracle.StageValidation
open VastitasKernel VastitasKernel.Indexed VastitasKernel.LLVM VastitasKernel.MidIR
open VastitasKernel.Indexed.Core.Semantics
open MidIR.StorageEffects (Call Site planCalls)
open MidIR.StorageEntry (source traceEntry plannedCalls)
open HostRun (Host accept runCalls)
open ResourceProgram (processCalls process ended ended_runCalls)

/-! ## Observers of the stages -/

/-- The checked resource entry of a request and the slot that it returns. -/
structure StorageSource where
  {json : Lean.Json}
  {main : Bool}
  req : PackageLink.Request json main
  entry : Nat
  selected : req.input.entry = some entry
  result : Storage.Symbol

/-- What a run leaves: its calls, and its Int unless it stopped at a guard. -/
abbrev Trace := List Call × Option Int

/-- The Int of a run with the calls that it leaves. -/
private def integer : Option Value → Option (List Call) → Option Trace
  | some (.integer n), calls => calls.map (·, some n)
  | none, calls => calls.map (·, none)
  | _, _ => none

private theorem integer_map (value : Option Int) (calls : Option (List Call)) :
    integer (value.map .integer) calls = calls.map (·, value) := by cases value <;> rfl

private theorem of_integer {value : Option Value} {calls : Option (List Call)} {o : Trace}
    (h : integer value calls = some o) : value = o.2.map .integer ∧ calls = some o.1 := by
  unfold integer at h
  split at h
  · obtain ⟨_, rfl, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, rfl, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, rfl⟩
  · cases h

/-- The calls of the plan of a run and its Int, with Core fuel as the budget. -/
def storageSource : Observer StorageSource Trace where
  run s fuel := (source s.req s.entry s.selected s.result fuel).bind fun (value, plan) =>
    integer value ((planCalls plan).map Prod.snd)
  mono _ _ := Extends.bind (fun _ h => StorageEntry.source_stable h _ (Nat.le_succ _)) fun _ => Extends.refl _

/-- The optimization module of a resource program. Its actions name loans and
owners. `places` gives the place of the physical call of each action, in the
order of the blocks, as the storage checker resolves it for the whole schedule. -/
structure Logical where
  module : MidIR.Module .optimization
  places : List (Site Storage.Symbol)

def entryOf {p : Phase} (m : MidIR.Module p) : Option (MidIR.Function p) := do m.functions[← m.entry]?

/-- The calls of the entered blocks and the returned Int, with the call depth as
the budget. -/
def logical : Observer Logical Trace where
  run l depth := (entryOf l.module).bind fun f =>
    (traceEntry l.module depth).bind fun t => integer t.value (plannedCalls f l.places t)
  mono l depth := Extends.bind (Extends.refl _) fun _ =>
    Extends.bind (traceEntry_extends l.module depth) fun _ => Extends.refl _

/-- The same for the execution module, whose blocks hold their calls. The entry
must pass the type check, which leads each failed call to the first-error exit. -/
def physical : Observer (MidIR.Module .execution) Trace where
  run m depth := (entryOf m).bind fun f =>
    if f.typed m.env then (traceEntry m depth).bind fun t => integer t.value (some t.calls) else none
  mono m depth := Extends.bind (Extends.refl _) fun f => by
    split
    · exact Extends.bind (traceEntry_extends m depth) fun _ => Extends.refl _
    · exact Extends.refl _

/-- The returned Int read as the process status. -/
def traceStatus (o : Trace) : Option (List Call × Option UInt8) := some (o.1, o.2.map exitStatus)

private theorem process_extends {σ : Type} (c : LLVM.ExactFlow.Code) (depth : Nat) (host : Host σ) (state : Option σ) :
    Extends (process c depth host state) (process c (depth + 1) host state) := by
  refine Extends.bind (Extends.refl _) fun _ => Extends.bind (Extends.refl _) fun f => ?_
  split
  · cases state with
    | none => exact Extends.refl _
    | some state =>
      exact Extends.bind (FlowRefinement.hostBlocks_mono host (FlowRefinement.invoke_stable c depth) c f _ _ _ _)
        fun _ => Extends.refl _
  · intro out h
    split at h
    next n ran => rw [FlowRefinement.runBlocks_mono (FlowRefinement.invoke_stable c depth) c f _ _ _ _ ran]; exact h
    next => cases h

/-- The process of a modeled LLVM module with an acquired arena. -/
def modelRun {σ : Type} (state : σ) (host : Host σ) : Observer LLVM.ExactFlow.Code (List Call × ResourceProgram.Exit) where
  run c depth := process c depth host (some state)
  mono c depth := process_extends c depth host _

/-- The calls and the status of a checked module in the run in which every call
succeeds. The first-error exit of this run comes from a guard. -/
def modelTrace : Observer LLVM.ExactFlow.Code (List Call × Option UInt8) where
  run c depth := if c.valid then (process c depth accept (some ())).bind fun
    | (calls, .success status) => some (calls, some status)
    | (calls, .failed) => some (calls, none)
    | _ => none else none
  mono c depth := by
    split
    · exact Extends.bind (process_extends c depth _ _) fun _ => Extends.refl _
    · exact Extends.refl _

/-- Core-to-Opt: the checked entry against the optimization module. -/
def sourceToLogical : StorageSource → Logical → Witness Trace → Bool :=
  validate storageSource logical

/-- Opt-to-Exec. -/
def logicalToPhysical : Logical → MidIR.Module .execution → Witness Trace → Bool :=
  validate logical physical

/-- Exec-to-modeled LLVM, through the process status. -/
def physicalToModel : MidIR.Module .execution → LLVM.ExactFlow.Code → Witness (List Call × Option UInt8) → Bool :=
  validate (physical.map traceStatus) modelTrace

/-- Modeled LLVM to bytes. -/
def modelToBytes : LLVM.ExactFlow.Code → List UInt8 → Witness (List Call × Option UInt8) → Bool :=
  validate modelTrace (parsed LLVM.ExactFlow.parse modelTrace)

/-! ## Observations under a foreign runtime

A runtime is a state and a response function. It returns the next state and
whether a call succeeded, so a state that counts calls gives any sequence of
responses. -/

/-- The run of an ordered call trace: calls in order up to the first failure,
then the failed exit, or the status of the Int. -/
def outcome {σ : Type} (state : σ) (host : Host σ) (o : Trace) : Option (List Call × ResourceProgram.Exit) :=
  some (processCalls host (o.2.map exitStatus) state o.1)

/-- The checked entry performs its resolved calls and returns its Int. -/
def sourceRun {σ : Type} (state : σ) (host : Host σ) : Observer StorageSource (List Call × ResourceProgram.Exit) :=
  storageSource.map (outcome state host)

/-- An optimization module performs the calls that the storage checker resolves. -/
def logicalRun {σ : Type} (state : σ) (host : Host σ) : Observer Logical (List Call × ResourceProgram.Exit) :=
  logical.map (outcome state host)

/-- The blocks of the entry of an execution module under the runtime. -/
def physicalRun {σ : Type} (state : σ) (host : Host σ) : Observer (MidIR.Module .execution) (List Call × ResourceProgram.Exit) where
  run m depth := (hostEntry host m state depth).bind ended
  mono m depth := Extends.bind (hostEntry_extends host m state depth) fun _ => Extends.refl _

/-- Every runtime follows the run in which every call succeeds until its first
failed call. -/
theorem physical_run {σ : Type} (state : σ) (host : Host σ) {m : MidIR.Module .execution}
    {o : Trace} (h : physical.Behaves m o) :
    (physicalRun state host).Behaves m (processCalls host (o.2.map exitStatus) state o.1) := by
  obtain ⟨b, hb⟩ := h
  have run := hb b (Nat.le_refl _)
  refine (physicalRun state host).persists (n := b) ?_
  cases b with
  | zero =>
    obtain ⟨f, _, run⟩ := Option.bind_eq_some_iff.mp run
    split at run
    · cases run
    · cases run
  | succ depth =>
    simp only [physical, entryOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨f, ⟨i, entry, at_⟩, run⟩ := run
    split at run
    next typed =>
      obtain ⟨t, trace, run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨value, calls⟩ := of_integer run
      simp only [traceEntry, entry, at_, Option.bind_eq_bind, Option.bind_some] at trace
      simp only [physicalRun, hostEntry, entry, at_, Option.bind_eq_bind, Option.bind_some]
      refine (congrArg (·.bind ended) (StorageEntry.trace_host Evaluation.noCells typed trace host state)).trans ?_
      simp only [value, Option.some.inj calls, Option.bind_some, ended_runCalls]
    next => cases run

theorem model_run {σ : Type} (state : σ) (host : Host σ) {c : LLVM.ExactFlow.Code}
    {o : List Call × Option UInt8} (h : modelTrace.Behaves c o) :
    (modelRun state host).Behaves c (processCalls host o.2 state o.1) := by
  obtain ⟨b, hb⟩ := h
  have run := hb b (Nat.le_refl _)
  refine (modelRun state host).persists (n := b) ?_
  simp only [modelTrace] at run
  split at run
  next valid =>
    obtain ⟨⟨calls, exit⟩, run, same⟩ := Option.bind_eq_some_iff.mp run
    simp only [process, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨i, entry, f, at_, run⟩ := run
    split at run
    next effects =>
      obtain ⟨⟨calls', value⟩, ran, finish⟩ := Option.bind_eq_some_iff.mp run
      have ends : ∃ n : Option Int, value = n.map .integer ∧ o = (calls', n.map exitStatus) := by
        cases value with
        | none => cases finish; cases same; exact ⟨none, rfl, rfl⟩
        | some v => cases v <;> cases finish; cases same; exact ⟨some _, rfl, rfl⟩
      obtain ⟨n, rfl, rfl⟩ := ends
      simp only [modelRun, process, entry, at_, effects, Option.bind_eq_bind, Option.bind_some, ite_true,
        FlowRefinement.host_of_accept host _ c (FlowRefinement.stops_of_valid valid at_) _ _ _ state _ _ ran,
        ended_runCalls]
    next =>
      split at run <;> cases run
      cases same
  next => cases run

private theorem refines_of {α β P : Type} {B : Observer α P} {A : Observer β P} {x : α} {y : β} {p : P}
    (hb : B.Behaves x p) (ha : A.Behaves y p) : Refines B.Behaves A.Behaves x y :=
  ⟨⟨p, ha⟩, fun _ h => A.unique ha h ▸ hb⟩

/-- Soundness of Core-to-Opt for every witness and every runtime. -/
theorem sourceToLogical_sound {s : StorageSource} {l : Logical} {w : Witness Trace}
    (h : sourceToLogical s l w = true) {σ : Type} (state : σ) (host : Host σ) :
    Refines (sourceRun state host).Behaves (logicalRun state host).Behaves s l :=
  have v := validate_sound _ _ _ _ _ h
  refines_of (storageSource.map_behaves _ v.2.1 rfl) (logical.map_behaves _ v.2.2 rfl)

/-- Soundness of Opt-to-Exec for every witness and every runtime: the blocks of
the execution module perform the calls of the actions. -/
theorem logicalToPhysical_sound {l : Logical} {e : MidIR.Module .execution}
    {w : Witness Trace} (h : logicalToPhysical l e w = true)
    {σ : Type} (state : σ) (host : Host σ) :
    Refines (logicalRun state host).Behaves (physicalRun state host).Behaves l e :=
  have v := validate_sound _ _ _ _ _ h
  refines_of (logical.map_behaves _ v.2.1 rfl) (physical_run state host v.2.2)

/-- Soundness of Exec-to-model for every witness and every runtime. -/
theorem physicalToModel_sound {e : MidIR.Module .execution} {c : LLVM.ExactFlow.Code}
    {w : Witness (List Call × Option UInt8)} (h : physicalToModel e c w = true)
    {σ : Type} (state : σ) (host : Host σ) :
    Refines (physicalRun state host).Behaves (modelRun state host).Behaves e c := by
  have v := validate_sound _ _ _ _ _ h
  obtain ⟨o, ho, fo⟩ := physical.behaves_of_map traceStatus v.2.1
  have same : (o.1, o.2.map exitStatus) = w.observation := Option.some.inj fo
  have model := model_run state host (c := c) v.2.2
  rw [← same] at model
  exact refines_of (physical_run state host ho) model

/-- Soundness of model-to-bytes for every witness and every runtime. -/
theorem modelToBytes_sound {c : LLVM.ExactFlow.Code} {bytes : List UInt8} {w : Witness (List Call × Option UInt8)}
    (h : modelToBytes c bytes w = true) {σ : Type} (state : σ) (host : Host σ) :
    Refines (modelRun state host).Behaves (parsed LLVM.ExactFlow.parse (modelRun state host)).Behaves c bytes := by
  have v := validate_sound _ _ _ _ _ h
  obtain ⟨b, hb⟩ := v.2.2
  obtain ⟨c', read, _⟩ := Option.bind_eq_some_iff.mp (hb b (Nat.le_refl _))
  have after := model_run state host ((parsed_behaves modelTrace read _).mp v.2.2)
  exact refines_of (model_run state host v.2.1) ((parsed_behaves _ read _).mpr after)

/-! ## Published resource programs -/

section Published
open LLVM.ExactFlow (Artifact)
open MidIR.StorageEntry (Checked Performed)

variable {json : Lean.Json} {main : Bool} {req : PackageLink.Request json main} {header : TargetHeader}

/-- The checked resource entry behind a published module. -/
def sourceOf {linked : PackageLink.Linked req} (s : Checked linked) : StorageSource :=
  ⟨req, s.entry, s.selected, s.result⟩

/-- The optimization phase of a resource program with the places of its checked
calls. -/
def logicalOf {linked : PackageLink.Linked req} (s : Checked linked) : Logical := ⟨s.opt, s.places⟩

/-- The entry of a published resource program has a storage call or a guard on
some path. Its `main` creates an arena. -/
def Effects (a : Artifact req header) : Prop :=
  ∃ f, a.model.functions[a.linked.exe.functions.size]? = some f ∧ f.effects = true

/-- The entry of a published module has a storage call when its source run makes
one. -/
theorem effects_of_calls {a : Artifact req header} {s : Checked a.linked} (resource : a.assembled = .entry s)
    {fuel : Nat} {value : Option Int} (r : Performed s fuel value) (calls : r.calls ≠ []) : Effects a := by
  have lowered := a.lowered
  rw [resource] at lowered
  obtain ⟨f, found, runs⟩ := ResourceProgram.entry_process s lowered
  refine ⟨f, found, ?_⟩
  cases effects : f.effects with
  | true => rfl
  | false => exact absurd ((runs r accept).1 effects).1 calls

/-- The entry of a published module that stops at a guard has a first-error
exit. -/
theorem effects_of_stop {a : Artifact req header} {s : Checked a.linked} (resource : a.assembled = .entry s)
    {fuel : Nat} (r : Performed s fuel none) : Effects a := by
  have lowered := a.lowered
  rw [resource] at lowered
  obtain ⟨f, found, runs⟩ := ResourceProgram.entry_process s lowered
  refine ⟨f, found, ?_⟩
  cases effects : f.effects with
  | true => rfl
  | false =>
    obtain ⟨_, _, none, _⟩ := (runs r accept).1 effects
    cases none

/-- Each stage observation of a published resource program: the checked call
trace and the returned Int, or its status. A run that stops at a guard has
neither. -/
theorem published_observations {a : Artifact req header} {s : Checked a.linked} (resource : a.assembled = .entry s)
    {fuel : Nat} {value : Option Int} (r : Performed s fuel value) (stored : Effects a) :
    storageSource.run (sourceOf s) fuel = some (r.calls, value) ∧
    logical.run (logicalOf s) fuel = some (r.calls, value) ∧
    physical.run s.exe fuel = some (r.calls, value) ∧
    modelTrace.run a.model (fuel - 1) = some (r.calls, value.map exitStatus) := by
  have lowered := a.lowered
  rw [resource] at lowered
  obtain ⟨f, found, runs⟩ := ResourceProgram.entry_process s lowered
  obtain ⟨f', found', effects⟩ := stored
  cases Option.some.inj (found'.symm.trans found)
  have valid := (StorageEntry.perform_identity s.phase).2.2.2.2
  simp only [validFunction, Bool.and_eq_true] at valid
  have env : s.exe.env = a.linked.opt.env := (MidIR.execute_identity _ _ a.linked.executed).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [storageSource, sourceOf, r.ran, integer_map, r.planned]
  · have at_ : entryOf s.opt = some (MidIR.StorageEntry.function a.linked s.owner s.body) := by
      simp [entryOf, MidIR.StorageEntry.Checked.opt, MidIR.StorageEntry.withEntry]
    simp [logical, logicalOf, at_, r.optRan, r.optValue, integer_map, r.logical]
  · have at_ : entryOf s.exe = some s.performed := by
      simp [entryOf, MidIR.StorageEntry.Checked.exe, MidIR.StorageEntry.withEntry]
    simp [physical, at_, env, valid.1.1, r.exeRan, r.exeValue, integer_map, r.performed]
  · have ran := ((runs r accept).2 effects).2 ()
    simp only [modelTrace, FlowRefinement.translate_valid lowered, ite_true, ran, Option.bind_some, processCalls,
      HostRun.runCalls_accept]
    cases value <;> rfl

/-- A published resource program with an arena passes every stage with the
checked call trace and the returned Int. For every runtime, each stage refines
the previous one, and the bytes refine the checked resource entry: they perform
its calls in order up to the first failure and exit with the status of its
Int. -/
theorem published_validated {a : Artifact req header} {s : Checked a.linked} (resource : a.assembled = .entry s)
    {fuel : Nat} {value : Option Int} (r : Performed s fuel value) (bytes : List UInt8)
    (read : LLVM.ExactFlow.parse bytes = some a.model) (stored : Effects a) :
    sourceToLogical (sourceOf s) (logicalOf s) ⟨fuel, fuel, (r.calls, value)⟩ = true ∧
      logicalToPhysical (logicalOf s) s.exe ⟨fuel, fuel, (r.calls, value)⟩ = true ∧
      physicalToModel s.exe a.model ⟨fuel, fuel - 1, (r.calls, value.map exitStatus)⟩ = true ∧
      modelToBytes a.model bytes ⟨fuel - 1, fuel - 1, (r.calls, value.map exitStatus)⟩ = true ∧
      ∀ {σ : Type} (state : σ) (host : Host σ),
        Refines (sourceRun state host).Behaves (logicalRun state host).Behaves (sourceOf s) (logicalOf s) ∧
        Refines (logicalRun state host).Behaves (physicalRun state host).Behaves (logicalOf s) s.exe ∧
        Refines (physicalRun state host).Behaves (modelRun state host).Behaves s.exe a.model ∧
        Refines (modelRun state host).Behaves (parsed LLVM.ExactFlow.parse (modelRun state host)).Behaves
          a.model bytes ∧
        Refines (sourceRun state host).Behaves (parsed LLVM.ExactFlow.parse (modelRun state host)).Behaves
          (sourceOf s) bytes ∧
        (sourceRun state host).Behaves (sourceOf s) (processCalls host (value.map exitStatus) state r.calls) := by
  obtain ⟨src, opt, exe, model⟩ := published_observations resource r stored
  have v1 : sourceToLogical (sourceOf s) (logicalOf s) ⟨fuel, fuel, (r.calls, value)⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨src, opt⟩
  have v2 : logicalToPhysical (logicalOf s) s.exe ⟨fuel, fuel, (r.calls, value)⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨opt, exe⟩
  have v3 : physicalToModel s.exe a.model ⟨fuel, fuel - 1, (r.calls, value.map exitStatus)⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨by simp [Observer.map, exe, traceStatus], model⟩
  have v4 : modelToBytes a.model bytes ⟨fuel - 1, fuel - 1, (r.calls, value.map exitStatus)⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨model, by simp [parsed, read, model]⟩
  refine ⟨v1, v2, v3, v4, fun state host => ?_⟩
  have r1 := sourceToLogical_sound v1 state host
  have r2 := logicalToPhysical_sound v2 state host
  have r3 := physicalToModel_sound v3 state host
  have r4 := modelToBytes_sound v4 state host
  exact ⟨r1, r2, r3, r4, ((r1.trans r2).trans r3).trans r4,
    storageSource.map_behaves _ (storageSource.persists src) rfl⟩

/-- The checked resource entry behind any published program, with or without a
storage call, performs the checked call trace and returns its Int. -/
theorem published_source {linked : PackageLink.Linked req} {s : Checked linked} {fuel : Nat} {value : Option Int}
    (r : Performed s fuel value) : storageSource.Behaves (sourceOf s) (r.calls, value) :=
  storageSource.persists (n := fuel) (by simp [storageSource, sourceOf, r.ran, integer_map, r.planned])

/-- At each stage of a published resource program, a witness that claims another
call trace fails, whatever its budgets and its claimed result. -/
theorem storage_rejects {a : Artifact req header} {s : Checked a.linked} (resource : a.assembled = .entry s)
    {fuel : Nat} {value : Option Int} (r : Performed s fuel value) (bytes : List UInt8)
    (read : LLVM.ExactFlow.parse bytes = some a.model) (stored : Effects a)
    (w : Witness Trace) (w' : Witness (List Call × Option UInt8))
    (other : w.observation.1 ≠ r.calls) (other' : w'.observation.1 ≠ r.calls) :
    sourceToLogical (sourceOf s) (logicalOf s) w = false ∧ logicalToPhysical (logicalOf s) s.exe w = false ∧
      physicalToModel s.exe a.model w' = false ∧ modelToBytes a.model bytes w' = false := by
  obtain ⟨v1, v2, v3, v4, _⟩ := published_validated resource r bytes read stored
  have ne : w.observation ≠ (r.calls, value) := fun h => other (by rw [h])
  have ne' : w'.observation ≠ (r.calls, value.map exitStatus) := fun h => other' (by rw [h])
  exact ⟨validate_rejects _ _ _ _ _ _ v1 ne, validate_rejects _ _ _ _ _ _ v2 ne,
    validate_rejects _ _ _ _ _ _ v3 ne', validate_rejects _ _ _ _ _ _ v4 ne'⟩

/-- The example of `compiler-ir.stage-validation`: a witness that keeps the
returned Int and status but drops one ordered call fails every stage. -/
theorem dropped_effect_rejects {a : Artifact req header} {s : Checked a.linked} (resource : a.assembled = .entry s)
    {fuel : Nat} {value : Option Int} (r : Performed s fuel value) (bytes : List UInt8)
    (read : LLVM.ExactFlow.parse bytes = some a.model) {i : Nat} (lt : i < r.calls.length) (before after : Nat) :
    let dropped := r.calls.eraseIdx i
    sourceToLogical (sourceOf s) (logicalOf s) ⟨before, after, (dropped, value)⟩ = false ∧
      logicalToPhysical (logicalOf s) s.exe ⟨before, after, (dropped, value)⟩ = false ∧
      physicalToModel s.exe a.model ⟨before, after, (dropped, value.map exitStatus)⟩ = false ∧
      modelToBytes a.model bytes ⟨before, after, (dropped, value.map exitStatus)⟩ = false := by
  have shorter : r.calls.eraseIdx i ≠ r.calls := fun h => by
    have := congrArg List.length h
    rw [List.length_eraseIdx_of_lt lt] at this
    omega
  exact storage_rejects resource r bytes read
    (effects_of_calls resource r fun none => by simp [none] at lt) _ _ shorter shorter

end Published
end VastitasOracle.StageValidation
