import VastitasKernel.MidIR.CellReplay
import VastitasOracle.FlowRefinement
import VastitasOracle.StorageEntry
import VastitasOracle.ExactFold

set_option autoImplicit false

/-! Runs of a resource program under every storage runtime.

The entry of a resource program calls the generated storage runtime. This module gives
the run of the modeled LLVM module for any runtime: `main` creates the arena,
the entry performs its calls in order up to the first failure or a false guard
of storage with run-time extents, and both exits from an acquired arena release
it (`entry_process`). The calls are those that the storage checker resolves for
the plan of the source run (`source_run`). -/
namespace VastitasOracle.ResourceProgram
open VastitasKernel VastitasKernel.LLVM VastitasKernel.MidIR.StorageEntry
open VastitasKernel.LLVM.ExactFlow (Code Func Edge Block)
open VastitasKernel.MidIR.StorageEffects (Call Callee Site resolveInstruction diagonalCall_operands)
open VastitasKernel.MidIR.PackageLink (Request Linked)
open VastitasKernel.Indexed.Core.Semantics
open HostRun (Host Outcome accept runCalls runCalls_accept runCalls_prefix)
open FlowRefinement (hostBlocks runBlocks runOps)

/-! ## The process -/

/-- The exits of a process. A program without a storage call creates no arena.
Any other has a normal exit, a first-error exit and an exit for an arena that
it cannot create. -/
inductive Exit where
  | immediate (status : UInt8)
  | success (status : UInt8)
  | failed
  | unavailable
  deriving DecidableEq

/-- The exits that release the arena. -/
def Exit.releases : Exit → Bool
  | .success _ | .failed => true
  | .immediate _ | .unavailable => false

def Exit.status : Exit → UInt8
  | .success n | .immediate n => n
  | .failed | .unavailable => 1

/-- Perform the calls of an ordered list up to the first failure, from an
acquired arena. A program that stops at a guard has no `status` of its own. -/
def processCalls {σ : Type} (host : Host σ) (status : Option UInt8) (state : σ) (calls : List Call) : List Call × Exit :=
  let out := runCalls host status state calls
  (out.1, match out.2 with | some status => .success status | none => .failed)

/-- For every response of the foreign runtime, the performed calls form a
prefix, and the acquired arena has one release on either possible exit. -/
theorem acquired_run {σ : Type} (host : Host σ) (status : Option UInt8) (state : σ) (calls : List Call) :
    (processCalls host status state calls).1 <+: calls ∧
    (processCalls host status state calls).2.releases = true := by
  refine ⟨(runCalls_prefix host status calls state).1, ?_⟩
  simp only [processCalls]
  split <;> rfl

/-- A failed operation ends the run. No later operation runs. The first-error
exit releases the arena and returns status 1. -/
theorem stop_on_failure {σ : Type} {host : Host σ} {status state op next}
    (failed : host state op = (next, false)) (tail : List Call) :
    processCalls host status state (op :: tail) = ([op], .failed) ∧
    Exit.failed.releases = true ∧ Exit.failed.status = 1 := by
  simp [processCalls, runCalls, failed, Exit.releases, Exit.status]

/-- The exit after a run of the entry. -/
def ended : Outcome Value → Option (List Call × Exit)
  | (calls, some (.integer n)) => some (calls, .success (exitStatus n))
  | (calls, none) => some (calls, .failed)
  | _ => none

private theorem ended_cons (call : Call) (out : Outcome Value) :
    ended (call :: out.1, out.2) = (ended out).map fun p => (call :: p.1, p.2) := by
  obtain ⟨calls, value⟩ := out
  cases value with
  | none => rfl
  | some v => cases v <;> rfl

theorem ended_runCalls {σ : Type} (host : Host σ) (n : Option Int) : ∀ (calls : List Call) (state : σ),
    ended (runCalls host (n.map Value.integer) state calls) =
      some (processCalls host (n.map exitStatus) state calls)
  | [], _ => by cases n <;> rfl
  | call :: rest, state => by
    simp only [runCalls, processCalls]
    split
    next next _ => rw [ended_cons, ended_runCalls host n rest next]; rfl
    next => rfl

/-- The run of `main` for a module with an entry. An entry with a storage call
needs the arena, which the runtime may fail to create (`none`). `depth` bounds
the calls between the functions of the module. -/
def process {σ : Type} (c : Code) (depth : Nat) (host : Host σ) (arena : Option σ)
    (cells : MidIR.Evaluation.Cells := MidIR.Evaluation.noCells) : Option (List Call × Exit) := do
  let f ← c.functions[← c.entry]?
  if f.effects then match arena with
    | none => some ([], .unavailable)
    | some state => (hostBlocks host (FlowRefinement.invoke c depth) c f f.steps 0 [] state cells).bind ended
  else match runBlocks (FlowRefinement.invoke c depth) c f f.steps 0 [] with
    | some (.integer n) => some ([], .immediate (exitStatus n))
    | _ => none

/-- A run that ends releases an arena that it acquired, with or without a failed
call. This holds for every module and every call depth. -/
theorem process_releases {σ : Type} {c : Code} {f : Func} (found : (do c.functions[← c.entry]?) = some f)
    (effects : f.effects = true) {depth : Nat} {host : Host σ} {state : σ} {calls : List Call} {exit : Exit}
    {cells : MidIR.Evaluation.Cells} (ran : process c depth host (some state) cells = some (calls, exit)) : exit.releases = true := by
  simp only [process, Option.bind_eq_bind] at ran found
  obtain ⟨i, entry, at_⟩ := Option.bind_eq_some_iff.mp found
  simp only [entry, at_, effects, Option.bind_some, ite_true] at ran
  obtain ⟨⟨performed, value⟩, _, finish⟩ := Option.bind_eq_some_iff.mp ran
  cases value with
  | none => cases finish; rfl
  | some v => cases v <;> cases finish; rfl

/-! ## The entry -/

variable {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req}

/-- The entry of the translated module. It has the calls of the checked schedule,
with both arms of every branch, and it runs them in the order of the source
plan under every storage runtime. An entry without a call and without a guard
returns a value. -/
private theorem entry_run_with (cells : MidIR.Evaluation.Cells) (s : Checked linked) {header outputs names} {c : Code}
    (lowered : LLVM.ExactFlow.translate s.exe header outputs names = some c) :
    ∃ f, c.entry = some linked.exe.functions.size ∧ c.functions[linked.exe.functions.size]? = some f ∧
      f.storageCalls.mapM (fun call => (call.site c.diagonals).map Site.shape) = some (s.places.map Site.shape) ∧
      ∀ {fuel : Nat} {value : Option Int} {actions : List Call},
        (∃ depth, fuel = depth + 1 ∧ ∀ {σ : Type} (host : Host σ) (state : σ),
          let blocks := s.performed.blocks.map
            (StorageEntry.observed cells ⟨MidIR.Evaluation.invoke s.exe depth,
              MidIR.Evaluation.primitiveValue s.exe⟩ s.exe.env)
          HostRun.go host blocks (MidIR.Evaluation.graphSteps blocks) 0 {} [] state =
            some (runCalls host (value.map Value.integer) state actions)) →
        (f.effects = false → actions = [] ∧ value.isSome = true) ∧
        ∀ {σ : Type} (host : Host σ) (state : σ),
          hostBlocks host (FlowRefinement.invoke c (fuel - 1)) c f f.steps 0 [] state cells =
            some (runCalls host (value.map Value.integer) state actions) := by
  have at_ : s.exe.functions[linked.exe.functions.size]? = some s.performed := Array.getElem?_push_size
  obtain ⟨fn, found, runs⟩ := FlowRefinement.translate_host cells lowered (exact := False) False.elim at_
  obtain ⟨_, data, _, functions⟩ := FlowRefinement.translate_module lowered
  obtain ⟨fn', found', translated⟩ := Support.mapM_some_getElem? (Support.array_list_mapM functions)
    (index := linked.exe.functions.size) (by simpa using at_)
  cases Option.some.inj ((by simpa using found' : c.functions[linked.exe.functions.size]? = some fn').symm.trans found)
  have calls := FlowRefinement.translate_storage translated
  rw [(data s.performed).diagonals, s.complete] at calls
  refine ⟨_, (FlowRefinement.translate_frame lowered).2.1, found, calls, fun {fuel value actions} r => ?_⟩
  have run {σ : Type} (host : Host σ) (state : σ) :
      hostBlocks host (FlowRefinement.invoke c (fuel - 1)) c fn fn.steps 0 [] state cells =
        some (runCalls host (value.map Value.integer) state actions) := by
    obtain ⟨depth, rfl, source⟩ := r
    have params : s.performed.params.toList = [] := by
      rw [(StorageEntry.perform_identity s.phase).2.1]; rfl
    have result : s.performed.result = .int := (StorageEntry.perform_identity s.phase).2.2.1
    obtain ⟨out, ran, same, related⟩ := (runs host depth state [] [] (params ▸ .nil)).forward _ (source host state)
    rw [Nat.add_sub_cancel, ran]
    refine congrArg some (Prod.ext same.symm ?_)
    rw [result] at related
    have read {left : Option Int} {right : Option Value}
        (related : Option.Rel (FlowRefinement.Represents s.exe.env .int) (left.map Value.integer) right) :
        right = left.map Value.integer := by
      cases left with
      | none => cases related; rfl
      | some n =>
        cases related
        rename_i h
        exact congrArg some (h.elim Eq.symm fun h => h.1.elim)
    rcases (runCalls_prefix host (value.map Value.integer) actions state).2 with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rw [h] at related ⊢
    · exact read related
    · exact read (left := none) related
  refine ⟨fun plain => ?_, run⟩
  have ends := FlowRefinement.hostBlocks_plain cells HostRun.accept _ c plain _ _ _ _ _ (run HostRun.accept ())
  rw [HostRun.runCalls_accept] at ends
  exact ⟨ends.1, by simpa using ends.2⟩

theorem entry_run (s : Checked linked) {header outputs names} {c : Code}
    (lowered : LLVM.ExactFlow.translate s.exe header outputs names = some c) :
    ∃ f, c.entry = some linked.exe.functions.size ∧ c.functions[linked.exe.functions.size]? = some f ∧
      f.storageCalls.mapM (fun call => (call.site c.diagonals).map Site.shape) = some (s.places.map Site.shape) ∧
      ∀ {fuel : Nat} {value : Option Int} (r : Performed s fuel value),
        (f.effects = false → r.calls = [] ∧ value.isSome = true) ∧
        ∀ {σ : Type} (host : Host σ) (state : σ),
          hostBlocks host (FlowRefinement.invoke c (fuel - 1)) c f f.steps 0 [] state =
            some (runCalls host (value.map Value.integer) state r.calls) := by
  obtain ⟨f, entry, found, calls, run⟩ := entry_run_with MidIR.Evaluation.noCells s lowered
  exact ⟨f, entry, found, calls, fun r => run (StorageEntry.entry_host r)⟩

/-- An exchange requires an arena even when the selected branch has no calls.
At each possible first failure the module stops before any subsequent read. -/
theorem cell_process (s : Checked linked) {header outputs names} {c : Code}
    (lowered : LLVM.ExactFlow.translate s.exe header outputs names = some c)
    {fuel value inputs} (r : CellReplay.Performed s fuel inputs value) :
    ∃ f, c.functions[linked.exe.functions.size]? = some f ∧ f.effects = true ∧
      ∀ {σ : Type} (host : Host σ),
        process c (fuel - 1) host none r.log.cells = some ([], .unavailable) ∧
        ∀ state, process c (fuel - 1) host (some state) r.log.cells =
          some (processCalls host (value.map exitStatus) state r.calls) := by
  obtain ⟨f, entry, found, calls, run⟩ := entry_run_with r.log.cells s lowered
  have effects : f.effects = true := by
    cases eff : f.effects with
    | true => rfl
    | false =>
      have empty : f.storageCalls = [] := by
        refine List.filterMap_eq_nil_iff.mpr fun b hb => ?_
        simp only [Func.effects, List.any_eq_false] at eff
        have absent := eff b hb
        cases exit : b.exit <;> first | rfl | simp [exit] at absent
      have same := MidIR.StoragePlaces.locate_call (fun _ => none) s.located
      have len := congrArg List.length same
      simp only [empty, List.mapM_nil, Option.pure_def, Option.some.injEq, eq_comm (a := ([] : List _))] at calls
      have none := List.map_eq_nil_iff.mp calls
      simp only [none,List.length_map,List.length_nil,eq_comm (a := 0),List.length_eq_zero_iff] at len
      have active := r.exchange
      simp [len] at active
  refine ⟨f, found, effects, fun host => ⟨by simp [process,entry,found,effects], fun state => ?_⟩⟩
  simp only [process,entry,found,effects,Option.bind_eq_bind,Option.bind_some,ite_true,
    (run (StorageEntry.cell_host r)).2 host state,ended_runCalls]

/-- The process of a resource program under every storage runtime. The entry
performs the calls of the source plan in order up to the first failure. A run
that stops at a guard has the first-error exit after its calls. A program
without a storage call and without a guard creates no arena. -/
theorem entry_process (s : Checked linked) {header outputs names} {c : Code}
    (lowered : LLVM.ExactFlow.translate s.exe header outputs names = some c) :
    ∃ f, c.functions[linked.exe.functions.size]? = some f ∧
      ∀ {fuel : Nat} {value : Option Int} (r : Performed s fuel value) {σ : Type} (host : Host σ),
        (f.effects = false → r.calls = [] ∧ ∃ n, value = some n ∧
          ∀ arena, process c (fuel - 1) host arena = some ([], .immediate (exitStatus n))) ∧
        (f.effects = true → process c (fuel - 1) host none = some ([], .unavailable) ∧
          ∀ state, process c (fuel - 1) host (some state) =
            some (processCalls host (value.map exitStatus) state r.calls)) := by
  obtain ⟨f, entry, found, _, runs⟩ := entry_run s lowered
  refine ⟨f, found, fun {fuel value} r {σ} host => ⟨fun plain => ?_, fun effects => ?_⟩⟩
  · obtain ⟨none, returns⟩ := (runs r).1 plain
    obtain ⟨n, rfl⟩ := Option.isSome_iff_exists.mp returns
    refine ⟨none, n, rfl, fun arena => ?_⟩
    have ran := (runs r).2 accept ()
    simp only [process, entry, found, plain, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false,
      FlowRefinement.runBlocks_accept, ran, none, runCalls, Option.map_some]
  · refine ⟨by simp [process, entry, found, effects], fun state => ?_⟩
    simp only [process, entry, found, effects, Option.bind_eq_bind, Option.bind_some, ite_true, (runs r).2 host state,
      ended_runCalls]

/-! ## The stages of a published program -/

/-- The parsed bytes keep the exact checked schedule of the resource entry. The
storage checker accepts the plan of the storage with constant extents and fixes
the allocation and the view of every operand, for both arms of each branch. The
entry of the module has the calls of the schedule in the same order. Without
run-time extents they are the calls of that plan. A call on storage with run-time
extents reads each of them from a value of the entry. An `expect` also has its
place in the source and those of the calls that lead to it, which change no call.
Execution of each native runtime call remains an assumption. -/
theorem correspondence {header : TargetHeader} (a : LLVM.ExactFlow.Artifact req header) (s : Checked a.linked)
    (resource : a.assembled = .entry s) (bytes : List UInt8) (parsed : LLVM.ExactFlow.parse bytes = some a.model) :
    let checked := (req.checked.execution s.entry s.selected).checked
    bytes = a.model.print ∧ a.model.header = header ∧
    Storage.ValueFlow.project checked.context.flow.toList = checked.statements ∧
    Storage.Native.lower 4096 {} checked.statements =
      .ok (s.physical.ownership.finalState, s.physical.instructions) ∧
    MidIR.StorageEffects.resolveArms s.physical.instructions = some s.physical.calls ∧
    MidIR.StorageEffects.sites checked.context.flow.toList s.physical = some s.scheduled ∧
    (Storage.Shapes.Flow.contains checked.context.flow.toList = false →
      s.scheduled = s.physical.calls.map Call.site) ∧
    MidIR.StoragePlaces.locate s.reports s.scheduled = some s.places ∧
    (∀ read, s.places.map (·.call read) = s.scheduled.map (·.call read)) ∧
    ∃ f, a.model.entry = some a.linked.exe.functions.size ∧
      a.model.functions[a.linked.exe.functions.size]? = some f ∧
      f.storageCalls.mapM (fun call => (call.site a.model.diagonals).map Site.shape) =
        some (s.places.map Site.shape) := by
  have lowered := a.lowered
  rw [resource] at lowered
  obtain ⟨f, entry, found, calls, _⟩ := entry_run s lowered
  refine ⟨(LLVM.ExactFlow.parse_sound parsed).2, a.target, (req.checked.execution s.entry s.selected).checked.projected,
    s.physical.lowered, s.physical.resolved, s.resolved, fun static => ?_, s.located,
    (MidIR.StoragePlaces.locate_call · s.located), f, entry, found, calls⟩
  have resolved : MidIR.StorageEffects.sites
    (req.checked.execution s.entry s.selected).checked.context.flow.toList s.physical = some s.scheduled := s.resolved
  rw [MidIR.StorageEffects.sites, static] at resolved
  exact (Option.some.inj resolved).symm

/-- One run of the source entry. Its end and its plan stay at every larger fuel.
Without run-time extents the run returns a value, and the plan is the checked
one with the condition that the run gives to each branch that it reaches. The
plan of a schedule with run-time extents has them as constants. The calls of the
process are those that the storage checker resolves for the plan of the run. The
status of a process that returns is the value modulo 256. -/
theorem source_run {s : Checked linked} {fuel : Nat} {value : Option Int} (r : Performed s fuel value) :
    (∀ n ≥ fuel, source req s.entry s.selected s.result n = some (value.map .integer, r.plan)) ∧
    (Storage.Shapes.Flow.contains (context req s.entry s.selected).flow.toList = false →
      value.isSome = true ∧ StorageEntry.unselected r.plan =
        StorageEntry.unselected (req.checked.execution s.entry s.selected).checked.statements) ∧
    (Storage.Native.lower 4096 {} r.plan).toOption.bind (fun (_, instructions) =>
      (MidIR.StorageEffects.selectedInstructions instructions).bind MidIR.StorageEffects.resolveCalls) =
        some r.calls ∧
    ∀ n, value = some n → (exitStatus n).toNat = (n % 256).toNat := by
  refine ⟨(StorageEntry.entry_values r).1, fun static => ?_, ?_, fun _ _ => exitStatus_exact _⟩
  · have ran := r.ran
    simp only [source, Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
    obtain ⟨out, ran, ends⟩ := ran
    obtain ⟨returns, plan⟩ := StorageEntry.run_plan _ _ _ static ran
    obtain ⟨slots, found⟩ := Option.isSome_iff_exists.mp returns
    simp only [found, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ends
    obtain ⟨_, _, same, kept⟩ := ends
    exact ⟨by simpa using congrArg Option.isSome same.symm, kept ▸
      plan.trans (congrArg _ (req.checked.execution s.entry s.selected).checked.projected)⟩
  · have planned := r.planned
    unfold MidIR.StorageEffects.planCalls at planned
    cases lowered : Storage.Native.lower 4096 {} r.plan with
    | error e => simp [lowered] at planned
    | ok out =>
      simp only [lowered, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at planned
      obtain ⟨code, selected, _, resolved, _, rfl⟩ := planned
      simp [Except.toOption, selected, resolved]

/-- Every foreign status sequence executes a prefix of the calls of the source
plan. Either exit from an acquired arena releases it. -/
theorem selected_cleanup (s : Checked linked) {header outputs names} {c : Code}
    (lowered : LLVM.ExactFlow.translate s.exe header outputs names = some c) {fuel : Nat} {value : Option Int}
    (r : Performed s fuel value) {f : Func} (found : c.functions[linked.exe.functions.size]? = some f)
    (effects : f.effects = true) {σ : Type} (host : Host σ) (state : σ) :
    ∃ calls exit, process c (fuel - 1) host (some state) = some (calls, exit) ∧ calls <+: r.calls ∧
      exit.releases = true := by
  obtain ⟨f', found', runs⟩ := entry_process s lowered
  cases Option.some.inj (found'.symm.trans found)
  have := acquired_run host (value.map exitStatus) state r.calls
  exact ⟨_, _, ((runs r host).2 effects).2 state, this⟩

private theorem edge_token {t : MidIR.Terminator} {edge : MidIR.Edge} (mem : edge ∈ t.edges) : edge.token ∈ t.tokens := by
  cases t with
  | ret | fail => cases mem
  | jump | branch | invoke => exact List.mem_map_of_mem mem

/-- The effects of a checked function have one order on every path: each edge of
an accepted block carries the token of the block to its successor. The failure
edge of a storage call leads to an empty block that ends in `fail`. -/
theorem block_transfers {p : MidIR.Phase} {env : Indexed.Environment} {f : MidIR.Function p}
    (valid : MidIR.validFunction env f = true) {i : Nat} {b : MidIR.Block p} (at_ : f.blocks[i]? = some b) :
    (∀ edge ∈ b.term.edges, edge.token = ⟨i⟩) ∧
    ∀ site normal failure, b.term = .invoke site normal failure →
      failure.args = [] ∧ ∃ stop, f.blocks[failure.dest]? = some stop ∧ stop.params = #[] ∧ stop.ops = #[] ∧
        ∃ token, stop.term = .fail token none := by
  simp only [MidIR.validFunction, Bool.and_eq_true] at valid
  obtain ⟨⟨typed, threaded⟩, _⟩ := valid
  have place : (b, i) ∈ f.blocks.toList.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using at_)
  constructor
  · intro edge mem
    have tokens := List.all_eq_true.mp (List.all_eq_true.mp threaded _ place)
    exact congrArg MidIR.Token.mk (eq_of_beq (tokens edge.token (edge_token mem)))
  · intro site normal failure term
    simp only [MidIR.Function.typed, Bool.and_eq_true, List.all_eq_true] at typed
    have here := (typed.2 _ place).2
    simp only [term, Bool.and_eq_true, MidIR.Function.stops, List.isEmpty_iff, Option.any_eq_true] at here
    obtain ⟨empty, stop, there, stops⟩ := here.2
    refine ⟨empty, stop, there, by simpa using stops.1.1, by simpa using stops.1.2, ?_⟩
    have last := stops.2
    split at last
    next token same => exact ⟨token, same⟩
    next => cases last

/-- A constant body evaluates to the constant of its operation at every
sufficient fuel. The schedule of the entry needs no call for it. The checked
Unit return of an expanded resource function is one of them. -/
theorem constant_evaluates (m : Indexed.Core.Module) {body : Indexed.Core.Term} {op : MidIR.Opcode .optimization}
    (constant : MidIR.PackageLink.constant? body = some op) :
    ∃ v bound, (∀ fuel ≥ bound, eval m fuel (fun _ => none) body = some v) ∧
      ∀ env resolver, MidIR.Evaluation.denote env op [] resolver = some v := by
  unfold MidIR.PackageLink.constant? at constant
  have inner {t : Indexed.Core.Term} {v : Value} (h : ∀ fuel, eval m (fuel + 1) (fun _ => none) t = some v) :
      ∀ fuel ≥ 2, eval m fuel (fun _ => none) (.scope t) = some v := fun fuel enough => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le enough
    rw [Nat.add_comm]
    exact h k
  split at constant
  · cases constant; exact ⟨.unit, 2, inner fun _ => rfl, fun _ _ => rfl⟩
  · cases constant; exact ⟨.boolean _, 2, inner fun _ => rfl, fun _ _ => rfl⟩
  · cases constant; exact ⟨.natural _, 2, inner fun _ => rfl, fun _ _ => rfl⟩
  · split at constant
    next literal _ =>
      cases constant
      obtain ⟨l, rfl⟩ := literal
      refine ⟨.integer l.value, 3, fun fuel enough => ?_, fun _ _ => rfl⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le enough
      rw [Nat.add_comm]
      cases l <;> rfl
    next =>
      obtain ⟨⟨n, folded⟩, _, rfl⟩ := Option.map_eq_some_iff.mp constant
      obtain ⟨bound, evaluates⟩ := ExactFold.evaluates m folded
      exact ⟨.integer n, bound, evaluates, fun _ _ => rfl⟩

/-- An operator in a scalar body of the resource entry uses the protected method
printed in the resource value pass, including its ordinal, result type and
position among repeated sites. -/
theorem folded_operator_revision {entry : Nat} (selected : req.input.entry = some entry)
    (fragments : req.input.pureFragments.isEmpty = false) (operators : MidIR.OperatorSites.CheckedSites req)
    (site : MidIR.OperatorSites.Site) (member : site ∈ operators.sites) :
    let typed := req.checked.values.executable.core.typed
    let revision := ResourceSource.FunctionRevision.artifact (ResourceSource.Wire.revisionInput json) req.checked
    (revision.getObjVal? "resource_values").bind (·.getObjVal? "operator_sites") =
      .ok (Lean.toJson (ResourceSource.FunctionRevision.operatorSites typed)) ∧
    ∃ atSite : site.key ∈ Indexed.ExactOperators.selections req.checked.values.executable.core.module,
      Indexed.ExactOperators.methodAt typed site.key atSite = (site.method.ordinal, site.method.result) := by
  refine ⟨ResourceSource.FunctionRevision.artifact_resource_operators _ req.checked fragments, ?_⟩
  have atSite := operators.revisionSites ▸ List.mem_map_of_mem (f := MidIR.OperatorSites.Site.key) member
  rw [MidIR.PackageLink.passes_values selected] at atSite
  refine ⟨atSite, ?_⟩
  have sole := Indexed.ExactOperators.methodAt_sole req.checked.values.executable.core.typed site.key atSite
  exact List.cons.inj (sole.symm.trans site.method.sole) |>.1

/-! ## The physical schedule -/

/-- The physical checker emits the two arm schedules in source order and checks
their join before lowering the continuation. Allocation identities for the
second arm start beyond those allocated in the first. -/
theorem lower_branch_schedule (fuel : Nat) (condition : Bool)
    {entry left right merged finalState : Storage.State} {yes no rest : List Storage.Statement}
    {yesCode noCode restCode : List Storage.Native.Instruction}
    (first : Storage.Native.lower fuel entry yes = .ok (left,yesCode))
    (second : Storage.Native.lower fuel {entry with nextAllocation := left.nextAllocation} no =
      .ok (right,noCode))
    (joined : Storage.join left right = .ok merged)
    (tail : Storage.Native.lower fuel merged rest = .ok (finalState,restCode)) :
    Storage.Native.lower (fuel+1) entry (.branch condition yes no :: rest) =
      .ok (finalState, ([.branch condition] ++ yesCode ++ [.skip,.otherwise] ++
        noCode ++ [.skip,.finish]) ++ restCode) := by
  simp [Storage.Native.lower, first, second, joined, tail, Bind.bind, Except.bind, pure, Except.pure]

/-- The hosted storage ABI takes a handle and the five fields of its physical view. -/
def viewWords (handle : Nat) (v : Storage.Layout) : List Nat :=
  [handle, v.offset, v.rows, v.columns, v.leading, v.transposed.toNat]

/-- The ABI represents each scalar literal by a tag and two zero-extended words. -/
def literalWords : Storage.Literal → List Nat
  | .f64 bits => [0,bits.toNat,0]
  | .complexF64 real imag => [1,real.toNat,imag.toNat]
  | .f32 bits => [2,bits.toNat,0]
  | .complexF32 real imag => [3,real.toNat,imag.toNat]

theorem allocate_operands (live : Std.HashMap Nat Storage.Scalar) (id count : Nat) (element : Storage.Scalar) :
    resolveInstruction live (.allocate id element count) =
      some ⟨.allocate, [id, Storage.NativeText.scalar element, count], []⟩ := rfl

theorem drop_operands (live : Std.HashMap Nat Storage.Scalar) (id : Nat) :
    resolveInstruction live (.drop id) = some ⟨.drop, [id], []⟩ := rfl

theorem fill_operands (live : Std.HashMap Nat Storage.Scalar) (id : Nat) (v : Storage.Layout) (x : Storage.Literal) :
    resolveInstruction live (.fill id v x) = some ⟨.fill, viewWords id v ++ literalWords x, []⟩ := by
  cases x <;> rfl

theorem store_operands (live : Std.HashMap Nat Storage.Scalar) (id : Nat) (v : Storage.Layout)
    (row col : Nat) (x : Storage.Literal) :
    resolveInstruction live (.store id v row col x) =
      some ⟨.store, viewWords id v ++ [row,col] ++ literalWords x, []⟩ := by cases x <;> rfl

theorem expect_operands (live : Std.HashMap Nat Storage.Scalar) (id : Nat) (v : Storage.Layout)
    (row col : Nat) (x : Storage.Literal) :
    resolveInstruction live (.expect id v row col x) =
      some ⟨.expect, viewWords id v ++ [row,col] ++ literalWords x, []⟩ := by cases x <;> rfl

/-- The slot connects to SSA in the caller. The runtime receives the physical view,
cell coordinates, scalar tag and access mode, never a user-supplied pointer. -/
theorem exchange_operands (live : Std.HashMap Nat Storage.Scalar) (id : Nat) (v : Storage.Layout)
    (access : Storage.CellAccess) (s : Storage.Scalar) (slot : Nat) :
    resolveInstruction live (.exchange id v access s slot) =
      some ⟨.exchange, viewWords id v ++ (match access with
        | .fill => [0,0,Storage.NativeText.scalar s,0]
        | .store r c => [r,c,Storage.NativeText.scalar s,1]
        | .load r c => [r,c,Storage.NativeText.scalar s,2]), []⟩ := by cases access <;> rfl

/-- Under the same observations of external numerical operations, the source
and both MidIR phases agree on the selected run, result and physical calls. -/
theorem cell_run {s : Checked linked} {fuel : Nat} {host : CellReplay.Host} {value : Option Int}
    (r : CellReplay.Performed s fuel host value) :
    CellReplay.source s fuel host = some (value.map .integer, r.plan, r.log) ∧
    MidIR.StorageEffects.planCalls r.plan = some (r.state, r.calls) ∧
    CellReplay.trace s.opt r.log.cells fuel = some r.opt ∧
    r.opt.value = value.map .integer ∧
    visitedActions (function linked s.owner s.body) r.opt = selectedActions r.plan ∧
    plannedCalls (function linked s.owner s.body) s.places r.opt = some r.calls ∧
    CellReplay.trace s.exe r.log.cells fuel = some r.exe ∧
    r.exe.value = value.map .integer ∧ r.exe.calls = r.calls :=
  ⟨r.ran, r.planned, r.optRan, r.optValue, r.actions, r.logical, r.exeRan, r.exeValue, r.performed⟩

theorem copy_operands (live : Std.HashMap Nat Storage.Scalar) (src dst : Nat) (input output : Storage.Layout) :
    resolveInstruction live (.copy src input dst output) =
      some ⟨.copy, viewWords src input ++ viewWords dst output, []⟩ := rfl

theorem storage_callees_complete (op : Callee) : op ∈ Callee.all := by cases op <;> simp [Callee.all]

theorem storage_symbols_unique : (Callee.all.map Callee.name).Nodup := by decide

/-- The fixed packing call preserves both physical views and the ordered i,k,j dimensions. -/
theorem pack3_operands (live : Std.HashMap Nat Storage.Scalar) (a b i k j : Nat) (v w : Storage.Layout) :
    resolveInstruction live (.pack3 a v b w i k j) = some ⟨.pack3, [
      a, v.offset, v.rows, v.columns, v.leading, v.transposed.toNat,
      b, w.offset, w.rows, w.columns, w.leading, w.transposed.toNat, i,k,j], []⟩ := rfl

/-- A regroup of two valid rank-three groupings preserves the input and output codes in order. -/
theorem regroup3_operands (live : Std.HashMap Nat Storage.Scalar) (a b i k j : Nat) (v w : Storage.Layout)
    (src dst : Storage.Tensor.Grouping) (hs : src.Valid 3) (hd : dst.Valid 3) :
    resolveInstruction live (.regroup3 a v b w [i,k,j] src dst) = some ⟨.regroup3, [
      a, v.offset, v.rows, v.columns, v.leading, v.transposed.toNat,
      b, w.offset, w.rows, w.columns, w.leading, w.transposed.toNat, i,k,j,src.code,dst.code], []⟩ := by
  simp [resolveInstruction, hs, hd] <;> rfl

/-- The tag crossing the GEMM ABI denotes the common representation of the
three matrix allocations in the checked physical schedule. -/
theorem gemm_representation {live : Std.HashMap Nat Storage.Scalar} {a va ca b vb cb out vo mode alpha beta call}
    (resolved : resolveInstruction live (.gemm a va ca b vb cb out vo mode .nativeFast alpha beta) = some call) :
    ∃ element, live[a]? = some element ∧ live[b]? = some element ∧ live[out]? = some element ∧
      call.target = .gemm ∧ call.arguments.head? = some (Storage.NativeText.scalar element) := by
  cases found : live[out]? with
  | none => simp [resolveInstruction, found] at resolved
  | some element =>
    simp only [resolveInstruction, found, Option.bind_eq_bind, Option.bind_some] at resolved
    split at resolved
    · rename_i same
      cases resolved
      exact ⟨element, same.1, same.2.1, rfl, rfl, rfl⟩
    · contradiction

/-- Physical scaling forwards the checked table and the conjugation flag. -/
theorem diagonal_scale_operands {live : Std.HashMap Nat Storage.Scalar} {a va b vb weight conjugate call}
    (h : resolveInstruction live (.diagonalScale a va b vb weight conjugate .nativeFast) = some call) :
    ∃ element, live[a]? = some element ∧ live[b]? = some element ∧
      call.target = .diagonalScale ∧ call.diagonals = [weight] ∧
      call.arguments.head? = some (Storage.NativeText.scalar element) ∧ call.arguments[13]? = some conjugate.toNat := by
  obtain ⟨s,ha,hb,op,weights,args⟩ := diagonalCall_operands (target := .diagonalScale) h
  exact ⟨s,ha,by simpa using hb,op,weights,by rw [args]; rfl,by rw [args]; rfl⟩

/-- The ordered source and target weight tables and their uniform flags survive
physical lowering, along with the common element representation. -/
theorem diagonal_adjoint_operands {live : Std.HashMap Nat Storage.Scalar} {a va b vb source target conjugate call}
    (h : resolveInstruction live (.diagonalAdjoint a va b vb source target conjugate .nativeFast) = some call) :
    ∃ element, live[a]? = some element ∧ live[b]? = some element ∧
      call.target = .diagonalAdjoint ∧ call.diagonals = [source,target] ∧
      call.arguments.head? = some (Storage.NativeText.scalar element) := by
  obtain ⟨s,ha,hb,op,weights,args⟩ := diagonalCall_operands (target := .diagonalAdjoint) h
  exact ⟨s,ha,by simpa using hb,op,weights,by rw [args]; rfl⟩

/-- A fused pairing preserves the checked scratch allocation and uses the
same physical element representation for all four views. -/
theorem diagonal_pair_operands {live : Std.HashMap Nat Storage.Scalar} {a va b vb out vo tmp vt w cl cr call}
    (h : resolveInstruction live (.diagonalPair a va b vb out vo tmp vt w cl cr .nativeFast) = some call) :
    ∃ element, live[a]? = some element ∧ live[b]? = some element ∧ live[out]? = some element ∧
      live[tmp]? = some element ∧ call.target = .diagonalPair ∧ call.diagonals = [w] ∧
      call.arguments.head? = some (Storage.NativeText.scalar element) ∧ call.arguments[19]? = some tmp := by
  obtain ⟨s,ha,others,op,weights,args⟩ := diagonalCall_operands (target := .diagonalPair) h
  simp at others
  exact ⟨s,ha,others.1,others.2.1,others.2.2,op,weights,by rw [args]; rfl,by rw [args]; rfl⟩

end VastitasOracle.ResourceProgram
