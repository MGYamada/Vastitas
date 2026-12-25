import VastitasOracle.FlowRefinement
import VastitasOracle.StorageEntry
import VastitasOracle.ExactFold

set_option autoImplicit false

/-! Runs of a resource program under every storage runtime.

The entry of a resource program calls the C storage runtime. This module gives
the run of the modeled LLVM module for any runtime: `main` creates the arena,
the entry performs its calls in order up to the first failure, and both exits
from an acquired arena release it (`entry_process`). The calls are those that
the storage checker resolves for the plan of the source run
(`correspondence`). -/
namespace VastitasOracle.ResourceProgram
open VastitasKernel VastitasKernel.LLVM VastitasKernel.MidIR.StorageEntry
open VastitasKernel.LLVM.ExactFlow (Code Func Edge Block)
open VastitasKernel.MidIR.StorageEffects (Call Callee resolveInstruction diagonalCall_operands)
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
acquired arena. -/
def processCalls {σ : Type} (host : Host σ) (status : UInt8) (state : σ) (calls : List Call) : List Call × Exit :=
  let out := runCalls host status state calls
  (out.1, match out.2 with | some status => .success status | none => .failed)

/-- For every response of the foreign runtime, the performed calls form a
prefix, and the acquired arena has one release on either possible exit. -/
theorem acquired_run {σ : Type} (host : Host σ) (status : UInt8) (state : σ) (calls : List Call) :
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

theorem ended_runCalls {σ : Type} (host : Host σ) (n : Int) : ∀ (calls : List Call) (state : σ),
    ended (runCalls host (Value.integer n) state calls) = some (processCalls host (exitStatus n) state calls)
  | [], _ => rfl
  | call :: rest, state => by
    simp only [runCalls, processCalls]
    split
    next next _ => rw [ended_cons, ended_runCalls host n rest next]; rfl
    next => rfl

/-- The run of `main` for a module with an entry. An entry with a storage call
needs the arena, which the runtime may fail to create (`none`). `depth` bounds
the calls between the functions of the module. -/
def process {σ : Type} (c : Code) (depth : Nat) (host : Host σ) (arena : Option σ) : Option (List Call × Exit) := do
  let f ← c.functions[← c.entry]?
  if f.effects then match arena with
    | none => some ([], .unavailable)
    | some state => (hostBlocks host (FlowRefinement.invoke c depth) c f f.steps 0 [] state).bind ended
  else match runBlocks (FlowRefinement.invoke c depth) c f f.steps 0 [] with
    | some (.integer n) => some ([], .immediate (exitStatus n))
    | _ => none

/-- A run that ends releases an arena that it acquired, with or without a failed
call. This holds for every module and every call depth. -/
theorem process_releases {σ : Type} {c : Code} {f : Func} (found : (do c.functions[← c.entry]?) = some f)
    (effects : f.effects = true) {depth : Nat} {host : Host σ} {state : σ} {calls : List Call} {exit : Exit}
    (ran : process c depth host (some state) = some (calls, exit)) : exit.releases = true := by
  simp only [process, Option.bind_eq_bind] at ran found
  obtain ⟨i, entry, at_⟩ := Option.bind_eq_some_iff.mp found
  simp only [entry, at_, effects, Option.bind_some, ite_true] at ran
  obtain ⟨⟨performed, value⟩, _, finish⟩ := Option.bind_eq_some_iff.mp ran
  cases value with
  | none => cases finish; rfl
  | some v => cases v <;> cases finish; rfl

/-! ## The entry -/

variable {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req}

private theorem no_calls {f : Func} (plain : f.effects = false) : f.storageCalls = [] := by
  simp only [Func.effects, List.any_eq_false] at plain
  refine List.filterMap_eq_nil_iff.mpr fun b mem => ?_
  have none := plain b mem
  cases exit : b.exit <;> simp_all [LLVM.ExactFlow.Exit.call?]

/-- The entry of the translated module. It has the calls of the checked plan,
with both arms of every branch, and it runs them in the order of the source
plan under every storage runtime. -/
theorem entry_run (s : Checked linked) {header outputs names} {c : Code}
    (lowered : LLVM.ExactFlow.translate s.exe header outputs names = some c) :
    ∃ f, c.entry = some linked.exe.functions.size ∧ c.functions[linked.exe.functions.size]? = some f ∧
      f.storageCalls.mapM (·.resolve c.diagonals) = some s.physical.calls ∧
      ∀ {fuel : Nat} {value : Int} (r : Performed s fuel value),
        (f.effects = false → r.calls = []) ∧
        ∀ {σ : Type} (host : Host σ) (state : σ),
          hostBlocks host (FlowRefinement.invoke c (fuel - 1)) c f f.steps 0 [] state =
            some (runCalls host (Value.integer value) state r.calls) := by
  have at_ : s.exe.functions[linked.exe.functions.size]? = some s.performed := Array.getElem?_push_size
  obtain ⟨fn, found, runs⟩ := FlowRefinement.translate_host lowered (exact := False) False.elim at_
  obtain ⟨_, data, _, functions⟩ := FlowRefinement.translate_module lowered
  obtain ⟨fn', found', translated⟩ := Support.mapM_some_getElem? (Support.array_list_mapM functions)
    (index := linked.exe.functions.size) (by simpa using at_)
  cases Option.some.inj ((by simpa using found' : c.functions[linked.exe.functions.size]? = some fn').symm.trans found)
  have calls := FlowRefinement.translate_storage translated
  rw [(data s.performed).diagonals, s.complete] at calls
  refine ⟨_, (FlowRefinement.translate_frame lowered).2.1, found, calls, fun {fuel value} r => ⟨fun plain => ?_, ?_⟩⟩
  · rw [no_calls plain] at calls
    have none : MidIR.StorageEntry.calls s.performed = [] := s.complete.trans (Option.some.inj calls).symm
    rw [← r.performed]
    refine List.filterMap_eq_nil_iff.mpr fun i _ => ?_
    cases block : s.performed.blocks[i]? with
    | none => rfl
    | some b =>
      exact List.filterMap_eq_nil_iff.mp none b (Array.mem_toList_iff.mpr (Array.mem_of_getElem? block))
  · intro σ host state
    obtain ⟨depth, rfl, source⟩ := StorageEntry.entry_host r
    have params : s.performed.params.toList = [] := by
      rw [(StorageEntry.perform_identity s.phase).2.1]; rfl
    have result : s.performed.result = .int := (StorageEntry.perform_identity s.phase).2.2.1
    obtain ⟨out, ran, same, related⟩ := (runs host depth state [] [] (params ▸ .nil)).forward _ (source host state)
    rw [Nat.add_sub_cancel, ran]
    refine congrArg some (Prod.ext same.symm ?_)
    rw [result] at related
    rcases (runCalls_prefix host (Value.integer value) r.calls state).2 with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rw [h] at related ⊢ <;> generalize out.2 = right at related ⊢ <;> cases related
    · rename_i h
      exact congrArg some (h.elim Eq.symm fun h => h.1.elim)
    · rfl

/-- The process of a resource program under every storage runtime. The entry
performs the calls of the source plan in order up to the first failure. A
program without a storage call creates no arena. -/
theorem entry_process (s : Checked linked) {header outputs names} {c : Code}
    (lowered : LLVM.ExactFlow.translate s.exe header outputs names = some c) :
    ∃ f, c.functions[linked.exe.functions.size]? = some f ∧
      ∀ {fuel : Nat} {value : Int} (r : Performed s fuel value) {σ : Type} (host : Host σ),
        (f.effects = false → r.calls = [] ∧
          ∀ arena, process c (fuel - 1) host arena = some ([], .immediate (exitStatus value))) ∧
        (f.effects = true → process c (fuel - 1) host none = some ([], .unavailable) ∧
          ∀ state, process c (fuel - 1) host (some state) =
            some (processCalls host (exitStatus value) state r.calls)) := by
  obtain ⟨f, entry, found, _, runs⟩ := entry_run s lowered
  refine ⟨f, found, fun {fuel value} r {σ} host => ⟨fun plain => ?_, fun effects => ?_⟩⟩
  · have none := (runs r).1 plain
    refine ⟨none, fun arena => ?_⟩
    have ran := (runs r).2 accept ()
    simp only [process, entry, found, plain, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false,
      FlowRefinement.runBlocks_accept, ran, none, runCalls]
  · refine ⟨by simp [process, entry, found, effects], fun state => ?_⟩
    simp only [process, entry, found, effects, Option.bind_eq_bind, Option.bind_some, ite_true, (runs r).2 host state,
      ended_runCalls]

/-! ## The stages of a published program -/

/-- The parsed bytes keep the exact checked schedule of the resource entry. The
storage checker accepts its plan and fixes the allocation and the view of every
operand, for both arms of each branch. The entry of the module has these calls
in the same order. The execution of each call in the C runtime is external. -/
theorem correspondence {header : TargetHeader} (a : LLVM.ExactFlow.Artifact req header) (s : Checked a.linked)
    (resource : a.assembled = .entry s) (bytes : List UInt8) (parsed : LLVM.ExactFlow.parse bytes = some a.model) :
    let checked := (req.checked.execution s.entry s.selected).checked
    bytes = a.model.print ∧ a.model.header = header ∧
    Storage.ValueFlow.project checked.context.flow.toList = checked.statements ∧
    Storage.Native.lower 4096 {} checked.statements =
      .ok (s.physical.ownership.finalState, s.physical.instructions) ∧
    MidIR.StorageEffects.resolveArms s.physical.instructions = some s.physical.calls ∧
    ∃ f, a.model.entry = some a.linked.exe.functions.size ∧
      a.model.functions[a.linked.exe.functions.size]? = some f ∧
      f.storageCalls.mapM (·.resolve a.model.diagonals) = some s.physical.calls := by
  have lowered := a.lowered
  rw [resource] at lowered
  obtain ⟨f, entry, found, calls, _⟩ := entry_run s lowered
  exact ⟨(LLVM.ExactFlow.parse_sound parsed).2, a.target, (req.checked.execution s.entry s.selected).checked.projected,
    s.physical.lowered, s.physical.resolved, f, entry, found, calls⟩

/-- One run of the source entry. Its value and its plan stay at every larger
fuel. The plan is the checked one with the condition that the run gives to each
branch that it reaches, and the calls of the process are those that the storage
checker resolves for this plan. The status of the process is the value modulo
256. -/
theorem source_run {s : Checked linked} {fuel : Nat} {value : Int} (r : Performed s fuel value) :
    (∀ n ≥ fuel, source req s.entry s.selected s.result n = some (.integer value, r.plan)) ∧
    StorageEntry.unselected r.plan =
      StorageEntry.unselected (req.checked.execution s.entry s.selected).checked.statements ∧
    (Storage.Native.lower 4096 {} r.plan).toOption.bind (fun (_, instructions) =>
      (MidIR.StorageEffects.selectedInstructions instructions).bind MidIR.StorageEffects.resolveCalls) =
        some r.calls ∧
    (exitStatus value).toNat = (value % 256).toNat := by
  refine ⟨(StorageEntry.entry_values r).1, ?_, ?_, exitStatus_exact _⟩
  · have ran := r.ran
    simp only [source, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, Prod.exists] at ran
    obtain ⟨_, _, ran, _, _, _, rfl⟩ := ran
    exact (StorageEntry.run_plan _ _ ran).trans
      (congrArg _ (req.checked.execution s.entry s.selected).checked.projected)
  · have planned := r.planned
    unfold MidIR.StorageEffects.planCalls at planned
    cases lowered : Storage.Native.lower 4096 {} r.plan with
    | error e => simp [lowered] at planned
    | ok out => simpa [lowered, Except.toOption] using planned

/-- Every foreign status sequence executes a prefix of the calls of the source
plan. Either exit from an acquired arena releases it. -/
theorem selected_cleanup (s : Checked linked) {header outputs names} {c : Code}
    (lowered : LLVM.ExactFlow.translate s.exe header outputs names = some c) {fuel : Nat} {value : Int}
    (r : Performed s fuel value) {f : Func} (found : c.functions[linked.exe.functions.size]? = some f)
    (effects : f.effects = true) {σ : Type} (host : Host σ) (state : σ) :
    ∃ calls exit, process c (fuel - 1) host (some state) = some (calls, exit) ∧ calls <+: r.calls ∧
      exit.releases = true := by
  obtain ⟨f', found', runs⟩ := entry_process s lowered
  cases Option.some.inj (found'.symm.trans found)
  have := acquired_run host (exitStatus value) state r.calls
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
    ∀ call normal failure, b.term = .invoke call normal failure →
      failure.args = [] ∧ ∃ stop, f.blocks[failure.dest]? = some stop ∧ stop.params = #[] ∧ stop.ops = #[] ∧
        ∃ token, stop.term = .fail token := by
  simp only [MidIR.validFunction, Bool.and_eq_true] at valid
  obtain ⟨⟨typed, threaded⟩, _⟩ := valid
  have place : (b, i) ∈ f.blocks.toList.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using at_)
  constructor
  · intro edge mem
    have tokens := List.all_eq_true.mp (List.all_eq_true.mp threaded _ place)
    exact congrArg MidIR.Token.mk (eq_of_beq (tokens edge.token (edge_token mem)))
  · intro call normal failure term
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
