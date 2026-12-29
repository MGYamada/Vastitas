import VastitasOracle.Emission
import VastitasOracle.StageValidationEntry
import VastitasOracle.StageValidationFunction
import VastitasOracle.StageValidationStorage
import VastitasOracle.TableFunction
import VastitasOracle.IndexedDispatch
import VastitasOracle.ResourceProgram

set_option autoImplicit false

/-! The global acceptance theorem (#752).

One theorem covers every output of the public LLVM preview check, with one
case for each preview output. Each output's artifact is indexed by the request
that the check accepted from the wire and by the target header. The theorem
names that request's revision, both MidIR phases, the canonical bytes and the
composed stage proofs of the kind: from the request's checked source, through
both phases and the model, to the published bytes.

A program and a library have one module form and one set of theorems. Each
function gives the value of its execution MidIR function for all arguments
(`FlowRefinement.Computes`). Each straight function, called or not, gives the
value of its Core function (`straight_computes`), and its bytes refine that
function. A function that reads one finite table, or forwards a call, has a
contract for every word of a foreign caller (`TableFunction`). Every function
follows one ownership convention of calls, and every direct dispatch call names
its winner. A program that runs within the limits of one compilation returns
the value of the source entry, or stops at a guard of storage with run-time
extents as the source does. A program whose loop runs past them has no composed
value: its Core returns an integer. A library has no entry.

The entry of a resource program also follows the calls of its checked schedule
(`Scheduled`), for every storage runtime. -/
namespace VastitasOracle.Composition
open VastitasKernel VastitasKernel.Indexed VastitasKernel.LLVM
open VastitasKernel.Indexed.Core.Semantics
open VastitasOracle.StageValidation (Refines source parsed flow coreFunction modelCall readBack sourceRun modelRun
  storageSource sourceOf Typed)
open VastitasKernel.MidIR.StorageEntry (Checked Performed)

/-- The checked request whose artifact an output publishes. -/
def request {json : Lean.Json} {header : TargetHeader} :
    LLVM.Emission.Output json header → (main : Bool) × ResourceSource.Wire.CheckedInput json main
  | .program (main := m) (req := r) .. => ⟨m, r⟩
  | .library (req := r) .. => ⟨false, r⟩

/-- The ownership convention of a module. A function borrows the parameters of
its first block. Every other boxed slot of a block owns one reference. An exit
turns these references into one for each boxed argument that it passes to the
next block or returns, once for each occurrence. It retains what is missing and
releases, at most once, what is left. So a caller lends its arguments and owns
what a callee returns. -/
def Owned (c : LLVM.ExactFlow.Code) : Prop :=
  ∀ f ∈ c.functions.toList, ∀ (i : Nat) (b : LLVM.ExactFlow.Block), f.blocks[i]? = some b →
    ∀ kinds, b.slotKinds c.signatures = some kinds →
      let owned := LLVM.ExactFlow.ownedSlots i b.params.length kinds
      owned.Nodup ∧
      (∀ s, s ∈ owned ↔ s < kinds.size ∧ (i ≠ 0 ∨ b.params.length ≤ s) ∧ kinds[s]?.any (·.abi == "ptr") = true) ∧
      ∀ args, let exit := LLVM.ExactFlow.exitSlots i b.params.length kinds args
        exit.2.Sublist owned ∧
        ∀ s, owned.count s + exit.1.count s =
          (if kinds[s]?.any (·.abi == "ptr") then args.count s else 0) + exit.2.count s

/-- What the run of a program at build time gives. Within the limits of one
compilation, the bytes refine the source entry, the source returns the value at
every larger fuel, and the process status is its low byte. An entry that stops
at a guard has no value: its source run and both phases perform the same calls
and stop there. Past the limits, the Core of a checked `main` still returns an
integer. A run that exchanges scalars with storage keeps the same typed cell
observations and return value for the specified numerical inputs. -/
def Observed {json : Lean.Json} {main : Bool} {header : TargetHeader} {req : ResourceSource.Wire.CheckedInput json main}
    (a : LLVM.ExactFlow.Program req header) (bytes : List UInt8) : Prop :=
  match a.run with
  | .evaluated r =>
    Refines source.Behaves (parsed LLVM.ExactFlow.parse flow).Behaves ⟨a.assembled⟩ bytes ∧
    source.Behaves ⟨a.assembled⟩ (.integer r.value) ∧
    (∀ n ≥ r.fuel, VastitasOracle.ExactFlow.sourceEntry a.assembled n = some (.integer r.value)) ∧
    VastitasOracle.PackageLink.entry a.opt r.fuel = some (.integer r.value) ∧
    VastitasOracle.PackageLink.entry a.exe r.fuel = some (.integer r.value) ∧
    a.model.entryValue.map (fun n => (exitStatus n).toNat) = some (r.value % 256).toNat ∧
    ∀ s, a.assembled = .entry s → Nonempty (Performed s r.fuel (some r.value))
  | .stopped r => a.model.stopped = true ∧ StageValidation.Effects a.toArtifact ∧
    ∃ (s : Checked a.linked) (p : Performed s r.fuel none), a.assembled = .entry s ∧
      storageSource.Behaves (sourceOf s) (p.calls, none)
  | .exchanged r =>
    a.assembled = .entry r.schedule ∧
    (∀ n ≥ r.fuel, MidIR.StorageEntry.CellReplay.source r.schedule n MidIR.StorageEntry.CellReplay.zeroInput =
      some (r.value.map .integer, r.stages.plan, r.stages.log)) ∧
    (LLVM.ExactFlow.parse bytes).bind (LLVM.ExactFlow.cellResult · r.stages.log.cells) = some r.value
  | .exhausted _ =>
    (main && req.input.entry.isNone) = true → ∃ (value : Int) (bound : Nat), ∀ fuel ≥ bound,
      FiniteCost.coreEntry (MidIR.PackageLink.core req) fuel = some (.integer value)

/-- What the entry of a resource program gives at the bytes of the module. The
storage checker accepts the plan of the storage with constant extents and fixes
the operands of its calls. The entry of the module has the calls of the
schedule, with both arms of each branch, in the order of the schedule. Without
run-time extents they are the calls of the plan. A call on storage with run-time
extents reads each of them from a value of the entry. An `expect` also has its
place in the source, which changes no call.

`runs` holds for each run of the source that the compilation checked, and for
every storage runtime. The entry performs a prefix of the calls of the run. If
it has a storage call or a guard on some path, `main` releases the arena once,
and the bytes refine the checked entry: they perform its calls up to the first
failure and exit with the status of its Int, or with status 1 at a false
guard. -/
structure Scheduled {json : Lean.Json} {main : Bool} {header : TargetHeader}
    {req : ResourceSource.Wire.CheckedInput json main} (a : LLVM.ExactFlow.Artifact req header)
    (s : Checked a.linked) (bytes : List UInt8) : Prop where
  lowered : Storage.Native.lower 4096 {} (req.checked.execution s.entry s.selected).checked.statements =
    .ok (s.physical.ownership.finalState, s.physical.instructions)
  resolved : MidIR.StorageEffects.resolveArms s.physical.instructions = some s.physical.calls
  placed : MidIR.StorageEffects.sites (req.checked.execution s.entry s.selected).checked.context.flow.toList
    s.physical = some s.scheduled
  static : Storage.Shapes.Flow.contains
      (req.checked.execution s.entry s.selected).checked.context.flow.toList = false →
    s.scheduled = s.physical.calls.map MidIR.StorageEffects.Call.site
  located : MidIR.StoragePlaces.locate s.reports s.scheduled = some s.places
  unchanged : ∀ read, s.places.map (·.call read) = s.scheduled.map (·.call read)
  schedule : ∃ f, a.model.entry = some a.linked.exe.functions.size ∧
    a.model.functions[a.linked.exe.functions.size]? = some f ∧
    f.storageCalls.mapM (fun call => (call.site a.model.diagonals).map (·.shape)) = some (s.places.map (·.shape)) ∧
    ∀ {fuel : Nat} {value : Option Int} (r : Performed s fuel value) {σ : Type} (host : HostRun.Host σ),
      (f.effects = false → r.calls = [] ∧ ∃ n, value = some n ∧
        ∀ arena, ResourceProgram.process a.model (fuel - 1) host arena = some ([], .immediate (exitStatus n))) ∧
      (f.effects = true →
        ResourceProgram.process a.model (fuel - 1) host none = some ([], .unavailable) ∧
        ∀ state, ∃ calls exit, ResourceProgram.process a.model (fuel - 1) host (some state) = some (calls, exit) ∧
          calls <+: r.calls ∧ exit.releases = true)
  /-- For any supplied numerical observations that pass the three stage checks,
  every possible first failure still causes an exit that releases the arena. -/
  cells : ∀ {fuel value inputs} (r : MidIR.StorageEntry.CellReplay.Performed s fuel inputs value),
    (∀ k ≥ fuel, MidIR.StorageEntry.CellReplay.source s k inputs =
      some (value.map .integer, r.plan, r.log)) ∧
    ∃ f, a.model.functions[a.linked.exe.functions.size]? = some f ∧ f.effects = true ∧
      ∀ {σ : Type} (host : HostRun.Host σ),
        ResourceProgram.process a.model (fuel - 1) host none r.log.cells = some ([], .unavailable) ∧
        ∀ state, ∃ calls exit, ResourceProgram.process a.model (fuel - 1) host (some state) r.log.cells =
          some (calls, exit) ∧ calls <+: r.calls ∧ exit.releases = true
  runs : ∀ {fuel : Nat} {value : Option Int} (r : Performed s fuel value),
    storageSource.Behaves (sourceOf s) (r.calls, value) ∧
    (StageValidation.Effects a → ∀ (σ : Type) (state : σ) (host : HostRun.Host σ),
      Refines (sourceRun state host).Behaves
        (parsed LLVM.ExactFlow.parse (modelRun state host)).Behaves (sourceOf s) bytes)

/-- Every resource program satisfies the statements of its entry at the bytes
that parse to its model. -/
theorem scheduled {json : Lean.Json} {main : Bool} {header : TargetHeader}
    {req : ResourceSource.Wire.CheckedInput json main} (a : LLVM.ExactFlow.Artifact req header)
    {s : Checked a.linked} (resource : a.assembled = .entry s) (bytes : List UInt8)
    (read : LLVM.ExactFlow.parse bytes = some a.model) : Scheduled a s bytes := by
  obtain ⟨-, -, -, lowered, resolved, placed, static, located, unchanged, f, entry, found, calls⟩ :=
    ResourceProgram.correspondence a s resource bytes read
  have translated := a.lowered
  rw [resource] at translated
  obtain ⟨f', found', process⟩ := ResourceProgram.entry_process s translated
  cases Option.some.inj (found'.symm.trans found)
  refine ⟨lowered, resolved, placed, static, located, unchanged, ⟨f, entry, found, calls, fun r σ host => ⟨(process r host).1, fun effects => ?_⟩⟩,
    ?_, fun r => ⟨StageValidation.published_source r, fun stored σ state host => ?_⟩⟩
  · exact ⟨((process r host).2 effects).1, ResourceProgram.selected_cleanup s translated r found effects host⟩
  · intro fuel value inputs r
    obtain ⟨fn, fnFound, effects, exchange⟩ := ResourceProgram.cell_process s translated r
    refine ⟨StorageEntry.cell_stable r.ran, fn, fnFound, effects, fun host =>
      ⟨(exchange host).1, fun state => ?_⟩⟩
    exact ⟨_, _, (exchange host).2 state, ResourceProgram.acquired_run host (value.map exitStatus) state r.calls⟩
  · exact ((StageValidation.published_validated resource r bytes read stored).2.2.2.2 state host).2.2.2.2.1

/-- What each function of a published program or library gives, at the bytes of
the module. The model is the translation of the execution phase, and each of
its functions computes its MidIR function. Each straight function computes its
Core function, and the bytes refine it at every argument list of the parameter
types. The contracts for every foreign word hold for table and forwarding
functions. Every function follows the ownership convention, and every direct
dispatch call names its winner. The entry of a resource program is one more
function of both phases, after the linked functions. -/
structure Published {json : Lean.Json} {main : Bool} {header : TargetHeader}
    {req : ResourceSource.Wire.CheckedInput json main} (a : LLVM.ExactFlow.Artifact req header)
    (bytes : List UInt8) : Prop where
  target : a.model.header = header
  valid : a.model.valid = true
  translated : LLVM.ExactFlow.translate a.exe header a.linked.outputs
    (LLVM.ExactFlow.exportNames req a.exe) = some a.model
  computes : FlowRefinement.Computes a.exe a.model
  straight : ∀ (i id : Nat) (f : MidIR.Function .execution), a.linked.originals[i]? = some id →
    a.linked.exe.functions[i]? = some f →
    Straight (MidIR.PackageLink.functions req) (LLVM.ExactFlow.observedEntry req) id → Computed a i id f
  refines : ∀ (i id : Nat) (fn : Core.Function) (f : MidIR.Function .execution),
    a.linked.originals[i]? = some id → a.linked.exe.functions[i]? = some f →
    (MidIR.PackageLink.functions req)[id]? = some fn →
    Straight (MidIR.PackageLink.functions req) (LLVM.ExactFlow.observedEntry req) id →
    ∀ xs ws, Typed a.exe.env f.params.toList xs →
      FlowRefinement.Values a.exe.env f.params.toList xs ws →
      Refines (coreFunction fn xs).Behaves
        ((parsed LLVM.ExactFlow.parse (modelCall i ws)).map (readBack a.exe.env f.result)).Behaves
        (MidIR.PackageLink.core req) bytes
  selects : ∀ (i id : Nat) (fn : Core.Function), a.linked.originals[i]? = some id →
    (MidIR.PackageLink.functions req)[id]? = some fn → LLVM.ExactFlow.observedEntry req ≠ some id →
    ∀ site operands, TableFunction.Fresh operands → fn.body = TableFunction.lookupBody site operands →
      TableFunction.Selects a i fn site operands
  forwards : ∀ (i id : Nat) (fn : Core.Function), a.linked.originals[i]? = some id →
    (MidIR.PackageLink.functions req)[id]? = some fn →
    Straight (MidIR.PackageLink.functions req) (LLVM.ExactFlow.observedEntry req) id →
    ∀ callee result operands, TableFunction.Fresh operands →
      fn.body = TableFunction.forwardBody callee result operands → TableFunction.Forwards a i callee fn operands
  owned : Owned a.model
  dispatch : ∀ call ∈ (MidIR.PackageLink.passes req).executable.lowered.dispatchCalls, ∃ family,
    (MidIR.PackageLink.passes req).compiler.input.dispatch.families[call.target.owner]? = some family ∧
    call.key ∈ family.domain ∧
    Dispatch.Selection family.nominals.hierarchy family.checked.methods call.key (some call.method) ∧
    (MidIR.PackageLink.passes req).compiler.input.dispatch.definitions[(call.method, call.key)]? = some call.definition

/-- Every program and library satisfies the statements of its module at the
bytes that parse to its model. -/
theorem published {json : Lean.Json} {main : Bool} {header : TargetHeader}
    {req : ResourceSource.Wire.CheckedInput json main} (a : LLVM.ExactFlow.Artifact req header) (bytes : List UInt8)
    (read : LLVM.ExactFlow.parse bytes = some a.model) : Published a bytes := by
  obtain ⟨-, valid, target, -, lowered⟩ := VastitasOracle.ExactFlow.published a bytes read
  exact {
    target, valid, translated := lowered
    computes := FlowRefinement.translate_computes lowered
    straight := fun i id f atId atSlot straight => straight_computes a atId atSlot straight
    refines := fun i id fn f atId atSlot found straight xs ws typed values =>
      (StageValidation.function_validated a atId atSlot found straight bytes read [(xs, ws)]
        (by simpa using ⟨typed, values⟩)).2.2.2.2 (xs, ws) List.mem_cons_self
    selects := fun i id fn atId found plain site operands fresh body =>
      TableFunction.lookup_words a atId found plain fresh body
    forwards := fun i id fn atId found straight callee result operands fresh body =>
      TableFunction.forward_words a atId found straight fresh body
    owned := fun f _ i b _ kinds _ =>
      ⟨(VastitasOracle.ExactFlow.edge_ownership i b.params.length kinds []).1,
        (VastitasOracle.ExactFlow.edge_ownership i b.params.length kinds []).2.1,
        fun args => (VastitasOracle.ExactFlow.edge_ownership i b.params.length kinds args).2.2⟩
    dispatch := fun call recorded => (IndexedDispatch.dispatch_call_selected _ call recorded).2.2.2 }

/-- The composed stage proofs of one output at its published bytes, by kind.
Each case names the request's checked source, the phases or the model of the
same artifact, and the bytes. -/
def Composed {json : Lean.Json} {header : TargetHeader} : LLVM.Emission.Output json header → Prop
  | .program a text _ => Published a.toArtifact text.toUTF8.data.toList ∧ Observed a text.toUTF8.data.toList ∧
    ∀ s, a.assembled = .entry s → Scheduled a.toArtifact s text.toUTF8.data.toList
  | .library a text _ => Published a.toArtifact text.toUTF8.data.toList ∧ a.model.entry = none

/-- Only the entry of a resource program stops at a guard. -/
theorem refused_entry {json : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput json main}
    {linked : MidIR.PackageLink.Linked req} {assembled : LLVM.ExactFlow.Assembled linked} {fuel : Nat}
    (refused : assembled.Refused fuel) :
    ∃ (s : Checked linked) (_ : Performed s fuel none), assembled = .entry s := by
  cases assembled with
  | functions => cases refused
  | entry s => exact ⟨s, refused, rfl⟩

/-- Every output satisfies the composed stage proofs of its kind. -/
theorem composed {json : Lean.Json} {header : TargetHeader} (o : LLVM.Emission.Output json header) :
    Composed o := by
  cases o with
  | program a text parsed =>
    refine ⟨published a.toArtifact _ parsed, ?_, fun s resource => scheduled a.toArtifact resource _ parsed⟩
    unfold Observed
    split
    next r _ =>
      obtain ⟨-, -, -, -, refines, value⟩ := StageValidation.flow_validated a r _ parsed
      obtain ⟨stable, opt, exe, -, status⟩ := VastitasOracle.ExactFlow.correspondence a r
      refine ⟨refines, value, stable, opt, exe, status, fun s resource => ?_⟩
      exact ⟨cast (congrArg (·.Stages r.fuel r.value) resource) r.stages⟩
    next r _ =>
      obtain ⟨s, performed, resource⟩ := refused_entry r.stages
      exact ⟨r.modeled, StageValidation.effects_of_stop resource performed, s, performed, resource,
        StageValidation.published_source performed⟩
    next r _ =>
      exact ⟨r.same, StorageEntry.cell_stable r.stages.ran, by rw [parsed, Option.bind_some]; exact r.modeled⟩
    next =>
      intro closed
      have pure := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp closed).2
      rw [MidIR.PackageLink.core, MidIR.PackageLink.passes_pure pure]
      exact VastitasOracle.ExactFlow.core_entry_total _ closed
  | library a text parsed => exact ⟨published a.toArtifact _ parsed, a.closed⟩

/-- Every output's revision is the revision of its request. -/
theorem request_revision {json : Lean.Json} {header : TargetHeader} (o : LLVM.Emission.Output json header) :
    o.revision = ResourceSource.FunctionRevision.artifact (ResourceSource.Wire.revisionInput json)
      (request o).2.checked := by
  cases o with
  | program a _ _ | library a _ _ => exact (VastitasOracle.ExactFlow.assembled_identity a.assembled).1

/-- Both MidIR phases of an output carry its revision and one environment. -/
theorem phase_identity {json : Lean.Json} {header : TargetHeader} (o : LLVM.Emission.Output json header) :
    o.midir.1.revision = o.revision ∧ o.midir.2.revision = o.revision ∧ o.midir.2.env = o.midir.1.env := by
  cases o with
  | program a _ _ | library a _ _ =>
    obtain ⟨-, revision, exe, opt⟩ := VastitasOracle.ExactFlow.assembled_identity a.assembled
    exact ⟨revision, rfl, exe.trans opt.symm⟩

/-- The global acceptance theorem. An output of the public check, for an
executable build or a library check, is also the output of the check action.
Its revision is the revision of the request it was checked from, which is
derived from that request's checked program, so evidence recorded under the
revision of a changed declaration does not name it. Both MidIR phases carry
that revision and one environment. The published text is the canonical print
of the artifact's model, the only bytes that decode to it, and the composed
stage proofs of its kind hold at those bytes. -/
theorem accepted {json : Lean.Json} {header : TargetHeader} {requireExecutable : Bool}
    {o : LLVM.Emission.Output json header}
    (checked : LLVM.Emission.check json header requireExecutable = .ok o) (candidate : List UInt8) :
    LLVM.Emission.check json header false = .ok o ∧
    o.revision = ResourceSource.FunctionRevision.artifact (ResourceSource.Wire.revisionInput json)
      (request o).2.checked ∧
    o.midir.1.revision = o.revision ∧ o.midir.2.revision = o.revision ∧ o.midir.2.env = o.midir.1.env ∧
    o.text.toUTF8.data.toList = VastitasOracle.Emission.canonicalBytes o ∧
    (o.Decodes candidate ↔ candidate = VastitasOracle.Emission.canonicalBytes o) ∧
    Composed o := by
  have replay : LLVM.Emission.check json header false = .ok o := by
    cases requireExecutable
    · exact checked
    · exact LLVM.Emission.check_of_build checked
  obtain ⟨-, printed, decodes⟩ := VastitasOracle.Emission.publication_binding o candidate
  obtain ⟨opt, exe, env⟩ := phase_identity o
  exact ⟨replay, request_revision o, opt, exe, env, printed, decodes, composed o⟩

end VastitasOracle.Composition
