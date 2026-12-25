import VastitasOracle.Emission
import VastitasOracle.CompositionStraight
import VastitasOracle.StageValidationEntry
import VastitasOracle.StageValidationDomain
import VastitasOracle.StageValidationStorage
import VastitasOracle.IndexedDispatch
import VastitasOracle.UnaryFunction
import VastitasOracle.BinaryFunction
import VastitasOracle.CallFunction
import VastitasOracle.ExactLibrary
import VastitasOracle.StorageProgram

set_option autoImplicit false

/-! The global acceptance theorem (#752).

One theorem covers every output of the public LLVM preview check, with one
case for each preview output. Each output's artifact is indexed by the request
that the check accepted from the wire and by the target header. The theorem
names that request's revision, both MidIR phases, the canonical bytes and the
composed stage proofs of the kind: from the request's returned Core, through
both phases and the model, to the published bytes.

Each function of a program gives the value of its execution MidIR function for
all arguments (`FlowRefinement.Computes`). Each straight function, called or
not, gives the value of its Core function (`straight_computes`). Every function
follows one ownership convention of calls, and every direct dispatch call names
its winner. A program that runs within the limits of one compilation returns
the value of the Core entry. A program whose loop runs past them has no
composed value: its Core returns an integer.

A storage program follows its checked effect trace. The table kinds also state
the foreign contract of a word outside their domain. -/
namespace VastitasOracle.Composition
open VastitasKernel VastitasKernel.Indexed VastitasKernel.LLVM
open VastitasKernel.Indexed.Core.Semantics
open VastitasOracle.StageValidation (Refines core parsed flow
  coreFunction callInput callOutput forwardModel libraryModel sourceRun modelRun sourceOf CoreCall Typed)

/-- The checked request whose artifact an output publishes. -/
def request {json : Lean.Json} {header : TargetHeader} :
    LLVM.Emission.Output json header → (main : Bool) × ResourceSource.Wire.CheckedInput json main
  | .storage (main := m) (req := r) .. => ⟨m, r⟩
  | .program (main := m) (req := r) .. => ⟨m, r⟩
  | .exactLibrary (req := r) .. => ⟨false, r⟩
  | .lookup (req := r) .. => ⟨false, r⟩
  | .binary (req := r) .. => ⟨false, r⟩
  | .forwarding (req := r) .. => ⟨false, r⟩

/-- The ownership convention of a program. A function borrows the parameters of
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
compilation, the bytes refine the Core entry, the Core returns the value at
every larger fuel, and the process status is its low byte. Past the limits, the
Core of a checked `main` still returns an integer. -/
def Observed {json : Lean.Json} {main : Bool} {header : TargetHeader} {req : ResourceSource.Wire.CheckedInput json main}
    (a : LLVM.ExactFlow.Program req header) (bytes : List UInt8) : Prop :=
  match a.run with
  | .evaluated r =>
    Refines core.Behaves (parsed LLVM.ExactFlow.parse flow).Behaves (MidIR.PackageLink.core req) bytes ∧
    core.Behaves (MidIR.PackageLink.core req) (.integer r.value) ∧
    (∀ n ≥ r.fuel, FiniteCost.coreEntry (MidIR.PackageLink.core req) n = some (.integer r.value)) ∧
    VastitasOracle.PackageLink.entry a.linked.opt r.fuel = some (.integer r.value) ∧
    VastitasOracle.PackageLink.entry a.linked.exe r.fuel = some (.integer r.value) ∧
    a.model.entryValue.map (fun n => (exitStatus n).toNat) = some (r.value % 256).toNat
  | .exhausted _ =>
    (main && req.input.entry.isNone) = true → ∃ (value : Int) (bound : Nat), ∀ fuel ≥ bound,
      FiniteCost.coreEntry (MidIR.PackageLink.core req) fuel = some (.integer value)

/-- The composed stage proofs of one output at its published bytes, by kind.
Each case names the request's returned Core, the phases or the model of the
same artifact, and the bytes. -/
def Composed {json : Lean.Json} {header : TargetHeader} : LLVM.Emission.Output json header → Prop
  | .storage (req := req) a text _ =>
    (∃ bound, ∀ fuel ≥ bound, Core.Semantics.eval req.checked.values.compiled.core.module fuel
      (fun _ => none) a.core.body = some (.integer a.result)) ∧
    a.model.status.toNat = (a.result % 256).toNat ∧
    (MidIR.StorageEffects.selectedInstructions a.effects.checked.instructions).bind
      MidIR.StorageEffects.resolveCalls = some a.effects.checked.trace ∧
    MidIR.StorageEffects.path a.model.steps.toArray = some a.effects.checked.trace ∧
    ((a.model.calls.any fun c => c.target == .gemm || c.target == .diagonalPair) = true →
      ∀ (σ : Type) (state : σ) (invoke : σ → MidIR.StorageEffects.Call → σ × Bool),
        Refines (sourceRun state invoke).Behaves
          (parsed StorageModule.parse (modelRun state invoke)).Behaves (sourceOf a) text.toUTF8.data.toList)
  | .program (req := req) a text _ =>
    a.model.header = header ∧ a.model.valid = true ∧
    LLVM.ExactFlow.translate a.linked.exe header a.linked.outputs = some a.model ∧
    Observed a text.toUTF8.data.toList ∧
    FlowRefinement.Computes a.linked.exe a.model ∧
    (∀ (i id : Nat) (f : MidIR.Function .execution), a.linked.originals[i]? = some id →
      a.linked.exe.functions[i]? = some f →
      Straight (MidIR.PackageLink.functions req) (LLVM.ExactFlow.observedEntry req) id →
      (a.model.primitives = #[] → ∀ xs ws, FlowRefinement.Values a.linked.exe.env f.params.toList xs ws →
        ∀ d w, FlowRefinement.invoke a.model d i ws = some w →
          ∃ v, CoreCall (MidIR.PackageLink.core req) id xs v ∧
            FlowRefinement.Represents a.linked.exe.env f.result v w) ∧
      ∀ xs, Typed f.params.toList xs → ∃ v, CoreCall (MidIR.PackageLink.core req) id xs v ∧
        (∃ bound, ∀ d ≥ bound, FlowRefinement.invoke a.model d i xs = some v) ∧
        ∀ d w, FlowRefinement.invoke a.model d i xs = some w → w = v) ∧
    Owned a.model ∧
    ∀ call ∈ req.checked.pureProgram.executable.lowered.dispatchCalls, ∃ family,
      req.checked.pureProgram.compiler.input.dispatch.families[call.target.owner]? = some family ∧
      call.key ∈ family.domain ∧
      Dispatch.Selection family.nominals.hierarchy family.checked.methods call.key (some call.method) ∧
      req.checked.pureProgram.compiler.input.dispatch.definitions[(call.method, call.key)]? = some call.definition
  | .exactLibrary (req := req) a text _ =>
    (∀ (rt : VastitasOracle.ExactLibrary.Runtime), rt.Exact → ∀ (args : List Value) (v : Value),
      (parsed LLVM.ExactLibrary.parse (libraryModel rt args)).Behaves text.toUTF8.data.toList v →
      (coreFunction a.source args).Behaves (LLVM.UnaryFunction.checkedCore req) v) ∧
    a.model.releases.Nodup ∧
    (∀ i, i ∈ a.model.releases ↔ a.model.arity ≤ i ∧ i < a.model.arity + a.model.steps.length ∧
      i ≠ a.model.result ∧ a.model.steps.toArray[i - a.model.arity]?.any LLVM.ExactLibrary.Step.owned = true)
  | .lookup (req := req) a _ _ =>
    (∀ (word : UInt32) (key : String), a.image.domain[word.toNat]? = some key → ∀ fuel : Nat,
      ∃ (tag : TableSwitch.Tag) (name : String),
        a.image.range[tag.val]? = some name ∧ TableSwitch.evaluate a.image.toModule word = tag.val.toUInt32 ∧
        eval (LLVM.UnaryFunction.checkedCore req) (fuel + 3)
          (bindValue (fun _ => none) a.view.param (.finiteTag (.carrier a.view.lookup.input) key))
          a.source.body = some (.finiteTag (.carrier a.view.lookup.output) name) ∧
        MidIR.run a.linked.opt.env a.optFn [.finiteTag (.carrier a.view.lookup.input) key] =
          some (.finiteTag (.carrier a.view.lookup.output) name) ∧
        MidIR.run a.linked.exe.env a.exeFn [.finiteTag (.carrier a.view.lookup.input) key] =
          some (.finiteTag (.carrier a.view.lookup.output) name)) ∧
    ∀ word : UInt32, a.image.domain[word.toNat]? = none →
      TableSwitch.evaluate a.image.toModule word = 0xFFFFFFFF
  | .binary (req := req) a _ _ =>
    (∀ (row col : UInt32) (x y : String), a.image.rows[row.toNat]? = some x →
      a.image.cols[col.toNat]? = some y → ∀ fuel : Nat, ∃ tag ∈ a.plan.range,
        a.plan.atKey [x,y] = some tag ∧
        BinaryTable.evaluate a.image.code (BinaryFunction.foreignArgs a.site row col).1
          (BinaryFunction.foreignArgs a.site row col).2 =
            ((a.plan.range.idxOf? tag).map Nat.toUInt32).getD 0xFFFFFFFF ∧
        ((bindArguments a.source.parameters
          (a.site.order (.finiteTag a.site.after x) (.finiteTag a.site.before y))).bind
          fun values => eval (LLVM.UnaryFunction.checkedCore req) (fuel+4) values a.source.body) =
            some (.finiteTag a.site.output tag) ∧
        MidIR.run a.linked.opt.env a.optFn (a.site.order (.finiteTag a.site.after x) (.finiteTag a.site.before y)) =
          some (.finiteTag a.site.output tag) ∧
        MidIR.run a.linked.exe.env a.exeFn (a.site.order (.finiteTag a.site.after x) (.finiteTag a.site.before y)) =
          some (.finiteTag a.site.output tag)) ∧
    ∀ row col : UInt32, a.image.rows[row.toNat]? = none ∨ a.image.cols[col.toNat]? = none →
      BinaryTable.evaluate a.image.code (BinaryFunction.foreignArgs a.site row col).1
        (BinaryFunction.foreignArgs a.site row col).2 = 0xFFFFFFFF
  | .forwarding (req := req) a text _ =>
    (∀ (word : UInt32) (key : String), a.image.domain[word.toNat]? = some key →
      Refines (coreFunction a.caller (callInput a key)).Behaves
        ((parsed ForwardCall.parse (forwardModel word)).map (callOutput a)).Behaves
        (LLVM.UnaryFunction.checkedCore req) text.toUTF8.data.toList) ∧
    ∀ word : UInt32, a.image.domain[word.toNat]? = none →
      ForwardCall.evaluate ⟨a.image.toModule⟩ .forward word = 0xFFFFFFFF

/-- Every output satisfies the composed stage proofs of its kind. -/
theorem composed {json : Lean.Json} {header : TargetHeader} (o : LLVM.Emission.Output json header) :
    Composed o := by
  cases o with
  | storage a text parsed =>
    obtain ⟨-, -, -, -, -, -, -, -, -, trace, steps, value, status⟩ :=
      VastitasOracle.StorageProgram.correspondence a _ parsed
    refine ⟨value, status, trace, steps, fun calls σ state invoke => ?_⟩
    obtain ⟨_, -, -, -, -, refines⟩ := StageValidation.storage_validated a _ parsed calls
    exact (refines state invoke).2.2.2.2.1
  | program a text parsed =>
    obtain ⟨-, valid, target, -, lowered⟩ := VastitasOracle.ExactFlow.published a _ parsed
    refine ⟨target, valid, lowered, ?_, FlowRefinement.translate_computes lowered,
      fun i id f atId atSlot straight => straight_computes a atId atSlot straight,
      fun f _ i b _ kinds _ => ?_, fun call recorded =>
        (IndexedDispatch.dispatch_call_selected _ call recorded).2.2.2⟩
    · unfold Observed
      split
      next r _ =>
        obtain ⟨-, -, -, -, refines, value⟩ := StageValidation.flow_validated a r _ parsed
        obtain ⟨stable, opt, exe, -, status⟩ := VastitasOracle.ExactFlow.correspondence a r
        exact ⟨refines, value, stable, opt, exe, status⟩
      next => exact VastitasOracle.ExactFlow.core_entry_total _
    · exact ⟨(VastitasOracle.ExactFlow.edge_ownership i b.params.length kinds []).1,
        (VastitasOracle.ExactFlow.edge_ownership i b.params.length kinds []).2.1,
        fun args => (VastitasOracle.ExactFlow.edge_ownership i b.params.length kinds args).2.2⟩
  | exactLibrary a text parsed =>
    obtain ⟨-, nodup, release, -⟩ := VastitasOracle.ExactLibrary.parsed_ownership parsed
    exact ⟨fun rt law args => (StageValidation.library_validated a _ parsed rt law args).2.1, nodup, release⟩
  | lookup a text parsed =>
    exact ⟨fun word key atIndex fuel =>
        (VastitasOracle.UnaryFunction.correspondence a _ parsed word key atIndex fuel).2,
      fun word miss => (VastitasOracle.UnaryFunction.foreign_miss a _ parsed word miss).2⟩
  | binary a text parsed =>
    exact ⟨fun row col x y hx hy fuel =>
        (VastitasOracle.BinaryFunction.correspondence a _ parsed row col x y hx hy fuel).2,
      fun row col outside => VastitasOracle.BinaryFunction.foreign_miss a.image row col outside⟩
  | forwarding a text parsed =>
    exact ⟨(StageValidation.call_validated a _ parsed).2.2.2.2,
      fun word miss => VastitasOracle.CallFunction.foreign_miss a word miss⟩

/-- Every output's revision is the revision of its request. -/
theorem request_revision {json : Lean.Json} {header : TargetHeader} (o : LLVM.Emission.Output json header) :
    o.revision = ResourceSource.FunctionRevision.artifact (ResourceSource.Wire.revisionInput json)
      (request o).2.checked := by
  cases o with
  | storage a _ _ => exact a.revisionFrom
  | program a _ _ | exactLibrary a _ _ | lookup a _ _ | binary a _ _ | forwarding a _ _ => exact a.linked.executedRevision

private theorem storage_identity {m : MidIR.Module .optimization} {e : MidIR.Module .execution}
    (h : MidIR.StorageFunction.Module.execute m = some e) : e.env = m.env ∧ e.revision = m.revision := by
  unfold MidIR.StorageFunction.Module.execute at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    cases h
    exact ⟨rfl, rfl⟩
  · cases h

/-- Both MidIR phases of an output carry its revision and one environment. -/
theorem phase_identity {json : Lean.Json} {header : TargetHeader} (o : LLVM.Emission.Output json header) :
    o.midir.1.revision = o.revision ∧ o.midir.2.revision = o.revision ∧ o.midir.2.env = o.midir.1.env := by
  cases o with
  | storage a _ _ =>
    have same := storage_identity a.phase
    have opt : a.optimized.revision = a.revision := by rw [a.optimizedFrom]
    exact ⟨opt, same.2.trans opt, same.1⟩
  | program a _ _ | exactLibrary a _ _ | lookup a _ _ | binary a _ _ | forwarding a _ _ =>
    have same := MidIR.execute_identity _ _ a.linked.executed
    exact ⟨same.2.symm, rfl, same.1⟩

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
