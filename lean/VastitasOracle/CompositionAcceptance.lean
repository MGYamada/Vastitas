import VastitasOracle.Emission
import VastitasOracle.CompositionCore
import VastitasOracle.FlowRefinement
import VastitasOracle.StageValidationEntry
import VastitasOracle.StageValidationDomain
import VastitasOracle.StageValidationStorage
import VastitasOracle.FiniteProgram
import VastitasOracle.UnaryFunction
import VastitasOracle.BinaryFunction
import VastitasOracle.CallFunction
import VastitasOracle.ExactLibrary
import VastitasOracle.DispatchFunction
import VastitasOracle.StorageProgram

set_option autoImplicit false

/-! The global acceptance theorem (#752).

One theorem covers every output of the public LLVM preview check, with one
case for each of the twelve preview outputs. Each output's artifact is indexed
by the request that the check accepted from the wire and by the target
header. The theorem names that request's revision, both MidIR phases, the
canonical bytes and the composed stage proofs of the kind: from the request's
returned Core, through both phases and the model, to the published bytes. A
boxed program composes across calls, and each of its functions follows one
ownership convention of calls. A storage program follows its checked effect
trace, and an assembled Boolean family names its dispatch winner. A program
whose loop runs past the limits of one compilation has no composed value: its
Core returns an integer, and its bytes print the checked translation. Each
function of a program with control flow gives the value of its execution MidIR
function for all arguments (`FlowRefinement.Computes`). The table kinds also
state the foreign contract of a word outside their domain. -/
namespace VastitasOracle.Composition
open VastitasKernel VastitasKernel.Indexed VastitasKernel.LLVM
open VastitasKernel.Indexed.Core.Semantics
open VastitasOracle.StageValidation (Refines core parsed program flow exitMain dispatchBool status
  coreFunction callInput callOutput forwardModel methodModel libraryModel sourceRun modelRun sourceOf CoreCall)

/-- The checked request whose artifact an output publishes. -/
def request {json : Lean.Json} {header : TargetHeader} :
    LLVM.Emission.Output json header → (main : Bool) × ResourceSource.Wire.CheckedInput json main
  | .storage (main := m) (req := r) .. => ⟨m, r⟩
  | .exactProgram (main := m) (req := r) .. => ⟨m, r⟩
  | .exactFlow (main := m) (req := r) .. => ⟨m, r⟩
  | .exactLoop (main := m) (req := r) .. => ⟨m, r⟩
  | .exactLibrary (req := r) .. => ⟨false, r⟩
  | .lookup (req := r) .. => ⟨false, r⟩
  | .binary (req := r) .. => ⟨false, r⟩
  | .forwarding (req := r) .. => ⟨false, r⟩
  | .executable (main := m) (req := r) .. => ⟨m, r⟩
  | .folded (main := m) (req := r) .. => ⟨m, r⟩
  | .dispatch (main := m) (req := r) .. => ⟨m, r⟩
  | .finite (main := m) (req := r) .. => ⟨m, r⟩

/-- The ownership convention of calls in a boxed program. Each function
borrows its parameters: it never releases one and retains one that it returns.
It releases every other owned temporary, each call result included, exactly
once. So a caller lends its arguments and owns what a callee returns. -/
theorem call_ownership (f : LLVM.ExactProgram.Function) :
    f.releases.Nodup ∧
    (∀ i, i ∈ f.releases ↔ f.params.length ≤ i ∧ i < f.params.length + f.ops.length ∧ i ≠ f.result) ∧
    (∀ i, i ∈ f.retains ↔ i = f.result ∧ i < f.params.length) := by
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · exact List.Pairwise.filter _ (List.pairwise_reverse.mpr
      ((List.nodup_range' (s := f.params.length) (n := f.ops.length) 1).imp Ne.symm))
  · simp only [LLVM.ExactProgram.Function.releases, List.mem_filter, List.mem_reverse, List.mem_range'_1,
      bne_iff_ne, ne_eq]
    omega
  · unfold LLVM.ExactProgram.Function.retains
    split <;> simp_all <;> omega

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
  | .exactProgram (req := req) a text _ =>
    Refines core.Behaves (parsed LLVM.ExactProgram.parse program).Behaves
      (MidIR.PackageLink.core req) text.toUTF8.data.toList ∧
    core.Behaves (MidIR.PackageLink.core req) (.integer a.value) ∧
    (∀ (i : Nat) (f : MidIR.Function .execution), a.linked.exe.functions[i]? = some f →
      ∀ (xs : List Value) (v : Value), xs.length = f.params.size →
        (∃ d s s', (LLVM.ExactProgram.evalFn a.model.functions d i xs).run s = some (v, s')) →
        ∃ id, a.linked.originals[i]? = some id ∧ CoreCall (MidIR.PackageLink.core req) id xs v) ∧
    ∀ f ∈ a.model.functions.toList, f.releases.Nodup ∧
      (∀ i, i ∈ f.releases ↔ f.params.length ≤ i ∧ i < f.params.length + f.ops.length ∧ i ≠ f.result) ∧
      (∀ i, i ∈ f.retains ↔ i = f.result ∧ i < f.params.length)
  | .exactFlow (req := req) a text _ =>
    Refines core.Behaves (parsed LLVM.ExactFlow.parse flow).Behaves
      (MidIR.PackageLink.core req) text.toUTF8.data.toList ∧
    core.Behaves (MidIR.PackageLink.core req) (.integer a.value) ∧
    FlowRefinement.Computes a.linked.exe a.model
  | .exactLoop (main := main) (req := req) a _ _ =>
    a.model.header = header ∧ a.model.valid = true ∧
    LLVM.ExactFlow.translate a.linked.exe header a.linked.outputs = some a.model ∧
    FlowRefinement.Computes a.linked.exe a.model ∧
    ((main && req.input.entry.isNone) = true → ∃ (value : Int) (bound : Nat), ∀ fuel ≥ bound,
      FiniteCost.coreEntry (MidIR.PackageLink.core req) fuel = some (.integer value))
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
  | .executable (req := req) _ text _ =>
    Refines (core.map status).Behaves (parsed ExitMain.parse exitMain).Behaves
      (LLVM.ExitFunction.core req) text.toUTF8.data.toList
  | .folded (req := req) _ text _ =>
    Refines (core.map status).Behaves (parsed ExitMain.parse exitMain).Behaves
      (LLVM.ExitFunction.core req) text.toUTF8.data.toList
  | .dispatch (req := req) a text _ =>
    Refines (core.map status).Behaves (parsed DispatchBool.parse dispatchBool).Behaves
      (LLVM.ExitFunction.core req) text.toUTF8.data.toList ∧
    a.selection.family.checked.winner a.selection.call.key = some a.selection.call.method ∧
    ∀ (i : Nat) (v : LLVM.DispatchSource.Member req a.selection.call.target.owner),
      (a.selection.selected :: a.selection.siblings)[i]? = some v → ∀ b : Bool,
      Refines (coreFunction v.source [.boolean b]).Behaves (parsed DispatchBool.parse (methodModel i b)).Behaves
        (LLVM.ExitFunction.core req) text.toUTF8.data.toList
  | .finite (req := req) a _ _ =>
    a.model.code.header = header ∧
    (∀ n ≥ a.observed.fuel, FiniteCost.coreEntry (MidIR.PackageLink.core req) n =
      some (.integer a.observed.value)) ∧
    VastitasOracle.PackageLink.entry a.linked.opt a.observed.fuel = some (.integer a.observed.value) ∧
    VastitasOracle.PackageLink.entry a.linked.exe a.observed.fuel = some (.integer a.observed.value) ∧
    FiniteModule.lower a.linked.exe header = some a.model ∧
    a.model.code.entryStatus = some (ExitMain.statusOf a.observed.value).toUInt32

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
  | exactProgram a text parsed =>
    obtain ⟨-, -, -, -, refines, value⟩ := StageValidation.program_validated a _ parsed
    obtain ⟨-, calls⟩ := program_refines_core a _ parsed
    exact ⟨refines, value, fun i f hf xs v len run => (calls i f hf xs v len run).1,
      fun f _ => call_ownership f⟩
  | exactFlow a text parsed =>
    obtain ⟨-, -, -, -, refines, value⟩ := StageValidation.flow_validated a _ parsed
    exact ⟨refines, value, FlowRefinement.translate_computes a.lowered⟩
  | exactLoop a text parsed =>
    obtain ⟨-, valid, target, -, lowered, total⟩ := VastitasOracle.ExactFlow.loop_correspondence a _ parsed
    exact ⟨target, valid, lowered, FlowRefinement.translate_computes a.lowered, total⟩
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
  | executable a text parsed =>
    show Refines _ _ _ _
    exact (StageValidation.entry_validated a _ parsed).2.2.2.2
  | folded a text parsed =>
    show Refines _ _ _ _
    exact (StageValidation.fold_validated a _ parsed).2.2.2.2
  | dispatch a text parsed =>
    obtain ⟨-, -, -, -, refines⟩ := StageValidation.dispatch_validated a header _ parsed
    obtain ⟨-, -, -, -, -, winner, -, -⟩ := VastitasOracle.DispatchFunction.correspondence a header _ parsed 0
    exact ⟨refines, winner, (StageValidation.methods_validated a header _ parsed).2.2.2.2⟩
  | finite a text parsed =>
    obtain ⟨-, target, -, entry, opt, exe, lower, status⟩ :=
      VastitasOracle.FiniteProgram.correspondence a _ parsed
    exact ⟨target, entry, opt, exe, lower, status⟩

/-- Every output's revision is the revision of its request. -/
theorem request_revision {json : Lean.Json} {header : TargetHeader} (o : LLVM.Emission.Output json header) :
    o.revision = ResourceSource.FunctionRevision.artifact (ResourceSource.Wire.revisionInput json)
      (request o).2.checked := by
  cases o with
  | storage a _ _ => exact a.revisionFrom
  | exactProgram a _ _ | exactFlow a _ _ | exactLoop a _ _ | finite a _ _ | exactLibrary a _ _ | lookup a _ _ | binary a _ _ | forwarding a _ _
  | executable a _ _ | folded a _ _ | dispatch a _ _ => exact a.linked.executedRevision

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
  | exactProgram a _ _ | exactFlow a _ _ | exactLoop a _ _ | finite a _ _ | exactLibrary a _ _ | lookup a _ _ | binary a _ _ | forwarding a _ _
  | executable a _ _ | folded a _ _ | dispatch a _ _ =>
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
