import VastitasOracle.Emission
import VastitasOracle.StageValidationEntry
import VastitasOracle.StageValidationFunction
import VastitasOracle.StageValidationStorage
import VastitasOracle.TableFunction
import VastitasOracle.IndexedDispatch
import VastitasOracle.StorageProgram

set_option autoImplicit false

/-! The global acceptance theorem (#752).

One theorem covers every output of the public LLVM preview check, with one
case for each preview output. Each output's artifact is indexed by the request
that the check accepted from the wire and by the target header. The theorem
names that request's revision, both MidIR phases, the canonical bytes and the
composed stage proofs of the kind: from the request's returned Core, through
both phases and the model, to the published bytes.

A program and a library have one module form and one set of theorems. Each
function gives the value of its execution MidIR function for all arguments
(`FlowRefinement.Computes`). Each straight function, called or not, gives the
value of its Core function (`straight_computes`), and its bytes refine that
function. A function that reads one finite table, or forwards a call, has a
contract for every word of a foreign caller (`TableFunction`). Every function
follows one ownership convention of calls, and every direct dispatch call names
its winner. A program that runs within the limits of one compilation returns
the value of the Core entry. A program whose loop runs past them has no
composed value: its Core returns an integer. A library has no entry.

A storage program follows its checked effect trace. -/
namespace VastitasOracle.Composition
open VastitasKernel VastitasKernel.Indexed VastitasKernel.LLVM
open VastitasKernel.Indexed.Core.Semantics
open VastitasOracle.StageValidation (Refines core parsed flow coreFunction modelCall readBack sourceRun modelRun
  sourceOf Typed)

/-- The checked request whose artifact an output publishes. -/
def request {json : Lean.Json} {header : TargetHeader} :
    LLVM.Emission.Output json header → (main : Bool) × ResourceSource.Wire.CheckedInput json main
  | .storage (main := m) (req := r) .. => ⟨m, r⟩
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

/-- What each function of a published program or library gives, at the bytes of
the module. The model is the translation of the execution phase, and each of
its functions computes its MidIR function. Each straight function computes its
Core function, and the bytes refine it at every argument list of the parameter
types. The contracts for every foreign word hold for table and forwarding
functions. Every function follows the ownership convention, and every direct
dispatch call names its winner. -/
structure Published {json : Lean.Json} {main : Bool} {header : TargetHeader}
    {req : ResourceSource.Wire.CheckedInput json main} (a : LLVM.ExactFlow.Artifact req header)
    (bytes : List UInt8) : Prop where
  target : a.model.header = header
  valid : a.model.valid = true
  translated : LLVM.ExactFlow.translate a.linked.exe header a.linked.outputs
    (LLVM.ExactFlow.exportNames req a.linked.exe) = some a.model
  computes : FlowRefinement.Computes a.linked.exe a.model
  straight : ∀ (i id : Nat) (f : MidIR.Function .execution), a.linked.originals[i]? = some id →
    a.linked.exe.functions[i]? = some f →
    Straight (MidIR.PackageLink.functions req) (LLVM.ExactFlow.observedEntry req) id → Computed a i id f
  refines : ∀ (i id : Nat) (fn : Core.Function) (f : MidIR.Function .execution),
    a.linked.originals[i]? = some id → a.linked.exe.functions[i]? = some f →
    (MidIR.PackageLink.functions req)[id]? = some fn →
    Straight (MidIR.PackageLink.functions req) (LLVM.ExactFlow.observedEntry req) id →
    ∀ xs ws, Typed a.linked.exe.env f.params.toList xs →
      FlowRefinement.Values a.linked.exe.env f.params.toList xs ws →
      Refines (coreFunction fn xs).Behaves
        ((parsed LLVM.ExactFlow.parse (modelCall i ws)).map (readBack a.linked.exe.env f.result)).Behaves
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
  dispatch : ∀ call ∈ req.checked.pureProgram.executable.lowered.dispatchCalls, ∃ family,
    req.checked.pureProgram.compiler.input.dispatch.families[call.target.owner]? = some family ∧
    call.key ∈ family.domain ∧
    Dispatch.Selection family.nominals.hierarchy family.checked.methods call.key (some call.method) ∧
    req.checked.pureProgram.compiler.input.dispatch.definitions[(call.method, call.key)]? = some call.definition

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
  | .program a text _ => Published a.toArtifact text.toUTF8.data.toList ∧ Observed a text.toUTF8.data.toList
  | .library a text _ => Published a.toArtifact text.toUTF8.data.toList ∧ a.model.entry = none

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
    refine ⟨published a.toArtifact _ parsed, ?_⟩
    unfold Observed
    split
    next r _ =>
      obtain ⟨-, -, -, -, refines, value⟩ := StageValidation.flow_validated a r _ parsed
      obtain ⟨stable, opt, exe, -, status⟩ := VastitasOracle.ExactFlow.correspondence a r
      exact ⟨refines, value, stable, opt, exe, status⟩
    next => exact VastitasOracle.ExactFlow.core_entry_total _
  | library a text parsed => exact ⟨published a.toArtifact _ parsed, a.closed⟩

/-- Every output's revision is the revision of its request. -/
theorem request_revision {json : Lean.Json} {header : TargetHeader} (o : LLVM.Emission.Output json header) :
    o.revision = ResourceSource.FunctionRevision.artifact (ResourceSource.Wire.revisionInput json)
      (request o).2.checked := by
  cases o with
  | storage a _ _ => exact a.revisionFrom
  | program a _ _ | library a _ _ => exact a.linked.executedRevision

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
  | program a _ _ | library a _ _ =>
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
