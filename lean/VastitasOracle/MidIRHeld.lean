import VastitasKernel.LLVM.Emission
import VastitasOracle.MidIRRegistry
import VastitasOracle.NumericalCoverage
import VastitasOracle.StorageCodegen

/-! Checked data that MidIR holds and constructors that no checked request or
MidIR module can hold (#751).

The coverage ledger gives each constructor of the source inventory a
disposition. Four dispositions need no instruction of their own:

* A `held` constructor belongs to a declaration in the type closure of a MidIR
  place that holds checked data verbatim (`holders`): the environment of a
  module, which MidIR types, finite tags, lookups and primitive calls refer to
  by declaration, and the application of an indexed MidIR type. The theorem of
  each place shows that the LLVM preview fills it from the checked input.
* An `unreachable` constructor belongs to a declaration outside the type
  closure of `roots`: neither a checked request of the public wire nor a MidIR
  module can hold one of its values. The checker uses it and discards it
  (diagnostics, binding kinds, realization metadata) or it belongs to a retired
  form.
* An `erased` constructor belongs to a declaration that a checked request can
  hold but a MidIR module cannot, and that no definition of the `lowering`
  namespaces names, private helpers included, apart from the `observations`:
  not the declaration, nor its constructors, fields, recursors or matchers. The checker consumes it,
  such as the raw syntax of a dispatch family or the initialization record of
  an allocation. A definition that the lowering calls may still use it, as the
  native code generator replays the checker's state transitions; the claim is
  only that the lowering itself never inspects it.
* An `excluded` constructor has a compiled and proved lowering, but the public
  check refuses every input that would reach it. The theorem of each entry of
  `exclusions` shows that the LLVM preview never meets the constructor.

`scripts/export_midir_lowerings.lean` computes the closures from the compiled
declarations, over the data fields of constructors: a proof field holds no data.
It also lists the declarations that the lowering names and the exclusions. The
coverage guard compares every `held`, `unreachable`, `erased` and `excluded`
row with them. -/

set_option autoImplicit false

namespace VastitasOracle.MidIRHeld
open Lean VastitasKernel VastitasKernel.LLVM VastitasKernel.LLVM.Emission

/-- The checked Core environment of the request behind a preview output: the
Core that the resource checker compiled for a storage program and the pure
Core otherwise. -/
def environment {json : Json} {header : TargetHeader} : Output json header → Indexed.Environment
  | .storage (req := req) .. => req.checked.values.compiled.core.module.declarations.indexed
  | .exactProgram (req := req) .. | .exactFlow (req := req) .. | .exactLoop (req := req) .. | .exactLibrary (req := req) ..
  | .lookup (req := req) .. | .binary (req := req) .. | .forwarding (req := req) ..
  | .executable (req := req) .. | .folded (req := req) .. | .dispatch (req := req) ..
  | .finite (req := req) .. => req.checked.pureProgram.compiled.core.module.declarations.indexed

/-- The execution phase of a storage module keeps the environment. -/
theorem storage_execute_env (m : MidIR.Module .optimization) (out : MidIR.Module .execution)
    (h : MidIR.StorageFunction.Module.execute m = some out) : out.env = m.env := by
  simp only [MidIR.StorageFunction.Module.execute, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, ho⟩ := h
    cases Option.some.inj ho
    rfl
  · cases h

/-- Both MidIR phases behind every output of the LLVM preview hold the checked
environment of its request verbatim. -/
theorem environment_held {json : Json} {header : TargetHeader} (o : Output json header) :
    o.midir.1.env = environment o ∧ o.midir.2.env = environment o := by
  cases o with
  | storage a text parsed =>
    have h := storage_execute_env _ _ a.phase
    have e : a.optimized.env = environment (.storage a text parsed) := by rw [a.optimizedFrom]; rfl
    exact ⟨e, h.trans e⟩
  | exactProgram a =>
    have e := a.linked.environment
    exact ⟨e, (MidIR.execute_identity _ _ a.linked.executed).1.trans e⟩
  | exactFlow a | exactLoop a =>
    have e := a.linked.environment
    exact ⟨e, (MidIR.execute_identity _ _ a.linked.executed).1.trans e⟩
  | finite a =>
    have e := a.linked.environment
    exact ⟨e, (MidIR.execute_identity _ _ a.linked.executed).1.trans e⟩
  | exactLibrary a | lookup a | binary a | forwarding a | executable a | folded a | dispatch a =>
    have e := (MidIR.lowerChecked_identity _ _ a.optFrom).1
    exact ⟨e, (MidIR.execute_identity _ _ a.exeFrom).1.trans e⟩

/-- Each MidIR place that holds checked data verbatim: the place, the type of
the data it holds and the theorem that the LLVM preview fills it from the
checked input. -/
def holders : List (Name × Name × Name) := [
  (``MidIR.Module.env, ``Indexed.Environment, ``environment_held),
  (``MidIR.Ty.indexed, ``Indexed.Application, ``MidIRRegistry.indexed_type_carried)]

/-- The types whose closure holds every value of a checked public request and
of a MidIR module of either phase. -/
def roots : List Name := [``ResourceSource.Wire.CheckedInput, ``MidIR.Module]

/-- The namespaces of the lowering: MidIR and its lowering from Core and
storage effects, the LLVM emitters and the native storage code generator. -/
def lowering : List Name := [`VastitasKernel.MidIR, `VastitasKernel.LLVM, `VastitasKernel.Storage.Native]

/-- The definitions inside the lowering namespaces that observe the checked
input for the coverage fixtures and lower nothing. -/
def observations : List Name := [`VastitasKernel.LLVM.Census]

/-- The native plan of a checked public storage entry holds no diagonal scale.
The numerical coverage audit refuses checked code that holds a standalone
diagonal-scale action, and the code generator emits the instruction only for
that action. A diagonal pairing lowers to its own fused instruction. -/
theorem standalone_scale_excluded {json : Json} {main : Bool}
    {req : ResourceSource.Wire.CheckedInput json main} {header : TargetHeader}
    (a : VastitasKernel.LLVM.StorageProgram.Artifact req header) :
    ∀ i ∈ a.effects.checked.instructions, StorageCodegen.scales i = false := by
  have quiet := NumericalCoverage.standalone_scales (req.checked.execution a.entry a.selected)
  rw [← a.effects.original] at quiet
  exact StorageCodegen.lower_scales a.effects.checked.lowered quiet

/-- Each constructor whose compiled lowering no checked public input reaches,
with the theorem that shows it. -/
def exclusions : List (Name × Name) :=
  [(``Storage.Native.Instruction.diagonalScale, ``standalone_scale_excluded)]

end VastitasOracle.MidIRHeld
