import VastitasKernel.LLVM.Emission
import VastitasOracle.MidIRRegistry

/-! Checked data that MidIR holds and constructors that no checked request or
MidIR module can hold (#751).

The coverage ledger gives each constructor of the source inventory a
disposition. Two dispositions need no instruction:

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

`scripts/export_midir_lowerings.lean` computes both closures from the compiled
declarations, over the data fields of constructors: a proof field holds no data.
The coverage guard compares every `held` and `unreachable` row with them. -/

set_option autoImplicit false

namespace VastitasOracle.MidIRHeld
open Lean VastitasKernel VastitasKernel.LLVM VastitasKernel.LLVM.Emission

/-- The checked Core environment of the request behind a preview output: the
Core that the resource checker compiled for a storage program and the pure
Core otherwise. -/
def environment {json : Json} {header : TargetHeader} : Output json header → Indexed.Environment
  | .storage (req := req) .. => req.checked.values.compiled.core.module.declarations.indexed
  | .exactProgram (req := req) .. | .exactFlow (req := req) .. | .exactLibrary (req := req) ..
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
  | exactFlow a =>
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

end VastitasOracle.MidIRHeld
