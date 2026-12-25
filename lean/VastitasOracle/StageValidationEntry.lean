import VastitasOracle.StageValidation
import VastitasOracle.ExactFlow

set_option autoImplicit false

/-! Stage validators for closed programs (#752).

Each published closed program that runs within the limits of one compilation
passes four stages: the checked source to optimization MidIR, optimization to execution
MidIR, execution MidIR to the modeled LLVM module, and the module to its
bytes. Every stage uses the generic validator, so its soundness holds for
every witness. The theorems below show that each published artifact passes
every stage with a witness read from the artifact, and that the stages compose
to a refinement of the source entry by the bytes. -/
namespace VastitasOracle.StageValidation
open VastitasKernel VastitasKernel.Indexed VastitasKernel.LLVM
open VastitasKernel.Indexed.Core.Semantics

/-- The integer that the modeled program returns from its entry. -/
def flow : Observer LLVM.ExactFlow.Code Value :=
  total fun c => c.entryValue.map .integer

/-- The checked source of a program: the returned Core with its entry, or the
schedule of a resource entry over it. -/
structure ProgramSource where
  {json : Lean.Json}
  {main : Bool}
  {req : ResourceSource.Wire.CheckedInput json main}
  {linked : MidIR.PackageLink.Linked req}
  assembled : LLVM.ExactFlow.Assembled linked

/-- The value that the source returns, with Core fuel as its budget. -/
def source : Observer ProgramSource Value where
  run s := ExactFlow.sourceEntry s.assembled
  mono s n := by
    obtain ⟨assembled⟩ := s
    cases assembled with
    | functions => exact core.mono _ n
    | entry s =>
      intro v h
      obtain ⟨out, ran, same⟩ := Option.bind_eq_some_iff.mp h
      exact Option.bind_eq_some_iff.mpr ⟨out, StorageEntry.source_stable ran _ (Nat.le_succ _), same⟩

/-- Without a resource entry the source is the returned Core module. -/
theorem source_core {json main} {req : ResourceSource.Wire.CheckedInput json main}
    {linked : MidIR.PackageLink.Linked req} (assembled : LLVM.ExactFlow.Assembled linked)
    (pure : req.input.entry = none) (v : Value) :
    source.Behaves ⟨assembled⟩ v ↔ core.Behaves (MidIR.PackageLink.core req) v := by
  cases assembled with
  | functions => exact Iff.rfl
  | entry s => cases pure.symm.trans s.selected

/-! ## The stages -/

abbrev sourceToOpt := validate source (mid .optimization)
abbrev optToExec := validate (mid .optimization) (mid .execution)
abbrev execToFlow := validate (mid .execution) flow
abbrev flowToBytes := validate flow (parsed LLVM.ExactFlow.parse flow)

/-- Each stage of a published program accepts the witness read from its run.
Through all of them, the bytes refine the source entry, and both observe the Int
that the source entry returns. -/
theorem flow_validated {json main header} {req : ResourceSource.Wire.CheckedInput json main}
    (a : LLVM.ExactFlow.Program req header) (r : LLVM.ExactFlow.Evaluated a.assembled a.model) (bytes : List UInt8)
    (read : LLVM.ExactFlow.parse bytes = some a.model) :
    sourceToOpt ⟨a.assembled⟩ a.opt ⟨r.fuel, r.fuel, .integer r.value⟩ = true ∧
    optToExec a.opt a.exe ⟨r.fuel, r.fuel, .integer r.value⟩ = true ∧
    execToFlow a.exe a.model ⟨r.fuel, 0, .integer r.value⟩ = true ∧
    flowToBytes a.model bytes ⟨0, 0, .integer r.value⟩ = true ∧
    Refines source.Behaves (parsed LLVM.ExactFlow.parse flow).Behaves ⟨a.assembled⟩ bytes ∧
    source.Behaves ⟨a.assembled⟩ (.integer r.value) := by
  obtain ⟨hs, ho, he, hm, -⟩ := ExactFlow.correspondence a r
  have model : flow.run a.model 0 = some (.integer r.value) := by simp [flow, total, hm]
  have v1 : sourceToOpt ⟨a.assembled⟩ a.opt ⟨r.fuel, r.fuel, .integer r.value⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨hs _ (Nat.le_refl _), ho⟩
  have v2 : optToExec a.opt a.exe ⟨r.fuel, r.fuel, .integer r.value⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨ho, he⟩
  have v3 : execToFlow a.exe a.model ⟨r.fuel, 0, .integer r.value⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨he, model⟩
  have v4 : flowToBytes a.model bytes ⟨0, 0, .integer r.value⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨model, by simp [parsed, read, model]⟩
  exact ⟨v1, v2, v3, v4,
    (((validate_sound _ _ _ _ _ v1).1.trans (validate_sound _ _ _ _ _ v2).1).trans
      (validate_sound _ _ _ _ _ v3).1).trans (validate_sound _ _ _ _ _ v4).1,
    (validate_sound _ _ _ _ _ v1).2.1⟩

/-- At each stage of a published program, a witness that claims any observation
other than the returned Int fails, whatever its budgets. -/
theorem flow_rejects {json main header} {req : ResourceSource.Wire.CheckedInput json main}
    (a : LLVM.ExactFlow.Program req header) (r : LLVM.ExactFlow.Evaluated a.assembled a.model) (bytes : List UInt8)
    (read : LLVM.ExactFlow.parse bytes = some a.model) (w : Witness Value)
    (other : w.observation ≠ .integer r.value) :
    sourceToOpt ⟨a.assembled⟩ a.opt w = false ∧
    optToExec a.opt a.exe w = false ∧
    execToFlow a.exe a.model w = false ∧
    flowToBytes a.model bytes w = false := by
  obtain ⟨v1, v2, v3, v4, -⟩ := flow_validated a r bytes read
  exact ⟨validate_rejects _ _ _ _ _ w v1 other, validate_rejects _ _ _ _ _ w v2 other,
    validate_rejects _ _ _ _ _ w v3 other, validate_rejects _ _ _ _ _ w v4 other⟩

end VastitasOracle.StageValidation
