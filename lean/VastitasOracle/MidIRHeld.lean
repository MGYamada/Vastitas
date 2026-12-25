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

/-- The checked Core environment of the request behind a preview output. The
Core of a program with a resource entry also has the scalar bodies of its
resource functions. -/
def environment {json : Json} {header : TargetHeader} : Output json header → Indexed.Environment
  | .program (req := req) .. | .library (req := req) .. => (MidIR.PackageLink.core req).declarations.indexed

/-- Both MidIR phases behind every output of the LLVM preview hold the checked
environment of its request verbatim. -/
theorem environment_held {json : Json} {header : TargetHeader} (o : Output json header) :
    o.midir.1.env = environment o ∧ o.midir.2.env = environment o := by
  cases o with
  | program a | library a =>
    obtain ⟨-, -, exe, opt⟩ := VastitasOracle.ExactFlow.assembled_identity a.assembled
    exact ⟨opt.trans a.linked.environment, exe.trans a.linked.environment⟩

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

/-- The physical plan of a checked resource entry holds no diagonal scale.
The numerical coverage audit refuses checked code that holds a standalone
diagonal-scale action, and the code generator emits the instruction only for
that action. A diagonal pairing lowers to its own fused instruction. -/
theorem standalone_scale_excluded {json : Json} {main : Bool}
    {req : ResourceSource.Wire.CheckedInput json main} {linked : MidIR.PackageLink.Linked req}
    (s : MidIR.StorageEntry.Checked linked) :
    ∀ i ∈ s.physical.instructions, StorageCodegen.scales i = false :=
  StorageCodegen.lower_scales s.physical.lowered
    (NumericalCoverage.standalone_scales (req.checked.execution s.entry s.selected))

/-- Each constructor whose compiled lowering no checked public input reaches,
with the theorem that shows it. -/
def exclusions : List (Name × Name) :=
  [(``Storage.Native.Instruction.diagonalScale, ``standalone_scale_excluded)]

end VastitasOracle.MidIRHeld
