import VastitasKernel.LLVM.Emission
import VastitasOracle.FlowPublication
import VastitasOracle.IndexedReverseCore
import VastitasOracle.ResourceSource
import VastitasOracle.StorageCodegen

set_option autoImplicit false

/-! The program that a build publishes, seen from the checked source.
`LLVM.Emission.check` returns a program only for a request that the combined
source checker accepts. The Core of that request is the Core that the module
lowers, and a resource entry has the audited native plan of its exact schedule.
`ExactFlow`, `FlowRefinement` and `FlowPublication` state what the module
computes and which bytes it prints. These statements model no storage runtime
and no LLVM code generation. -/
namespace VastitasOracle.EmittedProgram
open VastitasKernel VastitasKernel.Storage VastitasKernel.Indexed
open VastitasKernel.ResourceSource (Checked)
open VastitasKernel.ResourceSource.Wire (CheckedInput)
open VastitasKernel.LLVM (TargetHeader)
open VastitasKernel.LLVM.Emission (Output)
open VastitasKernel.LLVM.ExactFlow (Artifact Program)

variable {json : Lean.Json} {header : TargetHeader}

/-- `o` is the published program `a` of the accepted request `req`. The fields
follow the stages in order: the lowering of the retained Core functions, the
execution phase, the LLVM module and its printed bytes. -/
structure Publishes {req : CheckedInput json true} (a : Program req header) (o : Output json header) : Prop where
  output : ∃ text parsed, o = .program a text parsed
  accepted : ResourceSource.Wire.check json true = .ok req
  compiled : LLVM.ExactFlow.compile req header = some a
  lowered : MidIR.PackageLink.lowerFunctions req a.linked.originals =
    some (a.linked.opt.functions, a.linked.outputs)
  executed : a.linked.opt.execute = some a.linked.exe
  translated : LLVM.ExactFlow.translate a.exe header a.linked.outputs (LLVM.ExactFlow.exportNames req a.exe) =
    some a.model
  printed : o.text.toUTF8.data.toList = a.model.print

/-- `o` is the published program of the Core module `core`, which writes the
values `observations`. -/
def Emits (o : Output json header) (core : Core.Module) (observations : List Core.Output) : Prop :=
  ∃ (req : CheckedInput json true) (a : Program req header), Publishes a o ∧
    MidIR.PackageLink.core req = core ∧ req.checked.observations = observations

/-- A build decodes its request, accepts it with the combined authority, body
and resource checker, and publishes the program of exactly that certificate. -/
theorem built_checked {o : Output json header} (built : LLVM.Emission.check json header true = .ok o) :
    ∃ (req : CheckedInput json true) (a : Program req header), Publishes a o ∧
      ResourceSource.Wire.program json = .ok req.input ∧
      ResourceSource.check req.input true = .ok req.checked := by
  obtain ⟨req, a, text, parsed, rfl, accepted, compiled⟩ := LLVM.Emission.check_executable built
  exact ⟨req, a, ⟨⟨text, parsed, rfl⟩, accepted, compiled, a.linked.bodies, a.linked.executed, a.lowered,
    (LLVM.ExactFlow.parse_sound parsed).2⟩, req.decoded, req.accepted⟩

/-- The source program of a build is accepted. -/
theorem source_checked {program : ResourceSource.Program} (decoded : ResourceSource.Wire.program json = .ok program)
    {o : Output json header} (built : LLVM.Emission.check json header true = .ok o) :
    ∃ checked : Checked program true, ResourceSource.check program true = .ok checked := by
  obtain ⟨req, _, _, source, accepted⟩ := built_checked built
  cases Except.ok.inj (source.symm.trans decoded)
  exact ⟨req.checked, accepted⟩

/-! ## The Core of a published program -/

/-- The Core checker accepts the module of its own certificate. -/
theorem checked_again {requireMain : Bool} (core : Core.Typing.CheckedModule requireMain) :
    Core.Typing.checkModule core.module requireMain = .ok core := by
  simp [Core.Typing.checkModule, core.typed, core.ordered, core.entry, pure, Except.pure]

/-- The independent Core checker accepts the module that a request lowers. The
module has typed declarations and bodies, its calls refer to earlier functions
and its entry has the required signature. -/
theorem core_checked {main : Bool} (req : CheckedInput json main) :
    ∃ checked : Core.Typing.CheckedModule (MidIR.PackageLink.passes req).requireMain,
      Core.Typing.checkModule (MidIR.PackageLink.core req) (MidIR.PackageLink.passes req).requireMain = .ok checked ∧
      checked.module = MidIR.PackageLink.core req ∧ Core.Typing.ModuleTyped (MidIR.PackageLink.core req) ∧
      Dependency.OrderedFrom [] (Core.Typing.dependencyEntries (MidIR.PackageLink.core req)) ∧
      Core.Typing.MainValid (MidIR.PackageLink.core req) (MidIR.PackageLink.passes req).requireMain :=
  ⟨_, checked_again _, IndexedCore.checkModule_acceptance _ _ _ (checked_again _)⟩

/-- Each function that a program retains is a function of its Core module. A
function that a retained body calls is retained too. -/
theorem retained_present {main : Bool} {req : CheckedInput json main} (a : Artifact req header) :
    (∀ id ∈ a.linked.originals, ∃ f ∈ (MidIR.PackageLink.core req).functions, f.id = id) ∧
    MidIR.PackageLink.closed (MidIR.PackageLink.core req) a.linked.originals = true := by
  refine ⟨fun id member => ?_, a.linked.allCalls⟩
  have bodies := a.linked.bodies
  simp only [MidIR.PackageLink.lowerFunctions, bind, Option.bind_eq_some_iff] at bodies
  obtain ⟨_, made, _⟩ := bodies
  have each := Support.array_list_mapM made
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp (Array.mem_toList_iff.mpr member)
  obtain ⟨_, _, made⟩ := Support.mapM_some_getElem? each at_
  obtain ⟨f, found, _⟩ := Option.bind_eq_some_iff.mp made
  have recorded := a.linked.accounted
  simp only [MidIR.PackageLink.ledger, bind, Option.bind_eq_some_iff] at recorded
  obtain ⟨_, _, recorded⟩ := recorded
  have place : (MidIR.PackageLink.functions req).zipIdx.toList[id]? = some (f, id) := by
    simpa [Array.getElem?_zipIdx] using found
  obtain ⟨_, _, made⟩ := Support.mapM_some_getElem? (Support.array_list_mapM recorded) place
  simp only [Option.bind_eq_some_iff, guard] at made
  obtain ⟨_, _, _, _, _, same, _⟩ := made
  split at same
  · rename_i checked
    have checked := (Bool.and_eq_true_iff.mp checked).1
    refine ⟨f, ?_, eq_of_beq checked⟩
    have listed := Array.mem_of_getElem? found
    unfold MidIR.PackageLink.functions at listed
    split at listed
    · exact List.mem_toArray.mp listed
    · exact List.mem_mergeSort.mp (List.mem_toArray.mp listed)
  · cases same

/-- Without a resource entry, the execution phase of the program is the one of
its linked functions. -/
theorem pure_exe {main : Bool} {req : CheckedInput json main} (a : Artifact req header)
    (pure : req.input.entry = none) : a.exe = a.linked.exe := by
  show a.assembled.exe = _
  cases a.assembled with
  | functions => rfl
  | entry s => cases pure.symm.trans s.selected

private theorem main_present {required : Bool} (checked : Core.Typing.CheckedModule required) (same : required = true) :
    ∃ main, checked.module.main = some main := by
  subst same
  obtain ⟨main, _, _, found, _⟩ := IndexedProgramSafety.checked_main_total checked
  exact ⟨main, found⟩

/-- The entry of a program without a resource entry is `main` of its Core
module. The program has one output for each observation of `main`, and none
without observations. `ExactFlow.correspondence` gives the exit status. -/
theorem published_entry {req : CheckedInput json true} (a : Artifact req header) (pure : req.input.entry = none) :
    ∃ main entry, (MidIR.PackageLink.core req).main = some main ∧ a.model.entry = some entry ∧
      a.linked.originals[entry]? = some main ∧ a.model.outputs.size = req.checked.observations.length := by
  have required : (MidIR.PackageLink.passes req).requireMain = true := by
    simp [MidIR.PackageLink.passes_pure pure, MidIR.PackageLink.Passes.pure, pure]
  obtain ⟨main, found⟩ := main_present (MidIR.PackageLink.passes req).compiled.core required
  obtain ⟨_, entry, outputs⟩ := FlowRefinement.translate_frame a.lowered
  have entered := a.linked.entered.1
  rw [found] at entered
  obtain ⟨index, local_, original⟩ := Option.bind_eq_some_iff.mp entered.symm
  refine ⟨main, index, found, ?_, original, ?_⟩
  · refine entry.trans ((congrArg MidIR.Module.entry (pure_exe a pure)).trans (Eq.trans ?_ local_))
    have executed := a.linked.executed
    simp only [MidIR.Module.execute, bind, Option.bind_eq_some_iff] at executed
    obtain ⟨_, _, _, _, last⟩ := executed
    rw [← Option.some.inj last]
  · have bodies := a.linked.bodies
    simp only [MidIR.PackageLink.lowerFunctions, bind, Option.bind_eq_some_iff, guard] at bodies
    obtain ⟨_, _, _, count, _, _, _, _, last⟩ := bodies
    split at count
    · rename_i size
      have written : _ = a.linked.outputs := congrArg Prod.snd (Option.some.inj last)
      rw [outputs, ← written]
      exact eq_of_beq (Bool.and_eq_true_iff.mp size).1
    · cases count

/-! ## Programs without a resource entry -/

private theorem cast_module {left right : Bool} (same : left = right) (checked : Core.Typing.CheckedModule left) :
    ((congrArg Core.Typing.CheckedModule same).mp checked).module = checked.module := by
  cases same
  rfl

/-- The model of a program without a resource entry has no storage call, so it
passes no arena and cannot stop at a failed call. -/
theorem pure_effects {main : Bool} {req : CheckedInput json main} (a : Artifact req header)
    (pure : req.input.entry = none) : a.model.effects = false ∧ a.model.storageCalls = [] := by
  have each := Support.array_list_mapM (FlowRefinement.translate_module a.lowered).2.2.2
  have exits : ∀ fn ∈ a.model.functions.toList, ∀ b ∈ fn.blocks.toList,
      b.exit.call? = none ∧ (b.exit matches .invoke .. | .fail _) = false := by
    intro fn member b block
    obtain ⟨f, source, step⟩ := Support.mapM_some_mem each fn member
    obtain ⟨_, extra, _, size, blocks⟩ := FlowRefinement.translate_function step
    obtain ⟨pc, inside, rfl⟩ := List.mem_iff_getElem.mp block
    have inside : pc < f.blocks.size := by simpa [size] using inside
    obtain ⟨_, place, lowered⟩ := blocks pc _ (Array.getElem?_eq_getElem inside)
    have same := Option.some.inj ((Array.getElem?_toList ..).trans place |>.symm.trans
      (List.getElem?_eq_getElem (by simpa [size] using inside)))
    obtain ⟨_, _, _, _, _, exit⟩ := FlowRefinement.translate_block lowered
    have term := a.linked.pureExits f (pure_exe a pure ▸ Array.mem_toList_iff.mp source) _
      (Array.getElem_mem inside)
    rw [← same]
    generalize f.blocks[pc].term = source at exit term
    generalize LLVM.ExactFlow.Block.exit _ = target at exit
    cases exit <;> first | exact ⟨rfl, rfl⟩ | cases term
  constructor
  · simp only [LLVM.ExactFlow.Code.effects, LLVM.ExactFlow.Func.effects, List.any_eq_false]
    intro fn member found
    obtain ⟨b, block, stopped⟩ := List.any_eq_true.mp found
    exact Bool.false_ne_true ((exits fn member b block).2.symm.trans stopped)
  · refine List.flatMap_eq_nil_iff.mpr fun fn member => List.filterMap_eq_nil_iff.mpr fun b block => ?_
    exact (exits fn member b block).1

/-- A request without a resource entry publishes the program of the accepted
certificate's `pureProgram.compiled` module: the executable Core with its
reverse sites compiled into Core (#623). The program links neither the storage
runtime nor the runtime of the matrix products. -/
theorem pure_entry {program : ResourceSource.Program} (decoded : ResourceSource.Wire.program json = .ok program)
    (found : program.entry = none) {o : Output json header} (built : LLVM.Emission.check json header true = .ok o) :
    ∃ checked : Checked program true, ResourceSource.check program true = .ok checked ∧
      ∃ core : Core.Typing.CheckedModule true, core.module = checked.pureProgram.compiled.core.module ∧
        Emits o core.module checked.observations ∧ "storage" ∉ o.runtime ∧ "gemm" ∉ o.runtime := by
  obtain ⟨req, a, published, source, accepted⟩ := built_checked built
  obtain ⟨text, parsed, rfl⟩ := published.output
  cases Except.ok.inj (source.symm.trans decoded)
  let core : Core.Typing.CheckedModule true :=
    (congrArg Core.Typing.CheckedModule (by simp [found])).mp req.checked.pureProgram.compiled.core
  have same : core.module = req.checked.pureProgram.compiled.core.module := cast_module (by simp [found]) _
  have selected : MidIR.PackageLink.core req = core.module := by
    rw [same, MidIR.PackageLink.core, MidIR.PackageLink.passes_pure found]
    rfl
  obtain ⟨effects, calls⟩ := pure_effects a.toArtifact found
  exact ⟨req.checked, accepted, core, same, ⟨req, a, published, selected, rfl⟩,
    LLVM.Emission.runtime_without_storage a text parsed effects calls⟩

/-- The Core module of a program without a resource entry has typed, finite
evaluation for every function, and its `main` evaluates to an `Int`. This
concerns the checked Core. `ExactFlow.correspondence` relates its value to the
published module. -/
theorem pure_entry_total {program : ResourceSource.Program}
    (decoded : ResourceSource.Wire.program json = .ok program) (found : program.entry = none)
    {o : Output json header} (built : LLVM.Emission.check json header true = .ok o) :
    ∃ checked : Checked program true, ResourceSource.check program true = .ok checked ∧
      ∃ core : Core.Typing.CheckedModule true, core.module = checked.pureProgram.compiled.core.module ∧
        Emits o core.module checked.observations ∧
        (∀ function ∈ core.module.functions, IndexedFunctionSafety.FunctionReturns core.module function) ∧
        ∃ id function result, core.module.main = some id ∧
          core.module.functions.find? (fun function => function.id == id) = some function ∧
          IndexedEvaluation.Evaluates core.module (fun _ => none) function.body (.integer result) := by
  obtain ⟨checked, accepted, core, same, emitted, _⟩ := pure_entry decoded found built
  exact ⟨checked, accepted, core, same, emitted,
    IndexedProgramSafety.checked_functions_total_and_typed core, IndexedProgramSafety.checked_main_total core⟩

/-- `pure_entry` with the ledger of the compiled reverse sites. The Core of the
program is the compilation of the executable Core, and every entry of its
ledger resolves there. -/
theorem pure_entry_compiled {program : ResourceSource.Program}
    (decoded : ResourceSource.Wire.program json = .ok program) (found : program.entry = none)
    {o : Output json header} (built : LLVM.Emission.check json header true = .ok o) :
    ∃ checked : Checked program true, ResourceSource.check program true = .ok checked ∧
      ∃ core : Core.Typing.CheckedModule true, core.module = checked.pureProgram.compiled.core.module ∧
        Emits o core.module checked.observations ∧
        Core.Reverse.generate checked.pureProgram.executable.lowered.module =
          (core.module, checked.pureProgram.compiled.entries) ∧
        ∀ entry ∈ checked.pureProgram.compiled.entries,
          core.module.functions.find? (fun function => function.id == entry.function) = some entry.generated ∧
          ∀ declaration ∈ entry.declarations,
            core.module.declarations.primitive? declaration.id = some declaration.binding := by
  obtain ⟨checked, accepted, core, same, emitted, _⟩ := pure_entry decoded found built
  refine ⟨checked, accepted, core, same, emitted, ?_, ?_⟩
  · rw [same, ← checked.pureProgram.executable.coreInput]
    exact IndexedReverseCore.compiled_generate checked.pureProgram.compiled
  · intro entry member
    rw [same]
    exact IndexedReverseCore.compiled_entry_resolves checked.pureProgram.compiled member

/-! ## Programs with a resource entry -/

/-- The resource checker accepts a schedule with its certificate, which fixes
the final state and the work. -/
theorem plan_checked {statements : List Statement} (checked : CheckedPlan statements) :
    checkPlan statements = .ok checked := by
  obtain ⟨bounded, state, accepted, valid, closed, dependencies, work, metered⟩ := checked
  unfold checkPlan
  rw [dite_eq_left bounded]
  split
  · rename_i failed
    rw [failed] at metered
    cases metered
  · rename_i result spent measured
    rw [measured] at metered
    cases metered
    exact (dite_eq_left valid).trans ((dite_eq_left closed).trans (dite_eq_left dependencies))

/-- The instructions behind the physical calls of a schedule are the native plan
that the resource checker and the plan audit accept for it. -/
theorem physical_plan {statements : List Statement} (physical : MidIR.StorageEffects.Physical statements) :
    Native.compile statements = .ok ⟨statements, physical.instructions⟩ := by
  rw [Native.compile_eq_once]
  simp [Native.compileOnce, plan_checked physical.ownership, physical.lowered, bind, Except.bind, pure, Except.pure]

/-- A program with a resource entry performs the calls of the audited native
plan of that entry. The plan has the exact checked schedule as its input, and
its final state has no allocation and no loan. Both arms of every branch keep
their calls in the published function. This is not the missing converse from
every numerical operation to its receipt. -/
theorem resource_closed {req : CheckedInput json true} (a : Artifact req header) {entry : Nat}
    (found : req.input.entry = some entry) :
    ∃ plan : Native.Plan, ∃ native : Native.Checked plan,
      Native.compile (req.checked.execution entry found).checked.statements = .ok plan ∧
      plan.input = (req.checked.execution entry found).checked.statements ∧
      Native.audit plan = .ok native ∧
      Storage.run 4096 {} plan.input = .ok native.source.finalState ∧
      Storage.auditState native.source.finalState = true ∧
      native.source.finalState.allocations = [] ∧ native.source.finalState.loans = [] ∧
      ∃ s : MidIR.StorageEntry.Checked a.linked, a.assembled = .entry s ∧
        MidIR.StorageEffects.resolveArms plan.instructions = some s.physical.calls ∧
        (MidIR.StorageEntry.calls s.performed).map MidIR.StorageEffects.Site.shape =
          s.places.map MidIR.StorageEffects.Site.shape := by
  cases assembled : a.assembled with
  | functions pure => cases pure.symm.trans found
  | entry s =>
    cases Option.some.inj (s.selected.symm.trans found)
    have compiled := physical_plan s.physical
    obtain ⟨native, same, audited, run, valid, allocations, loans⟩ := StorageCodegen.compiled_closed compiled
    exact ⟨_, native, compiled, same, audited, run, valid, allocations, loans, s, rfl, s.physical.resolved, s.complete⟩

/-- `resource_closed` for the program of a build, from the decoded source. -/
theorem resource_plan {program : ResourceSource.Program} (decoded : ResourceSource.Wire.program json = .ok program)
    {entry : Nat} (found : program.entry = some entry) {o : Output json header}
    (built : LLVM.Emission.check json header true = .ok o) :
    ∃ checked : Checked program true, ResourceSource.check program true = .ok checked ∧
      ∃ plan : Native.Plan, ∃ native : Native.Checked plan,
        Native.compile (checked.execution entry found).checked.statements = .ok plan ∧
        plan.input = (checked.execution entry found).checked.statements ∧
        Native.audit plan = .ok native ∧
        Storage.run 4096 {} plan.input = .ok native.source.finalState ∧
        Storage.auditState native.source.finalState = true ∧
        native.source.finalState.allocations = [] ∧ native.source.finalState.loans = [] := by
  obtain ⟨req, a, _, source, accepted⟩ := built_checked built
  cases Except.ok.inj (source.symm.trans decoded)
  obtain ⟨plan, native, compiled, same, audited, run, valid, allocations, loans, _⟩ :=
    resource_closed a.toArtifact found
  exact ⟨req.checked, accepted, plan, native, compiled, same, audited, run, valid, allocations, loans⟩

end VastitasOracle.EmittedProgram
