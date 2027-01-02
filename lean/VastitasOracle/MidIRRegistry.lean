import VastitasKernel.MidIR.Registry
import VastitasKernel.MidIR.StorageOrigins
import VastitasOracle.MidIR
import VastitasOracle.LiteralCoverage
import VastitasOracle.FiniteOpcodeCoverage
import VastitasOracle.ConversionCoverage
import VastitasOracle.PairCoverage
import VastitasOracle.UnaryCoverage
import VastitasOracle.BranchCoverage
import VastitasOracle.BinaryCoverage
import VastitasOracle.StaticCallCoverage
import VastitasOracle.ObjectCoverage
import VastitasOracle.PrimitiveCall
import VastitasOracle.ExactFlow
import VastitasOracle.ResourceProgram
import VastitasOracle.StorageShaped
import VastitasOracle.NumericalCoverage
import VastitasOracle.IndexedEvaluation
import VastitasOracle.IndexedCore
import VastitasOracle.SmoothReverseCompiled

set_option autoImplicit false

/-! The checked theorems behind each entry of the closed MidIR registry (#751).

Each registered tag names the theorems that give its denotation against Core
or the storage checker and its lowering obligation. The names are resolved when
this module is elaborated, so a renamed or deleted theorem fails the build.
`evidence_tags` proves that the list has exactly the registry's tags, in
order. The storage runtime and the boxed runtime execute their calls outside
these theorems; the operand theorems fix only the words that cross the ABI. -/
namespace VastitasOracle.MidIRRegistry
open Lean VastitasKernel.MidIR

private def exact (op : ExactOp) : List Name :=
  match op with
  | .nat _ | .int _ | .natIntDiv | .intNatDiv =>
    [``VastitasOracle.MidIR.exact_binary_from_core, ``VastitasOracle.MidIR.binary_constructor_coverage]
  | .neg => [``VastitasOracle.MidIR.exact_unary_from_core, ``VastitasOracle.MidIR.unary_constructor_coverage]
  | .natToInt => [``VastitasOracle.MidIR.nat_to_int_constructor_coverage]
  | .pair _ => [``VastitasOracle.MidIR.pair_from_core, ``VastitasOracle.MidIR.pair_constructor_coverage]
  | .project .. => [``VastitasOracle.MidIR.pair_projections, ``VastitasOracle.MidIR.projection_constructor_coverage]
  -- A step on an `IOError` computes the value of its operator of Core, and
  -- the second IR computes the same value from the same operand.
  | .fault _ | .faultTag | .faultPart _ =>
    [``VastitasOracle.MidIR.fault_from_core, ``VastitasOracle.MidIR.default_from_core,
     ``VastitasOracle.MidIR.unary_constructor_coverage]

private def real (op : RealOp) : List Name :=
  match op with
  | .scalar _ => [``VastitasOracle.MidIR.scalar_from_core, ``VastitasOracle.MidIR.unary_constructor_coverage]
  | .complex => [``VastitasOracle.MidIR.selected_binary, ``VastitasOracle.MidIR.binary_constructor_coverage]
  | .neg => [``VastitasOracle.MidIR.real_neg_from_core, ``VastitasOracle.MidIR.unary_constructor_coverage]
  | .binary _ => [``VastitasOracle.MidIR.real_binary_from_core, ``VastitasOracle.ExactFlow.real_arithmetic,
      ``VastitasOracle.MidIR.binary_constructor_coverage]

/-- A step on an option computes the value of its operator of Core, and the
second IR computes the same value from the same operand. -/
private def option : List Name :=
  [``VastitasOracle.MidIR.option_from_core, ``VastitasOracle.MidIR.default_from_core,
   ``VastitasOracle.MidIR.unary_constructor_coverage]

/-- A step on a result computes the value of its operator of Core, and the
second IR computes the same value from the same operand. -/
private def resultStep : List Name :=
  [``VastitasOracle.MidIR.result_from_core, ``VastitasOracle.MidIR.default_from_core,
   ``VastitasOracle.MidIR.unary_constructor_coverage]

/-- A step on a vector computes the value of its operator of Core, and the
second IR computes the same value from the same operands. -/
private def vec : VecOp → List Name
  | .new | .len => [``VastitasOracle.MidIR.vec_from_core, ``VastitasOracle.MidIR.unary_constructor_coverage]
  | .push | .get => [``VastitasOracle.MidIR.selected_binary, ``VastitasOracle.MidIR.binary_constructor_coverage]

/-- A size of a string computes the value of its operator of Core, and the
test of a boundary is the instruction that its operator selects. The second
IR computes the same value from the same operands. -/
private def text : TextOp → List Name
  | .bytes | .scalars => [``VastitasOracle.MidIR.text_from_core, ``VastitasOracle.MidIR.unary_constructor_coverage]
  | .boundary => [``VastitasOracle.MidIR.selected_binary, ``VastitasOracle.MidIR.binary_constructor_coverage]

private def realLiteral : List Name := [``VastitasOracle.MidIR.real_literal_constructor_coverage]

/-- A string literal is a constant with the value of its operator of Core. -/
private def textLiteral : List Name := [``VastitasOracle.MidIR.unary_constructor_coverage]

private def literal : List Name := [``VastitasOracle.MidIR.literal_constructor_coverage]

private def comparison : List Name :=
  [``VastitasOracle.MidIR.selected_binary, ``VastitasOracle.MidIR.binary_signature_selected,
   ``VastitasOracle.MidIR.binary_constructor_coverage]

private def physical (c : StorageEffects.Callee) : List Name :=
  [match c with
   | .allocate => ``VastitasOracle.ResourceProgram.allocate_operands
   | .drop => ``VastitasOracle.ResourceProgram.drop_operands
   | .fill => ``VastitasOracle.ResourceProgram.fill_operands
   | .store => ``VastitasOracle.ResourceProgram.store_operands
   | .expect => ``VastitasOracle.ResourceProgram.expect_operands
   | .exchange => ``VastitasOracle.ResourceProgram.exchange_operands
   | .copy => ``VastitasOracle.ResourceProgram.copy_operands
   | .gemm => ``VastitasOracle.ResourceProgram.gemm_representation
   | .pack3 => ``VastitasOracle.ResourceProgram.pack3_operands
   | .regroup3 => ``VastitasOracle.ResourceProgram.regroup3_operands
   | .diagonalScale => ``VastitasOracle.ResourceProgram.diagonal_scale_operands
   | .diagonalAdjoint => ``VastitasOracle.ResourceProgram.diagonal_adjoint_operands
   | .diagonalPair => ``VastitasOracle.ResourceProgram.diagonal_pair_operands,
   ``VastitasOracle.ResourceProgram.correspondence]

/-- A nominal operation keeps the exact checked slice of its receipt, and each
numerical slice of an accepted plan has its certified origin. -/
private def nominal : List Name :=
  [``VastitasKernel.MidIR.StorageNominal.ofOrigin_code, ``VastitasOracle.NumericalCoverage.coverage,
   ``VastitasOracle.NumericalCoverage.full_slice]

/-- The evidence of every registered tag, in registry order. -/
def evidence : List (String × List Name) :=
  [("unit.const.v1", [``VastitasOracle.MidIR.unit_from_core] ++ literal),
   ("bool.const.v1", literal), ("nat.const.v1", literal), ("int.const.v1", literal)] ++
  Registry.exactOps.map (fun op => (op.name ++ ".v1", exact op)) ++
  [("finite.tag.v1", [``VastitasOracle.MidIR.finite_tag_constructor_coverage,
      ``VastitasOracle.MidIR.finite_tag_missing_rejected, ``VastitasOracle.MidIR.execute_denote_with]),
   ("finite.ordinal.v1", [``VastitasOracle.MidIR.execute_denote_with]),
   ("finite.lookup.tag.v1", [``VastitasOracle.MidIR.lookup_from_core,
      ``VastitasOracle.MidIR.finite_lookup_constructor_coverage, ``VastitasOracle.MidIR.finite_lookup_wrong_sort]),
   ("finite.lookup.ordinal.v1", [``VastitasOracle.MidIR.lookup_from_core, ``VastitasOracle.MidIR.execute_denote_with]),
   ("bool.and.v1", [``VastitasOracle.MidIR.boolAnd_from_core, ``VastitasOracle.MidIR.binary_constructor_coverage]),
   ("bool.or.v1", [``VastitasOracle.MidIR.boolOr_from_core, ``VastitasOracle.MidIR.binary_constructor_coverage]),
   ("bool.not.v1", [``VastitasOracle.MidIR.boolNot_from_core, ``VastitasOracle.MidIR.unary_constructor_coverage])] ++
  Registry.comparisons.map (fun k => (k.tag, comparison)) ++
  [("static.call.v1", [``VastitasOracle.MidIR.static_call_constructor_coverage, ``VastitasOracle.MidIR.runWith_call,
      ``VastitasOracle.MidIR.static_call_wrong_target]),
   ("storage.statement.v1", [``VastitasOracle.ResourceProgram.correspondence,
      ``VastitasOracle.ResourceProgram.block_transfers, ``VastitasOracle.NumericalCoverage.coverage]),
   ("storage.shaped.v1", [``VastitasOracle.StorageShaped.effect_action, ``VastitasOracle.StorageShaped.guard_tests,
      ``VastitasOracle.StorageShaped.condition_eval, ``VastitasOracle.StorageShaped.range_tests,
      ``VastitasOracle.ResourceProgram.source_run, ``VastitasOracle.ResourceProgram.entry_process]),
   ("storage.transfer.v1", [``VastitasOracle.ResourceProgram.cell_run]),
   ("indexed.primitive.v1", [``VastitasOracle.MidIR.primitive_constructor_coverage,
      ``VastitasOracle.IndexedCore.typed_primitive_contract, ``VastitasOracle.ExactFlow.translated_primitive,
      ``VastitasOracle.ExactFlow.primitive_call]),
   ("reverse.pullback.v1", [``VastitasOracle.SmoothReverseCompiled.EntryWellFormed.saved_pullback,
      ``VastitasOracle.MidIR.execute_denote_with]),
   ("object.view.v1", [``VastitasOracle.MidIR.view_value, ``VastitasOracle.MidIR.ascription_constructor_coverage]),
   ("static.call.objects.v1", [``VastitasOracle.MidIR.object_call_constructor_coverage,
      ``VastitasOracle.MidIR.static_call_constructor_coverage]),
   ("package.pack.v1", [``VastitasOracle.MidIR.pack_constructor_coverage]),
   ("package.witness.v1", [``VastitasOracle.MidIR.package_projections, ``VastitasOracle.MidIR.unpack_constructor_coverage]),
   ("package.field.v1", [``VastitasOracle.MidIR.package_projections, ``VastitasOracle.MidIR.unpack_constructor_coverage])] ++
  [("f32.const.v1", realLiteral), ("f64.const.v1", realLiteral), ("text.const.v1", textLiteral)] ++
  Registry.realOps.map (fun (f, op) => (op.name f ++ ".v1", real op)) ++
  Registry.optionOps.map (fun op => (op.name ++ ".v1", option)) ++
  Registry.vecOps.map (fun (element, op) => (op.name element ++ ".v1", vec op)) ++
  Registry.resultOps.map (fun op => (op.name ++ ".v1", resultStep)) ++
  Registry.textOps.map (fun op => (op.name ++ ".v1", text op)) ++
  [("control.ret.v1", [``VastitasOracle.MidIR.execute_run_with, ``VastitasOracle.MidIR.checked_runWith]),
   ("control.jump.v1", [``VastitasOracle.MidIR.branch_constructor_coverage, ``VastitasOracle.MidIR.execute_run_with]),
   ("control.branch.v1", [``VastitasOracle.MidIR.branch_constructor_coverage, ``VastitasOracle.MidIR.runWith_callBranch]),
   ("control.invoke.v1", [``VastitasOracle.ResourceProgram.block_transfers, ``VastitasOracle.ResourceProgram.acquired_run]),
   ("control.fail.v1", [``VastitasOracle.ResourceProgram.stop_on_failure, ``VastitasOracle.ResourceProgram.selected_cleanup])] ++
  StorageEffects.Callee.all.map (fun c => ((Registry.calleeEntry c).tag, physical c)) ++
  Registry.meanings.map (fun e => (e.tag, nominal))

theorem evidence_tags : evidence.map Prod.fst = Registry.all.map Registry.Entry.tag := by decide

theorem evidence_nonempty : evidence.all (fun e => !e.2.isEmpty) = true := by decide

/-- The theorem that closes each MidIR declaration of the coverage inventory.
Opcodes, terminators, storage calls and nominal operations each have a registry
entry; the other declarations are the payload vocabularies of those entries.
The coverage ledger cites the theorem for every constructor of the declaration.
`StorageNominal.TreeStep` is absent: its values are carried by the tree
operation. -/
def closure : List (Name × Name) := [
  (``Opcode, ``Registry.Opcode.entry_registered),
  (``Phase, ``Registry.Opcode.entry_phase),
  (``Ty, ``Registry.Opcode.entry_signature),
  (``Arithmetic, ``Registry.exactOps_complete),
  (``ExactOp, ``Registry.exactOps_complete),
  (``Comparison, ``Registry.comparisons_complete),
  (``RealOp, ``Registry.realOps_complete),
  (``OptionOp, ``Registry.optionOps_complete),
  (``VecOp, ``Registry.vecOps_complete),
  (``ResultOp, ``Registry.resultOps_complete),
  (``TextOp, ``Registry.textOps_complete),
  (``IntLiteral, ``Registry.intLiteral_registered),
  (``Terminator, ``Registry.terminator_registered),
  (``StorageEffects.Callee, ``Registry.callee_registered),
  (``Refusal, ``Registry.terminator_registered),
  (``StorageEffects.Operand, ``Registry.operand_used),
  (``StorageEffects.Argument, ``Registry.argument_used),
  (``StorageNominal.Meaning, ``Registry.meaning_registered)]

/-- The type lowering gives every pure Core type a MidIR type. -/
theorem pure_type_carried (type : VastitasKernel.Indexed.Core.PureType) :
    (Ty.ofCore (.pure type)).isSome := by
  cases type <;> rfl

/-- The type lowering keeps the item type of a vector. -/
theorem vec_element_carried (element : VastitasKernel.VecElem) :
    Ty.ofCore (.pure (.vec element)) = some (.vec element) := rfl

/-- The type lowering gives an integer type of a fixed width the `Int` where
the type has a sign and the `Nat` where it has none. -/
theorem fixed_kind_carried (kind : VastitasKernel.FixedInt) :
    Ty.ofCore (.pure (.fixed kind)) = some (Ty.ofFixed kind) := rfl

/-- The type lowering gives an error type of one number the `Nat`. -/
theorem code_kind_carried (kind : VastitasKernel.ErrorCode) :
    Ty.ofCore (.pure (.code kind)) = some .nat := rfl

/-- The type lowering keeps every finite sort as the same MidIR finite type. -/
theorem finite_type_carried (sort : VastitasKernel.Indexed.FiniteSort) :
    Ty.ofCore (.finite sort) = some (.finite sort) := rfl

/-- The type lowering keeps every application of an indexed family, with its
family and indices, as the same MidIR indexed type. -/
theorem indexed_type_carried (application : VastitasKernel.Indexed.Application) :
    Ty.ofCore (.indexed application) = some (.indexed application) := rfl

/-- A tree of one step is lawful exactly when the step is, and its slice is
that step's one action. -/
theorem tree_step_carried (step : StorageNominal.TreeStep) :
    (StorageNominal.Meaning.tree [step] [step.action]).lawful = step.lawful ∧
      (StorageNominal.Meaning.tree [step] [step.action]).code = [.action step.action] := by
  simp [StorageNominal.Meaning.lawful, StorageNominal.Meaning.code]

private def carriedBy (carrier proof : Name) (origins : List Name) : List (Name × Name × Name) :=
  origins.map fun origin => (origin, carrier, proof)

/-- Each carried constructor of the coverage ledger, the admitted or registered
constructor whose payload holds it, and the theorem that the carrier's lowering
accepts it. The theorems quantify over the whole payload type. A constructor
that its carrier's lowering refuses has no row; nor does a constructor of the
carrier's own declaration. -/
def carried : List (Name × Name × Name) :=
  carriedBy ``VastitasKernel.Indexed.Core.DataType.pure ``pure_type_carried
    [``VastitasKernel.Indexed.Core.PureType.nat, ``VastitasKernel.Indexed.Core.PureType.int,
     ``VastitasKernel.Indexed.Core.PureType.bool, ``VastitasKernel.Indexed.Core.PureType.unit,
     ``VastitasKernel.Indexed.Core.PureType.pair, ``VastitasKernel.Indexed.Core.PureType.real,
     ``VastitasKernel.Indexed.Core.PureType.complex, ``VastitasKernel.Indexed.Core.PureType.option,
     ``VastitasKernel.Indexed.Core.PureType.vec, ``VastitasKernel.Indexed.Core.PureType.fixed,
     ``VastitasKernel.Indexed.Core.PureType.result, ``VastitasKernel.Indexed.Core.PureType.code,
     ``VastitasKernel.Indexed.Core.PureType.ioError, ``VastitasKernel.Indexed.Core.PureType.string] ++
  carriedBy ``VastitasKernel.Indexed.Core.PureType.vec ``vec_element_carried [``VastitasKernel.VecElem.int] ++
  carriedBy ``VastitasKernel.Indexed.Core.PureType.fixed ``fixed_kind_carried
    [``VastitasKernel.FixedInt.i64, ``VastitasKernel.FixedInt.i32, ``VastitasKernel.FixedInt.u8,
     ``VastitasKernel.FixedInt.usize, ``VastitasKernel.FixedInt.u64] ++
  carriedBy ``VastitasKernel.Indexed.Core.PureType.code ``code_kind_carried
    [``VastitasKernel.ErrorCode.errorKind, ``VastitasKernel.ErrorCode.utf8Error] ++
  [(``VastitasKernel.Indexed.Core.DataType.pure, ``VastitasKernel.Indexed.Core.Term.ascribe, ``pure_type_carried),
   (``VastitasKernel.Indexed.Core.DataType.finite, ``VastitasKernel.Indexed.Core.Term.ascribe, ``finite_type_carried),
   (``VastitasKernel.Indexed.Core.DataType.indexed, ``VastitasKernel.Indexed.Core.Term.ascribe, ``indexed_type_carried),
   (``VastitasKernel.Indexed.Core.DataType.object, ``VastitasKernel.Indexed.Core.Term.ascribe,
     ``VastitasOracle.MidIR.object_type_carried),
   (``VastitasKernel.Indexed.Core.DataType.package, ``VastitasKernel.Indexed.Core.Term.ascribe,
     ``VastitasOracle.MidIR.package_type_carried)] ++
  carriedBy ``VastitasKernel.Indexed.Core.Term.finiteTag ``VastitasOracle.MidIR.finite_tag_constructor_coverage
    [``VastitasKernel.Indexed.FiniteSort.carrier, ``VastitasKernel.Indexed.FiniteSort.hom] ++
  carriedBy ``VastitasKernel.Indexed.Core.Term.pair ``VastitasOracle.MidIR.pair_constructor_coverage
    [``VastitasKernel.PairElem.int, ``VastitasKernel.PairElem.nat] ++
  carriedBy ``VastitasKernel.Indexed.Core.Term.unary ``VastitasOracle.MidIR.unary_constructor_coverage
    [``VastitasKernel.UnaryOp.neg, ``VastitasKernel.UnaryOp.not, ``VastitasKernel.UnaryOp.scalar,
     ``VastitasKernel.UnaryOp.absent, ``VastitasKernel.UnaryOp.present, ``VastitasKernel.UnaryOp.isPresent,
     ``VastitasKernel.UnaryOp.payload, ``VastitasKernel.UnaryOp.emptyVec, ``VastitasKernel.UnaryOp.length,
     ``VastitasKernel.UnaryOp.literal, ``VastitasKernel.UnaryOp.widen,
     ``VastitasKernel.UnaryOp.encode, ``VastitasKernel.UnaryOp.decode,
     ``VastitasKernel.UnaryOp.success, ``VastitasKernel.UnaryOp.failure, ``VastitasKernel.UnaryOp.isSuccess,
     ``VastitasKernel.UnaryOp.successValue, ``VastitasKernel.UnaryOp.failureValue,
     ``VastitasKernel.UnaryOp.fault, ``VastitasKernel.UnaryOp.faultTag, ``VastitasKernel.UnaryOp.faultPart,
     ``VastitasKernel.UnaryOp.text, ``VastitasKernel.UnaryOp.byteLength, ``VastitasKernel.UnaryOp.scalarLength] ++
  carriedBy ``VastitasKernel.UnaryOp.scalar ``VastitasOracle.MidIR.unary_constructor_coverage
    [``VastitasKernel.ScalarMap.ofInt, ``VastitasKernel.ScalarMap.floor, ``VastitasKernel.ScalarMap.abs,
     ``VastitasKernel.ScalarMap.component] ++
  carriedBy ``VastitasKernel.UnaryOp.fault ``VastitasOracle.MidIR.unary_constructor_coverage
    [``VastitasKernel.IOFault.unexpectedEof, ``VastitasKernel.IOFault.invalidUtf8,
     ``VastitasKernel.IOFault.invalidInteger, ``VastitasKernel.IOFault.outOfRange,
     ``VastitasKernel.IOFault.readFault, ``VastitasKernel.IOFault.writeFault, ``VastitasKernel.IOFault.os,
     ``VastitasKernel.IOFault.kind] ++
  carriedBy ``VastitasKernel.UnaryOp.faultPart ``VastitasOracle.MidIR.unary_constructor_coverage
    [``VastitasKernel.IOPart.invalidUtf8, ``VastitasKernel.IOPart.readFault, ``VastitasKernel.IOPart.writeFault,
     ``VastitasKernel.IOPart.os, ``VastitasKernel.IOPart.kind] ++
  carriedBy ``VastitasKernel.Indexed.Core.Term.real ``VastitasOracle.MidIR.real_literal_constructor_coverage
    [``VastitasKernel.BinaryFloat.Format.binary32, ``VastitasKernel.BinaryFloat.Format.binary64] ++
  carriedBy ``StorageNominal.Meaning.tree ``tree_step_carried
    [``StorageNominal.TreeStep.prepare, ``StorageNominal.TreeStep.regroup, ``StorageNominal.TreeStep.contraction]

/-- The declarations of the checked storage path: the resource source, its
lowered functions, the checked statements and actions, the numerical, tensor
and realization values and the coverage origins. `ResourceProgram.correspondence`
holds for every resource program that the LLVM preview accepts: the storage
calls of its entry are exactly those of the checked statements. A constructor of one of these declarations is admitted with the
`storage.statement.v1` opcode and that theorem once it occurs in the census
(`LLVM.Census`) of an accepted fixture; the coverage test checks the census. -/
def storageDeclarations : List Name := [
  ``VastitasKernel.ResourceSource.Action, ``VastitasKernel.ResourceSource.BindingKind,
  ``VastitasKernel.ResourceSource.Coefficient, ``VastitasKernel.ResourceSource.NumericalOperation,
  ``VastitasKernel.ResourceSource.Parameter, ``VastitasKernel.ResourceSource.Statement,
  ``VastitasKernel.Storage.Access, ``VastitasKernel.Storage.Action, ``VastitasKernel.Storage.CellAccess,
  ``VastitasKernel.Storage.Coefficient,
  ``VastitasKernel.Storage.Functions.Parameter, ``VastitasKernel.Storage.Functions.ResultType,
  ``VastitasKernel.Storage.Functions.ReturnedPayload, ``VastitasKernel.Storage.Functions.Statement,
  ``VastitasKernel.Storage.GemmMode, ``VastitasKernel.Storage.Literal,
  ``VastitasKernel.Storage.Native.Instruction, ``VastitasKernel.Storage.Numerical.Evaluation,
  ``VastitasKernel.Storage.Numerical.Gram, ``VastitasKernel.Storage.Numerical.Input,
  ``VastitasKernel.Storage.Numerical.MapOrigin, ``VastitasKernel.Storage.Numerical.Operation,
  ``VastitasKernel.Storage.Numerical.PackageOperation, ``VastitasKernel.Storage.Numerical.Precision,
  ``VastitasKernel.Storage.Numerical.SpaceOrigin, ``VastitasKernel.Storage.Numerical.Transform,
  ``VastitasKernel.Storage.Numerical.Value, ``VastitasKernel.Storage.Numerical.VectorOrigin,
  ``VastitasKernel.Storage.NumericalCoverage.Family, ``VastitasKernel.Storage.NumericalCoverage.Origin,
  ``VastitasKernel.Storage.NumericalPolicy, ``VastitasKernel.Storage.Realization.Operation,
  ``VastitasKernel.Storage.Realization.Representation, ``VastitasKernel.Storage.ResolvedCoefficient,
  ``VastitasKernel.Storage.Scalar, ``VastitasKernel.Storage.Source, ``VastitasKernel.Storage.Statement,
  ``VastitasKernel.Storage.Tensor.Operation, ``VastitasKernel.Storage.TensorNetwork.Role,
  ``VastitasKernel.Storage.TensorTree.PlanStep, ``VastitasKernel.Storage.TensorTree.Producer,
  ``VastitasKernel.Storage.TensorTree.StepOperation, ``VastitasKernel.Storage.ValueFlow.Condition,
  ``VastitasKernel.Storage.ValueFlow.Statement]

/-- The opcode of the optimization-phase storage effects. The coverage guard
checks that the registry lists it with the correspondence theorem. -/
def storageOpcode : String := (Opcode.storage [] none : Opcode .optimization).tag

/-- The declarations of storage with run-time extents. `ResourceProgram.source_run`
holds for every run of a resource entry within the limits of a compilation: the
plan of the run has the extents of the schedule as constants, and the calls of
the module are those that the storage checker resolves for that plan. A
constructor of one of these declarations is admitted with the `storage.shaped.v1`
opcode and that theorem once it occurs in the census of an accepted fixture. -/
def shapedDeclarations : List Name := [
  ``VastitasKernel.ResourceSource.RuntimeAction, ``VastitasKernel.ResourceSource.RuntimeExtent,
  ``VastitasKernel.ResourceSource.RuntimeNumerical, ``VastitasKernel.Storage.Shapes.Action,
  ``VastitasKernel.Storage.Shapes.Event, ``VastitasKernel.Storage.Shapes.Extent,
  ``VastitasKernel.Storage.Shapes.Functions.Input, ``VastitasKernel.Storage.Shapes.Guard,
  ``VastitasKernel.Storage.Shapes.Initialization, ``VastitasKernel.Storage.Shapes.Numerical.Operation,
  ``VastitasKernel.Storage.Shapes.Numerical.Value]

/-- The constructors of the declarations above that hold storage with run-time
extents. They take its opcode and its theorem. -/
def shapedConstructors : List Name := [
  ``VastitasKernel.ResourceSource.Parameter.runtimeSpace, ``VastitasKernel.ResourceSource.Parameter.runtimeBasis,
  ``VastitasKernel.ResourceSource.Parameter.runtimeMap, ``VastitasKernel.ResourceSource.Statement.runtime,
  ``VastitasKernel.ResourceSource.Statement.runtimeNumerical,
  ``VastitasKernel.Storage.Functions.Parameter.runtimeSpace, ``VastitasKernel.Storage.Functions.Parameter.runtimeBasis,
  ``VastitasKernel.Storage.Functions.Parameter.runtimeMap, ``VastitasKernel.Storage.Functions.Statement.runtime,
  ``VastitasKernel.Storage.Functions.Statement.runtimeNumerical, ``VastitasKernel.Storage.ValueFlow.Statement.runtime]

/-- The opcode of an action on storage with run-time extents. -/
def shapedOpcode : String := (Opcode.shaped ⟨.drop 0, [], none⟩ : Opcode .optimization).tag

end VastitasOracle.MidIRRegistry
