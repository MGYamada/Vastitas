import VastitasKernel.MidIR.Registry
import VastitasKernel.MidIR.Dump
import VastitasKernel.LLVM.ExactFlowPrint

set_option autoImplicit false

/-! The closed MidIR registry (#751) against the dump reader and the boxed
emitter.

The dump reader admits an operation in exactly the phases its registry entry
lists, so a dump cannot move an operation into a phase the registry excludes.
The boxed emitter calls exactly the registered runtime symbol of each exact
constant, operation and Nat/Int comparison. `scripts/check_midir_coverage.py`
checks that the C runtime defines every registered symbol and that the
compiled registry equals the reviewed `config/midir-registry.json`. Tags that
no constructor carries are not found. -/
namespace VastitasAlgebraTest.MidIRRegistryRegression
open VastitasKernel VastitasKernel.MidIR VastitasKernel.Indexed

private def sortTy : PairElem → MidIR.Ty | .nat => .nat | .int => .int

/-- The dump reader accepts an operation in a phase exactly when the registry
lists that phase. -/
theorem dump_phases {q : Phase} (op : Opcode q) (p : Phase) :
    (Dump.opcode p (Dump.data op)).isSome = true ↔ p ∈ op.entry.phases := by
  cases op with
  | real f _ => cases f <;> cases p <;> simp [Dump.data, Dump.opcode, Opcode.entry, Registry.both]
  | _ => cases p <;> simp [Dump.data, Dump.opcode, Opcode.entry, Registry.both]

/-- The boxed emitter names the registered symbol of every exact operation. -/
theorem exact_symbols (op : ExactOp) (args : List Nat) :
    LLVM.ExactLibrary.symbol (LLVM.ExactLibrary.Step.callee (.apply op args)) =
      "@" ++ (Registry.runtimeSymbol (.exactOp op)).getD "" := by
  cases op with
  | nat a | int a => cases a <;> simp [LLVM.ExactLibrary.symbol, LLVM.ExactLibrary.Step.callee, Registry.runtimeSymbol, ExactOp.name, Arithmetic.name]
  | pair e => cases e <;> simp [LLVM.ExactLibrary.symbol, LLVM.ExactLibrary.Step.callee, Registry.runtimeSymbol, ExactOp.name]
  | project e b => cases e <;> cases b <;> simp [LLVM.ExactLibrary.symbol, LLVM.ExactLibrary.Step.callee, Registry.runtimeSymbol, ExactOp.name]
  | fault tag => cases tag <;> simp [LLVM.ExactLibrary.symbol, LLVM.ExactLibrary.Step.callee, Registry.runtimeSymbol, ExactOp.name, IOFault.key]
  | faultPart part => cases part <;> simp [LLVM.ExactLibrary.symbol, LLVM.ExactLibrary.Step.callee, Registry.runtimeSymbol, ExactOp.name, IOPart.fault, IOFault.key]
  | _ => simp [LLVM.ExactLibrary.symbol, LLVM.ExactLibrary.Step.callee, Registry.runtimeSymbol, ExactOp.name]

/-- The boxed emitter names the registered predicate of every Nat/Int comparison. -/
theorem comparison_symbols (sort : PairElem) (k : Comparison) (a b : Nat) :
    LLVM.ExactLibrary.symbol (LLVM.ExactLibrary.Step.callee (.compare sort k a b)) =
      "@" ++ (Registry.runtimeSymbol (.compare k (sortTy sort))).getD "" := by
  cases sort <;> cases k <;>
    simp [LLVM.ExactLibrary.symbol, LLVM.ExactLibrary.Step.callee, Registry.runtimeSymbol, LLVM.ExactLibrary.predicateName, Registry.Comparison.short, sortTy]

/-- Decimal constants call the registered parsers of the boxed runtime. -/
theorem decimal_symbols (n : Nat) (i : Int) :
    LLVM.ExactLibrary.symbol (LLVM.ExactLibrary.Step.callee (.nat n)) =
      "@" ++ (Registry.runtimeSymbol (.natural n)).getD "" ∧
    LLVM.ExactLibrary.symbol (LLVM.ExactLibrary.Step.callee (.int i)) =
      "@" ++ (Registry.runtimeSymbol (.integer i)).getD "" := by
  constructor <;> simp [LLVM.ExactLibrary.symbol, LLVM.ExactLibrary.Step.callee, Registry.runtimeSymbol]

/-- A runtime call of an indexed primitive names the registered symbol of its
result, and the types without a symbol are those that the emitter refuses. -/
theorem primitive_symbols (declaration : DeclId) (operands : List MidIR.Ty) (result : MidIR.Ty) :
    ((LLVM.ExactFlow.flowKind result).bind fun kind => LLVM.ExactFlow.primitiveResults.lookup kind).map
        (fun _ => (LLVM.ExactFlow.primitiveSymbol ((LLVM.ExactFlow.flowKind result).getD .unit)).text) =
      (Registry.runtimeSymbol (.primitive declaration operands result)).map ("@" ++ ·) := by
  cases result with
  | pair element => cases element <;> rfl
  | option payload =>
    -- No primitive returns an option, whatever its payload is.
    have absent : (LLVM.ExactFlow.flowKind (.option payload)).bind
        (fun kind => LLVM.ExactFlow.primitiveResults.lookup kind) = none := by
      simp only [LLVM.ExactFlow.flowKind]
      cases LLVM.ExactFlow.flowKind payload with
      | none => rfl
      | some kind => cases kind <;> rfl
    rw [absent]
    rfl
  | result value error =>
    -- No primitive returns a result, whatever its two parts are.
    have absent : (LLVM.ExactFlow.flowKind (.result value error)).bind
        (fun kind => LLVM.ExactFlow.primitiveResults.lookup kind) = none := by
      simp only [LLVM.ExactFlow.flowKind]
      cases LLVM.ExactFlow.flowKind value with
      | none => rfl
      | some first =>
        cases LLVM.ExactFlow.flowKind error with
        | none => cases first <;> rfl
        | some second => cases first <;> cases second <;> rfl
    rw [absent]
    rfl
  | _ => rfl

/-- An operation on a package names the registered symbol of its result. -/
theorem package_symbols (op : Opcode .execution) (call : Indexed.Core.Semantics.PrimitiveCall)
    (selected : LLVM.ExactFlow.packageCall? op = some call) :
    some (LLVM.ExactFlow.primitiveSymbol .indexed).text = (Registry.runtimeSymbol op).map ("@" ++ ·) := by
  cases op <;> first | rfl | cases selected

/-- Every tag that the registry lists is found as itself, and a tag that no
constructor carries, or one without its version, is not. -/
example : Registry.all.all (fun e => (Registry.find e.tag).isSome == Registry.opcodes.contains e) = true := by
  decide
example : Registry.find "nat_pow.v1" = none ∧ Registry.find "nat_add" = none ∧
    Registry.find "storage.gemm.v1" = none := by decide

/-- Storage calls and nominal storage operations occur only in their phase. -/
example : Registry.callees.all (·.phases == [.execution]) = true ∧
    Registry.meanings.all (·.phases == [.optimization]) = true := by decide

end VastitasAlgebraTest.MidIRRegistryRegression
