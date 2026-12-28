import VastitasKernel.LLVM.ExactFlowExecution
import VastitasKernel.MidIR.PackageLink
import VastitasOracle.IndexedSemantics
import VastitasOracle.MidIR
import VastitasOracle.Support

set_option autoImplicit false

/-! Primitive calls of LLVM programs (#1018). An instruction names an entry of
the module's table of runtime calls. These theorems connect the entry to the
binding that the checked module declares, and the modeled result of the call to
the evaluation of that binding in Core. The Lean compiler, the adapter from
`cli.Runtime.Primitive` and the linked Lean runtime remain assumptions. -/
namespace VastitasOracle.ExactFlow
open VastitasKernel VastitasKernel.LLVM VastitasKernel.Indexed
open VastitasKernel.Indexed.Core.Semantics
open VastitasKernel.Indexed.Core (NamedPrimitive)

private theorem table_fold (d : DeclId) (i : Nat) :
    ∀ (used : List NamedPrimitive) (start : Nat) (table : Std.HashMap DeclId Nat),
      ((used.zipIdx start).foldl (fun table (named, i) => table.insertIfNew named.id i) table)[d]? = some i →
      table[d]? = some i ∨ (table[d]? = none ∧ ∃ k named, i = start + k ∧ used[k]? = some named ∧
        used.find? (·.id == d) = some named)
  | [], _, _, h => .inl h
  | named :: rest, start, table, h => by
    simp only [List.zipIdx_cons, List.foldl_cons] at h
    rcases table_fold d i rest (start + 1) _ h with found | ⟨absent, k, other, at_, slot, first⟩
    · simp only [Std.HashMap.getElem?_insertIfNew] at found
      split at found
      · next new =>
        obtain ⟨same, fresh⟩ := new
        cases Option.some.inj found
        refine .inr ⟨?_, 0, named, rfl, rfl, by simp [same]⟩
        rw [← eq_of_beq same]
        exact Std.HashMap.getElem?_eq_none fresh
      · exact .inl found
    · simp only [Std.HashMap.getElem?_insertIfNew] at absent
      split at absent
      · cases absent
      · next old =>
        refine .inr ⟨absent, k + 1, other, by omega, by simpa using slot, ?_⟩
        have different : (named.id == d) = false := by
          cases same : named.id == d with
          | false => rfl
          | true =>
            refine absurd ⟨same, ?_⟩ old
            rw [eq_of_beq same]
            exact fun mem => by simp [Std.HashMap.getElem?_eq_some_getElem mem] at absent
        simp [different, first]

/-- An entry of the table is the declaration that Core finds under the same
identifier, at its place in the list of the used declarations. -/
theorem primitiveTable_find {used : List NamedPrimitive} {d : DeclId} {i : Nat}
    (entry : (LLVM.ExactFlow.primitiveTable used)[d]? = some i) :
    ∃ named, used[i]? = some named ∧ used.find? (·.id == d) = some named := by
  rcases table_fold d i used 0 {} entry with found | ⟨_, k, named, at_, slot, first⟩
  · simp at found
  · obtain rfl : i = k := by omega
    exact ⟨named, slot, first⟩

/-- The list of the used declarations keeps the declaration that the checked
module finds under each of its identifiers. -/
theorem usedPrimitives_find {m : MidIR.Module .execution} {d : DeclId} {named : NamedPrimitive}
    (found : (LLVM.ExactFlow.usedPrimitives m).find? (·.id == d) = some named) :
    m.primitives.find? (·.id == d) = some named := by
  unfold LLVM.ExactFlow.usedPrimitives at found
  rw [List.find?_filter] at found
  have kept := List.find?_some found
  simp only [decide_eq_true_eq] at kept
  rw [← found]
  congr 1
  funext other
  cases same : other.id == d with
  | false => simp
  | true => rw [eq_of_beq same, ← eq_of_beq kept.2, kept.1]; rfl

/-- A translated primitive names the runtime call of the binding that the
checked module declares for it. -/
theorem translated_primitive {m : MidIR.Module .execution} {calls : List PrimitiveCall}
    (selected : (LLVM.ExactFlow.usedPrimitives m).mapM (·.binding.erasedCall?) = some calls)
    {declaration : DeclId} {operands : List MidIR.Ty} {result : MidIR.Ty} {slots : List Nat}
    {op : LLVM.ExactFlow.Op}
    (lowered : LLVM.ExactFlow.translateOp (.primitive declaration operands result) slots
      (LLVM.ExactFlow.Table.of m) = some op) :
    ∃ index inputs kind named call, op = .primitive index inputs kind slots ∧
      m.primitives.find? (·.id == declaration) = some named ∧
      named.binding.erasedCall? = some call ∧ calls.toArray[index]? = some call := by
  simp only [LLVM.ExactFlow.translateOp, bind, Option.bind_eq_some_iff] at lowered
  obtain ⟨index, entry, inputs, _, kind, _, final⟩ := lowered
  obtain ⟨named, slot, first⟩ := primitiveTable_find entry
  obtain ⟨call, at_, made⟩ := Support.mapM_some_getElem? selected slot
  exact ⟨index, inputs, kind, named, call, (Option.some.inj final).symm, usedPrimitives_find first, made,
    by simpa using at_⟩

/-- The modeled call returns the erased value of the checked Core call. The
slots hold any Core values with the erasure of the logical operands, because
the model keeps no implementation ID and no variance. -/
theorem primitive_call {env : Environment} {binding : PrimitiveBinding} {call : PrimitiveCall}
    (selected : binding.erasedCall? = some call) {table : Array PrimitiveCall} {index : Nat}
    (entry : table[index]? = some call) {vs : Array Value} {slots : List Nat} {models logical : List Value}
    (read : slots.mapM (vs[·]?) = some models)
    (same : models.mapM erasePrimitiveValue = logical.mapM erasePrimitiveValue)
    {value : Value} (evaluated : evalPrimitive env binding logical = some value)
    (inputs : List ExactLibrary.Kind) (kind : ExactLibrary.Kind) (fuel : Nat)
    (invoke : Nat → List Value → StateT Nat Option Value) :
    ∃ output, erasePrimitiveValue value = some output ∧
      (LLVM.ExactFlow.evalOp invoke vs (.primitive index inputs kind slots) table).run fuel =
        some (output.represent, fuel) := by
  obtain ⟨operands, output, erased, result, ran⟩ := IndexedSemantics.primitive_runtime_erasure evaluated
  refine ⟨output, result, ?_⟩
  have run : call.run operands = some output := by
    rw [← PrimitiveBinding.erasedCall_run selected]; exact ran
  simp [LLVM.ExactFlow.evalOp, LLVM.ExactFlow.primitiveOperands, entry, read, same, erased, run, liftM,
    StateT.run]
  rfl

/-- A Bool, Nat, Int or rational result is the Core value itself. Only the
values that stay inside the runtime are known up to erasure. -/
theorem represent_scalar {value : Value} {output : PrimitiveRuntimeValue}
    (erased : erasePrimitiveValue value = some output) (scalar : match output with
      | .natural _ | .boolean _ | .integer _ | .pairInt .. => True
      | _ => False) : output.represent = value := by
  unfold erasePrimitiveValue at erased
  split at erased <;> first
    | (cases erased <;> first | rfl | exact scalar.elim)
    | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp erased; exact scalar.elim)

end VastitasOracle.ExactFlow

namespace VastitasOracle.MidIR
open VastitasKernel VastitasKernel.Indexed VastitasKernel.MidIR
open VastitasKernel.Indexed.Core.Semantics

/-- The production lowering of a primitive term evaluates its arguments in
Core order and appends the one registered instruction. The instruction looks
the binding up under the declared identifier, so on equal environments and
declarations both phases give the value of the Core term, including every
failure. An object result names the object that the call returns. -/
theorem primitive_constructor_coverage (source : Core.Module) (declaration : DeclId) (terms : List Core.Term)
    (annotation : Core.Result) (values : Values) (fuel depth : Nat)
    (opt : Module .optimization) (exe : Module .execution) (executed : opt.execute = some exe)
    (environment : opt.env = source.declarations.indexed)
    (primitives : opt.primitives = source.declarations.primitives)
    (type : MidIR.Ty) (operands : List MidIR.Ty) :
    let code := Opcode.primitive (p := .optimization) declaration operands type
    let exec := Opcode.primitive (p := .execution) declaration operands type
    let arguments := terms.mapM (eval source fuel values)
    let term := Core.Term.primitive declaration terms annotation
    LowersPrimitive declaration terms annotation ∧ AppendsPrimitive declaration terms annotation ∧
    RejectsPrimitive declaration terms annotation ∧
    (``Core.Term.primitive, code.tag) = primitiveRegistryRow ∧ code.execute opt.env = some exec ∧
    code.operands = operands ∧ exec.operands = operands ∧ code.result = type ∧ exec.result = type ∧
    (arguments >>= fun args => Evaluation.denote opt.env code args
      ⟨Evaluation.invoke opt depth, Evaluation.primitiveValue opt⟩) = eval source (fuel+1) values term ∧
    (arguments >>= fun args => Evaluation.denote exe.env exec args
      ⟨Evaluation.invoke exe depth, Evaluation.primitiveValue exe⟩) = eval source (fuel+1) values term := by
  dsimp only
  have shape : exe.env = opt.env ∧ exe.primitives = opt.primitives := by
    simp only [Module.execute, bind, Option.bind_eq_some_iff] at executed
    obtain ⟨_, _, _, _, out⟩ := executed
    cases Option.some.inj out
    exact ⟨rfl, rfl⟩
  have value {p : Phase} (m : Module p) (env : m.env = source.declarations.indexed)
      (declared : m.primitives = source.declarations.primitives) :
      (terms.mapM (eval source fuel values) >>= fun args => Evaluation.primitiveValue m declaration args) =
        eval source (fuel+1) values (.primitive declaration terms annotation) := by
    simp only [eval, Evaluation.primitiveValue, env, declared, Core.Declarations.primitive?, bind]
    cases source.declarations.primitives.find? (·.id == declaration) <;>
      cases terms.mapM (eval source fuel values) <;> rfl
  exact ⟨lowers_primitive declaration terms annotation, appends_primitive declaration terms annotation,
    rejects_primitive declaration terms annotation, rfl, rfl, rfl, rfl, rfl, rfl,
    value opt environment primitives, value exe (shape.1.trans environment) (shape.2.trans primitives)⟩

end VastitasOracle.MidIR
