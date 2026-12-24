import VastitasKernel.MidIR.Lower
import VastitasOracle.MidIR

set_option autoImplicit false

namespace VastitasOracle.MidIR
open VastitasKernel VastitasKernel.Indexed VastitasKernel.MidIR
open VastitasKernel.Indexed.Core.Semantics

/-- The exact Core literal emits a nullary SSA opcode. Both phases give the
Core value for any call resolver and store, and reject an unexpected operand. -/
theorem literal_constructor_coverage (module : Core.Module) (values : Values) (fuel : Nat)
    (lit : Literal) (resolver : Resolver) (unexpected : Value) (rest : List Value) :
    AppendsLiteral lit ∧ lit.registryRow ∈ literalRegistry ∧
    (lit.opcode .optimization).execute module.declarations.indexed = some (lit.opcode .execution) ∧
    ∀ phase, let op := lit.opcode phase
      op.valid module.declarations.indexed = true ∧ op.operands = [] ∧
      Ty.ofCore lit.term.result.type = some op.result ∧
      denote module.declarations.indexed op [] resolver = eval module (fuel + 1) values lit.term ∧
      denote module.declarations.indexed op (unexpected :: rest) resolver = none := by
  refine ⟨appends_literal lit, lit.registered, ?_, ?_⟩
  · cases lit <;> rfl
  · intro phase
    cases lit <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def realLiteralTags : List String :=
  [(Opcode.real (p := .optimization) .binary32 0).tag, (Opcode.real (p := .optimization) .binary64 0).tag]

/-- A represented literal emits the nullary opcode of its width with the same
bits. The typing rule of Core and the validity of the opcode bound the bits
alike, so no literal of another width occurs. -/
theorem real_literal_constructor_coverage (module : Core.Module) (values : Values) (fuel : Nat)
    (format : BinaryFloat.Format) (bits : Nat) (resolver : Resolver) (unexpected : Value) (rest : List Value)
    (sigs : Core.Typing.Signatures) (ctx : Core.Typing.Context) :
    let lit := Core.Term.real format bits
    let code (phase : Phase) : Opcode phase := .real format bits
    AppendsNullary lit (code .optimization) ∧ (code .optimization).tag ∈ realLiteralTags ∧
    (code .optimization).execute module.declarations.indexed = some (code .execution) ∧
    ∀ phase,
      ((code phase).valid module.declarations.indexed = true ↔
        Core.Typing.HasType module.declarations sigs ctx lit) ∧
      (code phase).operands = [] ∧ Ty.ofCore lit.result.type = some (code phase).result ∧
      denote module.declarations.indexed (code phase) [] resolver = eval module (fuel + 1) values lit ∧
      denote module.declarations.indexed (code phase) (unexpected :: rest) resolver = none := by
  refine ⟨appends_real format bits, by cases format <;> simp [realLiteralTags, Opcode.tag], rfl, fun phase => ⟨?_, rfl, rfl, rfl, rfl⟩⟩
  simp [Opcode.valid, Core.Typing.HasType, Core.Term.result, Core.Result.Valid, Core.DataType.Valid]

end VastitasOracle.MidIR
