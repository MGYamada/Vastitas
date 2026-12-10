import VastitasOracle.LiteralCoverage
import VastitasOracle.FiniteOpcodeCoverage
import VastitasOracle.ConversionCoverage
import VastitasOracle.PairCoverage
import VastitasOracle.UnaryCoverage
import VastitasOracle.BindingCoverage
import VastitasOracle.BranchCoverage
import VastitasOracle.BinaryCoverage
import VastitasOracle.StorageProgram
import VastitasOracle.MidIRRegistry
import Lean.Data.Json

open Lean VastitasKernel.Indexed VastitasKernel.MidIR

-- Each exported origin/opcode pair is associated with its checked local theorem.
example := @VastitasOracle.MidIR.literal_constructor_coverage
example := @VastitasOracle.MidIR.finite_tag_constructor_coverage
example := @VastitasOracle.MidIR.finite_tag_missing_rejected
example := @VastitasOracle.MidIR.finite_lookup_constructor_coverage
example := @VastitasOracle.MidIR.finite_lookup_slots
example := @VastitasOracle.MidIR.finite_lookup_wrong_sort

example := @VastitasOracle.MidIR.linked_unary_method
example := @VastitasOracle.MidIR.linked_branch_method

private def row (entry : Name × String) (proof : Name) : Json :=
  Json.mkObj [("origin", toJson entry.1.toString), ("opcode", toJson entry.2),
    ("theorem", toJson proof.toString)]

/-- Every storage ABI symbol must name the physical instruction and local
operand theorem that justify its coverage row. -/
private def storageRow (callee : StorageEffects.Callee) : Json :=
  let (origin, proof) : Name × Name := match callee with
    | .allocate => (``VastitasKernel.Storage.Native.Instruction.allocate, ``VastitasOracle.StorageProgram.allocate_operands)
    | .drop => (``VastitasKernel.Storage.Native.Instruction.drop, ``VastitasOracle.StorageProgram.drop_operands)
    | .fill => (``VastitasKernel.Storage.Native.Instruction.fill, ``VastitasOracle.StorageProgram.fill_operands)
    | .store => (``VastitasKernel.Storage.Native.Instruction.store, ``VastitasOracle.StorageProgram.store_operands)
    | .expect => (``VastitasKernel.Storage.Native.Instruction.expect, ``VastitasOracle.StorageProgram.expect_operands)
    | .copy => (``VastitasKernel.Storage.Native.Instruction.copy, ``VastitasOracle.StorageProgram.copy_operands)
    | .gemm => (``VastitasKernel.Storage.Native.Instruction.gemm, ``VastitasOracle.StorageProgram.gemm_representation)
    | .pack3 => (``VastitasKernel.Storage.Native.Instruction.pack3, ``VastitasOracle.StorageProgram.pack3_operands)
    | .regroup3 => (``VastitasKernel.Storage.Native.Instruction.regroup3, ``VastitasOracle.StorageProgram.regroup3_operands)
    | .diagonalScale => (``VastitasKernel.Storage.Native.Instruction.diagonalScale, ``VastitasOracle.StorageProgram.diagonal_scale_operands)
    | .diagonalAdjoint => (``VastitasKernel.Storage.Native.Instruction.diagonalAdjoint, ``VastitasOracle.StorageProgram.diagonal_adjoint_operands)
    | .diagonalPair => (``VastitasKernel.Storage.Native.Instruction.diagonalPair, ``VastitasOracle.StorageProgram.diagonal_pair_operands)
  row (origin, (Registry.calleeEntry callee).tag) proof

/-- Keep the constructor name and value together. The coverage checker compares
the exported rows to the independently enumerated source constructors. -/
private def binaryOperators : List (Name × VastitasKernel.BinaryOp) := [
  (``VastitasKernel.BinaryOp.add, .add), (``VastitasKernel.BinaryOp.sub, .sub),
  (``VastitasKernel.BinaryOp.mul, .mul), (``VastitasKernel.BinaryOp.div, .div),
  (``VastitasKernel.BinaryOp.eq, .eq), (``VastitasKernel.BinaryOp.ne, .ne),
  (``VastitasKernel.BinaryOp.lt, .lt), (``VastitasKernel.BinaryOp.le, .le),
  (``VastitasKernel.BinaryOp.gt, .gt), (``VastitasKernel.BinaryOp.ge, .ge),
  (``VastitasKernel.BinaryOp.and, .and), (``VastitasKernel.BinaryOp.or, .or)]


private def phaseName : Phase → String
  | .optimization => "optimization" | .execution => "execution"

private def tyName : Ty → String
  | .unit => "Unit" | .bool => "Bool" | .nat => "Nat" | .int => "Int"
  | .pair .nat => "Pair<Nat>" | .pair .int => "Pair<Int>" | .finite _ => "finite" | .indexed _ => "indexed"

/-- One registry entry with the checked theorems that the oracle names for it. -/
private def entryJson (e : Registry.Entry) (evidence : List Name) : Json :=
  let signature := match e.signature with
    | .fixed operands result => Json.mkObj [("rule", toJson "fixed"),
        ("operands", toJson (operands.map tyName)), ("result", toJson (tyName result))]
    | s => Json.mkObj [("rule", toJson s.name)]
  let lowering := match e.lowering with
    | .resolve tag => Json.mkObj [("rule", toJson "resolve"), ("target", toJson tag)]
    | l => Json.mkObj [("rule", toJson l.name)]
  Json.mkObj [("tag", toJson e.tag), ("family", toJson e.family.name),
    ("phases", toJson (e.phases.map phaseName)), ("effect", toJson e.effect.name),
    ("signature", signature), ("lowering", lowering),
    ("evidence", toJson (evidence.map Name.toString))]

def main : IO Unit := do
  let literals := literalRegistry.map fun entry => row entry ``VastitasOracle.MidIR.literal_constructor_coverage
  let finite := row finiteTagRegistryRow ``VastitasOracle.MidIR.finite_tag_constructor_coverage
  let lookup := row lookupRegistryRow ``VastitasOracle.MidIR.finite_lookup_constructor_coverage
  let conversion := row natToIntRegistryRow ``VastitasOracle.MidIR.nat_to_int_constructor_coverage
  let call := row staticCallRegistryRow ``VastitasOracle.MidIR.static_call_constructor_coverage
  let storageRows := StorageEffects.Callee.all.map storageRow
  let structural (origin proof : Name) := Json.mkObj [
    ("origin", toJson origin.toString), ("opcode", Json.null), ("theorem", toJson proof.toString)]
  let alternatives (origin : Name) (tags : List String) (proof : Name) := Json.mkObj [
    ("origin", toJson origin.toString), ("opcode", toJson tags), ("theorem", toJson proof.toString)]
  let alternativesRows := [
    alternatives ``Core.Term.binary VastitasOracle.MidIR.binaryTags ``VastitasOracle.MidIR.binary_constructor_coverage,
    alternatives ``Core.Term.unary VastitasOracle.MidIR.unaryTags ``VastitasOracle.MidIR.unary_constructor_coverage,
    alternatives ``Core.Term.pair VastitasOracle.MidIR.pairConstructionTags ``VastitasOracle.MidIR.pair_constructor_coverage,
    alternatives ``Core.Term.project VastitasOracle.MidIR.pairProjectionTags ``VastitasOracle.MidIR.projection_constructor_coverage]
  let binaryRows := binaryOperators.map fun (origin, op) =>
    let proof := ``VastitasOracle.MidIR.binary_operator_coverage
    match VastitasOracle.MidIR.binaryOperatorTags op with
    | [tag] => row (origin, tag) proof
    | tags => alternatives origin tags proof
  let structureRows := [
    structural ``Core.Term.branch ``VastitasOracle.MidIR.branch_constructor_coverage,
    structural ``Core.Term.variable ``VastitasOracle.MidIR.variable_constructor_coverage,
    structural ``Core.Term.scope ``VastitasOracle.MidIR.scope_constructor_coverage,
    structural ``Core.Term.ascribe ``VastitasOracle.MidIR.ascription_constructor_coverage,
    structural ``Core.Term.letE ``VastitasOracle.MidIR.let_constructor_coverage]
  let lowerings := literals ++ [finite, lookup, call, conversion] ++ alternativesRows ++ binaryRows ++ structureRows ++ storageRows
  -- `evidence_tags` proves that the evidence list follows the registry order.
  let registry := (Registry.all.zip VastitasOracle.MidIRRegistry.evidence).map fun (e, _, names) => entryJson e names
  IO.println (Json.mkObj [("lowerings", toJson lowerings), ("registry", toJson registry),
    ("closure", toJson (VastitasOracle.MidIRRegistry.closure.map fun (declaration, proof) =>
      Json.mkObj [("declaration", toJson declaration.toString), ("theorem", toJson proof.toString)])),
    ("carried", toJson (VastitasOracle.MidIRRegistry.carried.map fun (origin, carrier, proof) =>
      Json.mkObj [("origin", toJson origin.toString), ("carrier", toJson carrier.toString),
        ("theorem", toJson proof.toString)])),
    ("storage", Json.mkObj [
      ("declarations", toJson (VastitasOracle.MidIRRegistry.storageDeclarations.map Name.toString)),
      ("opcode", toJson VastitasOracle.MidIRRegistry.storageOpcode),
      ("theorem", toJson (``VastitasOracle.StorageProgram.correspondence).toString)]),
    ("runtime_symbols", toJson Registry.runtimeSymbols),
    ("storage_symbols", toJson (StorageEffects.Callee.all.map Registry.calleeSymbol))]).compress
