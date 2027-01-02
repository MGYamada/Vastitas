import VastitasOracle.LiteralCoverage
import VastitasOracle.FiniteOpcodeCoverage
import VastitasOracle.ConversionCoverage
import VastitasOracle.PairCoverage
import VastitasOracle.UnaryCoverage
import VastitasOracle.BindingCoverage
import VastitasOracle.BranchCoverage
import VastitasOracle.LoopCoverage
import VastitasOracle.BinaryCoverage
import VastitasOracle.ResourceProgram
import VastitasOracle.MidIRRegistry
import VastitasOracle.MidIRHeld
import Lean.Data.Json

open Lean Meta VastitasKernel.Indexed VastitasKernel.MidIR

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
    | .allocate => (``VastitasKernel.Storage.Native.Instruction.allocate, ``VastitasOracle.ResourceProgram.allocate_operands)
    | .drop => (``VastitasKernel.Storage.Native.Instruction.drop, ``VastitasOracle.ResourceProgram.drop_operands)
    | .fill => (``VastitasKernel.Storage.Native.Instruction.fill, ``VastitasOracle.ResourceProgram.fill_operands)
    | .store => (``VastitasKernel.Storage.Native.Instruction.store, ``VastitasOracle.ResourceProgram.store_operands)
    | .expect => (``VastitasKernel.Storage.Native.Instruction.expect, ``VastitasOracle.ResourceProgram.expect_operands)
    | .exchange => (``VastitasKernel.Storage.Native.Instruction.exchange, ``VastitasOracle.ResourceProgram.exchange_operands)
    | .copy => (``VastitasKernel.Storage.Native.Instruction.copy, ``VastitasOracle.ResourceProgram.copy_operands)
    | .gemm => (``VastitasKernel.Storage.Native.Instruction.gemm, ``VastitasOracle.ResourceProgram.gemm_representation)
    | .pack3 => (``VastitasKernel.Storage.Native.Instruction.pack3, ``VastitasOracle.ResourceProgram.pack3_operands)
    | .regroup3 => (``VastitasKernel.Storage.Native.Instruction.regroup3, ``VastitasOracle.ResourceProgram.regroup3_operands)
    | .diagonalScale => (``VastitasKernel.Storage.Native.Instruction.diagonalScale, ``VastitasOracle.ResourceProgram.diagonal_scale_operands)
    | .diagonalAdjoint => (``VastitasKernel.Storage.Native.Instruction.diagonalAdjoint, ``VastitasOracle.ResourceProgram.diagonal_adjoint_operands)
    | .diagonalPair => (``VastitasKernel.Storage.Native.Instruction.diagonalPair, ``VastitasOracle.ResourceProgram.diagonal_pair_operands)
  row (origin, (Registry.calleeEntry callee).tag) proof

/-- Keep the constructor name and value together. The coverage checker compares
the exported rows to the independently enumerated source constructors. -/
private def binaryOperators : List (Name × VastitasKernel.BinaryOp) := [
  (``VastitasKernel.BinaryOp.add, .add), (``VastitasKernel.BinaryOp.sub, .sub),
  (``VastitasKernel.BinaryOp.mul, .mul), (``VastitasKernel.BinaryOp.div, .div),
  (``VastitasKernel.BinaryOp.eq, .eq), (``VastitasKernel.BinaryOp.ne, .ne),
  (``VastitasKernel.BinaryOp.lt, .lt), (``VastitasKernel.BinaryOp.le, .le),
  (``VastitasKernel.BinaryOp.gt, .gt), (``VastitasKernel.BinaryOp.ge, .ge),
  (``VastitasKernel.BinaryOp.and, .and), (``VastitasKernel.BinaryOp.or, .or),
  (``VastitasKernel.BinaryOp.push, .push), (``VastitasKernel.BinaryOp.item, .item),
  (``VastitasKernel.BinaryOp.boundary, .boundary)]


/-- A type-valued definition: an abbreviation or a type family. -/
private def returnsSort : Expr → Bool
  | .forallE _ _ body _ => returnsSort body
  | .sort _ => true
  | _ => false

/-- The inductive types, structures and type-valued definitions that the data
fields of the constructors of the roots name, transitively. A proof field
holds no data and is skipped; a definition of data occurs in a type only as an
index or inside a proposition. A type-valued definition stands for the types
of its body. The closure over-approximates: a name inside a type family's
argument or a subtype's predicate counts. -/
private partial def typeClosure (roots : List Name) : MetaM NameSet := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := roots
  for root in roots do
    unless (env.find? root).any (fun
        | .inductInfo _ => true
        | .defnInfo d => returnsSort d.type
        | _ => false) do
      throwError "the root {root} of a type closure is not a type"
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if seen.contains name then continue
    match env.find? name with
    | some (.inductInfo info) =>
      seen := seen.insert name
      for ctor in info.ctors do
        let some c := env.find? ctor | throwError "missing constructor {ctor}"
        let named ← forallTelescopeReducing c.type fun args _ => do
          let mut out : Array Name := #[]
          for a in args do
            let type ← inferType a
            unless ← isProp type do out := out ++ type.getUsedConstants
          return out
        for n in named do
          if (env.find? n).any (fun c => c matches .inductInfo _ | .defnInfo _) then todo := n :: todo
    | some (.defnInfo d) =>
      if returnsSort d.type then
        seen := seen.insert name
        for n in d.value.getUsedConstants do
          if (env.find? n).any (fun c => c matches .inductInfo _ | .defnInfo _) then todo := n :: todo
    | _ => pure ()
  return seen

/-- The kernel declarations of a closure, sorted. -/
private def kernelNames (s : NameSet) : List String :=
  ((s.toList.filter (`VastitasKernel).isPrefixOf).map Name.toString).mergeSort

open Elab Term in
/-- Each holder of `MidIRHeld.holders` with the closure of the type it holds. -/
elab "held_closures%" : term => do
  let rows ← VastitasOracle.MidIRHeld.holders.mapM fun (holder, type, proof) => do
    return (holder.toString, type.toString, proof.toString, kernelNames (← typeClosure [type]))
  return toExpr rows

open Elab Term in
/-- The closure of `MidIRHeld.roots`. -/
elab "reachable_closure%" : term => do
  return toExpr (kernelNames (← typeClosure VastitasOracle.MidIRHeld.roots))

open Elab Term in
/-- The closure of a MidIR module of either phase. -/
elab "midir_closure%" : term => do
  return toExpr (kernelNames (← typeClosure [``VastitasKernel.MidIR.Module]))

open Elab Term in
/-- The declarations of the reachable closure that a definition of the lowering
names, apart from its observations: the declaration itself or a name under it,
such as a constructor, field, recursor or auxiliary of the declaration. The
type and the value of every such definition, its matchers and equation lemmas
included, count. A private definition and a private name it uses count under
their user names. -/
elab "lowering_reads%" : term => do
  let env ← getEnv
  let lowering (n : Name) := VastitasOracle.MidIRHeld.lowering.any (·.isPrefixOf n) &&
    !VastitasOracle.MidIRHeld.observations.any (·.isPrefixOf n)
  let mut named : NameSet := {}
  -- A private definition has a mangled `_private` name: compare its user name,
  -- as the axiom auditor does, so that private helpers such as the term
  -- lowering count too. Every lowering namespace has private helpers, so a scan
  -- that finds none under one of them has lost them.
  let mut privateHelpers : NameSet := {}
  for (n, c) in env.constants.toList do
    let user := privateToUserName n
    unless lowering user do continue
    if isPrivateName n then
      for space in VastitasOracle.MidIRHeld.lowering do
        if space.isPrefixOf user then privateHelpers := privateHelpers.insert space
    let used := c.type.getUsedConstants ++ (c.value?.map Expr.getUsedConstants).getD #[]
    for u in used do
      let mut p := privateToUserName u
      while !p.isAnonymous do
        named := named.insert p
        p := p.getPrefix
  for space in VastitasOracle.MidIRHeld.lowering do
    unless privateHelpers.contains space do
      throwError "the lowering scan found no private definition under {space}"
  let reachable ← typeClosure VastitasOracle.MidIRHeld.roots
  return toExpr (kernelNames (reachable.toList.foldl (fun s d => if named.contains d then s.insert d else s) {}))

private def heldClosures : List (String × String × String × List String) := held_closures%
private def reachable : List String := reachable_closure%
private def midirClosure : List String := midir_closure%
private def loweringReads : List String := lowering_reads%

private def phaseName : Phase → String
  | .optimization => "optimization" | .execution => "execution"

private def tyName : Ty → String
  | .unit => "Unit" | .bool => "Bool" | .nat => "Nat" | .int => "Int"
  | .pair .nat => "Pair<Nat>" | .pair .int => "Pair<Int>" | .real f => f.label ++ "<RR>" | .finite _ => "finite" | .indexed _ => "indexed"
  | .complex f => f.label ++ "<CC>"
  | .option payload => "Option<" ++ tyName payload ++ ">"
  | .result value error => "Result<" ++ tyName value ++ ", " ++ tyName error ++ ">"
  | .vec element => "Vec<" ++ element.label ++ ">"
  | .ioError => "IOError"
  | .string => "String"
  | .object .. => "object" | .package _ => "package"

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
  let primitive := row primitiveRegistryRow ``VastitasOracle.MidIR.primitive_constructor_coverage
  let storageRows := StorageEffects.Callee.all.map storageRow
  let structural (origin proof : Name) := Json.mkObj [
    ("origin", toJson origin.toString), ("opcode", Json.null), ("theorem", toJson proof.toString)]
  let alternatives (origin : Name) (tags : List String) (proof : Name) := Json.mkObj [
    ("origin", toJson origin.toString), ("opcode", toJson tags), ("theorem", toJson proof.toString)]
  let call := alternatives staticCallRegistryRow.1 [staticCallRegistryRow.2, "static.call.objects.v1"]
    ``VastitasOracle.MidIR.static_call_constructor_coverage
  let ascription := row (``Core.Term.ascribe, "object.view.v1") ``VastitasOracle.MidIR.ascription_constructor_coverage
  let alternativesRows := [
    alternatives ``Core.Term.real VastitasOracle.MidIR.realLiteralTags
      ``VastitasOracle.MidIR.real_literal_constructor_coverage,
    alternatives ``Core.Term.binary VastitasOracle.MidIR.binaryTags ``VastitasOracle.MidIR.binary_constructor_coverage,
    alternatives ``Core.Term.unary VastitasOracle.MidIR.unaryTags ``VastitasOracle.MidIR.unary_constructor_coverage,
    alternatives ``Core.Term.pair VastitasOracle.MidIR.pairConstructionTags ``VastitasOracle.MidIR.pair_constructor_coverage,
    alternatives ``Core.Term.project VastitasOracle.MidIR.pairProjectionTags ``VastitasOracle.MidIR.projection_constructor_coverage]
  let packageRows := [
    row (``Core.Term.pack, "package.pack.v1") ``VastitasOracle.MidIR.pack_constructor_coverage,
    alternatives ``Core.Term.unpack ["package.field.v1", "package.witness.v1"]
      ``VastitasOracle.MidIR.unpack_constructor_coverage]
  let binaryRows := binaryOperators.map fun (origin, op) =>
    let proof := ``VastitasOracle.MidIR.binary_operator_coverage
    match VastitasOracle.MidIR.binaryOperatorTags op with
    | [tag] => row (origin, tag) proof
    | tags => alternatives origin tags proof
  let complexRow := alternatives ``VastitasKernel.BinaryOp.complex
    ([VastitasKernel.BinaryFloat.Format.binary32, .binary64].flatMap fun f =>
      VastitasOracle.MidIR.binaryOperatorTags (.complex f))
    ``VastitasOracle.MidIR.binary_operator_coverage
  let structureRows := [
    structural ``Core.Term.branch ``VastitasOracle.MidIR.branch_constructor_coverage,
    structural ``Core.Term.region ``VastitasOracle.MidIR.region_constructor_coverage,
    structural ``Core.Flow.jump ``VastitasOracle.MidIR.jump_constructor_coverage,
    structural ``Core.Flow.branch ``VastitasOracle.MidIR.flow_branch_constructor_coverage,
    structural ``Core.Flow.letE ``VastitasOracle.MidIR.flow_let_constructor_coverage,
    structural ``Core.Flow.join ``VastitasOracle.MidIR.join_constructor_coverage,
    structural ``Core.Flow.loop ``VastitasOracle.MidIR.loop_constructor_coverage,
    structural ``Core.Term.variable ``VastitasOracle.MidIR.variable_constructor_coverage,
    structural ``Core.Term.scope ``VastitasOracle.MidIR.scope_constructor_coverage,
    structural ``Core.Term.letE ``VastitasOracle.MidIR.let_constructor_coverage]
  let lowerings := literals ++ [finite, lookup, call, ascription, primitive, conversion] ++ alternativesRows ++ packageRows ++ binaryRows ++ [complexRow] ++ structureRows ++ storageRows
  -- `evidence_tags` proves that the evidence list follows the registry order.
  let registry := (Registry.all.zip VastitasOracle.MidIRRegistry.evidence).map fun (e, _, names) => entryJson e names
  IO.println (Json.mkObj [("lowerings", toJson lowerings), ("registry", toJson registry),
    ("closure", toJson (VastitasOracle.MidIRRegistry.closure.map fun (declaration, proof) =>
      Json.mkObj [("declaration", toJson declaration.toString), ("theorem", toJson proof.toString)])),
    ("carried", toJson (VastitasOracle.MidIRRegistry.carried.map fun (origin, carrier, proof) =>
      Json.mkObj [("origin", toJson origin.toString), ("carrier", toJson carrier.toString),
        ("theorem", toJson proof.toString)])),
    ("held", toJson (heldClosures.map fun (holder, type, proof, declarations) =>
      Json.mkObj [("holder", toJson holder), ("type", toJson type), ("theorem", toJson proof),
        ("declarations", toJson declarations)])),
    ("reachable", Json.mkObj [
      ("roots", toJson (VastitasOracle.MidIRHeld.roots.map Name.toString)),
      ("declarations", toJson reachable),
      ("midir", toJson midirClosure),
      ("lowering", toJson (VastitasOracle.MidIRHeld.lowering.map Name.toString)),
      ("observations", toJson (VastitasOracle.MidIRHeld.observations.map Name.toString)),
      ("read", toJson loweringReads)]),
    ("excluded", toJson (VastitasOracle.MidIRHeld.exclusions.map fun (origin, proof) =>
      Json.mkObj [("origin", toJson origin.toString), ("theorem", toJson proof.toString)])),
    ("storage", Json.arr #[
      Json.mkObj [
        ("declarations", toJson (VastitasOracle.MidIRRegistry.storageDeclarations.map Name.toString)),
        ("constructors", Json.arr #[]),
        ("opcode", toJson VastitasOracle.MidIRRegistry.storageOpcode),
        ("theorem", toJson (``VastitasOracle.ResourceProgram.correspondence).toString)],
      Json.mkObj [
        ("declarations", toJson (VastitasOracle.MidIRRegistry.shapedDeclarations.map Name.toString)),
        ("constructors", toJson (VastitasOracle.MidIRRegistry.shapedConstructors.map Name.toString)),
        ("opcode", toJson VastitasOracle.MidIRRegistry.shapedOpcode),
        ("theorem", toJson (``VastitasOracle.ResourceProgram.source_run).toString)]]),
    ("runtime_symbols", toJson Registry.runtimeSymbols),
    ("storage_symbols", toJson (StorageEffects.Callee.all.map Registry.calleeSymbol))]).compress
