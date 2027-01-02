import VastitasKernel.MidIR.StorageNominal
import VastitasKernel.MidIR.IR

set_option autoImplicit false

/-! The closed version-1 MidIR registry (#751).

Every opcode, terminator, physical storage call and nominal storage operation
has exactly one entry, keyed by a stable versioned tag. An entry fixes the
family, the legal phases, the effect, the typing rule and the lowering from
the optimization to the execution phase. The theorems below check each entry
against the definitions of `Opcode`, `Terminator`, `StorageEffects.Callee` and
`StorageNominal.Meaning`, so the registry cannot drift from the IR: a new
constructor has no entry until its tag is registered, and a tag that names no
constructor is not reachable from any operation.

The denotation of each entry is `Evaluation.denote` for pure operations, the
storage checker's plan and the nominal law of its meanings for storage
statements, and the linked Lean runtime for indexed primitives. The oracle
module `VastitasOracle.MidIRRegistry` names the checked theorems for each tag.
A registry entry grants no admission: only the checked lowering of an accepted
request produces MidIR, and only the emitters decide which operations the LLVM
preview prints. -/
namespace VastitasKernel.MidIR.Registry

/-- The operator families of #751. -/
inductive Family where
  | pure | control | memory | tensor | numerical | reverse | indexed
  deriving DecidableEq, Repr

def Family.name : Family → String
  | .pure => "pure" | .control => "control" | .memory => "memory" | .tensor => "tensor"
  | .numerical => "numerical" | .reverse => "reverse" | .indexed => "indexed"

/-- How an entry produces its slot or continues the block. -/
inductive Effect where
  /-- A value of the result type; no state changes. -/
  | value
  /-- One storage effect at its place in the effect order. A read returns its scalar. -/
  | ordered
  /-- The end of a block: a return, a jump, a branch, a storage call or the first-error exit. -/
  | transfer
  deriving DecidableEq, Repr

def Effect.name : Effect → String
  | .value => "value" | .ordered => "ordered" | .transfer => "transfer"

/-- The typing rule of an entry. -/
inductive Signature where
  /-- These operand types and this result type. -/
  | fixed (operands : List Ty) (result : Ty)
  /-- No operand; the declared finite carrier of the payload. -/
  | carrier
  /-- The input carriers of the lookup site; its output carrier. -/
  | lookup
  /-- Two operands of the compared type; a Boolean. -/
  | comparison
  /-- The parameters and result of the static call target. -/
  | target
  /-- The operands and result of a declared primitive of the module. -/
  | declared
  /-- The parameters and result of the static call target, with the caller's
  objects in place of the callee's. -/
  | instance
  /-- The object, package and field types that the payload names. -/
  | nominal
  /-- One integer for each extent that the payload names; Unit. -/
  | extents
  /-- A scalar value delivered to or obtained from the storage runtime. -/
  | cell
  /-- Edge arguments match the parameters of their target blocks. -/
  | edges
  /-- The fixed word signature of a storage call at the C boundary. -/
  | words
  /-- The nominal operands of the receipt that the storage checker certified. -/
  | receipt
  /-- The operands and result of a step on an option or a result, as the types
  of its parts give them. -/
  | payload
  deriving DecidableEq, Repr

def Signature.name : Signature → String
  | .fixed .. => "fixed" | .carrier => "carrier" | .lookup => "lookup"
  | .comparison => "comparison" | .target => "target" | .declared => "declared"
  | .instance => "instance" | .nominal => "nominal" | .extents => "extents" | .cell => "cell"
  | .edges => "edges" | .words => "words" | .receipt => "receipt" | .payload => "payload"

/-- How the execution phase realizes an optimization-phase entry. -/
inductive Lowering where
  /-- The same entry in both phases. -/
  | same
  /-- A declared tag becomes its ordinal: the execution entry has this tag. -/
  | resolve (tag : String)
  /-- Only the checked translation of the whole storage plan realizes it, as
  `invoke` terminators naming storage calls. -/
  | plan
  /-- The execution form of a `resolve` entry or of the storage translation. -/
  | image
  deriving DecidableEq, Repr

def Lowering.name : Lowering → String
  | .same => "same" | .resolve _ => "resolve" | .plan => "plan" | .image => "image"

structure Entry where
  tag : String
  family : Family
  phases : List Phase
  effect : Effect
  signature : Signature
  lowering : Lowering
  deriving DecidableEq

def both (tag : String) (family : Family) (signature : Signature) : Entry :=
  ⟨tag, family, [.optimization, .execution], .value, signature, .same⟩

/-- Every exact operation, in registry order. -/
def exactOps : List ExactOp :=
  [.nat .add, .nat .sub, .nat .mul, .nat .div, .int .add, .int .sub, .int .mul, .int .div,
   .natIntDiv, .intNatDiv, .neg, .natToInt, .pair .nat, .pair .int,
   .project .nat true, .project .nat false, .project .int true, .project .int false] ++
  IOFault.all.map .fault ++ [.faultTag] ++ IOPart.all.map .faultPart

def formats : List BinaryFloat.Format := [.binary32, .binary64]

/-- Every operation on represented real scalars, for each width in order. -/
def realOps : List (BinaryFloat.Format × RealOp) :=
  formats.flatMap fun f =>
    [RealOp.neg, .binary .add, .binary .sub, .binary .mul, .binary .div, .scalar .ofInt,
     .scalar .floor, .scalar .abs, .complex, .scalar (.component false), .scalar (.component true)].map (f, ·)

theorem realOps_complete (f : BinaryFloat.Format) (op : RealOp) : (f, op) ∈ realOps := by
  cases f <;> cases op with
  | neg | complex => decide
  | binary a => cases a <;> decide
  | scalar k =>
    cases k with
    | component im => cases im <;> decide
    | _ => decide

def comparisons : List Comparison := [.eq, .ne, .lt, .le, .gt, .ge]

/-- Every step on an option, in registry order. -/
def optionOps : List OptionOp := [.none, .some, .isSome, .get]

theorem optionOps_complete (op : OptionOp) : op ∈ optionOps := by cases op <;> decide

/-- Every step on a result, in registry order. -/
def resultOps : List ResultOp := [.ok, .err, .isOk, .getOk, .getErr]

theorem resultOps_complete (op : ResultOp) : op ∈ resultOps := by cases op <;> decide

/-- Every step on a vector, for each item type in order. -/
def vecOps : List (VecElem × VecOp) :=
  [VecElem.int].flatMap fun element => [VecOp.new, .push, .len, .get].map (element, ·)

theorem vecOps_complete (element : VecElem) (op : VecOp) : (element, op) ∈ vecOps := by
  cases element <;> cases op <;> decide

/-- Every step on a string, in registry order. -/
def textOps : List TextOp := [.bytes, .scalars, .boundary]

theorem textOps_complete (op : TextOp) : op ∈ textOps := by cases op <;> decide

theorem exactOps_complete (op : ExactOp) : op ∈ exactOps := by
  cases op with
  | nat a | int a => cases a <;> decide
  | pair e => cases e <;> decide
  | project e b => cases e <;> cases b <;> decide
  | fault tag => cases tag <;> decide
  | faultPart part => cases part <;> decide
  | _ => decide

theorem comparisons_complete (k : Comparison) : k ∈ comparisons := by cases k <;> decide

/-- The opcode entries. -/
def opcodes : List Entry :=
  [both "unit.const.v1" .pure (.fixed [] .unit),
   both "bool.const.v1" .pure (.fixed [] .bool),
   both "nat.const.v1" .pure (.fixed [] .nat),
   both "int.const.v1" .pure (.fixed [] .int)] ++
  exactOps.map (fun op => both (op.name ++ ".v1") .pure (.fixed op.operands op.result)) ++
  [⟨"finite.tag.v1", .pure, [.optimization], .value, .carrier, .resolve "finite.ordinal.v1"⟩,
   ⟨"finite.ordinal.v1", .pure, [.execution], .value, .carrier, .image⟩,
   ⟨"finite.lookup.tag.v1", .pure, [.optimization], .value, .lookup, .resolve "finite.lookup.ordinal.v1"⟩,
   ⟨"finite.lookup.ordinal.v1", .pure, [.execution], .value, .lookup, .image⟩,
   both "bool.and.v1" .pure (.fixed [.bool, .bool] .bool),
   both "bool.or.v1" .pure (.fixed [.bool, .bool] .bool),
   both "bool.not.v1" .pure (.fixed [.bool] .bool)] ++
  comparisons.map (fun k => both k.tag .pure .comparison) ++
  [both "static.call.v1" .pure .target,
   ⟨"storage.statement.v1", .memory, [.optimization], .ordered, .fixed [] .unit, .plan⟩,
   ⟨"storage.shaped.v1", .memory, [.optimization], .ordered, .extents, .plan⟩,
   ⟨"storage.transfer.v1", .memory, [.optimization, .execution], .ordered, .cell, .same⟩,
   both "indexed.primitive.v1" .indexed .declared,
   both "reverse.pullback.v1" .reverse .target,
   both "object.view.v1" .indexed .nominal,
   both "static.call.objects.v1" .indexed .instance,
   both "package.pack.v1" .indexed .nominal,
   both "package.witness.v1" .indexed .nominal,
   both "package.field.v1" .indexed .nominal] ++
  [both "f32.const.v1" .pure (.fixed [] (.real .binary32)),
   both "f64.const.v1" .pure (.fixed [] (.real .binary64)),
   both "text.const.v1" .pure (.fixed [] .string)] ++
  realOps.map (fun (f, op) => both (op.name f ++ ".v1") .pure (.fixed (op.operands f) (op.result f))) ++
  optionOps.map (fun op => both (op.name ++ ".v1") .pure .payload) ++
  vecOps.map (fun (e, op) => both (op.name e ++ ".v1") .pure (.fixed (op.operands e) (op.result e))) ++
  resultOps.map (fun op => both (op.name ++ ".v1") .pure .payload) ++
  textOps.map (fun op => both (op.name ++ ".v1") .pure (.fixed op.operands op.result))

/-- The entry of each opcode. Its tag is the opcode's tag. -/
def _root_.VastitasKernel.MidIR.Opcode.entry {p : Phase} : Opcode p → Entry
  | .unit => both "unit.const.v1" .pure (.fixed [] .unit)
  | .boolean _ => both "bool.const.v1" .pure (.fixed [] .bool)
  | .natural _ => both "nat.const.v1" .pure (.fixed [] .nat)
  | .integer _ => both "int.const.v1" .pure (.fixed [] .int)
  | .exactOp op => both (op.name ++ ".v1") .pure (.fixed op.operands op.result)
  | .real .binary32 _ => both "f32.const.v1" .pure (.fixed [] (.real .binary32))
  | .real .binary64 _ => both "f64.const.v1" .pure (.fixed [] (.real .binary64))
  | .realOp f op => both (op.name f ++ ".v1") .pure (.fixed (op.operands f) (op.result f))
  | .optionOp _ op => both (op.name ++ ".v1") .pure .payload
  | .vecOp e op => both (op.name e ++ ".v1") .pure (.fixed (op.operands e) (op.result e))
  | .resultOp _ _ op => both (op.name ++ ".v1") .pure .payload
  | .text _ => both "text.const.v1" .pure (.fixed [] .string)
  | .textOp op => both (op.name ++ ".v1") .pure (.fixed op.operands op.result)
  | .finiteTag .. => ⟨"finite.tag.v1", .pure, [.optimization], .value, .carrier, .resolve "finite.ordinal.v1"⟩
  | .finiteOrdinal .. => ⟨"finite.ordinal.v1", .pure, [.execution], .value, .carrier, .image⟩
  | .lookupTag _ => ⟨"finite.lookup.tag.v1", .pure, [.optimization], .value, .lookup, .resolve "finite.lookup.ordinal.v1"⟩
  | .lookupOrdinal _ => ⟨"finite.lookup.ordinal.v1", .pure, [.execution], .value, .lookup, .image⟩
  | .boolAnd => both "bool.and.v1" .pure (.fixed [.bool, .bool] .bool)
  | .boolOr => both "bool.or.v1" .pure (.fixed [.bool, .bool] .bool)
  | .boolNot => both "bool.not.v1" .pure (.fixed [.bool] .bool)
  | .compare k _ => both k.tag .pure .comparison
  | .call _ => both "static.call.v1" .pure .target
  | .storage .. => ⟨"storage.statement.v1", .memory, [.optimization], .ordered, .fixed [] .unit, .plan⟩
  | .transfer .. => ⟨"storage.transfer.v1", .memory, [.optimization, .execution], .ordered, .cell, .same⟩
  | .shaped _ => ⟨"storage.shaped.v1", .memory, [.optimization], .ordered, .extents, .plan⟩
  | .primitive .. => both "indexed.primitive.v1" .indexed .declared
  | .pullback .. => both "reverse.pullback.v1" .reverse .target
  | .view .. => both "object.view.v1" .indexed .nominal
  | .callWith .. => both "static.call.objects.v1" .indexed .instance
  | .pack .. => both "package.pack.v1" .indexed .nominal
  | .packageWitness .. => both "package.witness.v1" .indexed .nominal
  | .packageField .. => both "package.field.v1" .indexed .nominal

/-- The types of objects, packages and values of an indexed family. -/
def nominalType : Ty → Bool
  | .object .. | .package _ | .indexed _ => true
  | _ => false

/-- Does an opcode satisfy a typing rule? -/
def Signature.admits {p : Phase} : Signature → Opcode p → Bool
  | .fixed operands result, op => op.operands == operands && op.result == result
  | .carrier, op => op.operands.isEmpty && (match op.result with | .finite _ => true | _ => false)
  | .lookup, op => match op with
    | .lookupTag s | .lookupOrdinal s => op.operands == s.inputs.map Ty.finite && op.result == .finite s.output
    | _ => false
  | .comparison, op => match op with
    | .compare _ t => op.operands == [t, t] && op.result == .bool
    | _ => false
  | .target, op => match op with
    | .call t | .pullback _ t => op.operands == t.params && op.result == t.result
    | _ => false
  | .declared, op => match op with
    | .primitive _ operands result => op.operands == operands && op.result == result
    | _ => false
  | .instance, op => match op with
    | .callWith t substitution =>
      op.operands == t.params.map (·.rename substitution) && op.result == t.result.rename substitution
    | _ => false
  | .nominal, op => op.operands.all nominalType && nominalType op.result
  | .extents, op => match op with
    | .shaped effect => op.operands == effect.slots.map (fun _ => .int) && op.result == .unit
    | _ => false
  | .cell, op => match op with
    | .transfer s _ reading =>
      op.operands == (if reading then [] else [.cell s]) && op.result == (if reading then .cell s else .unit)
    | _ => false
  | .payload, op => match op with
    | .optionOp type step => op.operands == step.operands type && op.result == step.result type
    | .resultOp value error step =>
      op.operands == step.operands value error && op.result == step.result value error
    | _ => false
  | .edges, _ | .words, _ | .receipt, _ => false

namespace Opcode
variable {p : Phase}

theorem entry_tag (op : Opcode p) : op.entry.tag = op.tag := by
  cases op with
  | real f _ => cases f <;> rfl
  | _ => rfl

theorem entry_registered (op : Opcode p) : op.entry ∈ opcodes := by
  cases op with
  | exactOp op =>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (exactOps_complete op)))))))))))
  | compare k t =>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem (comparisons_complete k)))))))))
  | real f _ => cases f <;> simp [Opcode.entry, opcodes, both]
  | realOp f op =>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (realOps_complete f op))))))
  | optionOp payload op =>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (optionOps_complete op)))))
  | vecOp e op =>
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (vecOps_complete e op))))
  | resultOp value error op =>
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (resultOps_complete op)))
  | textOp op => exact List.mem_append_right _ (List.mem_map_of_mem (textOps_complete op))
  | _ => simp [Opcode.entry, opcodes, both]

theorem entry_phase (op : Opcode p) : p ∈ op.entry.phases := by
  cases op with
  | real f _ => cases f <;> cases p <;> simp [Opcode.entry, both]
  | _ => simp [Opcode.entry, both] <;> cases p <;> simp

theorem entry_signature (op : Opcode p) : op.entry.signature.admits op = true := by
  cases op with
  | real f _ => cases f <;> simp [Opcode.entry, both, Signature.admits, Opcode.operands, Opcode.result]
  | _ => simp [Opcode.entry, both, Signature.admits, Opcode.operands, Opcode.result, nominalType]

/-- Phase conversion follows the lowering of the entry: the same tag, or the
registered execution tag of a resolved declaration. A storage statement has
no per-operation execution form. -/
theorem execute_lowering {env : Indexed.Environment} {op : Opcode .optimization} {out : Opcode .execution}
    (h : op.execute env = some out) :
    match op.entry.lowering with
    | .same => out.tag = op.tag
    | .resolve tag => out.tag = tag
    | .plan | .image => False := by
  cases op with
  | finiteTag c t =>
    simp only [Opcode.execute] at h
    cases hc : Indexed.FiniteSort.tags env c with
    | none => simp [hc] at h
    | some tags =>
      by_cases ht : tags[tags.idxOf t]? = some t
      · simp [hc, ht] at h; subst out; rfl
      · simp [hc, ht] at h
  | storage s m => simp [Opcode.execute] at h
  | shaped e => simp [Opcode.execute] at h
  | real f bits => cases f <;> simp [Opcode.execute] at h <;> (subst out; rfl)
  | _ => simp [Opcode.execute] at h <;> (subst out; rfl)

theorem plan_unexecuted {env : Indexed.Environment} (op : Opcode .optimization)
    (h : op.entry.lowering = .plan) : op.execute env = none := by
  cases op with
  | real f _ => cases f <;> simp_all [Opcode.entry, both]
  | _ => simp_all [Opcode.entry, both, Opcode.execute]

end Opcode

theorem opcode_tags_unique : (opcodes.map Entry.tag).Nodup := by decide

/-- Find the unique entry of a tag. -/
def find (tag : String) : Option Entry := opcodes.find? (·.tag == tag)

/-! Terminators. `invoke` occurs only in the execution phase, where the checked
translation of a storage plan produces it, with the `fail` of its failed calls;
`validFunction` rejects both in the optimization phase. A `fail` with a refusal
ends a false guard in both phases. -/

def terminatorEntry : Terminator → Entry
  | .ret .. => ⟨"control.ret.v1", .control, [.optimization, .execution], .transfer, .edges, .same⟩
  | .jump _ => ⟨"control.jump.v1", .control, [.optimization, .execution], .transfer, .edges, .same⟩
  | .branch .. => ⟨"control.branch.v1", .control, [.optimization, .execution], .transfer, .edges, .same⟩
  | .invoke .. => ⟨"control.invoke.v1", .control, [.execution], .transfer, .words, .image⟩
  | .fail .. => ⟨"control.fail.v1", .control, [.optimization, .execution], .transfer, .edges, .same⟩

def terminators : List Entry :=
  [⟨"control.ret.v1", .control, [.optimization, .execution], .transfer, .edges, .same⟩,
   ⟨"control.jump.v1", .control, [.optimization, .execution], .transfer, .edges, .same⟩,
   ⟨"control.branch.v1", .control, [.optimization, .execution], .transfer, .edges, .same⟩,
   ⟨"control.invoke.v1", .control, [.execution], .transfer, .words, .image⟩,
   ⟨"control.fail.v1", .control, [.optimization, .execution], .transfer, .edges, .same⟩]

theorem terminator_registered (t : Terminator) : terminatorEntry t ∈ terminators := by
  cases t <;> simp [terminatorEntry, terminators]

/-! Physical storage calls. Each is one `invoke` of the fixed synchronous C ABI;
its words are checked by `Callee.signature` and `Operand.accepts`. -/

def calleeFamily : StorageEffects.Callee → Family
  | .gemm | .diagonalScale | .diagonalAdjoint | .diagonalPair => .numerical
  | .pack3 | .regroup3 => .tensor
  | .allocate | .drop | .fill | .store | .expect | .exchange | .copy => .memory

def calleeEntry (c : StorageEffects.Callee) : Entry :=
  ⟨"storage." ++ c.name ++ ".v1", calleeFamily c, [.execution], .ordered, .words, .image⟩

/-- The C symbol of a storage call. -/
def calleeSymbol (c : StorageEffects.Callee) : String := "vq_storage_" ++ c.name

def callees : List Entry := StorageEffects.Callee.all.map calleeEntry

theorem callee_registered (c : StorageEffects.Callee) : calleeEntry c ∈ callees := by
  cases c <;> simp [callees, StorageEffects.Callee.all]

/-! Nominal storage operations: the mathematical operation that a numerical
instruction slice keeps in the optimization phase. -/

def meaningEntry : StorageNominal.Meaning → Entry
  | .product .. => ⟨"nominal.product.v1", .numerical, [.optimization], .ordered, .receipt, .plan⟩
  | .network .. => ⟨"nominal.network.v1", .tensor, [.optimization], .ordered, .receipt, .plan⟩
  | .evaluation .. => ⟨"nominal.evaluation.v1", .numerical, [.optimization], .ordered, .receipt, .plan⟩
  | .contraction .. => ⟨"nominal.contraction.v1", .tensor, [.optimization], .ordered, .receipt, .plan⟩
  | .cached .. => ⟨"nominal.cached.v1", .tensor, [.optimization], .ordered, .receipt, .plan⟩
  | .tree .. => ⟨"nominal.tree.v1", .tensor, [.optimization], .ordered, .receipt, .plan⟩
  | .adjoint .. => ⟨"nominal.adjoint.v1", .numerical, [.optimization], .ordered, .receipt, .plan⟩
  | .pairing .. => ⟨"nominal.pairing.v1", .numerical, [.optimization], .ordered, .receipt, .plan⟩
  | .run .. => ⟨"nominal.run.v1", .numerical, [.optimization], .ordered, .receipt, .plan⟩

def meanings : List Entry :=
  [⟨"nominal.product.v1", .numerical, [.optimization], .ordered, .receipt, .plan⟩,
   ⟨"nominal.network.v1", .tensor, [.optimization], .ordered, .receipt, .plan⟩,
   ⟨"nominal.evaluation.v1", .numerical, [.optimization], .ordered, .receipt, .plan⟩,
   ⟨"nominal.contraction.v1", .tensor, [.optimization], .ordered, .receipt, .plan⟩,
   ⟨"nominal.cached.v1", .tensor, [.optimization], .ordered, .receipt, .plan⟩,
   ⟨"nominal.tree.v1", .tensor, [.optimization], .ordered, .receipt, .plan⟩,
   ⟨"nominal.adjoint.v1", .numerical, [.optimization], .ordered, .receipt, .plan⟩,
   ⟨"nominal.pairing.v1", .numerical, [.optimization], .ordered, .receipt, .plan⟩,
   ⟨"nominal.run.v1", .numerical, [.optimization], .ordered, .receipt, .plan⟩]

theorem meaning_registered (m : StorageNominal.Meaning) : meaningEntry m ∈ meanings := by
  cases m <;> simp [meaningEntry, meanings]

/-- The whole registry, in order: opcodes, terminators, storage calls and
nominal storage operations. -/
def all : List Entry := opcodes ++ terminators ++ callees ++ meanings

set_option maxRecDepth 4096 in
theorem tags_unique : (all.map Entry.tag).Nodup := by decide

/-! The external symbols at the LLVM boundary. Exact Nat/Int constants,
arithmetic, pairs and Nat/Int comparisons call the boxed runtime; an indexed
primitive and an operation on a package call the adapter of the compiled Lean
runtime for their result; storage calls call the storage runtime. Other execution opcodes have no external
symbol: LLVM instructions, tables, phi nodes and direct calls realize them
where an emitter admits them, and the emitters reject the rest. -/

def Comparison.short : Comparison → String
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"

/-- The results that a runtime call of an indexed primitive can have. Objects
and packages are values of the compiled runtime, as indexed values are. An Int
result does not occur, and other types have no runtime representation. -/
def primitiveResult : Ty → Option String
  | .bool => some "bool" | .nat => some "nat" | .pair .int => some "pair"
  | .indexed _ | .object .. | .package _ => some "indexed"
  | _ => none

def primitiveSymbol (result : String) : String := "vastitas_primitive_" ++ result ++ "_v1"

/-- The runtime function of a comparison of two strings: the two equalities. -/
def textComparison : Comparison → Option String
  | .eq => some "vastitas_text_eq_v1" | .ne => some "vastitas_text_ne_v1" | _ => none

def runtimeSymbol : Opcode .execution → Option String
  | .natural _ => some "vastitas_nat_decimal_v1"
  | .integer _ => some "vastitas_int_decimal_v1"
  | .exactOp op => some ("vastitas_" ++ op.name ++ "_v1")
  | .realOp f (.scalar .ofInt) => some ("vastitas_f" ++ toString f.width ++ "_of_int_v1")
  | .realOp f (.scalar .floor) => some ("vastitas_floor_f" ++ toString f.width ++ "_v1")
  | .optionOp _ op => some ("vastitas_" ++ op.name ++ "_v1")
  | .vecOp e op => some ("vastitas_" ++ op.name e ++ "_v1")
  | .resultOp _ _ op => some ("vastitas_" ++ op.name ++ "_v1")
  | .text _ => some "vastitas_text_v1"
  | .textOp op => some ("vastitas_" ++ op.name ++ "_v1")
  | .compare k .nat => some ("vastitas_nat_" ++ Comparison.short k ++ "_v1")
  | .compare k .int => some ("vastitas_int_" ++ Comparison.short k ++ "_v1")
  | .compare k .string => textComparison k
  | .primitive _ _ result => (primitiveResult result).map primitiveSymbol
  | .pack .. | .packageWitness .. | .packageField .. => some (primitiveSymbol "indexed")
  | _ => none

/-- Every boxed runtime symbol of the registry, in order. -/
def runtimeSymbols : List String :=
  ["vastitas_nat_decimal_v1", "vastitas_int_decimal_v1",
   "vastitas_f32_of_int_v1", "vastitas_f64_of_int_v1", "vastitas_floor_f32_v1", "vastitas_floor_f64_v1",
   "vastitas_text_v1", "vastitas_text_eq_v1", "vastitas_text_ne_v1"] ++
  exactOps.map (fun op => "vastitas_" ++ op.name ++ "_v1") ++
  comparisons.map (fun k => "vastitas_nat_" ++ Comparison.short k ++ "_v1") ++
  comparisons.map (fun k => "vastitas_int_" ++ Comparison.short k ++ "_v1") ++
  ["bool", "nat", "pair", "indexed"].map primitiveSymbol ++
  optionOps.map (fun op => "vastitas_" ++ op.name ++ "_v1") ++
  vecOps.map (fun (e, op) => "vastitas_" ++ op.name e ++ "_v1") ++
  resultOps.map (fun op => "vastitas_" ++ op.name ++ "_v1") ++
  textOps.map (fun op => "vastitas_" ++ op.name ++ "_v1")

theorem runtimeSymbol_registered (op : Opcode .execution) (s : String) (h : runtimeSymbol op = some s) :
    s ∈ runtimeSymbols := by
  cases op with
  | natural _ | integer _ | text _ => cases h; simp [runtimeSymbols]
  | realOp f op =>
    cases op with
    | scalar k => cases k <;> cases f <;> cases h <;> decide
    | _ => cases h
  | optionOp payload op =>
    cases h
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (optionOps_complete op)))))
  | vecOp e op =>
    cases h
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (vecOps_complete e op))))
  | resultOp value error op =>
    cases h
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (resultOps_complete op)))
  | textOp op =>
    cases h
    exact List.mem_append_right _ (List.mem_map_of_mem (textOps_complete op))
  | exactOp op =>
    cases h
    simp only [runtimeSymbols, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨op, exactOps_complete op, rfl⟩)))))))
  | compare k t =>
    cases t with
    | nat =>
      cases h
      simp only [runtimeSymbols, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, comparisons_complete k, rfl⟩))))))
    | int =>
      cases h
      simp only [runtimeSymbols, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, comparisons_complete k, rfl⟩)))))
    | string => cases k <;> cases h <;> decide
    | _ => cases h
  | primitive d operands result =>
    simp only [runtimeSymbol, Option.map_eq_some_iff] at h
    obtain ⟨kind, selected, rfl⟩ := h
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem ?_)))))
    unfold primitiveResult at selected
    split at selected <;> cases selected <;> decide
  | pack | packageWitness | packageField => cases h; decide
  | _ => simp [runtimeSymbol] at h

theorem runtimeSymbols_unique : runtimeSymbols.Nodup := by decide

/-! The payload vocabularies of the registry. Each is closed by a theorem: the
coverage ledger cites it for the declaration's constructors. -/

deriving instance DecidableEq for StorageEffects.Operand

/-- Every operand kind types a word of some registered storage call. -/
theorem operand_used (o : StorageEffects.Operand) :
    ∃ c ∈ StorageEffects.Callee.all, o ∈ c.signature := by
  cases o <;> decide

/-- A valid site of a registered call reads an extent of the run only where the
call takes an extent. Its other words are constants. -/
theorem argument_used {α : Type} (s : StorageEffects.Site α) (valid : s.valid = true) :
    ∀ word ∈ s.target.signature.zip s.arguments, ∀ x, word.2 = .extent x → word.1 = .extent := by
  intro (kind, word) found x read
  simp only [StorageEffects.Site.valid, Bool.and_eq_true, List.all_eq_true] at valid
  have typed := valid.2 _ found
  cases read
  cases kind <;> simp_all

/-- A folded entry literal, signed or not, is one registered `int.const.v1`
operation in either phase. -/
theorem intLiteral_registered (lit : IntLiteral) (p : Phase) :
    (lit.block p).ops.toList.map (fun op => op.code.tag) = ["int.const.v1"] := by
  cases p <;> rfl

/-! The tags a module uses. They are an observation of the lowered module, not
evidence: the coverage tests compare them with the fixtures of admitted rows. -/

/-- The tag of an operation and of the nominal storage operation it keeps. -/
def opTags : {p : Phase} → Opcode p → List String
  | _, .storage actions meaning =>
    (Opcode.storage actions meaning).tag :: meaning.toList.map fun meaning => (meaningEntry meaning).tag
  | _, op => [op.tag]

/-- The tag of a terminator and, for an `invoke`, of its storage call. -/
def terminatorTags : Terminator → List String
  | .invoke site normal failure => [(terminatorEntry (.invoke site normal failure)).tag, (calleeEntry site.target).tag]
  | t => [(terminatorEntry t).tag]

/-- Every registry tag of the operations, terminators, storage calls and
nominal storage operations of a module, sorted and without repeats. -/
def moduleTags {p : Phase} (m : Module p) : List String :=
  let tags := m.functions.toList.flatMap fun f => f.blocks.toList.flatMap fun b =>
    b.ops.toList.flatMap (fun op => opTags op.code) ++ terminatorTags b.term
  (tags.mergeSort fun a b => decide (a ≤ b)).eraseDups

end VastitasKernel.MidIR.Registry
