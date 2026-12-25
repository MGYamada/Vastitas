import VastitasKernel.IndexedCore
import VastitasKernel.FunctionId
import VastitasKernel.IndexedFunctionState
import VastitasKernel.IndexedReverse
import VastitasKernel.MidIR.StorageCall
import VastitasKernel.MidIR.StorageNominal

set_option autoImplicit false

/-! MidIR v1: one phase-indexed representation of modules, functions, blocks,
operations and terminators. Each block receives an ordering token; exactly the
taken edge, the return or the first-error exit forwards it. Values and token
references occupy separate namespaces. The optimization phase keeps each
checked logical storage statement, or the slice of one numerical operation, as
an ordered effect with its nominal operations; the execution phase replaces
them with physical calls, each ending its block in an `invoke` whose normal and
failure edges carry the token. Values of an indexed family keep the family and
its nominal object indices. A primitive operation names its declaration, and a
reverse site keeps its compiled site with the selected generated backward
function. -/
namespace VastitasKernel.MidIR

open Indexed

inductive Phase where
  | optimization | execution
  deriving DecidableEq

inductive Ty where
  | unit
  | bool
  | nat
  | int
  | pair (element : PairElem)
  /-- `F32<RR>` or `F64<RR>`. -/
  | real (format : BinaryFloat.Format)
  | finite (carrier : FiniteSort)
  /-- A value of an indexed family, such as a smooth map or a covector, with
  its family and nominal object indices. Equal dimensions never make two
  applications equal. -/
  | indexed (application : Application)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

def Ty.valid (env : Environment) : Ty → Bool
  | .unit | .bool | .nat | .int | .pair _ | .real _ => true
  | .finite c => (FiniteSort.tags env c).isSome
  | .indexed application => validApplication env application

def Ty.ofCore : Core.DataType → Option Ty
  | .pure .unit => some .unit
  | .pure .bool => some .bool
  | .pure .nat => some .nat
  | .pure .int => some .int
  | .pure (.pair e) => some (.pair e)
  | .pure (.real f) => some (.real f)
  | .finite c => some (.finite c)
  | .indexed application => some (.indexed application)
  | _ => none

/-- The operand type of a primitive call. Object values, which carry a local
reference, have no MidIR type. -/
def Ty.valueType? : Ty → Option ValueType
  | .nat => some .natural
  | .bool => some .boolean
  | .int => some .integer
  | .pair .int => some .integerPair
  | .indexed application => some (.indexed application)
  | _ => none

/-- Only these same-kind arithmetic operations have an exact runtime ABI.
Mixed division has two distinct ordered signatures. -/
inductive Arithmetic where
  | add | sub | mul | div
  deriving DecidableEq, Repr

def Arithmetic.ofCore : BinaryOp → Option Arithmetic
  | .add => some .add | .sub => some .sub | .mul => some .mul | .div => some .div
  | _ => none

def Arithmetic.name : Arithmetic → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div"

inductive ExactOp where
  | nat (op : Arithmetic)
  | int (op : Arithmetic)
  | natIntDiv | intNatDiv | neg | natToInt
  | pair (element : PairElem)
  | project (element : PairElem) (first : Bool)
  deriving DecidableEq, Repr

def ExactOp.binary (op : BinaryOp) (left right : Core.DataType) : Option ExactOp := do
  let arith ← Arithmetic.ofCore op
  match left, right with
  | .pure .nat, .pure .nat => return .nat arith
  | .pure .int, .pure .int => return .int arith
  | .pure .nat, .pure .int => guard (arith = .div); return .natIntDiv
  | .pure .int, .pure .nat => guard (arith = .div); return .intNatDiv
  | _, _ => none

def pairScalar : PairElem → Ty | .nat => .nat | .int => .int

def ExactOp.operands : ExactOp → List Ty
  | .nat _ => [.nat, .nat] | .int _ => [.int, .int]
  | .natIntDiv => [.nat, .int] | .intNatDiv => [.int, .nat]
  | .neg => [.int] | .natToInt => [.nat]
  | .pair e => [pairScalar e, pairScalar e]
  | .project e _ => [.pair e]

def ExactOp.result : ExactOp → Ty
  | .nat _ => .nat
  | .int _ | .natIntDiv | .intNatDiv | .neg | .natToInt => .int
  | .pair e => .pair e
  | .project e _ => pairScalar e

def ExactOp.name : ExactOp → String
  | .nat op => "nat_" ++ op.name
  | .int op => "int_" ++ op.name
  | .natIntDiv => "nat_int_div" | .intNatDiv => "int_nat_div"
  | .neg => "int_neg" | .natToInt => "nat_to_int"
  | .pair .nat => "nat_pair" | .pair .int => "int_pair"
  | .project .nat true => "nat_pair_first" | .project .nat false => "nat_pair_second"
  | .project .int true => "int_pair_first" | .project .int false => "int_pair_second"

/-- An operation on represented real scalars of one width. It has a sequence
of floating-point instructions and no call of the runtime. -/
inductive RealOp where
  | neg
  | binary (op : Arithmetic)
  deriving DecidableEq, Repr

def RealOp.arity : RealOp → Nat | .neg => 1 | .binary _ => 2

def RealOp.name (f : BinaryFloat.Format) (op : RealOp) : String :=
  (match f with | .binary32 => "f32_" | .binary64 => "f64_") ++
    match op with | .neg => "neg" | .binary op => op.name

inductive Comparison where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

def Comparison.tag : Comparison → String
  | .eq => "exact.eq.v1" | .ne => "exact.ne.v1"
  | .lt => "exact.lt.v1" | .le => "exact.le.v1"
  | .gt => "exact.gt.v1" | .ge => "exact.ge.v1"

/-- Only numerical operands have an order. Unit, Bool and nominal tags support equality. -/
def Comparison.equality : Comparison → Bool → Option Bool
  | .eq, same => some same
  | .ne, same => some (!same)
  | _, _ => none

def Comparison.numbers {α : Type} [BEq α] [LT α] [LE α] [DecidableLT α] [DecidableLE α]
    (k : Comparison) (a b : α) : Bool :=
  match k with
  | .eq => a == b | .ne => a != b
  | .lt => decide (a < b) | .le => decide (a ≤ b)
  | .gt => decide (a > b) | .ge => decide (a ≥ b)

/-- The IEEE comparisons. Only `ne` holds when an operand is a NaN. -/
def Comparison.reals {f : BinaryFloat.Format} (k : Comparison) (a b : BinaryFloat.Scalar f) : Bool :=
  match k with
  | .eq => BinaryFloat.eqIEEE a b | .ne => !BinaryFloat.eqIEEE a b
  | .lt => BinaryFloat.ltIEEE a b | .le => BinaryFloat.leIEEE a b
  | .gt => BinaryFloat.ltIEEE b a | .ge => BinaryFloat.leIEEE b a

/-- A total table on one nominal carrier with a nominal result. The table
identity is retained even if another declaration has identical rows. -/
structure UnaryLookup where
  table : DeclId
  input : DeclId
  output : DeclId
  deriving BEq, DecidableEq, Repr

def UnaryLookup.site (s : UnaryLookup) : FiniteLookup :=
  ⟨s.table, none, [.carrier s.input], .carrier s.output⟩

/-- A first-order call carries its selected symbol and full nominal signature.
The enclosing module supplies the common declaration environment and revision. -/
structure CallTarget where
  family : Namespace.FunctionId
  symbol : Nat
  key : FunctionSource.Compiler.Key
  params : List Ty
  result : Ty
  deriving DecidableEq

def CallTarget.ofCore (f : Core.Function) (key : FunctionSource.Compiler.Key) : Option CallTarget := do
  let params ← f.parameters.mapM fun p => do
    guard p.result.reference.isNone
    Ty.ofCore p.result.type
  return ⟨⟨f.definition⟩, f.id, key, params, ← Ty.ofCore f.returnType⟩

/-- The target fits the generated backward function of a compiled reverse
site: its symbol and owner, and the parameters and result that the site
determines (the opaque maps, the points that its residual policy passes, and
the seed). -/
def CallTarget.pullsBack (target : CallTarget) (entry : Core.Reverse.Entry) : Bool :=
  target.symbol == entry.function &&
    target.family == ⟨Core.Reverse.functionOwner entry.scope entry.index⟩ &&
    (Core.Reverse.functionParameters entry.site).mapM (fun p => do
      guard p.result.reference.isNone
      Ty.ofCore p.result.type) == some target.params &&
    target.result == .indexed ⟨entry.site.cotangent, [.object (.global entry.site.input)]⟩

/-- A negative source literal is elaborated as a negation of an Int literal.
Both spellings preserve an unbounded Int. No run-time operation is folded. -/
inductive IntLiteral where
  | integer (n : Int)
  | negated (n : Int)

def IntLiteral.term : IntLiteral → Core.Term
  | .integer n => .integer n
  | .negated n => .unary .neg (.integer n) ⟨.pure .int, none⟩

def IntLiteral.value : IntLiteral → Int
  | .integer n => n
  | .negated n => -n

def IntLiteral.inspect : (term : Core.Term) → Option { l : IntLiteral // term = l.term }
  | .integer n => some ⟨.integer n, rfl⟩
  | .unary .neg (.integer n) r =>
    if h : r = ⟨.pure .int, none⟩ then some ⟨.negated n, by subst r; rfl⟩ else none
  | _ => none

/-- The opcode constructor fixes its legal phases. All operations except
`storage` are pure. Exact arithmetic has a boxed runtime ABI at the LLVM
boundary. Equality compares values of one nominal type. A `storage` operation
is one logical statement of a plan accepted by the kernel storage checker, or
the whole slice of one numerical operation, with the nominal operation of each
numerical instruction slice in it at an address relative to the effect. Its
slot holds Unit, and its position is its place in the effect order. A
`primitive` operation applies a declared primitive of the module; the module
checks the call against the declaration. A `pullback` is the call of the
generated backward function that reverse compilation selected for one site,
with the site: its maps, objects, residual policy and seed. -/
inductive Opcode : Phase → Type where
  | unit {p} : Opcode p
  | boolean {p} (value : Bool) : Opcode p
  | natural {p} (value : Nat) : Opcode p
  | exactOp {p} (op : ExactOp) : Opcode p
  | integer {p} (value : Int) : Opcode p
  | real {p} (format : BinaryFloat.Format) (bits : Nat) : Opcode p
  | realOp {p} (format : BinaryFloat.Format) (op : RealOp) : Opcode p
  | finiteTag (carrier : FiniteSort) (tag : String) : Opcode .optimization
  | finiteOrdinal (carrier : FiniteSort) (ordinal : Nat) : Opcode .execution
  | lookupTag (s : FiniteLookup) : Opcode .optimization
  | lookupOrdinal (s : FiniteLookup) : Opcode .execution
  | boolAnd {p} : Opcode p
  | boolOr {p} : Opcode p
  | boolNot {p} : Opcode p
  | compare {p} (kind : Comparison) (type : Ty) : Opcode p
  | call {p} (target : CallTarget) : Opcode p
  | storage (statements : List Storage.Statement) (meanings : List StorageNominal.Placed) : Opcode .optimization
  | primitive {p} (declaration : DeclId) (operands : List Ty) (result : Ty) : Opcode p
  | pullback {p} (entry : Core.Reverse.Entry) (target : CallTarget) : Opcode p
  deriving DecidableEq

namespace Opcode
variable {p : Phase}

def tag : Opcode p → String
  | .unit => "unit.const.v1"
  | .boolean _ => "bool.const.v1"
  | .natural _ => "nat.const.v1"
  | .exactOp op => op.name ++ ".v1"
  | .integer _ => "int.const.v1"
  | .real .binary32 _ => "f32.const.v1"
  | .real .binary64 _ => "f64.const.v1"
  | .realOp f op => op.name f ++ ".v1"
  | .finiteTag .. => "finite.tag.v1"
  | .finiteOrdinal .. => "finite.ordinal.v1"
  | .lookupTag _ => "finite.lookup.tag.v1"
  | .lookupOrdinal _ => "finite.lookup.ordinal.v1"
  | .boolAnd => "bool.and.v1"
  | .boolOr => "bool.or.v1"
  | .boolNot => "bool.not.v1"
  | .compare k _ => k.tag
  | .call _ => "static.call.v1"
  | .storage .. => "storage.statement.v1"
  | .primitive .. => "indexed.primitive.v1"
  | .pullback .. => "reverse.pullback.v1"

def operands : Opcode p → List Ty
  | .lookupTag s | .lookupOrdinal s => s.inputs.map Ty.finite
  | .boolAnd | .boolOr => [.bool, .bool]
  | .boolNot => [.bool]
  | .compare _ t => [t, t]
  | .exactOp op => op.operands
  | .realOp f op => List.replicate op.arity (.real f)
  | .call t | .pullback _ t => t.params
  | .primitive _ operands _ => operands
  | _ => []

def result : Opcode p → Ty
  | .finiteTag c _ | .finiteOrdinal c _ => .finite c
  | .lookupTag s | .lookupOrdinal s => .finite s.output
  | .boolean _ | .boolAnd | .boolOr | .boolNot | .compare .. => .bool
  | .unit => .unit
  | .natural _ => .nat
  | .exactOp op => op.result
  | .integer _ => .int
  | .real f _ | .realOp f _ => .real f
  | .call t | .pullback _ t => t.result
  | .storage .. => .unit
  | .primitive _ _ result => result

def valid (env : Environment) : Opcode p → Bool
  | .unit | .boolean _ | .natural _ | .exactOp _ | .integer _ | .realOp .. | .boolAnd | .boolOr | .boolNot => true
  | .real f bits => bits < 2 ^ f.width
  | .finiteTag c t => (FiniteSort.tags env c).any (·.contains t)
  | .finiteOrdinal c n => (FiniteSort.tags env c).any (n < ·.length)
  | .lookupTag s | .lookupOrdinal s => (s.plan? env).isSome
  | .compare _ .nat | .compare _ .int | .compare _ (.real _) => true
  | .compare _ (.pair _) => false
  | .compare .eq t | .compare .ne t => t.valid env
  | .compare _ _ => false
  | .call t => t.params.all (·.valid env) && t.result.valid env
  -- Each numerical instruction has one lawful operation at its exact cells.
  -- Only the storage checker, on the whole plan, decides the statement.
  | .storage statements meanings => StorageNominal.valid statements meanings
  | .primitive _ operands result => operands.all (·.valid env) && result.valid env
  | .pullback entry t => t.params.all (·.valid env) && t.result.valid env && t.pullsBack entry

/-- Resolve the ordinal from the exact carrier declaration, in declared order.
A storage statement has no per-operation execution form: only the checked
translation of its whole plan yields the physical calls. -/
def execute (env : Environment) : Opcode .optimization → Option (Opcode .execution)
  | .unit => some .unit
  | .boolean b => some (.boolean b)
  | .natural n => some (.natural n)
  | .exactOp op => some (.exactOp op)
  | .integer n => some (.integer n)
  | .real f bits => some (.real f bits)
  | .realOp f op => some (.realOp f op)
  | .boolAnd => some .boolAnd
  | .boolOr => some .boolOr
  | .boolNot => some .boolNot
  | .compare k t => some (.compare k t)
  | .lookupTag s => some (.lookupOrdinal s)
  | .call t => some (.call t)
  | .finiteTag c tag => do
    let tags ← FiniteSort.tags env c
    let n := tags.idxOf tag
    if tags[n]? = some tag then return .finiteOrdinal c n else none
  | .storage .. => none
  | .primitive declaration operands result => some (.primitive declaration operands result)
  | .pullback entry t => some (.pullback entry t)

end Opcode

/-- A slot is either a block argument (first) or a following instruction
result. Definition identity is its position, so no two definitions can alias. -/
structure Ref where
  block : Nat
  slot : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Hashable

structure Op (p : Phase) where
  code : Opcode p
  args : List Ref
  deriving DecidableEq

/-- The unique token at the start of a block. No instruction in the pure
fragment consumes or produces tokens. -/
structure Token where
  block : Nat
  deriving BEq, DecidableEq, Repr

structure Edge where
  dest : Nat
  token : Token
  args : List Ref
  deriving Repr, DecidableEq

/-- `invoke` and `fail` occur only in the execution phase. An invoke performs
one physical storage call; a nonzero status takes the failure edge, which leads
to the block whose `fail` releases the arena and exits with status 1. -/
inductive Terminator where
  | ret (token : Token) (value : Ref)
  | jump (edge : Edge)
  | branch (condition : Ref) (yes no : Edge)
  | invoke (call : StorageEffects.Call) (normal failure : Edge)
  | fail (token : Token)
  deriving Repr, DecidableEq

structure Block (p : Phase) where
  params : Array Ty
  ops : Array (Op p)
  term : Terminator
  deriving DecidableEq

def UnaryLookup.code (s : UnaryLookup) : (p : Phase) → Opcode p
  | .optimization => .lookupTag s.site
  | .execution => .lookupOrdinal s.site

def UnaryLookup.block (s : UnaryLookup) (p : Phase) : Block p :=
  ⟨#[.finite (.carrier s.input)], #[⟨s.code p, [⟨0,0⟩]⟩], .ret ⟨0⟩ ⟨0,1⟩⟩

def IntLiteral.block (lit : IntLiteral) (p : Phase) : Block p :=
  ⟨#[], #[⟨.integer lit.value, []⟩], .ret ⟨0⟩ ⟨0,0⟩⟩

structure Function (p : Phase) where
  id : Namespace.FunctionId
  coreId : Nat
  specialization : FunctionSource.Compiler.Key
  params : Array Ty
  result : Ty
  blocks : Array (Block p)
  deriving DecidableEq

def Function.target {p : Phase} (f : Function p) : CallTarget :=
  ⟨f.id, f.coreId, f.specialization, f.params.toList, f.result⟩

structure Module (p : Phase) where
  /-- The complete function revision for this exact input, shared across
  functions. No hash or printed function name substitutes for this evidence. -/
  revision : Lean.Json
  env : Environment
  functions : Array (Function p)
  entry : Option Nat
  /-- The declared primitives of the checked Core module. Each primitive
  operation names one of them. -/
  primitives : List Core.NamedPrimitive := []

end VastitasKernel.MidIR
