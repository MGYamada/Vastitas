import VastitasKernel.IndexedCore
import VastitasKernel.IndexedTyping
import VastitasKernel.FunctionId
import VastitasKernel.IndexedFunctionState
import VastitasKernel.IndexedReverse
import VastitasKernel.MidIR.StorageCall
import VastitasKernel.MidIR.StorageShaped

set_option autoImplicit false

/-! MidIR v1: one phase-indexed representation of modules, functions, blocks,
operations and terminators. Each block receives an ordering token; exactly the
taken edge, the return or the first-error exit forwards it. Values and token
references occupy separate namespaces. The optimization phase keeps each
checked logical storage action, or the slice of one numerical operation, as an
ordered effect with its nominal operation. An action on storage with run-time
extents reads them as integers of the function, after the tests of its guards;
a failed test leads to a first-error exit. The execution phase replaces the
actions with physical calls, each ending its block in an `invoke` whose normal
and failure edges carry the token. Values of an indexed family keep the family and
its nominal object indices. A value of a type `Scheme` or `CInfScheme` keeps
the reference that names it, and an existential package keeps its family and
declared case. A primitive operation names its declaration, and a reverse site
keeps its compiled site with the selected generated backward function. -/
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
  | complex (format : BinaryFloat.Format)
  /-- `Option<T>` with the type of its payload. -/
  | option (payload : Ty)
  /-- `Vec<T>` with the type of its items. -/
  | vec (element : VecElem)
  /-- `Result<T, E>` with the type of its value and the type of its error. -/
  | result (value error : Ty)
  /-- `IOError`. -/
  | ioError
  /-- `String`. -/
  | string
  | finite (carrier : FiniteSort)
  /-- A value of an indexed family, such as a smooth map or a covector, with
  its family and nominal object indices. Equal dimensions never make two
  applications equal. -/
  | indexed (application : Application)
  /-- An object of an admitted implementation domain. The reference names the
  object for the types that depend on it. An object without a reference, such
  as the result of a call, needs a `view` that names it before a type can
  mention it. -/
  | object (type : ObjectType) (reference : Option Indexed.ObjectRef)
  /-- An existential package: one declared case of a package family. -/
  | package (application : Application)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- The module checks that a package type names a declared case. -/
def Ty.valid (env : Environment) : Ty → Bool
  | .unit | .bool | .nat | .int | .pair _ | .real _ | .complex _ | .vec _ | .ioError | .string => true
  | .option payload => payload.valid env
  | .result value error => value.valid env && error.valid env
  | .finite c => (FiniteSort.tags env c).isSome
  | .indexed application => validApplication env application
  | .object type none => decide (type.Valid env)
  | .object type (some reference) => decide (WitnessFits env type reference)
  | .package application => application.indices.all fun index => decide (index.Valid env)

/-- The type of the values of an integer type of a fixed width: the integer
with a sign or without one. MidIR keeps the representation and not the range,
which Core checks. -/
def Ty.ofFixed (kind : FixedInt) : Ty := if kind.signed then .int else .nat

/-- The type of a value that names no object. -/
def Ty.ofPure : Core.PureType → Ty
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .int => .int
  | .pair e => .pair e
  | .real f => .real f
  | .complex f => .complex f
  | .option payload => .option (Ty.ofPure payload)
  | .vec element => .vec element
  | .fixed kind => Ty.ofFixed kind
  | .code _ => .nat
  | .result value error => .result (Ty.ofPure value) (Ty.ofPure error)
  | .ioError => .ioError
  | .string => .string

/-- Every pure type is a type of any module. -/
theorem Ty.ofPure_valid (env : Environment) (type : Core.PureType) : (Ty.ofPure type).valid env = true := by
  induction type with
  | option payload valid => exact valid
  | fixed kind => cases kind <;> rfl
  | result value error valueValid errorValid =>
    simp only [Ty.ofPure, Ty.valid, valueValid, errorValid, Bool.and_self]
  | _ => rfl

/-- The type of a pure value: the operand of `Some`. A checked operand has no
other type, and Unit stands for one. -/
def Ty.pureOf : Core.DataType → Ty
  | .pure type => Ty.ofPure type
  | _ => .unit

/-- The payload type of an option. A checked operand has no other type, and
Unit stands for one. -/
def Ty.payloadOf : Core.DataType → Ty
  | .pure (.option payload) => Ty.ofPure payload
  | _ => .unit

/-- The type of the value of a result. A checked operand has no other type,
and Unit stands for one. -/
def Ty.valueOf : Core.DataType → Ty
  | .pure (.result value _) => Ty.ofPure value
  | _ => .unit

/-- The type of the error of a result. A checked operand has no other type,
and Unit stands for one. -/
def Ty.errorOf : Core.DataType → Ty
  | .pure (.result _ error) => Ty.ofPure error
  | _ => .unit

/-- The item type of a vector. A checked operand has no other type, and the
integer stands for one. -/
def Ty.elementOf : Core.DataType → VecElem
  | .pure (.vec element) => element
  | _ => .int

/-- The type of a value without a reference. Every Core type has one. -/
def Ty.ofCore : Core.DataType → Option Ty
  | .pure .unit => some .unit
  | .pure .bool => some .bool
  | .pure .nat => some .nat
  | .pure .int => some .int
  | .pure (.pair e) => some (.pair e)
  | .pure (.real f) => some (.real f)
  | .pure (.complex f) => some (.complex f)
  | .pure (.option payload) => some (.option (Ty.ofPure payload))
  | .pure (.vec element) => some (.vec element)
  | .pure (.fixed kind) => some (Ty.ofFixed kind)
  | .pure (.code _) => some .nat
  | .pure (.result value error) => some (.result (Ty.ofPure value) (Ty.ofPure error))
  | .pure .ioError => some .ioError
  | .pure .string => some .string
  | .finite c => some (.finite c)
  | .indexed application => some (.indexed application)
  | .object type => some (.object type none)
  | .package application => some (.package application)

/-- The type of a Core value. A reference belongs to an object, and only an
object has one, as `Core.Result.Valid` requires. -/
def Ty.ofResult (result : Core.Result) : Option Ty :=
  match result.type, result.reference with
  | .object type, some reference => some (.object type (some reference))
  | .object _, none => none
  | type, none => Ty.ofCore type
  | _, some _ => none

/-- A plain result has the type of its data. -/
theorem Ty.ofResult_plain (type : Core.DataType) (plain : ∀ object, type ≠ .object object) :
    Ty.ofResult ⟨type, none⟩ = Ty.ofCore type := by
  cases type <;> first | rfl | exact absurd rfl (plain _)

/-- Every value of checked Core has a type. -/
theorem Ty.ofResult_valid {env : Core.Declarations} {result : Core.Result} (valid : result.Valid env) :
    ∃ type, Ty.ofResult result = some type := by
  obtain ⟨type, reference⟩ := result
  obtain ⟨_, named⟩ := valid
  cases type with
  | pure type => cases reference with
    | some _ => exact named.elim
    | none => cases type <;> exact ⟨_, rfl⟩
  | _ => cases reference <;> first | exact named.elim | exact ⟨_, rfl⟩

/-- The same type after a call replaces the callee's object references. -/
def Ty.rename (substitution : List (Indexed.ObjectRef × Indexed.ObjectRef)) : Ty → Ty
  | .indexed application => .indexed (application.rename substitution)
  | .package application => .package (application.rename substitution)
  | .object type reference => .object type (reference.map (Indexed.renameRef substitution))
  | other => other

/-- The reference that a value of the type has. -/
def Ty.reference? : Ty → Option Indexed.ObjectRef
  | .object _ reference => reference
  | _ => none

/-- The object references that a type mentions. -/
def Ty.refs : Ty → List Indexed.ObjectRef
  | .indexed application | .package application => application.refs
  | .object _ reference => reference.toList
  | _ => []

/-- The operand type of a primitive call. -/
def Ty.valueType? : Ty → Option ValueType
  | .nat => some .natural
  | .bool => some .boolean
  | .int => some .integer
  | .pair .int => some .integerPair
  | .indexed application => some (.indexed application)
  | .object type (some reference) => some (.object type reference)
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
  /-- The `IOError` of a constructor. The operand is its part, and a
  constructor without a part has no operand. -/
  | fault (tag : IOFault)
  /-- The tag of the constructor of an `IOError`. -/
  | faultTag
  /-- The part of an `IOError` of a constructor, or the default value of the
  type of the part. -/
  | faultPart (part : IOPart)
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
  | .fault tag => match tag.part? with
    | some part => [Ty.ofPure part.type]
    | none => []
  | .faultTag | .faultPart _ => [.ioError]

def ExactOp.result : ExactOp → Ty
  | .nat _ => .nat
  | .int _ | .natIntDiv | .intNatDiv | .neg | .natToInt => .int
  | .pair e => .pair e
  | .project e _ => pairScalar e
  | .fault _ => .ioError
  | .faultTag => .nat
  | .faultPart part => Ty.ofPure part.type

def ExactOp.name : ExactOp → String
  | .nat op => "nat_" ++ op.name
  | .int op => "int_" ++ op.name
  | .natIntDiv => "nat_int_div" | .intNatDiv => "int_nat_div"
  | .neg => "int_neg" | .natToInt => "nat_to_int"
  | .pair .nat => "nat_pair" | .pair .int => "int_pair"
  | .project .nat true => "nat_pair_first" | .project .nat false => "nat_pair_second"
  | .project .int true => "int_pair_first" | .project .int false => "int_pair_second"
  | .fault tag => "fault_" ++ tag.key
  | .faultTag => "fault_tag"
  | .faultPart part => "fault_get_" ++ part.fault.key

/-- One step on a string. -/
inductive TextOp where
  /-- The number of the bytes of the UTF-8 encoding, as a `Nat`. -/
  | bytes
  /-- The number of the Unicode scalar values, as a `Nat`. -/
  | scalars
  /-- Whether a byte offset of type `Int` is the start of a scalar or the end
  of the string. -/
  | boundary
  deriving DecidableEq, Repr

def TextOp.operands : TextOp → List Ty
  | .bytes | .scalars => [.string]
  | .boundary => [.string, .int]

def TextOp.result : TextOp → Ty
  | .bytes | .scalars => .nat
  | .boundary => .bool

def TextOp.name : TextOp → String
  | .bytes => "text_bytes" | .scalars => "text_scalars" | .boundary => "text_boundary"

/-- One step on an option. The payload type of the opcode gives the types. -/
inductive OptionOp where
  /-- `None`. The operand is `()`. -/
  | none
  | some
  | isSome
  /-- The value of the option, or the default value of the payload type. -/
  | get
  deriving DecidableEq, Repr

def OptionOp.operands (payload : Ty) : OptionOp → List Ty
  | .none => [.unit]
  | .some => [payload]
  | .isSome => [.option payload]
  | .get => [.option payload]

def OptionOp.result (payload : Ty) : OptionOp → Ty
  | .none | .some => .option payload
  | .isSome => .bool
  | .get => payload

def OptionOp.name : OptionOp → String
  | .none => "option_none" | .some => "option_some" | .isSome => "option_is_some" | .get => "option_get"

/-- One step on a result. The type of the value and the type of the error of
the opcode give the types. -/
inductive ResultOp where
  /-- `Ok(x)` -/
  | ok
  /-- `Err(e)` -/
  | err
  | isOk
  /-- The value of the result, or the default value of its type. -/
  | getOk
  /-- The error of the result, or the default value of its type. -/
  | getErr
  deriving DecidableEq, Repr

def ResultOp.operands (value error : Ty) : ResultOp → List Ty
  | .ok => [value]
  | .err => [error]
  | .isOk | .getOk | .getErr => [.result value error]

def ResultOp.result (value error : Ty) : ResultOp → Ty
  | .ok | .err => .result value error
  | .isOk => .bool
  | .getOk => value
  | .getErr => error

def ResultOp.name : ResultOp → String
  | .ok => "result_ok" | .err => "result_err" | .isOk => "result_is_ok"
  | .getOk => "result_get_ok" | .getErr => "result_get_err"

/-- One step on a vector. The item type of the opcode gives the types. -/
inductive VecOp where
  /-- The vector without an item. The operand is `()`. -/
  | new
  /-- The vector with one item more at its end. -/
  | push
  | len
  /-- The item at an index of type `Int`, as an option. -/
  | get
  deriving DecidableEq, Repr

def VecOp.operands (element : VecElem) : VecOp → List Ty
  | .new => [.unit]
  | .push => [.vec element, Ty.ofPure element.type]
  | .len => [.vec element]
  | .get => [.vec element, .int]

def VecOp.result (element : VecElem) : VecOp → Ty
  | .new | .push => .vec element
  | .len => .nat
  | .get => .option (Ty.ofPure element.type)

/-- The name of a step. A vector of integers has the plain names. -/
def VecOp.name : VecElem → VecOp → String
  | .int, .new => "vec_new" | .int, .push => "vec_push" | .int, .len => "vec_len" | .int, .get => "vec_get"

/-- One scalar step. Only explicit conversions to and from the unbounded
integer representation need the runtime. Complex arithmetic consists of
ordinary real steps between unpacking and packing. -/
inductive RealOp where
  | neg
  | binary (op : Arithmetic)
  | scalar (op : ScalarMap)
  | complex
  deriving DecidableEq, Repr

def RealOp.arity : RealOp → Nat | .neg | .scalar _ => 1 | .binary _ | .complex => 2

def RealOp.operands (f : BinaryFloat.Format) : RealOp → List Ty
  | .scalar .ofInt => [.int]
  | .scalar (.component _) => [.complex f]
  | op => List.replicate op.arity (.real f)

def RealOp.result (f : BinaryFloat.Format) : RealOp → Ty
  | .scalar .floor => .int
  | .complex => .complex f
  | _ => .real f

def RealOp.name (f : BinaryFloat.Format) (op : RealOp) : String :=
  (match f with | .binary32 => "f32_" | .binary64 => "f64_") ++
    match op with
    | .neg => "neg" | .binary op => op.name
    | .scalar k => k.name | .complex => "complex"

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
  let params ← f.parameters.mapM fun p => Ty.ofResult p.result
  return ⟨⟨f.definition⟩, f.id, key, params, ← Ty.ofCore f.returnType⟩

/-- The target fits the generated backward function of a compiled reverse
site: its symbol and owner, and the parameters and result that the site
determines (the opaque maps, the points that its residual policy passes, and
the seed). -/
def CallTarget.pullsBack (target : CallTarget) (entry : Core.Reverse.Entry) : Bool :=
  target.symbol == entry.function &&
    target.family == ⟨Core.Reverse.functionOwner entry.scope entry.index⟩ &&
    (Core.Reverse.functionParameters entry.site).mapM (fun p => Ty.ofResult p.result) == some target.params &&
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

/-- The scoped literal that a function body holds. -/
def IntLiteral.body : (term : Core.Term) → Option { l : IntLiteral // term = .scope l.term }
  | .scope t => (IntLiteral.inspect t).map fun ⟨lit, same⟩ => ⟨lit, congrArg Core.Term.scope same⟩
  | _ => none

def Ty.cell : Storage.Scalar → Ty
  | .f32 => .real .binary32
  | .f64 => .real .binary64
  | .complexF32 => .complex .binary32
  | .complexF64 => .complex .binary64

/-- The opcode constructor fixes its legal phases. All operations except
`storage` and `shaped` are pure. Exact arithmetic has a boxed runtime ABI at the LLVM
boundary. Equality compares values of one nominal type. A `storage` operation
is one logical action of a plan accepted by the kernel storage checker, or the
whole slice of one numerical operation with its nominal operation. Its slot
holds Unit, and its position is its place in the effect order. A branch of the
plan is a branch of the function. A `shaped` operation is one action on storage
with run-time extents, which are its operands. A
`primitive` operation applies a declared primitive of the module; the module
checks the call against the declaration. A `pullback` is the call of the
generated backward function that reverse compilation selected for one site,
with the site: its maps, objects, residual policy and seed.

A `view` returns its object with a wider implementation domain, without its
reference or, for an object without one, with a local reference that the view
introduces. A `callWith` is the call of a function with object parameters: the
substitution replaces the callee's references in its types. `pack` builds an
existential package from a witness and the fields over it. `packageWitness`
opens a package: its result introduces the brand of the witness.
`packageField` reads one field and takes the package with the opened witness
that the field's type names. -/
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
  | optionOp {p} (payload : Ty) (op : OptionOp) : Opcode p
  | vecOp {p} (element : VecElem) (op : VecOp) : Opcode p
  | resultOp {p} (value error : Ty) (op : ResultOp) : Opcode p
  /-- A string: a literal. -/
  | text {p} (value : String) : Opcode p
  | textOp {p} (op : TextOp) : Opcode p
  | lookupTag (s : FiniteLookup) : Opcode .optimization
  | lookupOrdinal (s : FiniteLookup) : Opcode .execution
  | boolAnd {p} : Opcode p
  | boolOr {p} : Opcode p
  | boolNot {p} : Opcode p
  | compare {p} (kind : Comparison) (type : Ty) : Opcode p
  | call {p} (target : CallTarget) : Opcode p
  | storage (actions : List Storage.Action) (meaning : Option StorageNominal.Meaning) : Opcode .optimization
  | shaped (effect : StorageShaped.Effect) : Opcode .optimization
  /-- The scalar side of one synchronous storage exchange. Each slot
  identifies one observation in a checked resource execution. -/
  | transfer {p} (scalar : Storage.Scalar) (slot : Storage.Symbol) (reading : Bool) : Opcode p
  | primitive {p} (declaration : DeclId) (operands : List Ty) (result : Ty) : Opcode p
  | pullback {p} (entry : Core.Reverse.Entry) (target : CallTarget) : Opcode p
  | view {p} (source : ObjectType) (before : Option Indexed.ObjectRef) (type : ObjectType) (after : Option Indexed.ObjectRef) : Opcode p
  | callWith {p} (target : CallTarget) (substitution : List (Indexed.ObjectRef × Indexed.ObjectRef)) : Opcode p
  | pack {p} (application : Application) (type : ObjectType) (witness : Indexed.ObjectRef) (fields : List Application) : Opcode p
  | packageWitness {p} (application : Application) (type : ObjectType) (brand : Nat) : Opcode p
  | packageField {p} (application : Application) (type : ObjectType) (brand index : Nat) (field : Application) : Opcode p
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
  | .optionOp _ op => op.name ++ ".v1"
  | .vecOp element op => op.name element ++ ".v1"
  | .resultOp _ _ op => op.name ++ ".v1"
  | .text _ => "text.const.v1"
  | .textOp op => op.name ++ ".v1"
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
  | .shaped _ => "storage.shaped.v1"
  | .transfer .. => "storage.transfer.v1"
  | .primitive .. => "indexed.primitive.v1"
  | .pullback .. => "reverse.pullback.v1"
  | .view .. => "object.view.v1"
  | .callWith .. => "static.call.objects.v1"
  | .pack .. => "package.pack.v1"
  | .packageWitness .. => "package.witness.v1"
  | .packageField .. => "package.field.v1"

def operands : Opcode p → List Ty
  | .lookupTag s | .lookupOrdinal s => s.inputs.map Ty.finite
  | .boolAnd | .boolOr => [.bool, .bool]
  | .boolNot => [.bool]
  | .compare _ t => [t, t]
  | .exactOp op => op.operands
  | .realOp f op => op.operands f
  | .optionOp payload op => op.operands payload
  | .vecOp element op => op.operands element
  | .resultOp value error op => op.operands value error
  | .textOp op => op.operands
  | .call t | .pullback _ t => t.params
  | .primitive _ operands _ => operands
  | .view source before _ _ => [.object source before]
  | .callWith t substitution => t.params.map (·.rename substitution)
  | .pack _ type witness fields => .object type (some witness) :: fields.map .indexed
  | .packageWitness application _ _ => [.package application]
  | .packageField application type brand _ _ => [.package application, .object type (some (.local type brand))]
  | .shaped effect => effect.slots.map fun _ => .int
  | .transfer s _ reading => if reading then [] else [.cell s]
  | _ => []

def result : Opcode p → Ty
  | .finiteTag c _ | .finiteOrdinal c _ => .finite c
  | .lookupTag s | .lookupOrdinal s => .finite s.output
  | .boolean _ | .boolAnd | .boolOr | .boolNot | .compare .. => .bool
  | .unit => .unit
  | .natural _ => .nat
  | .exactOp op => op.result
  | .integer _ => .int
  | .real f _ => .real f
  | .realOp f op => op.result f
  | .optionOp payload op => op.result payload
  | .vecOp element op => op.result element
  | .resultOp value error op => op.result value error
  | .text _ => .string
  | .textOp op => op.result
  | .call t | .pullback _ t => t.result
  | .storage .. | .shaped _ => .unit
  | .transfer s _ reading => if reading then .cell s else .unit
  | .primitive _ _ result => result
  | .view _ _ type after => .object type after
  | .callWith t substitution => t.result.rename substitution
  | .pack application _ _ _ => .package application
  | .packageWitness _ type brand => .object type (some (.local type brand))
  | .packageField _ _ _ _ field => .indexed field

/-- The brand of the local object that an operation introduces: the fresh
object of a primitive, the opened witness of a package and an object that a
view names. -/
def brand? : Opcode p → Option Nat
  | .primitive _ _ (.object _ (some (.local _ brand))) | .packageWitness _ _ brand
  | .view _ none _ (some (.local _ brand)) => some brand
  | _ => none

def valid (env : Environment) : Opcode p → Bool
  | .unit | .boolean _ | .natural _ | .exactOp _ | .integer _ | .realOp .. | .boolAnd | .boolOr | .boolNot
  | .vecOp .. | .text _ | .textOp _ => true
  | .real f bits => bits < 2 ^ f.width
  | .optionOp payload _ => payload.valid env
  | .resultOp value error _ => value.valid env && error.valid env
  | .finiteTag c t => (FiniteSort.tags env c).any (·.contains t)
  -- The ordinal is the first position of its tag.
  | .finiteOrdinal c n => (FiniteSort.tags env c).any fun tags => tags[n]?.any (tags.idxOf? · == some n)
  | .lookupTag s | .lookupOrdinal s => (s.plan? env).isSome
  | .compare _ .nat | .compare _ .int | .compare _ (.real _) => true
  | .compare _ (.pair _) | .compare _ (.object ..) | .compare _ (.package _) => false
  | .compare .eq t | .compare .ne t => t.valid env
  | .compare _ _ => false
  | .call t => t.params.all (·.valid env) && t.result.valid env
  -- Each numerical instruction belongs to the exact slice of one lawful
  -- operation. Only the storage checker, on the whole plan, decides the action.
  | .storage actions meaning => StorageNominal.valid actions meaning
  | .shaped effect => effect.valid
  | .transfer _ slot _ => slot < 100000
  | .primitive _ operands result => operands.all (·.valid env) && result.valid env
  | .pullback entry t => t.params.all (·.valid env) && t.result.valid env && t.pullsBack entry
  | .view source before type after =>
    (Ty.object source before).valid env && (Ty.object type after).valid env && decide (source.Refines env type) &&
      (after.isNone || after == before ||
        before.isNone && source == type && after.any fun | .local named _ => named == type | .global _ => false)
  -- The substitution has exactly the object parameters, the last one first,
  -- as `Core.Typing.ArgumentsMatch` collects them.
  | .callWith t substitution =>
    t.params.all (·.valid env) && t.result.valid env && !substitution.isEmpty &&
      substitution.map Prod.fst == (t.params.filterMap Ty.reference?).reverse &&
      decide (Core.Typing.CallSubstitution ⟨env, [], []⟩ substitution) &&
      t.params.all (fun ty => (ty.rename substitution).valid env) && (t.result.rename substitution).valid env
  | .pack application type witness fields =>
    (Ty.package application).valid env && (Ty.object type (some witness)).valid env &&
      fields.all (validApplication env)
  | .packageWitness application type _ => (Ty.package application).valid env && (Ty.object type none).valid env
  | .packageField application type _ _ field =>
    (Ty.package application).valid env && (Ty.object type none).valid env && validApplication env field

/-- Resolve the ordinal from the exact carrier declaration, in declared order.
A storage effect has no per-operation execution form: only the checker's
translation of the whole plan yields the physical calls. -/
def execute (env : Environment) : Opcode .optimization → Option (Opcode .execution)
  | .unit => some .unit
  | .boolean b => some (.boolean b)
  | .natural n => some (.natural n)
  | .exactOp op => some (.exactOp op)
  | .integer n => some (.integer n)
  | .real f bits => some (.real f bits)
  | .realOp f op => some (.realOp f op)
  | .optionOp payload op => some (.optionOp payload op)
  | .vecOp element op => some (.vecOp element op)
  | .resultOp value error op => some (.resultOp value error op)
  | .text value => some (.text value)
  | .textOp op => some (.textOp op)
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
  | .storage .. | .shaped _ => none
  | .transfer s slot reading => some (.transfer s slot reading)
  | .primitive declaration operands result => some (.primitive declaration operands result)
  | .pullback entry t => some (.pullback entry t)
  | .view source before type after => some (.view source before type after)
  | .callWith t substitution => some (.callWith t substitution)
  | .pack application type witness fields => some (.pack application type witness fields)
  | .packageWitness application type brand => some (.packageWitness application type brand)
  | .packageField application type brand index field => some (.packageField application type brand index field)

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

/-- Why a function stops before a storage action: an extent has no signed
native size, or a guard of the action is false. -/
inductive Refusal where
  | extent | guard
  deriving DecidableEq, Repr

/-- `invoke` occurs only in the execution phase. It performs one physical
storage call; a nonzero status takes the failure edge, which leads to the block
whose `fail` has no refusal. The test of a guard is a branch to a `fail` with
its refusal, in both phases. Each `fail` releases the arena and exits with
status 1. -/
inductive Terminator where
  | ret (token : Token) (value : Ref)
  | jump (edge : Edge)
  | branch (condition : Ref) (yes no : Edge)
  | invoke (site : StorageEffects.Site Ref) (normal failure : Edge)
  | fail (token : Token) (refusal : Option Refusal := none)
  deriving Repr, DecidableEq

def Terminator.edges : Terminator → List Edge
  | .ret .. | .fail .. => []
  | .jump edge => [edge]
  | .branch _ yes no => [yes, no]
  | .invoke _ normal failure => [normal, failure]

/-- The effect tokens that a terminator takes. An exit takes one, and each edge
carries one to its block. -/
def Terminator.tokens : Terminator → List Token
  | .ret token _ | .fail token _ => [token]
  | term => term.edges.map (·.token)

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
  /-- The declared package families of the checked Core module. Each package
  type names one case of them. -/
  packages : List Core.NamedPackage := []

/-- The declarations of the checked Core module. -/
def Module.declarations {p : Phase} (m : Module p) : Core.Declarations := ⟨m.env, m.packages, m.primitives⟩

end VastitasKernel.MidIR
