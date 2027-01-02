import VastitasKernel.IndexedTyping
import VastitasKernel.IndexedRuntime
import VastitasKernel.SmoothRuntime

/-! Operational semantics of the actual declaration-driven Core over the values
of `IndexedPrimitiveValues`: the typing of values against worlds, the primitive
evaluators, which read each registry entry's own evaluators, and the bounded
term evaluator. Implementation IDs are logical tags erased before native
execution; they are not dispatch keys or runtime equality tests. Worlds are
activation-local and need not be injective. The executable evaluator is a
bounded semantic test oracle, not a public language interpreter. Whole-program
typed totality and source/native refinement require separate proofs; the
definitions alone do not establish those properties. -/
namespace VastitasKernel.Indexed.Core.Semantics

def ObjectHasType (env : Indexed.Environment) (object : Object) (type : ObjectType) : Prop :=
  type.Valid env ∧ object.implementation ∈ type.implementations env

/-- Numeric serials, not claimed type metadata, identify local world slots. -/
abbrev World := Nat → Option Object

def interpretRef (env : Indexed.Environment) (world : World) : ObjectRef → Option Object
  | .global id => globalObject env id
  | .local _ brand => world brand

def RefDenotes (env : Indexed.Environment) (world : World) (ref : ObjectRef) (object : Object) : Prop :=
  interpretRef env world ref = some object ∧
    ∃ type, ref.type? env = some type ∧ ObjectHasType env object type

def bindLocal (world : World) (brand : Nat) (object : Object) : World :=
  fun other => if other = brand then some object else world other

def WorldExtends (before after : World) : Prop :=
  ∀ brand object, before brand = some object → after brand = some object

def witnessWorld (witness : Object) : World := bindLocal (fun _ => none) 0 witness

/-- A fiber over a smooth object of dimension `dimension`: the failure value,
or a point and components with `dimension` entries each. -/
def FiberTyped (dimension : Nat) : SmoothRuntime.FiberValue → Prop
  | none => True
  | some fiber => fiber.point.length = dimension ∧ fiber.components.length = dimension

/-- The matrix of a linear map `ℝⁿ → ℝᵐ` between tangent fibers in two frames
(Stage 4): the failure value, or a source point with `n` coordinates, a target
point with `m` coordinates and `m` rows of `n` entries. -/
def FrameMatrixTyped (source target : Nat) : FrameRuntime.FrameMatrixValue → Prop
  | none => True
  | some matrix => matrix.source.length = source ∧ matrix.target.length = target ∧
      matrix.entries.length = target ∧ ∀ row ∈ matrix.entries, row.length = source

/-- The residual relation of a tape `ℝⁿ → ℝᵐ`: it is the forward record of a
program checked as `ℝⁿ → ℝᵐ` at a point with `n` coordinates. -/
def TapeTyped (source target : Nat) (tape : SmoothRuntime.Tape) : Prop :=
  ∃ (program : SmoothRuntime.Program) (point : List Rat),
    program.wellTyped source target = true ∧ point.length = source ∧ tape = program.forward point

/-- Tokens also retain every object-index obligation through the world. Empty
runtime representation does not permit an undefined or ill-typed local brand. -/
def IndexedHasType (env : Indexed.Environment) (world : World)
    (value : IndexedValue) (application : Application) : Prop :=
  application.Valid env ∧ match value, familyRepresentation env application.family, application.indices with
  | .token, some .token, _ => ∀ ref ∈ application.refs, ∃ object, RefDenotes env world ref object
  | .point point, some .point, [.object target, .object source] =>
      RefDenotes env world target point.target ∧ RefDenotes env world source point.source
  | .morphism map, some .morphism, [.object source, .object target] =>
      RefDenotes env world source map.source ∧ RefDenotes env world target map.target
  | .relative _, some .relative, _ => ∀ ref ∈ application.refs, ∃ object, RefDenotes env world ref object
  | .smooth program, some .smooth, [.object (.global source), .object (.global target)] =>
      ∃ n m, smoothDimension? env source = some n ∧ smoothDimension? env target = some m ∧
        program.wellTyped n m = true
  | .fiber variance value, some (.fiber variance'), [.object (.global object)] =>
      variance = variance' ∧ ∃ n, smoothDimension? env object = some n ∧ FiberTyped n value
  | .tape tape, some .tape, [.object (.global source), .object (.global target)] =>
      ∃ n m, smoothDimension? env source = some n ∧ smoothDimension? env target = some m ∧
        TapeTyped n m tape
  -- Frame arrays and maps (Stage 4). A fiber value never has a frame type.
  | .frameArray variance value, some (.frameFiber variance'), [.frame frame] =>
      variance = variance' ∧ ∃ object n, frameObject? env frame = some object ∧
        smoothDimension? env object = some n ∧ FiberTyped n value
  | .frameMatrix value, some .frameMap, [.frame source, .frame target] =>
      ∃ x y n m, frameObject? env source = some x ∧ frameObject? env target = some y ∧
        smoothDimension? env x = some n ∧ smoothDimension? env y = some m ∧ FrameMatrixTyped n m value
  | _, _, _ => False

def FieldsHaveTypes (env : Indexed.Environment) (world : World) : List IndexedValue → List Application → Prop
  | [], [] => True
  | value :: values, application :: applications =>
      IndexedHasType env world value application ∧ FieldsHaveTypes env world values applications
  | _, _ => False

def PackageHasType (env : Declarations) (witness : Object) (fields : List IndexedValue)
    (application : Application) : Prop :=
  ∃ shape, env.package? application = some shape ∧ ObjectHasType env.indexed witness shape.witnessType ∧
    FieldsHaveTypes env.indexed (witnessWorld witness) fields
      (shape.instantiate shape.representative)

/-- The value of an integer type of a fixed width: an `Int` where the type
has a sign and a `Nat` where it has none. -/
def _root_.VastitasKernel.FixedInt.value (kind : FixedInt) (value : Int) : Value :=
  if kind.signed then .integer value else .natural value.toNat

/-- The values of a pure type, as `ValueHasType` gives them. The payload of
an option reads this predicate, so `ValueHasType` itself has no recursion. -/
def PayloadHasType : Value → PureType → Prop
  | .natural _, .nat | .integer _, .int | .boolean _, .bool | .unit, .unit => True
  | .pairNat _ _, .pair .nat | .pairInt _ _, .pair .int => True
  | .real actual bits, .real expected => actual = expected ∧ bits < 2 ^ actual.width
  | .complex actual re im, .complex expected =>
    actual = expected ∧ re < 2 ^ actual.width ∧ im < 2 ^ actual.width
  | .absent, .option _ => True
  | .present value, .option payload => PayloadHasType value payload
  | .vector _, .vec .int => True
  | .integer value, .fixed kind => kind.signed = true ∧ kind.contains value = true
  | .natural value, .fixed kind => kind.signed = false ∧ kind.contains value = true
  | .natural _, .code _ => True
  | .success value, .result type _ => PayloadHasType value type
  | .failure error, .result _ type => PayloadHasType error type
  | .fault tag part, .ioError => PayloadHasType part tag.operand
  | .text _, .string => True
  | _, _ => False

def ValueHasType (env : Declarations) (world : World) : Value → DataType → Prop
  | .finiteTag c tag, .finite expected => c = expected ∧ (FiniteSort.tags env.indexed c).any (·.contains tag) = true
  | .natural _, .pure .nat | .integer _, .pure .int
  | .boolean _, .pure .bool | .unit, .pure .unit => True
  | .pairNat _ _, .pure (.pair .nat) | .pairInt _ _, .pure (.pair .int) => True
  | .real actual bits, .pure (.real expected) => actual = expected ∧ bits < 2 ^ actual.width
  | .complex actual re im, .pure (.complex expected) =>
    actual = expected ∧ re < 2 ^ actual.width ∧ im < 2 ^ actual.width
  | .absent, .pure (.option _) => True
  | .present value, .pure (.option payload) => PayloadHasType value payload
  | .vector _, .pure (.vec .int) => True
  | .integer value, .pure (.fixed kind) => kind.signed = true ∧ kind.contains value = true
  | .natural value, .pure (.fixed kind) => kind.signed = false ∧ kind.contains value = true
  | .natural _, .pure (.code _) => True
  | .success value, .pure (.result type _) => PayloadHasType value type
  | .failure error, .pure (.result _ type) => PayloadHasType error type
  | .fault tag part, .pure .ioError => PayloadHasType part tag.operand
  | .text _, .pure .string => True
  | .object object, .object type => ObjectHasType env.indexed object type
  | .indexed value, .indexed application => IndexedHasType env.indexed world value application
  | .package witness fields, .package application => PackageHasType env witness fields application
  | _, _ => False

/-- A value of a pure type is a payload of that type, and conversely. -/
theorem payload_typed {env : Declarations} {world : World} {value : Value} {type : PureType} :
    ValueHasType env world value (.pure type) ↔ PayloadHasType value type := by
  cases value <;> cases type <;> first
    | exact Iff.rfl
    | (rename_i element; cases element <;> exact Iff.rfl)

/-- A type without a sign has no negative value. -/
theorem fixed_nonnegative {kind : FixedInt} {value : Int} (unsigned : kind.signed = false)
    (inside : kind.contains value = true) : 0 ≤ value := by
  have least : kind.least = 0 := by cases kind <;> first | rfl | cases unsigned
  simp only [FixedInt.contains, Bool.and_eq_true, decide_eq_true_eq, least] at inside
  exact inside.1

/-- An integer in the range of a type of a fixed width is a value of the type. -/
theorem fixed_typed (env : Declarations) (world : World) (kind : FixedInt) (value : Int)
    (inside : kind.contains value = true) : ValueHasType env world (kind.value value) (.pure (.fixed kind)) := by
  unfold FixedInt.value
  cases signed : kind.signed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨signed, ?_⟩
    rw [show ((value.toNat : Nat) : Int) = value from Int.toNat_of_nonneg (fixed_nonnegative signed inside)]
    exact inside
  · simp only [↓reduceIte]
    exact ⟨signed, inside⟩

/-- A value of an integer type of a fixed width is an `Int` in its range
where the type has a sign, and a `Nat` in its range where it has none. -/
theorem fixed_value {env : Declarations} {world : World} {value : Value} {kind : FixedInt}
    (typed : ValueHasType env world value (.pure (.fixed kind))) :
    (∃ n, value = .integer n ∧ kind.signed = true ∧ kind.contains n = true) ∨
    (∃ n : Nat, value = .natural n ∧ kind.signed = false ∧ kind.contains n = true) := by
  cases value <;> first
    | exact .inl ⟨_, rfl, typed⟩
    | exact .inr ⟨_, rfl, typed⟩
    | cases typed

def ValueHasRef (env : Indexed.Environment) (world : World) (value : Value) : Option ObjectRef → Prop
  | none => True
  | some ref => ∃ object, value = .object object ∧ RefDenotes env world ref object

def ValueHasResult (env : Declarations) (world : World) (value : Value) (result : Result) : Prop :=
  ValueHasType env world value result.type ∧ ValueHasRef env.indexed world value result.reference

def PrimitiveValueHasType (env : Indexed.Environment) (world : World) : Value → ValueType → Prop
  | .natural _, .natural | .boolean _, .boolean | .integer _, .integer | .pairInt _ _, .integerPair => True
  | .object object, .object type ref => ObjectHasType env object type ∧ RefDenotes env world ref object
  | .indexed value, .indexed application => IndexedHasType env world value application
  | _, _ => False

def PrimitiveValuesHaveTypes (env : Indexed.Environment) (world : World) : List Value → List ValueType → Prop
  | [], [] => True
  | value :: values, type :: types =>
      PrimitiveValueHasType env world value type ∧ PrimitiveValuesHaveTypes env world values types
  | _, _ => False

/-- The fresh slot an allocating call needs: its brand is unbound. Every other
call needs none. -/
def PrimitiveFresh (binding : PrimitiveBinding) (world : World) (brand : Nat) : Prop :=
  binding.allocates = true → world brand = none

abbrev Values := Nat → Option Value

def bindValue (values : Values) (symbol : Nat) (value : Value) : Values :=
  fun other => if other = symbol then some value else values other

def bindArguments : List Parameter → List Value → Option Values
  | [], [] => some (fun _ => none)
  | parameter :: parameters, value :: values => do
      let rest ← bindArguments parameters values
      pure (bindValue rest parameter.symbol value)
  | _, _ => none

def bindFields (values : Values) : List Nat → List IndexedValue → Option Values
  | [], [] => some values
  | symbol :: symbols, field :: fields => bindFields (bindValue values symbol (.indexed field)) symbols fields
  | _, _ => none

def ContextHasType (env : Declarations) (world : World) (values : Values) (ctx : Typing.Context) : Prop :=
  ∀ parameter ∈ ctx, ∃ value, values parameter.symbol = some value ∧ ValueHasResult env world value parameter.result

/-- The value of a reference operation. `NativeFast` reports no flags, so the
evaluation of Core forgets them. -/
def realValue {format : BinaryFloat.Format} (result : BinaryFloat.Local (BinaryFloat.Scalar format)) : Value :=
  .real format result.value.bits.toNat

/-- Both operands have the width `format`. The division is totalized. -/
def evalRealBinary (operator : BinaryOp) (format : BinaryFloat.Format) (left right : Nat) : Option Value :=
  let a := BinaryFloat.fromBits format left
  let b := BinaryFloat.fromBits format right
  match operator with
  | .add => some (realValue (BinaryFloat.add a b))
  | .sub => some (realValue (BinaryFloat.sub a b))
  | .mul => some (realValue (BinaryFloat.mul a b))
  | .div => some (realValue (BinaryFloat.realDiv a b))
  | .eq => some (.boolean (BinaryFloat.eqIEEE a b))
  | .ne => some (.boolean (!BinaryFloat.eqIEEE a b))
  | .lt => some (.boolean (BinaryFloat.ltIEEE a b))
  | .le => some (.boolean (BinaryFloat.leIEEE a b))
  | .gt => some (.boolean (BinaryFloat.ltIEEE b a))
  | .ge => some (.boolean (BinaryFloat.leIEEE b a))
  | .complex f => if f == format then some (.complex f a.bits.toNat b.bits.toNat) else none
  | .and | .or | .push | .item | .boundary => none

/-- Exact floor of a finite encoded rational, unbounded in both directions.
Both infinities and all NaNs map to zero. -/
def floorInt (f : BinaryFloat.Format) (bits : Nat) : Int :=
  match BinaryFloat.denote? (BinaryFloat.fromBits f bits) with
  | none => 0
  | some q => q.num / Int.ofNat q.den

def evalScalar (f : BinaryFloat.Format) : ScalarMap → Value → Option Value
  | .ofInt, .integer n => some (realValue (BinaryFloat.roundRNE f (n : Rat)))
  | .floor, .real g bits => if f == g then some (.integer (floorInt f bits)) else none
  | .abs, .real g bits =>
    if f == g then some (.real f (BinaryFloat.absolute (BinaryFloat.fromBits f bits)).bits.toNat) else none
  | .component imag, .complex g re im =>
    if f == g then some (.real f (if imag then im else re)) else none
  | _, _ => none

/-- The Lean type of the part of an `IOError` of a constructor: `Unit` for a
constructor without a part. -/
def FaultEl : IOFault → Type
  | .unexpectedEof | .invalidInteger | .outOfRange => Unit
  | .invalidUtf8 | .readFault | .writeFault | .kind => Nat
  | .os => { value : Int // FixedInt.i32.contains value = true }

/-- The value of the part of an `IOError` of a constructor. -/
def faultValue : (tag : IOFault) → FaultEl tag → Value
  | .unexpectedEof, _ | .invalidInteger, _ | .outOfRange, _ => .unit
  | .invalidUtf8, x | .readFault, x | .writeFault, x | .kind, x => .natural x
  | .os, x => FixedInt.i32.value x.val

/-- The `IOError` of a constructor with a value of its part has the type. -/
theorem fault_typed (env : Declarations) (world : World) (tag : IOFault) (x : FaultEl tag) :
    ValueHasType env world (.fault tag (faultValue tag x)) (.pure .ioError) := by
  cases tag
  case os => exact payload_typed.mp (fixed_typed env world .i32 x.val x.property)
  all_goals trivial

/-- A value of each pure type: zero, `false`, `()`, the option without a
value, the result with the value of its value type, the `IOError` of the
first constructor and the string without a byte. The payload of an option without a value reads as this
value, and so does the part of a result or of an `IOError` that the value
does not hold. A `match` reads a payload only in the arm for its constructor,
so no program observes it. -/
def Value.default : PureType → Value
  | .nat => .natural 0
  | .int => .integer 0
  | .bool => .boolean false
  | .unit => .unit
  | .pair .nat => .pairNat 0 0
  | .pair .int => .pairInt 0 0
  | .real format => .real format 0
  | .complex format => .complex format 0 0
  | .option _ => .absent
  | .vec _ => .vector []
  | .fixed kind => kind.value 0
  | .code _ => .natural 0
  | .result value _ => .success (Value.default value)
  | .ioError => .fault .unexpectedEof .unit
  | .string => .text ""

/-- Whether the byte offset `index` of a string is the start of a scalar or
the end of the string. An offset below zero or beyond the end is none of
them, and neither is an offset inside the encoding of a scalar. -/
def textBoundary (text : String) (index : Int) : Bool :=
  0 ≤ index && (⟨index.toNat⟩ : String.Pos.Raw).isValid text

def evalUnary : UnaryOp → Value → Option Value
  | .neg, .integer value => some (.integer (-value))
  | .neg, .real format bits => some (realValue (BinaryFloat.neg (BinaryFloat.fromBits format bits)))
  | .not, .boolean value => some (.boolean (!value))
  | .scalar f op, v => evalScalar f op v
  | .absent _, .unit => some .absent
  | .present, v => if v.plain then some (.present v) else none
  | .isPresent, .absent => some (.boolean false)
  | .isPresent, .present _ => some (.boolean true)
  | .payload type, .absent => some (Value.default type)
  | .payload _, .present value => some value
  | .emptyVec _, .unit => some (.vector [])
  | .length, .vector items => some (.natural items.length)
  | .literal kind value, .unit => some (kind.value value)
  | .widen _, .integer value => some (.integer value)
  | .widen _, .natural value => some (.integer (Int.ofNat value))
  | .encode _, .natural value => some (.natural value)
  | .decode _, .natural value => some (.natural value)
  | .success _, v => if v.plain then some (.success v) else none
  | .failure _, v => if v.plain then some (.failure v) else none
  | .isSuccess, .success _ => some (.boolean true)
  | .isSuccess, .failure _ => some (.boolean false)
  | .successValue _ _, .success value => some value
  | .successValue type _, .failure _ => some (Value.default type)
  | .failureValue _ _, .failure error => some error
  | .failureValue _ type, .success _ => some (Value.default type)
  | .fault tag, v => if v.plain then some (.fault tag v) else none
  | .faultTag, .fault tag _ => some (.natural tag.tag)
  | .faultPart part, .fault tag value => some (if tag == part.fault then value else Value.default part.type)
  | .text value, .unit => some (.text value)
  | .byteLength, .text value => some (.natural value.utf8ByteSize)
  | .scalarLength, .text value => some (.natural value.length)
  | _, _ => none

def evalNatBinary (operator : BinaryOp) (left right : Nat) : Option Value :=
  match operator with
  | .add => some (.natural (left + right))
  | .sub => some (.natural (left - right))
  | .mul => some (.natural (left * right))
  | .div => some (.natural (left / right))
  | .eq => some (.boolean (left == right))
  | .ne => some (.boolean (left != right))
  | .lt => some (.boolean (decide (left < right)))
  | .le => some (.boolean (decide (left ≤ right)))
  | .gt => some (.boolean (decide (left > right)))
  | .ge => some (.boolean (decide (left ≥ right)))
  | _ => none

def evalIntBinary (operator : BinaryOp) (left right : Int) : Option Value :=
  match operator with
  | .add => some (.integer (left + right))
  | .sub => some (.integer (left - right))
  | .mul => some (.integer (left * right))
  | .div => some (.integer (left / right))
  | .eq => some (.boolean (left == right))
  | .ne => some (.boolean (left != right))
  | .lt => some (.boolean (decide (left < right)))
  | .le => some (.boolean (decide (left ≤ right)))
  | .gt => some (.boolean (decide (left > right)))
  | .ge => some (.boolean (decide (left ≥ right)))
  | _ => none

def evalBinary (operator : BinaryOp) : Value → Value → Option Value
  | .finiteTag l x, .finiteTag r y =>
    if l != r then none else match operator with
      | .eq => some (.boolean (x == y)) | .ne => some (.boolean (x != y)) | _ => none
  | .natural left, .natural right => evalNatBinary operator left right
  | .integer left, .integer right => evalIntBinary operator left right
  | .integer left, .natural right => if operator == .div then some (.integer (left / Int.ofNat right)) else none
  | .natural left, .integer right => if operator == .div then some (.integer (Int.ofNat left / right)) else none
  | .boolean left, .boolean right => match operator with
    | .and => some (.boolean (left && right)) | .or => some (.boolean (left || right))
    | .eq => some (.boolean (left == right)) | .ne => some (.boolean (left != right)) | _ => none
  | .unit, .unit => match operator with
    | .eq => some (.boolean true) | .ne => some (.boolean false) | _ => none
  | .real format left, .real other right =>
    if format == other then evalRealBinary operator format left right else none
  | .vector items, .integer right => match operator with
    | .push => some (.vector (items ++ [right]))
    | .item => some (if right < 0 then .absent else match items[right.toNat]? with
        | some value => .present (.integer value)
        | none => .absent)
    | _ => none
  | .text left, .text right => match operator with
    | .eq => some (.boolean (left == right)) | .ne => some (.boolean (left != right)) | _ => none
  | .text left, .integer right => match operator with
    | .boundary => some (.boolean (textBoundary left right))
    | _ => none
  | _, _ => none

/-- The logical evaluator of the closed registry: the registry entry's, on the
values of `IndexedPrimitiveValues`. -/
def evalPrimitive (env : Indexed.Environment) (binding : PrimitiveBinding) (values : List Value) : Option Value :=
  binding.contract.eval env values

/-- The erased evaluator of the closed registry: the registry entry's, on the
actual runtime structures linked into generated programs. -/
def evalRuntimePrimitive (binding : PrimitiveBinding) (values : List PrimitiveRuntimeValue) :
    Option PrimitiveRuntimeValue :=
  binding.contract.evalRuntime values

def evalPair : PairElem → Value → Value → Option Value
  | .nat, .natural first, .natural second => some (.pairNat first second)
  | .int, .integer first, .integer second => some (.pairInt first second)
  | _, _, _ => none

def readFiniteTags (values : Values) : List Nat → List FiniteSort → Option (List String)
  | [], [] => some []
  | symbol :: rest, sort :: sorts => do
    let .finiteTag actual tag ← values symbol | none
    guard (actual == sort)
    return tag :: (← readFiniteTags values rest sorts)
  | _, _ => none

def evalFiniteLookup (env : Indexed.Environment) (values : Values) (site : FiniteLookup)
    (symbols : List Nat) : Option Value := do
  let plan ← site.plan? env
  let key ← readFiniteTags values symbols site.inputs
  return .finiteTag site.output (← plan.atKey key)

def evalProject : PairElem → Bool → Value → Option Value
  | .nat, first, .pairNat left right => some (.natural (if first then left else right))
  | .int, first, .pairInt left right => some (.integer (if first then left else right))
  | _, _, _ => none

/-- Bind the values that a jump carries, on top of the enclosing scope. The
first parameter is the innermost binding, as in the typing context. -/
def bindParameters (values : Values) : List Parameter → List Value → Option Values
  | [], [] => some values
  | parameter :: parameters, value :: rest => do
      pure (bindValue (← bindParameters values parameters rest) parameter.symbol value)
  | _, _ => none

/-- How a piece of control flow ends: a jump to a label with its values. -/
structure Exit where
  label : Nat
  values : List Value
  deriving Repr, Inhabited

/-- Run a loop body until it jumps elsewhere. `fuel` bounds the iterations of
this observation; a checked rank bounds those of the loop. -/
def iterate (step : Values → Option Exit) (label : Nat) (parameters : List Parameter) (values : Values) :
    Nat → List Value → Option Exit
  | 0, _ => none
  | fuel + 1, state => do
      let exit ← step (← bindParameters values parameters state)
      if exit.label = label then iterate step label parameters values fuel exit.values else some exit

/-- Control flow over a given evaluator of terms. A jump ends the innermost
piece that declares its label. -/
def execFlow (term : Values → Term → Option Value) : Nat → Values → Flow → Option Exit
  | 0, _, _ => none
  | fuel + 1, values, flow => match flow with
    | .jump label arguments => do return ⟨label, ← arguments.mapM (term values)⟩
    | .branch condition yes no => do
        let .boolean choice ← term values condition | none
        execFlow term fuel values (if choice then yes else no)
    | .letE symbol value body => do
        execFlow term fuel (bindValue values symbol (← term values value)) body
    | .join label parameters body rest => do
        let exit ← execFlow term fuel values rest
        if exit.label = label then execFlow term fuel (← bindParameters values parameters exit.values) body
        else some exit
    | .loop label parameters initial _ body => do
        iterate (fun values => execFlow term fuel values body) label parameters values fuel
          (← initial.mapM (term values))

/-- A finite-depth observation of the exact Core. Result annotations and call
substitutions do not choose operational behavior. Fuel bounds the semantic
test, not the source language or the native program. -/
def eval (module : Module) : Nat → Values → Term → Option Value
  | 0, _, _ => none
  | fuel + 1, values, term => match term with
    | .finiteLookup site symbols => evalFiniteLookup module.declarations.indexed values site symbols
    | .finiteTag id t => some (.finiteTag id t)
    | .natural value => some (.natural value)
    | .integer value => some (.integer value)
    | .boolean value => some (.boolean value)
    | .unit => some .unit
    | .real format bits => some (.real format bits)
    | .variable symbol _ => values symbol
    | .unary operator operand _ => do evalUnary operator (← eval module fuel values operand)
    | .binary operator left right _ => do
        evalBinary operator (← eval module fuel values left) (← eval module fuel values right)
    | .pair element first second => do
        evalPair element (← eval module fuel values first) (← eval module fuel values second)
    | .project element first value => do evalProject element first (← eval module fuel values value)
    | .natToInt value => do
        let .natural value ← eval module fuel values value | none
        pure (.integer (Int.ofNat value))
    | .ascribe _ value | .scope value => eval module fuel values value
    | .primitive id arguments _ => do
        let binding ← module.declarations.primitive? id
        evalPrimitive module.declarations.indexed binding (← arguments.mapM (eval module fuel values))
    | .call id arguments _ _ => do
        let function ← module.functions.find? fun function => function.id == id
        let arguments ← arguments.mapM (eval module fuel values)
        let activation ← bindArguments function.parameters arguments
        eval module fuel activation function.body
    | .branch condition yes no _ => do
        let .boolean choice ← eval module fuel values condition | none
        eval module fuel values (if choice then yes else no)
    | .pack _ witness fields => do
        let .object witness ← eval module fuel values witness | none
        let fields ← fields.mapM fun field => do
          let .indexed value ← eval module fuel values field | none
          pure value
        pure (.package witness fields)
    | .unpack witnessSymbol fieldSymbols package body => do
        let .package witness fields ← eval module fuel values package | none
        let opened ← bindFields (bindValue values witnessSymbol (.object witness)) fieldSymbols fields
        eval module fuel opened body
    | .letE symbol value body => do
        let value ← eval module fuel values value
        eval module fuel (bindValue values symbol value) body
    | .region label parameters flow body => do
        let exit ← execFlow (eval module fuel) fuel values flow
        guard (exit.label = label)
        eval module fuel (← bindParameters values parameters exit.values) body

end VastitasKernel.Indexed.Core.Semantics
