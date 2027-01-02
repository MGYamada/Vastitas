import VastitasKernel.BinaryFloat
import VastitasKernel.IndexedSmoothContracts
import VastitasKernel.FiniteSort
import VastitasKernel.PrimitiveRuntime
import VastitasKernel.IOFault

set_option autoImplicit false

/-! The values of the closed primitive registry (#622).

The logical values the Core semantics computes (`Value`), the erased runtime
values of a program (`PrimitiveRuntimeValue`), the erasure between
them and the value builders of the variadic primitives live here so that each
registry entry can carry its own evaluators. They are the definitions of
`IndexedSemantics`, moved as they were; that module keeps the typing of values
against worlds and the term evaluator. Implementation IDs are logical tags
erased before native execution; they are not dispatch keys or runtime equality
tests. Other value shapes are not registry operands; the erased values are not
a dynamic fallback for unsupported indexed families. -/
namespace VastitasKernel.Indexed.Core.Semantics

structure Object where
  implementation : DeclId
  descriptor : IndexedRuntime.Object
  deriving Repr, DecidableEq

def globalObject (env : Indexed.Environment) (id : DeclId) : Option Object := do
  let implementation ← (Indexed.lookup env id).bind Declaration.objectImplementation?
  pure ⟨implementation, IndexedRuntime.baseObject⟩

structure Point where
  target : Object
  source : Object
  deriving Repr, DecidableEq

def Point.erase (point : Point) : IndexedRuntime.Point :=
  ⟨point.target.descriptor, point.source.descriptor⟩

structure Morphism where
  source : Object
  target : Object
  deriving Repr, DecidableEq

def Morphism.erase (map : Morphism) : IndexedRuntime.Morphism :=
  ⟨map.source.descriptor, map.target.descriptor⟩

inductive IndexedValue where
  | token
  | point (value : Point)
  | morphism (value : Morphism)
  /-- A morphism over a base between presented objects: its exact pullback map. -/
  | relative (value : AlgebraRuntime.Map)
  /-- A smooth map between smooth objects: the program that checked Core builds. -/
  | smooth (value : SmoothRuntime.Program)
  /-- A vector or covector at a point of a smooth object, or the failure value
  `none`. The variance is the variance of its family. -/
  | fiber (variance : Variance) (value : SmoothRuntime.FiberValue)
  /-- The saved forward values of a smooth program at a point. -/
  | tape (value : SmoothRuntime.Tape)
  /-- The coordinates of a vector or covector in a frame, with its basepoint,
  or the failure value `none` (Stage 4). The variance is the variance of its
  family. Its runtime value is a fiber, but it is a separate logical value: a
  fiber never has a frame type. -/
  | frameArray (variance : Variance) (value : SmoothRuntime.FiberValue)
  /-- The matrix of a linear map between tangent fibers in two frames, with
  both basepoints, or the failure value `none` (Stage 4). -/
  | frameMatrix (value : FrameRuntime.FrameMatrixValue)
  deriving Repr, DecidableEq

inductive Value where
  | finiteTag (carrier : FiniteSort) (tag : String)
  | natural (value : Nat)
  | integer (value : Int)
  | boolean (value : Bool)
  | unit
  | pairNat (first second : Nat)
  | pairInt (first second : Int)
  /-- The bits of a represented real scalar. -/
  | real (format : BinaryFloat.Format) (bits : Nat)
  | complex (format : BinaryFloat.Format) (re im : Nat)
  /-- An option without a value. -/
  | absent
  /-- An option with its value. -/
  | present (value : Value)
  /-- A vector of integers, by its items in order. -/
  | vector (items : List Int)
  /-- A result with its value. -/
  | success (value : Value)
  /-- A result with its error. -/
  | failure (error : Value)
  /-- An `IOError` of a constructor with its part. A constructor without a
  part holds `()`. -/
  | fault (tag : VastitasKernel.IOFault) (part : Value)
  /-- A string. -/
  | text (value : String)
  | object (value : Object)
  | indexed (value : IndexedValue)
  | package (witness : Object) (fields : List IndexedValue)
  deriving Repr, DecidableEq

/-- A value that an option or a result holds: a value of a pure type. An object, a value
of an indexed family and a package are none. -/
def Value.plain : Value → Bool
  | .object _ | .indexed _ | .package .. => false
  | _ => true

def Value.integer? : Value → Option Int
  | .integer value => some value
  | _ => none

def intPointValue (values : List Value) : Option Value := do
  let coordinates ← values.mapM Value.integer?
  pure (.indexed (.relative (AlgebraRuntime.Map.intPoint coordinates)))

def smoothPointValue (values : List Value) : Option Value := do
  let coordinates ← values.mapM Value.integer?
  pure (.indexed (.smooth (SmoothRuntime.intPoint coordinates)))

/-- A fiber of `family` at `point` from integer components. Its variance is
the declared variance of `family`. -/
def fiberVectorValue (env : Indexed.Environment) (family : DeclId) (point : SmoothRuntime.Program)
    (values : List Value) : Option Value := do
  let variance ← fiberVariance? env family
  let components ← values.mapM Value.integer?
  pure (.indexed (.fiber variance (SmoothRuntime.vector point components)))

/-- The runtime value of a field. A `token` has none. -/
def eraseField : IndexedValue → Option PackageField
  | .token => none
  | .relative map => some (.relative map)
  | .point point => some (.point point.erase)
  | .morphism map => some (.morphism map.erase)
  | .smooth program => some (.smooth program)
  | .fiber _ value | .frameArray _ value => some (.fiber value)
  | .tape tape => some (.tape tape)
  | .frameMatrix value => some (.frameMatrix value)

def erasePrimitiveValue : Value → Option PrimitiveRuntimeValue
  | .natural value => some (.natural value)
  | .boolean value => some (.boolean value)
  | .integer value => some (.integer value)
  | .pairInt first second => some (.pairInt first second)
  | .indexed (.relative map) => some (.relative map)
  | .object object => some (.object object.descriptor)
  | .indexed (.point point) => some (.point point.erase)
  | .indexed (.morphism map) => some (.morphism map.erase)
  | .indexed (.smooth program) => some (.smooth program)
  | .indexed (.fiber _ value) => some (.fiber value)
  | .indexed (.tape tape) => some (.tape tape)
  | .indexed (.frameArray _ value) => some (.fiber value)
  | .indexed (.frameMatrix value) => some (.frameMatrix value)
  | .package witness fields => (fields.mapM eraseField).map (.package witness.descriptor)
  | _ => none

/-- A field erases as the same value outside a package. -/
theorem erase_field (value : IndexedValue) :
    erasePrimitiveValue (.indexed value) = (eraseField value).map (·.value) := by
  cases value <;> rfl

/-- A Core value of an indexed family with the given runtime value. -/
def PackageField.represent : PackageField → IndexedValue
  | .point ⟨target, source⟩ => .point ⟨⟨default, target⟩, ⟨default, source⟩⟩
  | .morphism ⟨source, target⟩ => .morphism ⟨⟨default, source⟩, ⟨default, target⟩⟩
  | .relative map => .relative map
  | .smooth program => .smooth program
  | .fiber value => .fiber .tangent value
  | .tape saved => .tape saved
  | .frameMatrix value => .frameMatrix value

@[simp] theorem PackageField.erase_represent (field : PackageField) :
    eraseField field.represent = some field := by
  cases field <;> rfl

/-- A Core value with the given runtime value. It stands for every Core value
that erases to it: the LLVM model keeps no implementation ID and no variance. -/
def PrimitiveRuntimeValue.represent : PrimitiveRuntimeValue → Value
  | .natural value => .natural value
  | .boolean value => .boolean value
  | .integer value => .integer value
  | .pairInt first second => .pairInt first second
  | .object value => .object ⟨default, value⟩
  | .point ⟨target, source⟩ => .indexed (.point ⟨⟨default, target⟩, ⟨default, source⟩⟩)
  | .morphism ⟨source, target⟩ => .indexed (.morphism ⟨⟨default, source⟩, ⟨default, target⟩⟩)
  | .relative map => .indexed (.relative map)
  | .smooth program => .indexed (.smooth program)
  | .fiber value => .indexed (.fiber .tangent value)
  | .tape saved => .indexed (.tape saved)
  | .frameMatrix value => .indexed (.frameMatrix value)
  | .package witness fields => .package ⟨default, witness⟩ (fields.map (·.represent))

@[simp] theorem PrimitiveRuntimeValue.erase_represent (value : PrimitiveRuntimeValue) :
    erasePrimitiveValue value.represent = some value := by
  cases value with
  | package witness fields =>
    have fields_back : (fields.map (·.represent)).mapM eraseField = some fields := by
      induction fields with
      | nil => rfl
      | cons field fields ih => simp [List.mapM_cons, ih]
    simp [PrimitiveRuntimeValue.represent, erasePrimitiveValue, fields_back]
  | _ => rfl

end VastitasKernel.Indexed.Core.Semantics
