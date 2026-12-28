import VastitasKernel.IndexedRuntime
import VastitasKernel.SpectralRuntime

set_option autoImplicit false

/-! Primitive calls of native programs (#1018). An executable that LLVM builds
links this module, the runtime modules it imports and the Lean runtime as one
foreign library. A `PrimitiveCall` is what remains of a checked
`PrimitiveBinding` after erasure: the operation and its exact data, without
declaration IDs. `PrimitiveBinding.erasedCall?` selects it, and its `run` is
the `evalRuntime` of the registry entry.

Like the other runtime modules, this one imports no compiler, oracle or
mathlib module: a linked program initializes every module that it imports. -/
namespace VastitasKernel.Indexed.Core.Semantics

/-- A field of an existential package: a value of an indexed family. -/
inductive PackageField where
  | point (value : IndexedRuntime.Point)
  | morphism (value : IndexedRuntime.Morphism)
  | relative (value : AlgebraRuntime.Map)
  | smooth (value : SmoothRuntime.Program)
  | fiber (value : SmoothRuntime.FiberValue)
  | tape (value : SmoothRuntime.Tape)
  | frameMatrix (value : FrameRuntime.FrameMatrixValue)
  deriving Repr, DecidableEq

/-- The closed registry's erased operands/results use the actual runtime
structures linked into generated programs. Other value shapes are not registry
operands; this is not a dynamic fallback for unsupported indexed families. No
registry entry takes a `package`: only `PrimitiveCall.pack` and the two calls
that open a package do. -/
inductive PrimitiveRuntimeValue where
  | natural (value : Nat)
  | object (value : IndexedRuntime.Object)
  | point (value : IndexedRuntime.Point)
  | morphism (value : IndexedRuntime.Morphism)
  | relative (value : AlgebraRuntime.Map)
  | smooth (value : SmoothRuntime.Program)
  | fiber (value : SmoothRuntime.FiberValue)
  | tape (value : SmoothRuntime.Tape)
  | frameMatrix (value : FrameRuntime.FrameMatrixValue)
  | boolean (value : Bool)
  | integer (value : Int)
  | pairInt (first second : Int)
  | package (witness : IndexedRuntime.Object) (fields : List PackageField)
  deriving Repr, DecidableEq

/-- A field as a value of its own. -/
def PackageField.value : PackageField → PrimitiveRuntimeValue
  | .point value => .point value
  | .morphism value => .morphism value
  | .relative value => .relative value
  | .smooth value => .smooth value
  | .fiber value => .fiber value
  | .tape value => .tape value
  | .frameMatrix value => .frameMatrix value

/-- Only a value of an indexed family can be a field. -/
def PrimitiveRuntimeValue.field? : PrimitiveRuntimeValue → Option PackageField
  | .point value => some (.point value)
  | .morphism value => some (.morphism value)
  | .relative value => some (.relative value)
  | .smooth value => some (.smooth value)
  | .fiber value => some (.fiber value)
  | .tape value => some (.tape value)
  | .frameMatrix value => some (.frameMatrix value)
  | _ => none

theorem PackageField.field_value (field : PackageField) : field.value.field? = some field := by
  cases field <;> rfl

def PrimitiveRuntimeValue.integer? : PrimitiveRuntimeValue → Option Int
  | .integer value => some value
  | _ => none

def intPointRuntime (values : List PrimitiveRuntimeValue) : Option PrimitiveRuntimeValue := do
  let coordinates ← values.mapM PrimitiveRuntimeValue.integer?
  pure (.relative (AlgebraRuntime.Map.intPoint coordinates))

def smoothPointRuntime (values : List PrimitiveRuntimeValue) : Option PrimitiveRuntimeValue := do
  let coordinates ← values.mapM PrimitiveRuntimeValue.integer?
  pure (.smooth (SmoothRuntime.intPoint coordinates))

def fiberVectorRuntime (point : SmoothRuntime.Program) (values : List PrimitiveRuntimeValue) :
    Option PrimitiveRuntimeValue := do
  let components ← values.mapM PrimitiveRuntimeValue.integer?
  pure (.fiber (SmoothRuntime.vector point components))

/-- One erased primitive operation with its exact data. -/
inductive PrimitiveCall where
  | descriptor | baseObject | origin | identity | dimension | compose | apply
  | relativeMap (map : AlgebraRuntime.Map)
  | relativeCompose | relativeView | relativeEqual | relativePair | relativeIntPoint
  | relativeCoefficient (coordinate : Nat) (monomial : AlgebraRuntime.Monomial)
  | smoothMap (map : AlgebraRuntime.Map)
  | smoothCompose | smoothEqual | smoothIntPoint | smoothComposite | smoothApply
  | fiberVector | fiberAt | fiberEqual | fiberPairing
  | fiberComponent (coordinate : Nat)
  | pullback (mode : SmoothRuntime.PullbackMode)
  | differential | linearize | backward
  /-- `flat` with a Gram matrix, or `sharp` with its certified inverse. -/
  | transform (matrix : SmoothRuntime.Matrix)
  /-- The closed form of a transition average on the chart of its branch. -/
  | averageAt (localize numerator denominator : AlgebraRuntime.Poly)
  /-- The coordinates of a vector or covector in a frame, and back. `matrix` is
  the one matrix of the frame that the variance reads. -/
  | frameEncode (covector : Bool) (matrix : List (List AlgebraRuntime.Poly))
  | frameDecode (covector : Bool) (matrix : List (List AlgebraRuntime.Poly))
  /-- A tangent map, or a change of frames, from the frame with matrix `source`
  to the frame with inverse `target`. -/
  | frameMatrix (source target : List (List AlgebraRuntime.Poly))
  | frameTransition (source target : List (List AlgebraRuntime.Poly))
  | frameApply | frameCoapply | frameCompose
  | frameEntry (row column : Nat)
  /-- Equality of two arrays, or of two maps. -/
  | frameEqual
  /-- The module action of `element` on the endomorphism `rows`. -/
  | annihilates (rows : List (List AlgebraRuntime.Poly)) (element : AlgebraRuntime.Poly)
  | actionEntry (rows : List (List AlgebraRuntime.Poly)) (element : AlgebraRuntime.Poly) (row column : Nat)
  /-- The observations of a spectral branch. -/
  | onBranch (localize characteristic : AlgebraRuntime.Poly)
  | branchDifferential (localize characteristic : AlgebraRuntime.Poly)
  | branchProjector (localize characteristic : AlgebraRuntime.Poly)
      (adjugate : List (List AlgebraRuntime.Poly)) (row column : Nat)
  /-- One step of a compiled reverse pass, with the Jacobian table of its map. -/
  | jacobianStep (outputs : Nat) (jacobian : List (List AlgebraRuntime.Poly))
  /-- Build a package from its witness and fields, and read each back. A field
  is read next to the opened witness, which its type names. -/
  | pack | packageWitness
  | packageField (index : Nat)
  deriving Repr, DecidableEq

/-- A rational result as its numerator and denominator. -/
@[simp] def PrimitiveRuntimeValue.ofFraction (value : Int × Int) : PrimitiveRuntimeValue := .pairInt value.1 value.2

/-- Apply the operation to erased operands. Other operand lists have no value. -/
def PrimitiveCall.run : PrimitiveCall → List PrimitiveRuntimeValue → Option PrimitiveRuntimeValue
  | .descriptor, [.natural size] => some (.object (IndexedRuntime.descriptor size))
  | .baseObject, [] => some (.object IndexedRuntime.baseObject)
  | .origin, [.object object] => some (.point (IndexedRuntime.origin object IndexedRuntime.baseObject))
  | .identity, [.object object] => some (.morphism (IndexedRuntime.identity object))
  | .dimension, [.object object] => some (.natural object.dimension)
  | .compose, [.morphism after, .morphism before] => some (.morphism (IndexedRuntime.compose after before))
  | .apply, [.morphism map, .point point] => some (.point (IndexedRuntime.apply map point))
  | .relativeMap map, [] => some (.relative map)
  | .relativeCompose, [.relative after, .relative before] =>
    some (.relative (AlgebraRuntime.Map.compose after before))
  | .relativeView, [.relative map] => some (.relative map)
  | .relativeEqual, [.relative left, .relative right] => some (.boolean (AlgebraRuntime.Map.same left right))
  | .relativePair, [.relative left, .relative right] => some (.relative (AlgebraRuntime.Map.pair left right))
  | .relativeIntPoint, values => intPointRuntime values
  | .relativeCoefficient coordinate monomial, [.relative map] => some (.ofFraction (map.coefficient coordinate monomial))
  | .smoothMap map, [] => some (.smooth (.primitive map))
  | .smoothCompose, [.smooth after, .smooth before] => some (.smooth (.compose after before))
  | .smoothEqual, [.smooth left, .smooth right] => some (.boolean (SmoothRuntime.same left right))
  | .smoothIntPoint, values => smoothPointRuntime values
  | .smoothComposite, [.smooth program] => some (.smooth (SmoothRuntime.composite program))
  | .smoothApply, [.smooth map, .smooth point] => some (.smooth (SmoothRuntime.applyPoint map point))
  | .fiberVector, .smooth point :: components => fiberVectorRuntime point components
  | .fiberAt, [.fiber value, .smooth point] => some (.boolean (SmoothRuntime.fiberAt value point))
  | .fiberEqual, [.fiber left, .fiber right] => some (.boolean (SmoothRuntime.fiberEqual left right))
  | .fiberPairing, [.fiber covector, .fiber vector] => some (.ofFraction (SmoothRuntime.pairing covector vector))
  | .fiberComponent coordinate, [.fiber value] => some (.ofFraction (SmoothRuntime.component value coordinate))
  | .pullback mode, [.smooth map, .smooth point, .fiber seed] =>
    some (.fiber (SmoothRuntime.pullback mode map point seed))
  | .differential, [.smooth function, .smooth point] => some (.fiber (SmoothRuntime.differential function point))
  | .linearize, [.smooth map, .smooth point] => some (.tape (SmoothRuntime.linearize map point))
  | .backward, [.tape record, .fiber seed] => some (.fiber (SmoothRuntime.backward record seed))
  | .transform matrix, [.fiber value] => some (.fiber (SmoothRuntime.transform matrix value))
  | .averageAt localize numerator denominator, [.smooth point] =>
    some (.ofFraction (SpectralRuntime.averageAt localize numerator denominator point))
  | .frameEncode covector matrix, [.fiber value] =>
    some (.fiber (if covector then FrameRuntime.encodeCotangent matrix value
      else FrameRuntime.encodeTangent matrix value))
  | .frameDecode covector matrix, [.fiber value] =>
    some (.fiber (if covector then FrameRuntime.decodeCotangent matrix value
      else FrameRuntime.decodeTangent matrix value))
  | .frameMatrix source target, [.smooth map, .smooth point] =>
    some (.frameMatrix (FrameRuntime.frameMatrix map point source target))
  | .frameTransition source target, [.smooth point] =>
    some (.frameMatrix (FrameRuntime.transition point source target))
  | .frameApply, [.frameMatrix matrix, .fiber value] => some (.fiber (FrameRuntime.apply matrix value))
  | .frameCoapply, [.frameMatrix matrix, .fiber value] => some (.fiber (FrameRuntime.coapply matrix value))
  | .frameCompose, [.frameMatrix after, .frameMatrix before] =>
    some (.frameMatrix (FrameRuntime.compose after before))
  | .frameEntry row column, [.frameMatrix matrix] => some (.ofFraction (FrameRuntime.entry matrix row column))
  | .frameEqual, [.fiber left, .fiber right] => some (.boolean (SmoothRuntime.fiberEqual left right))
  | .frameEqual, [.frameMatrix left, .frameMatrix right] => some (.boolean (FrameRuntime.matrixEqual left right))
  | .annihilates rows element, [.smooth point] => some (.boolean (SpectralRuntime.annihilates rows element point))
  | .actionEntry rows element row column, [.smooth point] =>
    some (.ofFraction (SpectralRuntime.actionEntry rows element point row column))
  | .onBranch localize characteristic, [.smooth point, .smooth value] =>
    some (.boolean (SpectralRuntime.onBranch localize characteristic point value))
  | .branchDifferential localize characteristic, [.smooth point, .smooth value] =>
    some (.fiber (SpectralRuntime.branchDifferential localize characteristic point value))
  | .branchProjector localize characteristic adjugate row column, [.smooth point, .smooth value] =>
    some (.ofFraction (SpectralRuntime.projectorEntry localize characteristic adjugate point value row column))
  | .jacobianStep outputs jacobian, [.smooth input, .smooth output, .fiber seed] =>
    some (.fiber (SmoothRuntime.jacobianStep outputs jacobian input output seed))
  | .pack, .object witness :: fields => (fields.mapM PrimitiveRuntimeValue.field?).map (.package witness)
  | .packageWitness, [.package witness _] => some (.object witness)
  | .packageField index, [.package _ fields, .object _] => (fields[index]?).map (·.value)
  | _, _ => none

/-! ### The constant of a call in a module

The emitted module holds each call as one text of decimal integers: the tag of
the operation, then its data. A list starts with its length, and a rational
number is its numerator and its denominator. The compiler emits a text only
after it has read the same call back from it (`LLVM.ExactFlow.Code.valid`). -/

namespace PrimitiveCall

private abbrev Writer (α : Type) := α → List Int
private abbrev Reader := StateT (List Int) Option

private def writeNat : Writer Nat := fun n => [Int.ofNat n]
private def writeRat : Writer Rat := fun q => [q.num, Int.ofNat q.den]
private def writeList {α : Type} (item : Writer α) : Writer (List α) :=
  fun items => Int.ofNat items.length :: items.flatMap item

private def readInt : Reader Int := do
  let next :: rest ← get | none
  set rest
  return next

private def readNat : Reader Nat := do
  match ← readInt with
  | .ofNat n => return n
  | .negSucc _ => none

private def readRat : Reader Rat := do
  let numerator ← readInt
  let denominator ← readNat
  return mkRat numerator denominator

/-- The length cannot exceed the integers that are left, so a corrupt length
allocates nothing. Every item takes at least one integer. -/
private def readList {α : Type} (item : Reader α) : Reader (List α) := do
  let length ← readNat
  guard (length ≤ (← get).length)
  (List.replicate length ()).mapM fun _ => item

private def writePoly : Writer AlgebraRuntime.Poly :=
  writeList fun term => writeList writeNat term.monomial ++ writeRat term.coefficient
private def readPoly : Reader AlgebraRuntime.Poly :=
  readList do return ⟨← readList readNat, ← readRat⟩

private def writeMap : Writer AlgebraRuntime.Map := fun map =>
  writeNat map.arity ++ writeList writePoly map.basis ++ writeList writePoly map.images
private def readMap : Reader AlgebraRuntime.Map :=
  return ⟨← readNat, ← readList readPoly, ← readList readPoly⟩

private def writeRows : Writer (List (List AlgebraRuntime.Poly)) := writeList (writeList writePoly)
private def readRows : Reader (List (List AlgebraRuntime.Poly)) := readList (readList readPoly)

private def codes : PrimitiveCall → List Int
  | .descriptor => [0]
  | .baseObject => [1]
  | .origin => [2]
  | .identity => [3]
  | .dimension => [4]
  | .compose => [5]
  | .apply => [6]
  | .relativeMap map => 7 :: writeMap map
  | .relativeCompose => [8]
  | .relativeView => [9]
  | .relativeEqual => [10]
  | .relativePair => [11]
  | .relativeIntPoint => [12]
  | .relativeCoefficient coordinate monomial => 13 :: writeNat coordinate ++ writeList writeNat monomial
  | .smoothMap map => 14 :: writeMap map
  | .smoothCompose => [15]
  | .smoothEqual => [16]
  | .smoothIntPoint => [17]
  | .smoothComposite => [18]
  | .smoothApply => [19]
  | .fiberVector => [20]
  | .fiberAt => [21]
  | .fiberEqual => [22]
  | .fiberPairing => [23]
  | .fiberComponent coordinate => 24 :: writeNat coordinate
  | .pullback .saved => [25]
  | .pullback .recomputed => [26]
  | .differential => [27]
  | .linearize => [28]
  | .backward => [29]
  | .transform matrix => 30 :: writeList (writeList writeRat) matrix
  | .averageAt localize numerator denominator =>
    31 :: writePoly localize ++ writePoly numerator ++ writePoly denominator
  | .frameEncode covector matrix => (if covector then 33 else 32) :: writeRows matrix
  | .frameDecode covector matrix => (if covector then 35 else 34) :: writeRows matrix
  | .frameMatrix source target => 36 :: writeRows source ++ writeRows target
  | .frameTransition source target => 37 :: writeRows source ++ writeRows target
  | .frameApply => [38]
  | .frameCoapply => [39]
  | .frameCompose => [40]
  | .frameEntry row column => 41 :: writeNat row ++ writeNat column
  | .frameEqual => [42]
  | .annihilates rows element => 43 :: writeRows rows ++ writePoly element
  | .actionEntry rows element row column =>
    44 :: writeRows rows ++ writePoly element ++ writeNat row ++ writeNat column
  | .onBranch localize characteristic => 45 :: writePoly localize ++ writePoly characteristic
  | .branchDifferential localize characteristic => 46 :: writePoly localize ++ writePoly characteristic
  | .branchProjector localize characteristic adjugate row column =>
    47 :: writePoly localize ++ writePoly characteristic ++ writeRows adjugate ++ writeNat row ++ writeNat column
  | .jacobianStep outputs jacobian => 48 :: writeNat outputs ++ writeRows jacobian
  | .pack => [49]
  | .packageWitness => [50]
  | .packageField index => 51 :: writeNat index

private def readCall : Reader PrimitiveCall := do
  match ← readNat with
  | 0 => return .descriptor
  | 1 => return .baseObject
  | 2 => return .origin
  | 3 => return .identity
  | 4 => return .dimension
  | 5 => return .compose
  | 6 => return .apply
  | 7 => return .relativeMap (← readMap)
  | 8 => return .relativeCompose
  | 9 => return .relativeView
  | 10 => return .relativeEqual
  | 11 => return .relativePair
  | 12 => return .relativeIntPoint
  | 13 => return .relativeCoefficient (← readNat) (← readList readNat)
  | 14 => return .smoothMap (← readMap)
  | 15 => return .smoothCompose
  | 16 => return .smoothEqual
  | 17 => return .smoothIntPoint
  | 18 => return .smoothComposite
  | 19 => return .smoothApply
  | 20 => return .fiberVector
  | 21 => return .fiberAt
  | 22 => return .fiberEqual
  | 23 => return .fiberPairing
  | 24 => return .fiberComponent (← readNat)
  | 25 => return .pullback .saved
  | 26 => return .pullback .recomputed
  | 27 => return .differential
  | 28 => return .linearize
  | 29 => return .backward
  | 30 => return .transform (← readList (readList readRat))
  | 31 => return .averageAt (← readPoly) (← readPoly) (← readPoly)
  | 32 => return .frameEncode false (← readRows)
  | 33 => return .frameEncode true (← readRows)
  | 34 => return .frameDecode false (← readRows)
  | 35 => return .frameDecode true (← readRows)
  | 36 => return .frameMatrix (← readRows) (← readRows)
  | 37 => return .frameTransition (← readRows) (← readRows)
  | 38 => return .frameApply
  | 39 => return .frameCoapply
  | 40 => return .frameCompose
  | 41 => return .frameEntry (← readNat) (← readNat)
  | 42 => return .frameEqual
  | 43 => return .annihilates (← readRows) (← readPoly)
  | 44 => return .actionEntry (← readRows) (← readPoly) (← readNat) (← readNat)
  | 45 => return .onBranch (← readPoly) (← readPoly)
  | 46 => return .branchDifferential (← readPoly) (← readPoly)
  | 47 => return .branchProjector (← readPoly) (← readPoly) (← readRows) (← readNat) (← readNat)
  | 48 => return .jacobianStep (← readNat) (← readRows)
  | 49 => return .pack
  | 50 => return .packageWitness
  | 51 => return .packageField (← readNat)
  | _ => none

/-- The text of a call. -/
def encode (call : PrimitiveCall) : String := String.intercalate " " (call.codes.map toString)

/-- Read the whole text as one call. -/
def decode (text : String) : Option PrimitiveCall := do
  let (call, []) ← readCall.run (← (text.splitOn " ").mapM String.toInt?) | none
  return call

end PrimitiveCall

/-! ### The functions that the generated primitive adapter calls

A failure is a value outside the result type, on which the adapter stops the
program. The checked model has a value for every call that it emits. -/

@[export vastitas_primitive_operand_nat]
def nativeNatural (value : Nat) : PrimitiveRuntimeValue := .natural value

@[export vastitas_primitive_operand_int]
def nativeInteger (value : Int) : PrimitiveRuntimeValue := .integer value

@[export vastitas_primitive_operand_push]
def nativePush (value : PrimitiveRuntimeValue) (rest : List PrimitiveRuntimeValue) :
    List PrimitiveRuntimeValue := value :: rest

/-- Decode the constant of the module and apply its call. The adapter pushes the
operands from the first one on, so the last one is the head of `reversed`. -/
@[export vastitas_primitive_run]
def nativeRun (text : String) (reversed : List PrimitiveRuntimeValue) : Option PrimitiveRuntimeValue := do
  (← PrimitiveCall.decode text).run reversed.reverse

@[export vastitas_primitive_result_bool]
def nativeBoolean : Option PrimitiveRuntimeValue → UInt32
  | some (.boolean value) => if value then 1 else 0
  | _ => 2

@[export vastitas_primitive_result_nat]
def nativeNaturalResult : Option PrimitiveRuntimeValue → Option Nat
  | some (.natural value) => some value
  | _ => none

@[export vastitas_primitive_result_pair]
def nativePairResult : Option PrimitiveRuntimeValue → Option (Int × Int)
  | some (.pairInt first second) => some (first, second)
  | _ => none

/-- A result that stays boxed for later calls. -/
@[export vastitas_primitive_result_indexed]
def nativeIndexedResult : Option PrimitiveRuntimeValue → Option PrimitiveRuntimeValue
  | some (.natural _) | some (.boolean _) | some (.integer _) | some (.pairInt _ _) => none
  | value => value

end VastitasKernel.Indexed.Core.Semantics
