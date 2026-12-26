import VastitasKernel.IndexedDescriptorExample
import VastitasKernel.IndexedSourceDiagnostics
import VastitasKernel.IndexedSemantics
import VastitasKernel.IndexedPrimitiveCalls
import VastitasKernel.IndexedDeclarationProtocol
import VastitasKernel.IndexedSourceChecker
import VastitasKernel.RegressionSupport

set_option autoImplicit false

/-! A primitive outside the registry on the derived tables (#622).

`directionalDerivative`, a hypothetical primitive, is one
`PrimitiveDescriptor` value outside `PrimitiveBinding.contract`; it and its
wire form are defined in `IndexedDescriptorExample`, which holds no check.
Every derivation the kernel reads from a descriptor runs on it below: the
validity contract and the agreement of its two forms, result inference, the
association decision, the role table of a rejected call and its soundness,
the argument hints, both evaluators on concrete values, their erasure, the
operand count, whether a call allocates, and the two runtime calls that it
replaces. The oracle proves its `Sound` instance in
`VastitasOracle.IndexedDescriptorDemo`.

The wire form is a `PrimitiveFamily` value, `directionalDerivativeFamily`,
also outside the registry (`families`). The parts of the decoder and the
resolver that take a family or its fields as a parameter run on it:
`Wire.familyPrimitive` (the admitted field set, the wire order, the kinds and
the messages of a near miss), `Wire.wireArgument`,
`PrimitiveFamily.fieldNames`, `PrimitiveFamily.resolutionOrder` and
`Source.resolveArgument`. The parts that look the op up in `families` do not
take a family value, so they reject the demo's op, as they must for an op the
registry does not hold: `primitiveFamily?`, `Wire.primitive` and
`Source.resolvePrimitive`. The
field and kind comparison and the resolution loop of `resolvePrimitive` are
inline in its body, after that lookup; the regression runs the same comparison
and the same order on the demo's decoded form. `PrimitiveFamily.build` returns
a `PrimitiveBinding`, a closed inductive with no constructor for the demo, so
the demo family's `build` rejects every argument list; `buildDescriptor` is
the same step with the descriptor as its result. The frontend's table has the
ops of `families` only, so it does not hold the demo's op.
For every family of the registry, the regression also checks that
`resolveFirst` is duplicate-free and names only fields of the family.
These are executable regressions, not proofs, except where a theorem is
stated. -/
namespace VastitasKernel.Indexed.DescriptorRegression
open VastitasKernel.Indexed.Core.Semantics (Value PrimitiveRuntimeValue erasePrimitiveValue)
open VastitasKernel.Indexed.Source.Diagnostics (RoleRequirement)

/-! ## The generic facts, instantiated at the descriptor -/

/-- The checker's verdict gives the proofs' contract, by the descriptor's own
agreement proof: here, the dimension of the line. -/
theorem line_of_valid {env : Environment} {smooth tangent line : DeclId}
    (valid : (directionalDerivative smooth tangent line).validBool env = true) :
    smoothDimension? env line = some 1 :=
  have contract : isSmoothFamily env smooth = true ∧ smoothDimension? env line = some 1 ∧
      fiberVariance? env tangent = some .tangent :=
    ((directionalDerivative smooth tangent line).valid_iff env).mp valid
  contract.2.1

/-- The demo's role table reports only genuine failures of its association:
the kernel's `Shape.roles_sound` at the demo's shape. -/
theorem directionalDerivative_roles_sound {env : Environment} {smooth tangent line : DeclId}
    {allowed : List ObjectRef} {brand : Nat} {operands : List ValueType} {result : ValueType}
    (association : Shape.Association env (directionalDerivative smooth tangent line).shape allowed brand
      operands result) :
    ∀ requirement ∈ Shape.roles env (directionalDerivative smooth tangent line).shape operands,
      requirement.holds env = true :=
  Shape.roles_sound association

/-- A call of the demo allocates nothing: its result is not a fresh object. -/
theorem directionalDerivative_pure (smooth tangent line : DeclId) :
    (directionalDerivative smooth tangent line).shape.allocates = false := rfl

/-- No operand of the demo takes a hint for an integer literal: the shape has
no natural operand and no integer tail, so `Shape.argumentHint`, the
derivation the body checkers read through `PrimitiveBinding.argumentHint`,
gives none at every position. -/
theorem directionalDerivative_hints (smooth tangent line : DeclId) (position : Nat) :
    (directionalDerivative smooth tangent line).shape.argumentHint position = none := by
  match position with
  | 0 | 1 | 2 => rfl
  | _ + 3 => rfl

/-! ## An environment and a call -/

private def id (name : String) : DeclId := ⟨⟨⟨"/descriptor", "descriptor", "1"⟩, []⟩, name⟩
private def affine : DeclId := id "CInfAffine"
private def env : Environment := [
  ⟨id "CInfReal", .marker⟩,
  ⟨id "SmoothR", .implementation (id "CInfReal") .smoothAffine []⟩,
  ⟨affine, .classification [] [id "SmoothR"]⟩,
  ⟨id "Smooth", .family ⟨[.object affine, .object affine], [.canonical 0, .canonical 1], .smooth⟩⟩,
  ⟨id "Tangent", .family ⟨[.object affine], [.canonical 0], .fiber .tangent⟩⟩,
  ⟨id "Cotangent", .family ⟨[.object affine], [.canonical 0], .fiber .cotangent⟩⟩,
  ⟨id "Pt", .smoothAffine (id "SmoothR") []⟩,
  ⟨id "Line", .smoothAffine (id "SmoothR") ["t"]⟩,
  ⟨id "Plane", .smoothAffine (id "SmoothR") ["x", "y"]⟩ ]

/-- The descriptor a binding `directional_derivative(Smooth, Tangent, Line)` would carry. -/
private def demo : PrimitiveDescriptor := directionalDerivative (id "Smooth") (id "Tangent") (id "Line")

private def obj (name : String) : Index := .object (.global (id name))
private def smoothType (x y : String) : ValueType := .indexed ⟨id "Smooth", [obj x, obj y]⟩
private def fiberType (family x : String) : ValueType := .indexed ⟨id family, [obj x]⟩
/-- A function `Plane → Line`, a point of the plane and a vector on the plane. -/
private def operands : List ValueType :=
  [smoothType "Plane" "Line", smoothType "Pt" "Plane", fiberType "Tangent" "Plane"]

private def check := RegressionSupport.check "indexed descriptor regression failed"
private def checkEq {α : Type} [BEq α] [Repr α] (name : String) (actual expected : α) : IO Unit :=
  unless actual == expected do
    throw (IO.userError s!"indexed descriptor regression failed: {name}: {repr actual} is not {repr expected}")

#eval check "finite environment" (validEnvironment env)
#eval check "the smooth objects have their dimensions"
  (smoothDimension? env (id "Pt") == some 0 && smoothDimension? env (id "Line") == some 1 &&
    smoothDimension? env (id "Plane") == some 2)

/-! ## Validity -/

#eval check "the binding contract holds" (demo.validBool env)
#eval check "a 2-dimensional line fails the contract"
  (!(directionalDerivative (id "Smooth") (id "Tangent") (id "Plane")).validBool env)
#eval check "a cotangent family in the vector slot fails the contract"
  (!(directionalDerivative (id "Smooth") (id "Cotangent") (id "Line")).validBool env)
#eval check "a fiber family is not a smooth family"
  (!(directionalDerivative (id "Tangent") (id "Tangent") (id "Line")).validBool env)
#eval check "the operand types and the result type are valid"
  (operands.all (validValueType env) && validValueType env .integerPair)

/-! ## Result inference and the association -/

#eval checkEq "inference gives the integer pair" (Shape.infer env demo.shape 0 operands) (some .integerPair)
#eval checkEq "inference is loose: a wrong family reaches the association"
  (Shape.infer env demo.shape 0 [smoothType "Plane" "Line", smoothType "Pt" "Plane", fiberType "Cotangent" "Plane"])
  (some .integerPair)
#eval checkEq "a wrong operand kind is a shape mismatch"
  (Shape.infer env demo.shape 0 [.natural, smoothType "Pt" "Plane", fiberType "Tangent" "Plane"]) none
#eval checkEq "a missing operand is a shape mismatch"
  (Shape.infer env demo.shape 0 [smoothType "Plane" "Line", smoothType "Pt" "Plane"]) none

private def associates (arguments : List ValueType) (result : ValueType) : Bool :=
  decide (Shape.Association env demo.shape [] 0 arguments result)

#eval check "the association accepts the call" (associates operands .integerPair)
#eval check "a forged result type is rejected" (!associates operands .boolean)
#eval check "a point of the wrong object is rejected"
  (!associates [smoothType "Plane" "Line", smoothType "Pt" "Line", fiberType "Tangent" "Plane"] .integerPair)
#eval check "a vector over the wrong object is rejected"
  (!associates [smoothType "Plane" "Line", smoothType "Pt" "Plane", fiberType "Tangent" "Line"] .integerPair)
#eval check "a function into the plane is rejected"
  (!associates [smoothType "Plane" "Plane", smoothType "Pt" "Plane", fiberType "Tangent" "Plane"] .integerPair)
#eval check "a point from a 1-dimensional object is rejected"
  (!associates [smoothType "Plane" "Line", smoothType "Line" "Plane", fiberType "Tangent" "Plane"] .integerPair)
#eval check "a covector in the vector slot is rejected"
  (!associates [smoothType "Plane" "Line", smoothType "Pt" "Plane", fiberType "Cotangent" "Plane"] .integerPair)
#eval check "three operands and no tail" (Shape.arity env demo.shape == 3)
#eval check "the call does not allocate" (!demo.shape.allocates)
#eval checkEq "no position has an argument hint" ((List.range 5).map demo.shape.argumentHint)
  (List.replicate 5 none)

/-! ## The role table of a rejected call -/

private def wrongObject : List ValueType :=
  [smoothType "Plane" "Line", smoothType "Pt" "Plane", fiberType "Tangent" "Line"]

#eval checkEq "the role table of a vector over the wrong object: families, the fixed line, the relations"
  (Shape.roles env demo.shape wrongObject)
  [.family "function" (id "Smooth") (id "Smooth"), .family "point" (id "Smooth") (id "Smooth"),
    .family "vector" (id "Tangent") (id "Tangent"),
    .object "function" "target" (.global (id "Line")) (.global (id "Line")) "the primitive's declared line",
    .object "point" "target" (.global (id "Plane")) (.global (id "Plane")) "the function's source",
    .object "vector" "object" (.global (id "Plane")) (.global (id "Line")) "the function's source"]
#eval checkEq "the failing requirement names the vector's object"
  ((Shape.roles env demo.shape wrongObject).find? (!·.holds env))
  (some (.object "vector" "object" (.global (id "Plane")) (.global (id "Line")) "the function's source"))
#eval checkEq "a covector in the vector slot fails its family requirement"
  ((Shape.roles env demo.shape
    [smoothType "Plane" "Line", smoothType "Pt" "Plane", fiberType "Cotangent" "Plane"]).find? (!·.holds env))
  (some (.family "vector" (id "Tangent") (id "Cotangent")))
#eval checkEq "an accepted call fails no requirement"
  ((Shape.roles env demo.shape operands).find? (!·.holds env)) none

/-! ## The evaluators and their erasure

`f(x, y) = x² + y`, `p = (1, 2)` and `v = (3, 4)` at `p`: `df_p = (2, 1)`, so
`⟨df_p, v⟩ = 10`. -/

open AlgebraRuntime in
private def f : SmoothRuntime.Program :=
  .primitive ⟨2, [], [Poly.add (Poly.pow 2 (Poly.var 2 0) 2) (Poly.var 2 1)]⟩
private def p : SmoothRuntime.Program := SmoothRuntime.intPoint [1, 2]
private def v : SmoothRuntime.FiberValue := SmoothRuntime.vector p [3, 4]
private def values : List Value := [.indexed (.smooth f), .indexed (.smooth p), .indexed (.fiber .tangent v)]
private def erased : List PrimitiveRuntimeValue := [.smooth f, .smooth p, .fiber v]

#eval check "the operand values are typed: a map of the plane to the line, a point of the plane, two components"
  (f.wellTyped 2 1 && p.wellTyped 0 2 && v.map (·.components.length) == some 2)
#eval checkEq "the differential of x² + y at (1, 2) is (2, 1)"
  (SmoothRuntime.differential f p) (some ⟨[1, 2], [2, 1]⟩)
#eval checkEq "the logical evaluator pairs the differential with the vector" (demo.eval env values)
  (some (.pairInt 10 1))
#eval checkEq "the erased evaluator agrees on the erased operands" (demo.evalRuntime erased) (some (.pairInt 10 1))
#eval checkEq "the operand values erase to the erased operands" (values.mapM erasePrimitiveValue) (some erased)
#eval checkEq "the result erases to the erased result" (erasePrimitiveValue (.pairInt 10 1)) (some (.pairInt 10 1))
#eval checkEq "a vector at another point pairs to the failure value"
  (demo.eval env [.indexed (.smooth f), .indexed (.smooth p),
    .indexed (.fiber .tangent (SmoothRuntime.vector (SmoothRuntime.intPoint [0, 0]) [3, 4]))])
  (some (.pairInt 0 0))
#eval checkEq "the evaluators reject any other operand list"
  (demo.eval env [.indexed (.smooth f), .indexed (.smooth p)], demo.evalRuntime [.smooth f, .fiber v, .smooth p])
  (none, none)

/-! ## Runtime calls

A program that LLVM builds calls the runtime operation of a registry entry
(`PrimitiveBinding.erasedCall?`), which takes a `PrimitiveBinding`, so the
demo has none. Its erased evaluator is the composition of the two calls that
it replaces: `fiber_pairing(differential(f, p), v)`. -/

/-- The message of a failed decoding. -/
private def failure? {α : Type} : Except String α → Option String
  | .error message => some message
  | .ok _ => none

private def replaced (values : List PrimitiveRuntimeValue) : Option PrimitiveRuntimeValue := do
  let [function, point, vector] := values | none
  let first ← (PrimitiveBinding.differential (id "Smooth") (id "Cotangent") (id "Line")).erasedCall?
  let second ← (PrimitiveBinding.fiberPairing (id "Cotangent") (id "Tangent")).erasedCall?
  second.run [← first.run [function, point], vector]

#eval checkEq "the erased evaluator is that of the two registry calls it replaces" (replaced erased)
  (demo.evalRuntime erased)
#eval check "any other operand count has no value"
  ([erased.take 2, erased ++ erased.take 1, []].all fun values =>
    (demo.evalRuntime values).isNone && (replaced values).isNone)

/-- A map over a basis on the plane. -/
private def planeMap : AlgebraRuntime.Map :=
  ⟨2, [AlgebraRuntime.Poly.var 2 0, AlgebraRuntime.Poly.var 2 1], [AlgebraRuntime.Poly.var 2 0]⟩
private def gram : SmoothRuntime.Matrix := [[2, 1], [1, 1]]
private def inverse : SmoothRuntime.Matrix := [[1, -1], [-1, 2]]
#eval checkEq "a call carries the map, the Gram matrix or the certified inverse of its declaration"
  ([PrimitiveBinding.relativeConstant ⟨id "Over", []⟩ planeMap, .smoothConstant ⟨id "Smooth", []⟩ planeMap,
    .metricFlat (id "Skew") (id "Plane") gram (id "Tangent") (id "Cotangent"),
    .metricSharp (id "Skew") (id "Invertible") (id "Plane") gram inverse (id "Cotangent") (id "Tangent")].map
      (·.erasedCall?))
  [some (.relativeMap planeMap), some (.smoothMap planeMap), some (.transform gram), some (.transform inverse)]

/-- `t ↦ t²` and `t ↦ t² + 1`, which have one Jacobian table, and `t ↦ t³`. -/
private def square : AlgebraRuntime.Map := ⟨1, [], [[⟨[2], 1⟩]]⟩
private def shiftedSquare : AlgebraRuntime.Map := ⟨1, [], [[⟨[2], 1⟩, ⟨[0], 1⟩]]⟩
private def cube : AlgebraRuntime.Map := ⟨1, [], [[⟨[3], 1⟩]]⟩
/-- The call of the backward step along a map of the line to itself. -/
private def step (map : AlgebraRuntime.Map) : Option Core.Semantics.PrimitiveCall :=
  (PrimitiveBinding.cotangentJacobian (id "Cotangent")
    ⟨id "Smooth", [.object (.global (id "Line")), .object (.global (id "Line"))]⟩ map).erasedCall?
#eval checkEq "a backward step carries the Jacobian table of its map"
  ([square, shiftedSquare, cube].map step)
  [some (.jacobianStep 1 [[[⟨[1], 2⟩]]]), some (.jacobianStep 1 [[[⟨[1], 2⟩]]]), some (.jacobianStep 1 [[[⟨[2], 3⟩]]])]

/-! ## Wire form

`directional_derivative` takes the paths of its smooth family, its tangent
family and its line, as `differential` takes `map_family`, `cotangent` and
`line`; `directionalDerivativeFamily` and `buildDescriptor` are defined in
`IndexedDescriptorExample`. -/

private def spanJson (n : Nat) : Lean.Json := Lean.Json.mkObj [("start", Lean.toJson (10 * n)),
  ("end", Lean.toJson (10 * n + 5)), ("line", Lean.toJson (1 : Nat)), ("column", Lean.toJson (n + 1))]
private def pathJson (name : String) (n : Nat) : Lean.Json :=
  Lean.Json.mkObj [("path", Lean.toJson [name]), ("span", spanJson n)]
/-- The form the frontend would send, one span per path. -/
private def wireJson : Lean.Json := Lean.Json.mkObj [("op", Lean.toJson "directional_derivative"),
  ("map_family", pathJson "Smooth" 1), ("tangent", pathJson "Tangent" 2), ("line", pathJson "Line" 3)]
private def withField (j : Lean.Json) (key : String) (value : Lean.Json) : Lean.Json :=
  Lean.Json.mkObj ((key, value) :: ((j.getObj?.toOption.getD {}).toArray.toList.filter (·.1 != key)))
private def without (j : Lean.Json) (key : String) : Lean.Json :=
  Lean.Json.mkObj ((j.getObj?.toOption.getD {}).toArray.toList.filter (·.1 != key))

/-- The generic decoder, on the demo family. -/
private def decode (j : Lean.Json) : Except String Source.Primitive := Wire.familyPrimitive j directionalDerivativeFamily
private def names (primitive : Source.Primitive) : List String := primitive.arguments.map (·.1)
private def kinds (primitive : Source.Primitive) : List Source.WireKind := primitive.arguments.map (·.2.kind)

#eval checkEq "the decoder gives the demo's op" ((decode wireJson).toOption.map (·.op)) (some "directional_derivative")
#eval checkEq "the decoder gives the family's fields in wire order" ((decode wireJson).toOption.map names)
  (some directionalDerivativeFamily.fieldNames)
#eval checkEq "each field has the family's kind" ((decode wireJson).toOption.map kinds)
  (some [.path, .path, .path])
#eval checkEq "the wire order is the family's, not the object's: reversed fields decode reversed"
  ((Wire.familyPrimitive wireJson { directionalDerivativeFamily with
    fields := directionalDerivativeFamily.fields.reverse }).toOption.map names)
  (some ["line", "tangent", "map_family"])
#eval checkEq "the decoded paths are the object's" ((decode wireJson).toOption.map fun primitive =>
    primitive.arguments.map fun | (_, .path path) => path.path | _ => [])
  (some [["Smooth"], ["Tangent"], ["Line"]])

/-! A near miss of the wire form: the decoder admits exactly `op` and the
family's fields, and decodes each by its kind. -/

#eval checkEq "a dropped field" (failure? (decode (without wireJson "line"))) (some "property not found: line")
#eval checkEq "a field of `differential`" (failure? (decode (withField wireJson "cotangent" (pathJson "Cotangent" 4))))
  (some "unknown protocol field 'cotangent'")
#eval checkEq "a forged owner" (failure? (decode (withField wireJson "owner" (Lean.toJson "forged"))))
  (some "unknown protocol field 'owner'")
#eval checkEq "the field set is checked before any field is decoded"
  (failure? (decode (withField (without wireJson "line") "cotangent" (pathJson "Cotangent" 4))))
  (some "unknown protocol field 'cotangent'")
#eval checkEq "a string in a path field" (failure? (decode (withField wireJson "line" (Lean.toJson "Line"))))
  (some "object expected")
#eval checkEq "a path without its span"
  (failure? (decode (withField wireJson "line" (Lean.Json.mkObj [("path", Lean.toJson ["Line"])]))))
  (some "property not found: span")
#eval checkEq "an empty path"
  (failure? (decode (withField wireJson "tangent" (Lean.Json.mkObj [("path", Lean.toJson ([] : List String)),
    ("span", spanJson 2)]))))
  (some "indexed reference requires a nonempty path")

/-! The entry points that look the op up in `families` do not know it: the
registry holds no test primitive, and the trusted decoder admits none. -/

#eval check "no family of the registry has the demo's op"
  ((primitiveFamily? directionalDerivativeFamily.op).isNone &&
    families.all (·.op != directionalDerivativeFamily.op))
#eval checkEq "the trusted decoder rejects the demo's op"
  (failure? (Wire.primitive wireJson)) (some "unknown indexed primitive contract")

/-! ## Resolution

A package whose declarations are markers named like the environment's
declarations, in the environment's package and module, so that a resolved
path is the environment's identity. -/

private def pkg : Namespace.PackageId := (id "Smooth").scope.package
private def program : Source.Program := {
  file := "descriptor-regression", root := pkg.source,
  packages := [⟨pkg, [], [{
    module := { path := [], isPublic := true, imports := [], functions := [], generics := [], methods := [], span := {} },
    declarations := ["Smooth", "Tangent", "Cotangent", "Line"].map fun name => ⟨name, .marker, true, {}⟩ }], none⟩] }
private def index : Namespace.Indexed := program.indexed
private def scope : Namespace.Scope := ⟨pkg, []⟩

/-- The comparison `Source.resolvePrimitive` makes before it resolves a name:
the decoded arguments are the family's fields, names and kinds, in wire order. -/
private def isWireForm (primitive : Source.Primitive) : Bool :=
  primitive.arguments.map (fun (name, argument) => (name, argument.kind)) ==
    directionalDerivativeFamily.fields.map fun field => (field.name, field.kind)

/-- Each argument resolved by `Source.resolveArgument`, in the family's
resolution order; with nothing resolved first, that is the wire order. -/
private def resolveDemo (primitive : Source.Primitive) : Source.ResolveM (List ResolvedArgument) :=
  (directionalDerivativeFamily.resolutionOrder.filterMap (primitive.arguments.lookup ·)).mapM
    (Source.resolveArgument index scope)

private def declaration? : ResolvedArgument → Option DeclId
  | .declaration id => some id
  | _ => none

#eval check "nothing is resolved first, so the resolution order is the wire order"
  (directionalDerivativeFamily.resolutionOrder == directionalDerivativeFamily.fieldNames)

/-- A family resolves each of its fields once: `resolveFirst` is duplicate-free
and names only fields of the family, so the resolution order is a permutation
of the field names. `resolvePrimitive` skips a name in `resolveFirst` that is
not a field, and resolves a repeated one twice. -/
private def resolvesEachFieldOnce (family : PrimitiveFamily) : Bool :=
  decide family.resolveFirst.Nodup && family.resolveFirst.all (family.fieldNames.contains ·) &&
    family.resolutionOrder.isPerm family.fieldNames

#eval check "every family of the registry, and the demo's, resolves each of its fields once"
  (families.all resolvesEachFieldOnce && resolvesEachFieldOnce directionalDerivativeFamily)
#eval check "a misspelt or a repeated name in `resolveFirst` fails that check"
  ((primitiveFamily? "flat").map (fun family => resolvesEachFieldOnce { family with resolveFirst := ["metrc"] }) ==
      some false &&
    (primitiveFamily? "sharp").map (fun family =>
      resolvesEachFieldOnce { family with resolveFirst := ["metric", "evidence", "metric"] }) == some false)

#eval check "the decoded form passes the comparison" ((decode wireJson).toOption.map isWireForm == some true)
#eval check "a form with its fields in another order fails it"
  ((decode wireJson).toOption.map (fun primitive => isWireForm { primitive with
    arguments := primitive.arguments.reverse }) == some false)
#eval check "a form with a coordinate in a path field fails it"
  ((decode wireJson).toOption.map (fun primitive => isWireForm { primitive with
    arguments := primitive.arguments.map fun (name, argument) =>
      (name, if name == "line" then .coordinate "t" else argument) }) == some false)

#eval checkEq "the arguments resolve to the environment's declarations, in wire order"
  (match decode wireJson with
    | .ok primitive => match (resolveDemo primitive).run [] with
      | .ok (arguments, _) => some (arguments.map declaration?)
      | .error _ => none
    | .error _ => none)
  (some [some (id "Smooth"), some (id "Tangent"), some (id "Line")])
#eval checkEq "the references are recorded in resolution order, the last first"
  (match decode wireJson with
    | .ok primitive => match (resolveDemo primitive).run [] with
      | .ok (_, references) => some (references.map (·.path.path))
      | .error _ => none
    | .error _ => none)
  (some [["Line"], ["Tangent"], ["Smooth"]])
#eval checkEq "an unresolvable name is the resolver's diagnostic"
  (match decode (withField wireJson "tangent" (pathJson "Missing" 2)) with
    | .ok primitive => match (resolveDemo primitive).run [] with
      | .ok _ => none
      | .error diagnostic => some (diagnostic.code, diagnostic.message)
    | .error _ => none)
  (some ("E_NAME", "undefined name 'Missing' in this module"))

/-- The descriptor of the resolved wire form: it is the demo, so it is valid
in the environment, and it lowers and evaluates a call as the demo does. -/
private def resolvedDescriptor : Option PrimitiveDescriptor :=
  match decode wireJson with
  | .ok primitive => match (resolveDemo primitive).run [] with
    | .ok (arguments, _) => (buildDescriptor arguments).toOption
    | .error _ => none
  | .error _ => none

#eval check "the resolved wire form builds the demo"
  (match resolvedDescriptor with
    | some descriptor =>
      -- Relations hold functions, so they are compared through the role table
      -- of a rejected call and the association decision, which read them.
      descriptor.shape.operands == demo.shape.operands && descriptor.shape.result == demo.shape.result &&
        descriptor.shape.tail.isNone &&
        Shape.roles env descriptor.shape wrongObject == Shape.roles env demo.shape wrongObject &&
        decide (Shape.Association env descriptor.shape [] 0 operands .integerPair) &&
        !decide (Shape.Association env descriptor.shape [] 0 wrongObject .integerPair) && descriptor.validBool env &&
        descriptor.evalRuntime erased == some (.pairInt 10 1) &&
        descriptor.eval env values == some (.pairInt 10 1)
    | none => false)
#eval checkEq "the family's build has no binding to return"
  (match decode wireJson with
    | .ok primitive => match (resolveDemo primitive).run [] with
      | .ok (arguments, _) => failure? (directionalDerivativeFamily.build arguments)
      | .error _ => none
    | .error _ => none)
  (some "`directional_derivative` has no `PrimitiveBinding` constructor")
#eval checkEq "and reports other arguments as a registry family does"
  (failure? (directionalDerivativeFamily.build [.declaration (id "Smooth")]))
  (some "the arguments of `directional_derivative` do not match its wire fields")
#eval checkEq "the trusted resolver rejects the demo's op before resolving a name"
  (match decode wireJson with
    | .ok primitive => match (Source.resolvePrimitive index scope primitive).run [] with
      | .ok _ => none
      | .error diagnostic => some (diagnostic.code, diagnostic.message)
    | .error _ => none)
  (some ("E_PROTOCOL", "unknown indexed primitive contract"))

end VastitasKernel.Indexed.DescriptorRegression
