import VastitasKernel.IndexedSourceChecker
import VastitasKernel.RegressionSupport

/-! Fiber products, Cartesian evidence and base isomorphisms through the actual
common source checker. These are executable regressions, not proofs. -/
namespace VastitasKernel.Indexed.AffineFiberRegression

open AlgebraRuntime

private def pkg : Namespace.PackageId := ⟨"/fibers/Vastitas.toml", "fibers", "0.1.0"⟩
private def id (name : String) : DeclId := ⟨⟨pkg, []⟩, name⟩
private def path (name : String) : Source.Path := ⟨[name], {}⟩
private def decl (name : String) (body : Source.Body) : Source.Declaration := ⟨name, body, true, {}⟩
private def c (name : String) : Source.PolyExpr := .coordinate name
private def n (value : Nat) : Source.PolyExpr := .natural value
private def sq (name : String) : Source.PolyExpr := .pow (c name) 2
private def affine (name : String) (generators : List String) (relations : List Source.PolyExpr)
    (base : Option String := none) (bindings : List (String × Source.PolyExpr) := []) :
    Source.Declaration :=
  decl name (.affine (path "AffineQQ") generators relations (base.map path) bindings)
private def fiber (name left right : String)
    (via : Option (List (String × Source.PolyExpr) × List (String × Source.PolyExpr)) := none) :
    Source.Declaration :=
  decl name (.affineFiber (path "AffineQQ") (path left) (path right) via)
private def morphism (name x y s : String) (definition : Source.MorphismDefinition) : Source.Declaration :=
  decl name (.morphism (path "Over") [path x, path y, path s] definition)
private def cartesian (name first second fiber inverse : String) : Source.Declaration :=
  decl name (.cartesian (path first) (path second) (path fiber) (path inverse))

private def declarations : List Source.Declaration := [
  decl "QQ" .marker,
  decl "AffineQQ" (.implementation (path "QQ") (.presentedAffine .rational) []),
  decl "AffineScheme" (.classification [] [path "AffineQQ"]),
  decl "Over" (.family ⟨[.object (path "AffineScheme"), .object (path "AffineScheme"),
    .object (path "AffineScheme")], [.structural 0 2, .structural 1 2], .relative⟩),
  affine "SpecQQ" [] [],
  affine "S" ["t"] [] "SpecQQ",
  affine "X" ["t", "x"] [.sum [sq "x", .neg (c "t")]] "S" [("t", c "t")],
  affine "Origin" [] [] "S" [("t", n 0)],
  affine "DS" ["e"] [sq "e"] "S" [("t", n 0)],
  fiber "Fiber" "X" "Origin",
  morphism "toX" "DS" "X" "S" (.pullback [("t", n 0), ("x", c "e")]),
  morphism "toOrigin" "DS" "Origin" "S" (.pullback []),
  morphism "prX" "Fiber" "X" "S" .first,
  morphism "prO" "Fiber" "Origin" "S" .second,
  morphism "back" "Fiber" "DS" "S" (.pullback [("e", c "X::x")]),
  cartesian "fiberIsDual" "toX" "toOrigin" "Fiber" "back",
  decl "lift" (.primitive ⟨"relative_pair", [("family", .path (path "Over")), ("fiber", .path (path "Fiber"))]⟩),
  -- A separately declared copy of S, comparable only through a chosen isomorphism.
  affine "S2" ["t"] [] "SpecQQ",
  affine "Origin2" [] [] "S2" [("t", n 0)],
  fiber "Fiber2" "X" "Origin2" (some ([("t", c "t")], [("t", c "t")])),
  morphism "toS2" "S" "S2" "SpecQQ" (.pullback [("t", c "t")]),
  morphism "fromS2" "S2" "S" "SpecQQ" (.pullback [("t", c "t")]),
  decl "sameBase" (.iso (path "toS2") (path "fromS2")) ]

private def program (ds := declarations) : Source.Program := {
  file := "affine fibers", root := pkg.source,
  packages := [⟨pkg, [], [{
    module := {path := [], isPublic := true, imports := [], functions := [], generics := [], methods := [], span := {}}
    declarations := ds }], none⟩] }

private def check := RegressionSupport.check "affine fiber regression failed"

private def with' (extra : List Source.Declaration) : Source.Program := program (declarations ++ extra)
private def replacing (name : String) (d : Source.Declaration) : Source.Program :=
  program (declarations.map fun e => if e.name == name then d else e)

private def code (p : Source.Program) : String :=
  match Source.checkDeclarations p with
  | .ok _ => "accepted"
  | .error e => e.code

private def resolved : Option Core.Declarations :=
  match Source.checkDeclarations program with
  | .ok checked => some checked.resolved.declarations
  | .error _ => none

private def data (name : String) : Option AlgebraDeclarations.AffineData :=
  resolved.bind fun env => affineData? env.indexed (id name)

private def mapOf (name : String) : Option Map :=
  match resolved.bind (·.primitive? (id name)) with
  | some (.relativeConstant _ map) => some map
  | _ => none

#eval check "the common source checker accepts fibers and evidence" (code (program) == "accepted")
#eval check "declaration order independent" (code (program declarations.reverse) == "accepted")
#eval check "qualified fiber coordinates" ((data "Fiber").map (·.generators) == some ["X::t", "X::x"])
#eval check "the fiber of x^2 = t over the origin has basis [x^2, t]"
  ((data "Fiber").map (·.basis) == some [Poly.pow 2 (Poly.var 2 1) 2, Poly.var 2 0])
#eval check "the fiber lies over S" ((data "Fiber").bind (·.base) == some (id "S"))
#eval check "projections pick the factor coordinates"
  ((mapOf "prX").map (·.images) == some [[], Poly.var 2 1] && (mapOf "prO").map (·.images) == some [])
#eval check "a fiber over a separately declared base through a chosen isomorphism"
  ((data "Fiber2").map (·.basis) == some [Poly.pow 2 (Poly.var 2 1) 2, Poly.var 2 0])
#eval check "the pair contract names a plain fiber"
  ((resolved.bind (·.primitive? (id "lift"))) == some (.relativePair (id "Over") (id "Fiber")))
#eval check "pair concatenates factor images in the written order"
  (match mapOf "toX", mapOf "toOrigin" with
    | some f, some g => (Map.pair f g).images == f.images
    | _, _ => false)

#eval check "a self-product qualifies coordinates by occurrence"
  (match Source.checkDeclarations (with' [fiber "XX" "X" "X"]) with
    | .ok checked => (affineData? checked.resolved.declarations.indexed (id "XX")).map (·.generators) ==
        some ["first::t", "first::x", "second::t", "second::x"]
    | .error _ => false)
#eval check "a nested fiber nests its qualifiers"
  (match Source.checkDeclarations (with' [fiber "Nested" "Fiber" "Origin",
      decl "nx" (.primitive ⟨"relative_coefficient", [("family", .path (path "Over")), ("source", .path (path "DS")),
        ("target", .path (path "Nested")), ("coordinate", .coordinate "Fiber::X::x"),
        ("monomial", .polynomial (c "e"))]⟩)]) with
    | .ok checked => (affineData? checked.resolved.declarations.indexed (id "Nested")).map (·.generators) ==
        some ["Fiber::X::t", "Fiber::X::x"]
    | .error _ => false)

-- Rejections with specific codes.
#eval check "different bases need a chosen isomorphism"
  (code (with' [fiber "Bad" "X" "Origin2"]) == "E_AFFINE_BASE")
#eval check "a base map that is not an isomorphism"
  (code (with' [fiber "Bad" "X" "Origin2" (some ([("t", sq "t")], [("t", c "t")]))]) == "E_AFFINE_RELATION")
#eval check "a base isomorphism must name every coordinate"
  (code (with' [fiber "Bad" "X" "Origin2" (some ([], [("t", c "t")]))]) == "E_AFFINE_BASE")
#eval check "a forged inverse in a Cartesian square"
  (code (replacing "back" (morphism "back" "Fiber" "DS" "S" (.pullback [("e", n 0)]))) == "E_AFFINE_RELATION")
#eval check "a square over a different base"
  (code (with' [affine "DS2" ["e"] [sq "e"] "S2" [("t", n 0)],
    morphism "toOrigin2" "DS2" "Origin2" "S2" (.pullback []),
    morphism "toX2" "DS2" "Origin2" "S2" (.pullback []),
    cartesian "bad" "toX2" "toOrigin2" "Fiber" "back"]) == "E_AFFINE_BASE")
#eval check "a square whose arrows miss the factors"
  (code (with' [cartesian "bad" "toOrigin" "toX" "Fiber" "back"]) == "E_AFFINE_BASE")
#eval check "a projection from a non-fiber" (code (with' [morphism "bad" "X" "S" "S" .first]) == "E_AFFINE_BASE")
#eval check "a projection to the wrong factor"
  (code (with' [morphism "bad" "Fiber" "Origin" "S" .first]) == "E_AFFINE_BASE")
#eval check "pair is not admitted for products through an isomorphism"
  (code (with' [decl "bad" (.primitive ⟨"relative_pair",
    [("family", .path (path "Over")), ("fiber", .path (path "Fiber2"))]⟩)]) != "accepted")
#eval check "isomorphisms must compose to the identity"
  (code (with' [morphism "sq2" "S" "S2" "SpecQQ" (.pullback [("t", sq "t")]),
    decl "bad" (.iso (path "sq2") (path "fromS2"))]) == "E_AFFINE_RELATION")
#eval check "a fiber factor must be a presented object"
  (code (with' [fiber "Bad" "X" "Missing"]) != "accepted")

-- Budget paths of base isomorphisms and evidence composites: E_LIMIT, never expansion.
private def sumOf (k : Nat) : Poly := (List.range k).foldl (fun p i => Poly.add p (Poly.var k i)) []
private def t16 : Poly := Poly.pow 1 (Poly.var 1 0) 16
private def free (k : Nat) (basis : List Poly := []) (structureImages : List Poly := []) :
    AlgebraDeclarations.AffineData :=
  { generators := (List.range k).map (s!"x{·}"), construction := .presented [], base := none, bindings := [],
    structureImages, basis, cofactors := [] }
private def codeOf (r : Except AlgebraBasis.Error α) : String :=
  match r with
  | .ok _ => "ok"
  | .error e => e.code
#eval check "a base isomorphism into t^16 is budgeted"
  (codeOf (AlgebraBasis.run (AlgebraDeclarations.checkIso (free 1 [t16]) (free 15) [sumOf 15]
    ((List.range 15).map fun _ => Poly.var 1 0))) == "E_LIMIT")
#eval check "composing a right structure map with a base isomorphism is budgeted"
  (codeOf (AlgebraBasis.run (AlgebraDeclarations.fiberImages (free 15 [] [sumOf 15]) (some ([t16], []))))
    == "E_LIMIT")
#eval check "evidence composites are budgeted, and the validator rejects them"
  (codeOf (checkComposite ⟨1, [], [t16]⟩ ⟨15, [], [sumOf 15]⟩ ⟨15, [], []⟩ (.relation "")) == "E_LIMIT" &&
    !composesTo ⟨1, [], [t16]⟩ ⟨15, [], [sumOf 15]⟩ ⟨15, [], []⟩)
#eval check "evidence errors are specific"
  (code (with' [cartesian "bad" "toX" "toOrigin" "Fiber2" "back"]) == "E_AFFINE_BASE" &&
    code (with' [morphism "sq2" "S" "S2" "SpecQQ" (.pullback [("t", sq "t")]),
      decl "bad" (.iso (path "sq2") (path "fromS2"))]) == "E_AFFINE_RELATION")

-- Tampered Core: the audit re-derives every fiber presentation.
private def tamper (name : String) (edit : AlgebraDeclarations.AffineData → AlgebraDeclarations.AffineData) :
    Bool :=
  match resolved with
  | some env => !Core.validDeclarations { env with indexed := env.indexed.map fun entry =>
      match entry.declaration with
      | .affine implementation d => if entry.id == id name then ⟨entry.id, .affine implementation (edit d)⟩ else entry
      | _ => entry }
  | none => false
#eval check "accepted Core is valid" (resolved.map Core.validDeclarations == some true)
#eval check "forged fiber relations" (tamper "Fiber" fun d => match d.construction with
  | .fiber l r v _ => {d with construction := .fiber l r v [], basis := [], cofactors := []}
  | _ => d)
#eval check "forged fiber coordinates" (tamper "Fiber" fun d => {d with generators := ["t", "x"]})
#eval check "forged fiber base" (tamper "Fiber" fun d => {d with base := some (id "SpecQQ")})
#eval check "dropped base isomorphism" (tamper "Fiber2" fun d => match d.construction with
  | .fiber l r _ rel => {d with construction := .fiber l r none rel}
  | _ => d)
#eval check "forged evidence maps" (match resolved with
  | some env => !Core.validDeclarations { env with primitives := env.primitives.map fun entry =>
      match entry.binding with
      | .relativeCartesian q1 q2 ⟨owner, (application, map)⟩ fiber =>
        ⟨entry.id, .relativeCartesian q1 q2 ⟨owner, (application, {map with images := [[]]})⟩ fiber⟩
      | _ => entry }
  | none => false)

-- Both negated arrows still form an isomorphism. Standalone validity
-- therefore cannot catch this replacement. The registry check must.
private def negateImage (ref : RelativeRef) : RelativeRef :=
  ⟨ref.id, (ref.value.1, { ref.value.2 with images := [Poly.neg (Poly.var 1 0)] })⟩

private def staleEvidence (edit : PrimitiveBinding → PrimitiveBinding) : Bool :=
  match resolved with
  | none => false
  | some env =>
    let altered := { env with primitives := env.primitives.map fun e => { e with binding := edit e.binding } }
    altered.primitives.all (fun e => validPrimitiveBinding altered.indexed e.binding) &&
      !Core.validReferences altered && !Core.indexedReferences altered && !Core.validDeclarations altered

#eval check "even mutually inverse replacements must equal the declared maps"
  (staleEvidence fun binding => match binding with
    | .relativeIso f g => .relativeIso (negateImage f) (negateImage g)
    | _ => binding)
#eval check "a stale morphism revision in a Cartesian square"
  (staleEvidence fun binding => match binding with
    | .relativeCartesian f g h fiber =>
      let changed := { h.id.scope.package with version := "0.2.0" }
      .relativeCartesian f g { h with id := ⟨{h.id.scope with package := changed}, h.id.name⟩ } fiber
    | _ => binding)
#eval check "same name and version in a different package"
  (staleEvidence fun binding => match binding with
    | .relativeIso f g =>
      let changed := { f.id.scope.package with source := "/other/Vastitas.toml" }
      .relativeIso { f with id := ⟨{f.id.scope with package := changed}, f.id.name⟩ } g
    | _ => binding)
#eval check "a deleted arrow cannot be replaced by the evidence's copy"
  (match resolved with
  | some env => !Core.validDeclarations { env with primitives := env.primitives.filter (·.id != id "back") }
  | none => false)

private def memoChecks (env : Core.Declarations) : Bool := Id.run do
  let some (.relativeIso f g) := env.primitive? (id "sameBase") | return false
  let some (.relativeCartesian a b h fiber) := env.primitive? (id "fiberIsDual") | return false
  -- Evidence may precede either of its arrows in the source.
  let (ok, first) := (RelativeMemo.iso f g env.indexed (id "sameBase") {}).val
  unless ok && first.checked.size == 2 do return false
  let (ok, all) := (RelativeMemo.cartesian a b h fiber env.indexed (id "fiberIsDual") first).val
  unless ok && all.checked.size == 5 do return false
  let count := all.images.size
  let mut memo := all
  for _ in List.range 64 do
    let (ok, again) := (RelativeMemo.iso f g env.indexed (id "sameBase") memo).val
    unless ok do return false
    let (ok, more) := (RelativeMemo.cartesian a b h fiber env.indexed (id "fiberIsDual") again).val
    unless ok && more.checked.size == 5 && more.images.size == count do return false
    memo := more
  -- A corrupt arrow under an already-checked ID is still invalid.
  let broken : RelativeRef := ⟨f.id, (f.value.1, {f.value.2 with images := []})⟩
  return !(RelativeMemo.verify env.indexed broken memo).val.1 &&
    Core.validDeclarations { env with primitives := env.primitives.reverse }

#eval check "repeated and reordered evidence uses exactly the five declared arrows"
  (resolved.map memoChecks == some true)
#eval check "repeated evidence through source elaboration"
  (code (with' ((List.range 32).flatMap fun i =>
    [decl s!"sameBase{i}" (.iso (path "toS2") (path "fromS2")),
     cartesian s!"fiberIsDual{i}" "toX" "toOrigin" "Fiber" "back"])) == "accepted")

-- The maps along this chain are t ↦ t + 1. One edited declaration
-- changes the first substitution without changing any name or dimension.
private def tower (levels : Nat) (edit : Bool := false) : Environment :=
  (List.range levels).map fun i =>
    let parent := if i == 0 then none else some (id s!"Tower{i-1}")
    let delta := if edit && i == 1 then 2 else 1
    let image := Poly.add (Poly.var 1 0) (Poly.const 1 delta)
    let data := { free 1 with base := parent, structureImages := if i == 0 then [] else [image] }
    ⟨id s!"Tower{i}", .affine (id "AffineQQ") data⟩

private def chainChecks (height : Nat) : Bool := Id.run do
  let env := tower (height + 2)
  let x := id s!"Tower{height}"
  let b := id "Tower0"
  let cache : StructureImages.Cache env := StructureImages.includePair {} x b
  unless cache.size == height + 1 do return false
  let some cell := cache.get? (x, b) | return false
  let .ok (images, used) := cell.result | return false
  unless used > 0 && cell.depth == height + 1 &&
      images == [Poly.add (Poly.var 1 0) (Poly.const 1 height)] do return false
  let .ok (original, work) := (chainImages env (height + 1) x b).run 0 | return false
  unless work == used && images == original do return false
  for i in List.range (height + 1) do
    let y := id s!"Tower{i}"
    unless (StructureImages.includePair cache y b).size == cache.size &&
        (StructureImages.read cache y b).toOption == structureImages? env y b do return false
  -- Revisiting a suffix with too little fuel must not grant an extra step.
  unless (StructureImages.prepare height x b cache).2.isNone do return false
  let higher := id s!"Tower{height+1}"
  let grown := StructureImages.includePair cache higher b
  if height + 1 == Limits.algebraChain then
    unless grown.size == cache.size && (StructureImages.read grown higher b).toOption.isNone do return false
  else
    unless grown.size == cache.size + 1 do return false
  let changed := tower (height + 2) true
  let updated : StructureImages.Cache changed := StructureImages.includePair {} x b
  return (StructureImages.read updated x b).toOption != some images &&
    (StructureImages.read updated x b).toOption == structureImages? changed x b

#eval check "increasing chains reuse suffixes, preserve fuel and charge all previous work"
  ([1, 4, 8, Limits.algebraChain - 1].all chainChecks)

#eval check "a failed substitution remains a budget failure even on a warm hit" (Id.run do
  let env : Environment :=
    [⟨id "A", .affine (id "AffineQQ") (free 1)⟩,
     ⟨id "B", .affine (id "AffineQQ") {free 1 [] [t16] with base := some (id "A")}⟩,
     ⟨id "C", .affine (id "AffineQQ") {free 15 [] [sumOf 15] with base := some (id "B")}⟩]
  let warm : StructureImages.Cache env := StructureImages.includePair {} (id "B") (id "A")
  let full := StructureImages.includePair warm (id "C") (id "A")
  return full.size == 3 && codeOf (StructureImages.read full (id "C") (id "A")) == "E_LIMIT" &&
    codeOf (structureImagesWithin env (id "C") (id "A")) == "E_LIMIT")

end VastitasKernel.Indexed.AffineFiberRegression
