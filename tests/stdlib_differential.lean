import tests.common

/-! The smooth affine profile from the standard library (#604, S9a; C17).
A path package uses `std::geometry::smooth::affine`, `std::geometry::metric`
and `std::differential`. The tests run copies of
`examples/packages/stdlib/stdlib-differential` against copies of the stdlib, and
check the name audit and the package boundaries of ADR 0001 §10. -/
namespace Vastitas.Test.StdlibDifferential

open Lean (Json toJson)
open System (FilePath)

def MAIN : IO String := read "examples/packages/stdlib/stdlib-differential/main.vast"

def MANIFEST : IO String := read "examples/packages/stdlib/stdlib-differential/Vastitas.toml"

/-- A metric-free program: the pullback, the differential and a tape. -/
def METRIC_FREE : String := r#"
use std::geometry::smooth::affine::SmoothR;
use std::geometry::smooth::affine::Smooth;
use std::geometry::smooth::affine::Cotangent;
use std::geometry::smooth::affine::Pt;
use std::geometry::smooth::affine::Line;
use std::geometry::smooth::affine::compose_smooth;
use std::geometry::smooth::affine::line_at;
use std::geometry::smooth::affine::same_covector;
use std::differential::pullback;
use std::differential::differential;
use std::differential::linearize;
use std::differential::backward;

indexed affine Plane(SmoothR) = Affine(2)[x, y];
indexed primitive plane_at = smooth_int_point(Smooth, Plane, Pt);
indexed morphism f: Smooth<Line, Plane> = pullback(x -> t, y -> t^2);
indexed morphism g: Smooth<Plane, Line> = pullback(t -> x^2 + y);
indexed primitive dline = fiber_vector(Cotangent, Smooth, Line);
indexed primitive dt = fiber_component(Cotangent, Line, t);
indexed primitive dx = fiber_component(Cotangent, Plane, x);

fn main() -> Int {
    let x: Smooth<Pt, Line> = line_at(3);
    let seed: Cotangent<Line> = dline(line_at(18), 1);
    let stepped: Cotangent<Line> = pullback(f(), x, pullback(g(), compose_smooth(f(), x), seed));
    let taped: Cotangent<Line> = backward(linearize(compose_smooth(g(), f()), x), seed);
    let dg: Cotangent<Plane> = differential(g(), plane_at(1, 2));
    if pair_first(dt(stepped)) == 12 && same_covector(stepped, taped) && pair_first(dx(dg)) == 2 {
        42
    } else {
        0
    }
}
"#

def GRADIENT : String := "gradient(g(), p, using = Skew, evidence = SkewInvertible)"

/-- The application `main` in `app/`, with a copy of the stdlib in `stdlib/`
as its `std` path dependency. `skip` lists stdlib directories to leave out. -/
def fixture (main : String) (skip : Array String) : IO Scratch := do
  let manifest ← checkedReplace (← MANIFEST) "../../../../stdlib" "../stdlib"
  stdlibApp "stdlib calculus" manifest main skip

def check (s : Scratch) : IO Output := do
  s.checkManifest "app/Vastitas.toml"

def run (s : Scratch) : IO Run := do
  s.checkBuildAndRun "app/Vastitas.toml"

/-- What the example does when the codes of its failed checks add up to
`failures`: it shows the sum, and returns 0 only when it is 0. -/
def failed (failures : Nat) : Run :=
  { status := (failures != 0).toNat, stderr := s!"failures = {failures}\n" : Run }

/-- The example with extra items inserted before its helpers. -/
def with' (extra : String) : IO String := do
  checkedReplace (← MAIN) "fn verdict(" s!"{extra}\nfn verdict("

def rejects (main : String) (code : String) : IO String := do
  expectCode (← check (← fixture main #[])) code

def request (s : Scratch) : IO Json := do
  s.captured "app/Vastitas.toml" currentProtocol

def package (wire : Json) (name : String) : IO Json := do
  ((← wire["packages"].items).find?
      (fun (p : Json) => p["name"] == name)).mustOr s!"no package {name}"

/-- Every string in `value`, in any position. -/
partial def strings (value : Json) (out : IO.Ref (Array String)) : IO Unit := do
  match value with
  | .str s => out.set ((← out.get).push s)
  | .arr items => items.forM (fun item => strings item out)
  | .obj fields => fields.valuesArray.forM (fun field => strings field out)
  | _ => pure ()

@[test] def library_profile_checks_builds_and_runs_from_a_path_package : IO Unit := do
  let s ← fixture (← MAIN) #[]
  expect! (← run s) == failed 0
  -- The library and the application share one request.
  let wire ← request s
  expect! (← reverseResults wire) == (0, 0)
  for name in #["vastitas_geometry", "vastitas_differential", "vastitas_std"] do
    discard <| package wire name

/-- `value` without its source spans. -/
partial def withoutSpans (value : Json) : Json := match value with
  | .obj fields => .mkObj <| (fields.toList.filter (·.1 != "span")).map fun (key, field) => (key, withoutSpans field)
  | .arr items => Json.arr (items.map withoutSpans)
  | other => other

/-- Each public binding of the library is the documented operation over the
library's families. A binding with another mode or family, such as a
recomputing `pullback` or a `tangent_over` on covectors, fails here even
though it computes the same values in the example. -/
@[test] def library_bindings_are_the_documented_operations : IO Unit := do
  let wire ← request (← fixture (← MAIN) #[])
  let path := fun (name : String) => json% {"path": [$(name)]}
  let expected :=
      #[
        ("vastitas_geometry",
         #["smooth", "affine"],
         "compose_smooth",
         json% {"op": "smooth_compose", "family": $(path "Smooth")}),
        ("vastitas_geometry",
         #["smooth", "affine"],
         "composite",
         json% {"op": "smooth_composite", "family": $(path "Smooth")}),
        ("vastitas_geometry",
         #["smooth", "affine"],
         "same_smooth",
         json% {"op": "smooth_equal", "family": $(path "Smooth")}),
        ("vastitas_geometry",
         #["smooth", "affine"],
         "line_at",
         json% {"op": "smooth_int_point",
          "family": $(path "Smooth"),
          "object": $(path "Line"),
          "point": $(path "Pt")}),
        ("vastitas_geometry",
         #["smooth", "affine"],
         "lies_over",
         json% {"op": "fiber_at", "family": $(path "Cotangent"), "map_family": $(path "Smooth")}),
        ("vastitas_geometry",
         #["smooth", "affine"],
         "tangent_over",
         json% {"op": "fiber_at", "family": $(path "Tangent"), "map_family": $(path "Smooth")}),
        ("vastitas_geometry",
         #["smooth", "affine"],
         "same_covector",
         json% {"op": "fiber_equal", "family": $(path "Cotangent")}),
        ("vastitas_geometry",
         #["smooth", "affine"],
         "same_vector",
         json% {"op": "fiber_equal", "family": $(path "Tangent")}),
        ("vastitas_geometry",
         #["smooth", "affine"],
         "pairing",
         json% {"op": "fiber_pairing",
          "cotangent": $(path "Cotangent"),
          "tangent": $(path "Tangent")}),
        ("vastitas_differential",
         #[],
         "pullback",
         json% {"op": "cotangent_pullback",
          "map_family": $(path "Smooth"),
          "cotangent": $(path "Cotangent"),
          "mode": "saved"}),
        ("vastitas_differential",
         #[],
         "differential",
         json% {"op": "differential",
          "map_family": $(path "Smooth"),
          "cotangent": $(path "Cotangent"),
          "line": $(path "Line")}),
        ("vastitas_differential",
         #[],
         "linearize",
         json% {"op": "linearize", "map_family": $(path "Smooth"), "tape": $(path "Tape")}),
        ("vastitas_differential",
         #[],
         "backward",
         json% {"op": "cotangent_backward",
          "tape": $(path "Tape"),
          "cotangent": $(path "Cotangent")})]
  for (library, module, name, binding) in expected do
    let module ← ((← (← package wire library)["modules"].items).find?
        (fun (m : Json) =>
          m["path"] == toJson module)).mustOr s!"{library}: no module {repr module}"
    let declaration ← ((← module["indexed_declarations"].items).find?
        (fun (d : Json) => d["name"] == name)).mustOr s!"{library}: no declaration {name}"
    expect! declaration["kind"] == "primitive", s!"{library}::{name}"
    expect! declaration["public"] == true, s!"{library}::{name}"
    expect! withoutSpans declaration["binding"] == binding, s!"{library}::{name}"

/-- The library's other operations work from an application: `tangent_over`,
`composite`, `same_smooth` and the `Tape` family. Each check has its own
code, so the program exits with status 42 only when all of them hold. -/
@[test] def library_fiber_and_map_operations_work_from_an_application : IO Unit := do
  let main ← checkedReplace (← MAIN) "use std::geometry::metric::MetricForm;"
      "use std::geometry::metric::MetricForm;\nuse std::geometry::smooth::affine::Tape;\nuse std::geometry::smooth::affine::tangent_over;\nuse std::geometry::smooth::affine::composite;\nuse std::geometry::smooth::affine::same_smooth;"
  let main ← checkedReplace main "indexed morphism g: Smooth<Plane, Line> = pullback(t -> x^2 + y);"
      "indexed morphism g: Smooth<Plane, Line> = pullback(t -> x^2 + y);\nindexed morphism twice_square: Smooth<Line, Line> = pullback(t -> 2*t^2);\nindexed morphism square: Smooth<Line, Line> = pullback(t -> t^2);"
  let main ← checkedReplace main "    let failures = verdict("
      ("    let tape: Tape<Line, Line> = linearize(gAfterF, x);\n" ++ "    let failures = verdict(tangent_over(grad, p), 12)\n" ++ "       + verdict(!tangent_over(vplane(plane_at(0, 0), 1, 0), p), 13)\n" ++ "       + verdict(same_smooth(composite(gAfterF), twice_square()), 14)\n" ++ "       + verdict(same_smooth(gAfterF, twice_square()), 15)\n" ++ "       + verdict(!same_smooth(gAfterF, square()), 16)\n" ++ "       + verdict(same_covector(backward(tape, seed), stepped), 17)\n" ++ "       + verdict(")
  expect! (← run (← fixture main #[])) == failed 0
  -- Each new check can fail: a vector at (1, 2) does not lie over (0, 0),
  -- and the composite is not t^2.
  let failing ← checkedReplace main "verdict(tangent_over(grad, p), 12)"
      "verdict(tangent_over(grad, plane_at(0, 0)), 12)"
  let failing ← checkedReplace failing "verdict(same_smooth(gAfterF, twice_square()), 15)"
      "verdict(same_smooth(gAfterF, square()), 15)"
  expect! (← run (← fixture failing #[])) == failed 27

@[test] def mutated_observations_change_the_native_result : IO Unit := do
  -- 13 dt is wrong (code 1). The seed at 18 is right, so the failure check
  -- fails (6). Under sharp with Euclid, the gradient (2, 1) is not (1, 0)
  -- (8 and 11), flat under Skew maps it to (5, 3), not dg (9), and it pairs
  -- with dg to 5 (10). The metric selection decides the gradient.
  let main ← checkedReplace (← MAIN) "reads(dt(stepped), 12, 1)" "reads(dt(stepped), 13, 1)"
  let main ← checkedReplace main "dline(line_at(17), 1)" "dline(line_at(18), 1)"
  let main ← checkedReplace main "gradient(g(), p, using = Skew, evidence = SkewInvertible)"
      "gradient(g(), p, using = Euclid, evidence = EuclidInvertible)"
  let main ← checkedReplace main "indexed evidence SkewInvertible"
      "indexed metric Euclid: MetricForm<Plane> = euclidean;\nindexed evidence EuclidInvertible = nondegenerate(Euclid);\nindexed evidence SkewInvertible"
  let s ← fixture main #[]
  expect! (← run s) == failed 45
  -- Read the failure mask to distinguish a changed metric from a broken pullback.
  discard <| s.write "app/main.vast" (← failureMask main 11)
  let expected := 1 <<<
                              0 ||| 1 <<< 5 ||| 1 <<< 7 ||| 1 <<< 8 ||| 1 <<< 9 ||| 1 <<< 10
  expect! (← reverseResults (← request s)) == (expected, expected)

@[test] def gradient_is_ordinary_code_over_the_metric_free_differential : IO Unit := do
  let wire ← request (← fixture (← MAIN) #[])
  -- No binding in the closure is a gradient operation.
  for p in ← wire["packages"].items do
    for module in ← p["modules"].items do
      for declaration in module["indexed_declarations"].items?.getD #[] do
        expect! declaration["binding"]["op"] != "gradient", s!"{declaration}"
  let app ← package wire "stdlib_differential_demo"
  let functions ← app["modules"][0]["functions"].items
  expect! functions.all (fun (f : Json) => f["name"] != "gradient")
  let library := (← package wire "vastitas_differential")["modules"][0]
  let gradient ← ((← library["functions"].items).find?
      (fun (f : Json) => f["name"] == "gradient")).must
  expect! gradient["public"] == true
  expect! gradient["body"]["result"]["callee"] == "e::sharp"
  expect! gradient["body"]["result"]["args"][0]["callee"] == "differential"
  expect! gradient["finite_binders"][0]["kind"] == "canonical"
  expect! gradient["finite_binders"][1]["kind"] == "metric_on"
  expect! gradient["finite_binders"][2]["kind"] == "nondegenerate"
  -- The concrete metric and inverse are bound only during specialization.
  let libraryStrings := fun (name : String) => do
    let out ← IO.mkRef #[]
    strings (← package wire name) out
    out.get
  for name in #["vastitas_geometry", "vastitas_differential"] do
    let library ← libraryStrings name
    expect! !library.any (fun s => s == "sharp" || s == "flat"), name
  -- The kernel admits no gradient primitive either.
  discard <| rejects
      (← with'
          "indexed primitive grad = gradient(Smooth, Cotangent, Tangent, using = Skew, evidence = SkewInvertible);")
      "E_TYPE"

@[test] def metric_selection_uses_exact_declarations_and_input_endpoints : IO Unit := do
  let main ← with' "indexed metric Copy: MetricForm<Plane> = gram((2, 1), (1, 1));\n\
         indexed evidence Inverse = nondegenerate(Copy);\n\
         indexed evidence Positive = riemannian(Skew);\n\
         indexed affine Other(SmoothR) = Affine(2)[x, y];\n\
         indexed primitive other_at = smooth_int_point(Smooth, Other, Pt);\n\
         indexed metric Elsewhere: MetricForm<Other> = euclidean;\n\
         indexed evidence ElsewhereE = nondegenerate(Elsewhere);"
  success (← check (← fixture main #[]))
  for (call, code) in #[
    ("gradient(g(), p)", "E_TYPE"),
    ("gradient(g(), p, using = Skew)", "E_PARSE"),
    ("gradient(g(), p, evidence = SkewInvertible, using = Skew)", "E_PARSE"),
    ("gradient(g(), p, using = Skew, evidence = Positive)", "E_METRIC"),
    ("gradient(g(), p, using = Skew, evidence = Inverse)", "E_METRIC"),
    ("gradient(g(), p, using = Copy, evidence = SkewInvertible)", "E_METRIC"),
    ("gradient(g(), p, using = Elsewhere, evidence = ElsewhereE)", "E_METRIC"),
    ("gradient(g(), other_at(1, 2), using = Skew, evidence = SkewInvertible)", "E_TYPE"),
    ("gradient(f(), line_at(0), using = Skew, evidence = SkewInvertible)", "E_ENDPOINT")] do
    discard <| rejects (← checkedReplace main GRADIENT call) code

@[test] def static_selection_is_rechecked_on_the_wire : IO Unit := do
  let wire ← Place.of (← request (← fixture (← MAIN) #[]))
  let app ← (← (← wire["packages"].items).findM?
      (fun p => do return (← p["name"].get) == Json.str "stdlib_differential_demo")).must
  let main ← (← (← app["modules"][0]["functions"].items).findM?
      (fun f => do return (← f["name"].get) == Json.str "main")).must
  let grad ← (← (← main["body"]["statements"].items).findM?
      (fun s => do return (← s["name"].get) == Json.str "grad")).must
  let call := grad["value"]
  expect! (← call["kind"].get) == Json.str "finite_call"
  expect! (← call["indices"]["using"]["path"][0].get) == Json.str "Skew"
  expect! (← call["indices"]["evidence"]["path"][0].get) == Json.str "SkewInvertible"
  call["indices"]["extra"].set Json.null
  discard <| assertRejected (← wire.get) "E_PROTOCOL"

@[test] def canonical_templates_are_checked_even_without_instantiation : IO Unit := do
  let source := "stdlib/src/differential/mod.vast"
  let s ← fixture METRIC_FREE #[]
  let original ← read (s.path / source)
  for (from', to, code) in #[
    ("e::sharp(differential(phi, x))", "e::sharp(x)", "E_ENDPOINT"),
    ("e::sharp(differential(phi, x))", "differential(phi, x)", "E_TYPE"),
    ("MetricOn<X>", "MetricOn<Line>", "E_TYPE"),
    ("Nondegenerate<g, Cotangent, Tangent>", "Nondegenerate<g, Tangent, Cotangent>", "E_TYPE"),
    ("phi: Smooth<X, Line>", "phi: Smooth<X, X>", "E_ENDPOINT")] do
    discard <| s.write source (← checkedReplace original from' to)
    discard <| expectCode (← check s) code

@[test] def the_function_name_does_not_select_the_projection : IO Unit := do
  let s ← fixture ((← MAIN).replace "gradient" "raise_at") #[]
  let source := "stdlib/src/differential/mod.vast"
  let renamed ← checkedReplace (← read (s.path / source)) "fn gradient<" "fn raise_at<"
  discard <| s.write source
      (← checkedReplace renamed "e::sharp(differential(phi, x))"
          "let df: Cotangent<X> = differential(phi, x); e::sharp(df)")
  success (← check s)
  expect! (← reverseResults (← request s)) == (0, 0)
  let main ← with' "use std::geometry::smooth::affine::CInfAffine;\n\
         fn keep<X: Canonical<CInfAffine>>(v: Cotangent<X>) -> Cotangent<X> { v }\n\
         fn raise<X: Canonical<CInfAffine>, m: MetricOn<X>, inv: Nondegenerate<m, Cotangent, Tangent>>(v: Cotangent<X>) -> Tangent<X> { inv::sharp(v) }"
  let main ← checkedReplace main GRADIENT "raise(keep(dg), using = Skew, evidence = SkewInvertible)"
  let s ← fixture main #[]
  success (← check s)
  expect! (← reverseResults (← request s)) == (0, 0)

/-- A runtime object cannot fill a canonical slot. A static function
and an indexed primitive remain direct-call only. -/
@[test] def static_selection_does_not_widen_fn_or_runtime_object_types : IO Unit := do
  -- The smooth families take declared objects only, never an object parameter.
  let object :=
      "X: Object<std::geometry::smooth::affine::CInfAffine, std::geometry::smooth::CInfReal>"
  for (body, label) in #[
    (s!"fn grad_at({object}, h: Smooth<X, Line>, p: Smooth<Pt, X>) -> Int \{ 0 }",
     "Smooth<X, Line>"),
    (s!"fn grad_at({object}, c: Cotangent<X>) -> Int \{ 0 }", "Cotangent<X>")] do
    let stderr ← rejects (← with' body) "E_TYPE"
    expect! stderr.contains s!"invalid indexed annotation {label}", stderr
  -- sharp is not a function value, and this declaration uses an indexed cotangent outside the callable profile.
  for (body, code, message) in #[
    ("fn probe() -> Int { let s = sharp_skew; 0 }",
     "E_TYPE",
     "`sharp_skew` names a primitive, which is not a value; call it with its operands"),
    ("fn probe() -> Int { let s = gradient; 0 }",
     "E_TYPE",
     "a finite function requires a direct call"),
    ("fn probe() -> Int { let s = fn(c: Cotangent<Plane>) -> Tangent<Plane> { sharp_skew(c) }; 0 }",
     "E_TYPE",
     "lambda signatures require scalars, finite Hom or Fn"),
    ("fn apply_sharp(s: Fn<Cotangent<Plane>, Tangent<Plane>>, c: Cotangent<Plane>) -> Tangent<Plane> { s(c) }",
     "E_TYPE",
     "Fn signatures support scalars, finite Hom and recursive Fn types")] do
    let explicit :=
        s!"indexed primitive sharp_skew = sharp(Cotangent, Tangent, using = Skew, evidence = SkewInvertible);\n{body}"
    let stderr ← rejects (← with' explicit) code
    expect! stderr.contains message, stderr

@[test] def smooth_operations_are_not_ambiguous_with_stage_one_geometry : IO Unit := do
  -- The smooth module declares no compose, identity or equality of its own
  -- under the Stage 1 names.
  for name in #["compose", "id", "same", "apply", "Morphism"] do
    let stderr ← rejects (← with' s!"use std::geometry::smooth::affine::{name};") "E_NAME"
    expect! stderr.contains s!"undefined name '{name}'", stderr
  -- Each spelling names one operation, and each operation takes one family.
  for (body, message) in #[
    ("fn bad() -> Int { let h = std::geometry::compose(g(), f()); 0 }",
     "compose requires a first map of family Morphism, but the supplied first map has family Smooth"),
    -- The legacy bare `compose` is std::geometry::compose.
    ("fn bad() -> Int { let h = compose(g(), f()); 0 }",
     "compose requires a first map of family Morphism, but the supplied first map has family Smooth"),
    ("fn bad() -> Int { let X = std::geometry::smooth::Affine(2); let h = compose_smooth(std::geometry::smooth::id(X), std::geometry::smooth::id(X)); 0 }",
     "compose_smooth requires a first map of family Smooth, but the supplied first map has family Morphism"),
    ("indexed morphism idL: Smooth<Line, Line> = identity;\nfn bad() -> Bool { std::geometry::smooth::affine::same_smooth(idL(), std::geometry::smooth::id(std::geometry::smooth::Affine(1))) }",
     "same_smooth requires a second map of family Smooth, but the supplied second map has family Morphism")
  ] do
    let stderr ← rejects (← with' body) "E_ENDPOINT"
    expect! stderr.contains message, stderr
  -- Both compositions in one program, each on its own family.
  let main ← checkedReplace (← MAIN) "use std::differential::pullback;"
      "use std::geometry::compose;\nuse std::geometry::smooth::id;\nuse std::differential::pullback;"
  let main ← checkedReplace main "    let failures = verdict("
      "    let X = std::geometry::smooth::Affine(2);\n    let m: std::geometry::Morphism<X, X> = compose(id(X), id(X));\n    let failures = verdict("
  expect! (← run (← fixture main #[])) == failed 0

@[test] def library_objects_keep_their_identity_and_classification : IO Unit := do
  -- A line declared by the application is not the library's line.
  let stderr ← rejects
      (← with'
          "indexed affine MyLine(SmoothR) = Affine(1)[t];\nindexed morphism k: Smooth<Plane, MyLine> = pullback(t -> x^2 + y);\nfn bad() -> Bool { lies_over(differential(k(), plane_at(1, 2)), plane_at(1, 2)) }")
      "E_ENDPOINT"
  expect! stderr.contains "but the supplied function has target MyLine", stderr
  -- Smooth affine objects index neither Stage 1 families nor the reverse.
  for body in #[
    "fn probe(p: std::geometry::Point<Line, std::geometry::smooth::BaseSmooth>) -> Int { 0 }",
    "fn probe(m: Smooth<std::geometry::smooth::BaseSmooth, Line>) -> Int { 0 }"] do
    discard <| rejects (← with' body) "E_TYPE"
  -- MetricForm is distinct from the numerical Metric and from MetricSpace.
  for name in #["Metric", "MetricSpace"] do
    discard <| rejects (← with' s!"use std::geometry::metric::{name};") "E_NAME"
  let stderr ← rejects
      (← with' "indexed metric Bad: MetricForm<std::geometry::smooth::BaseSmooth> = euclidean;")
      "E_METRIC"
  expect! stderr.contains "which is not a smooth object", stderr

@[test] def geometry_package_does_not_depend_on_differential : IO Unit := do
  let s ← fixture (← MAIN) #[]
  let wire ← request s
  let algebra ← (← package wire "vastitas_geometry")["dependencies"].items
  expect! algebra.size == 1
  expect! (← algebra[0]?.must)["alias"] == "algebra"
  expect! (← algebra[0]?.must)["target"] == "vastitas_algebra@0.1.0/Vastitas.toml"
  expect! (← package wire "vastitas_algebra")["dependencies"] == json% []
  expect! (← package wire "vastitas_category")["dependencies"] == json% []
  let dependencies ← (← package wire "vastitas_differential")["dependencies"].items
  expect! dependencies.size == 1
  expect! (← dependencies[0]?.must)["alias"] == "geometry"
  expect! (← dependencies[0]?.must)["target"] == "vastitas_geometry@0.1.0/Vastitas.toml"
  -- The geometry package checks on its own.
  success (← s.checkManifest "stdlib/src/geometry/Vastitas.toml")
  -- A geometry package that depends on differential forms a cycle.
  let manifest ← checkedReplace (← read (s.path / "stdlib/src/geometry/Vastitas.toml"))
      "[dependencies]\n" "[dependencies]\ndifferential = { path = \"../differential\" }\n"
  discard <| s.write "stdlib/src/geometry/Vastitas.toml" manifest
  discard <| expectCode (← check s) "E_CYCLE"

@[test] def metric_free_programs_need_no_metric_module : IO Unit := do
  -- The pullback and the differential name no metric declaration.
  let wire ← request (← fixture METRIC_FREE #[])
  let library ← IO.mkRef #[]
  strings (← package wire "vastitas_differential") library
  for word in #["metric", "MetricForm", "metric_form", "flat", "sharp", "evidence"] do
    expect! !(← library.get).any (fun s => s == word), word
  -- Without the metric module, the metric-free program still runs, and a
  -- program that names MetricForm cannot resolve it.
  let s ← fixture METRIC_FREE #["src/geometry/metric"]
  let root ← read (s.path / "stdlib/src/geometry/mod.vast")
  discard <| s.write "stdlib/src/geometry/mod.vast" (← checkedReplace root "pub mod metric;\n" "")
  expect! !(← (s.path / "stdlib/src/geometry/metric").pathExists)
  expect! (← run s) == exits 42
  discard <| s.write "app/main.vast" (← MAIN)
  discard <| expectCode (← check s) "E_NAME"

/-- The reverse pass numbers its generated bindings above every binding of the
function, so a loop beside its call sites keeps its own variables. The type
audit refuses a repeated number, and the native run shows the values. -/
@[test] def a_loop_beside_a_pullback_keeps_its_variables : IO Unit := do
  let source ← checkedReplace METRIC_FREE "    let x: Smooth<Pt, Line> = line_at(3);"
      "    let mut n = 0;
    for i in 0..4 { let square = i * i; if square > 1 { n = n + square; } }
    let x: Smooth<Pt, Line> = line_at(3);"
  let source ← checkedReplace source "    if pair_first(dt(stepped)) == 12" "    let mut m = 0;
    while m < n { m = m + 1; if m == 11 { break; } }
    if n == 13 && m == 11 && pair_first(dt(stepped)) == 12"
  expect! (← run (← fixture source #[])) == exits 42

end Vastitas.Test.StdlibDifferential
