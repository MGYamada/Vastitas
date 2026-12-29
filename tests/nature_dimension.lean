import tests.common

/-! `nature::dimension` from a path package (Stage 4, #759; C17, C18, C19,
C20, C21). An application that depends on copies of the stdlib and of the
`nature` package declares a chart with a length and a time coordinate, a
std metric with its evidence, a reading, scales and physical
interpretations. The tests check what the kernel accepts and rejects, run
the gradient natively, compare the LLVM modules with and without the
nature declarations, and audit the module's public names (ADR 0002). -/
namespace Vastitas.Test.NatureDimension

open Lean (Json toJson)
open System (FilePath)

/-- The nature declarations of `MAIN`: a reading, two scales and the physical
interpretation of the std metric G = diag(1/9, 1/4) by them. -/
def NATURE : String := "indexed reading phys: Reading<C> = (x: Length, t: Time);
indexed scale l0 = 3 of Length;
indexed scale t0 = 2 of Time;
indexed physical PG: PhysicalMetric<C> = interpret(G, reading = phys, gram((l0^-2, 0), (0, t0^-2)));
"

/-- The chart C = Affine(2)[x, t] with the std metric G = diag(1/9, 1/4) and
its evidence, and the gradient of h(x, t) = x + t under G at (1, 2), which
is (9, 4). `main` shows its x and t components, exact fractions as
`(numerator, denominator)`. -/
def MAIN : String := "use std::geometry::smooth::affine::SmoothR;
use std::geometry::smooth::affine::Smooth;
use std::geometry::smooth::affine::Tangent;
use std::geometry::smooth::affine::Cotangent;
use std::geometry::smooth::affine::Pt;
use std::geometry::smooth::affine::Line;
use std::geometry::metric::MetricForm;
use std::differential::differential;
use nature::dimension::Reading;
use nature::dimension::PhysicalMetric;
use nature::dimension::Length;
use nature::dimension::Time;

indexed affine C(SmoothR) = Affine(2)[x, t];
indexed metric G: MetricForm<C> = gram((frac(1, 9), 0), (0, frac(1, 4)));
indexed evidence GInvertible = nondegenerate(G);
indexed primitive sharp_g = sharp(Cotangent, Tangent, using = G, evidence = GInvertible);
indexed primitive chart_at = smooth_int_point(Smooth, C, Pt);
indexed primitive vx = fiber_component(Tangent, C, x);
indexed primitive vt = fiber_component(Tangent, C, t);
indexed morphism h: Smooth<C, Line> = pullback(t -> x + t);

indexed reading phys: Reading<C> = (x: Length, t: Time);
indexed scale l0 = 3 of Length;
indexed scale t0 = 2 of Time;
indexed physical PG: PhysicalMetric<C> = interpret(G, reading = phys, gram((l0^-2, 0), (0, t0^-2)));

// The gradient under G: sharp applied to the metric-free differential.
fn gradient(f: Smooth<C, Line>, p: Smooth<Pt, C>) -> Tangent<C> {
    sharp_g(differential(f, p))
}

fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(log: &mut StdErr) -> Int
        !{io.stderr(log)} {
        let grad: Tangent<C> = gradient(h(), chart_at(1, 2));
        let horizontal = log.show_or_exit(vx(grad));
        let vertical = log.show_or_exit(vt(grad));
        0
    })
}
"

def APP_MANIFEST : String :=
  "[package]\nedition = \"2026\"\nname = \"nature_dimension_demo\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n\n[dependencies]\nstd = { path = \"../stdlib\" }\nnature = { path = \"../nature\" }\n"

/-- The application `main` in `app/` with copies of the stdlib in `stdlib/`
and of the nature package in `nature/`, as in the repository. The app and
the nature package both depend on `../stdlib`. -/
def fixture (main : String) : IO Scratch := do
  let s ← stdlibApp "nature dimension" APP_MANIFEST main #[]
  s.copyNature
  return s

def check (s : Scratch) : IO Output := do
  s.checkManifest "app/Vastitas.toml"

def run (s : Scratch) : IO Run := do
  s.checkBuildAndRun "app/Vastitas.toml"

/-- The components (9, 4) of the gradient that `MAIN` shows. -/
def gradient : Run := shows #["vx(grad) = (9, 1)", "vt(grad) = (4, 1)"]

/-- `MAIN` with extra items inserted before `gradient`. -/
def with' (extra : String) : IO String := do
  checkedReplace MAIN "// The gradient under G" s!"{extra}\n// The gradient under G"

def rejects (main : String) (code : String) : IO String := do
  expectCode (← check (← fixture main)) code

def request (s : Scratch) : IO Json := do
  s.captured "app/Vastitas.toml" currentProtocol

def packages (wire : Json) (name : String) : IO (Array Json) := do
  return (← wire["packages"].items).filter (fun (p : Json) => p["name"] == name)

/-- The scaled metric is accepted, and its gradient through the Stage 3
`sharp` is (9, 4): the gradient depends on the units through the Gram
matrix (C18). -/
@[test] def the_scaled_metric_is_accepted_and_its_gradient_is_nine_four : IO Unit := do
  expect! (← run (← fixture MAIN)) == gradient

/-- The application and the package of `nature::dimension` reach one std
package, so the reading of the application's chart is a reading of a
`CInfAffine` object of the one std package (C21). The root package of
`nature` depends on the dimension package and, since the Stage 6
skeleton (#841), on the model and errorbar packages, and re-exports each. -/
@[test] def nature_and_the_application_share_one_std_package : IO Unit := do
  let wire ← request (← fixture MAIN)
  let #[std] := (← packages wire "vastitas_std") | throw <| IO.userError "not 1 item"
  let #[nature] := (← packages wire "vastitas_nature") | throw <| IO.userError "not 1 item"
  let #[dimension] := (← packages wire "vastitas_dimension") | throw <| IO.userError "not 1 item"
  let #[app] := (← packages wire "nature_dimension_demo") | throw <| IO.userError "not 1 item"
  for package in #[dimension, app] do
    let stdDependency :=
        (← package["dependencies"].items).filter (fun (d : Json) => d["alias"] == "std")
    expect! stdDependency.size == 1, s!"{package.compress}"
    expect! (← stdDependency[0]?.must)["target"] == std["source"]
  -- The dimension package depends on std alone, and the root of nature on
  -- the dimension, errorbar and model packages alone, in the order of their
  -- aliases.
  expect! (← dimension["dependencies"].items).size == 1
  let #[model] := (← packages wire "vastitas_model") | throw <| IO.userError "not 1 item"
  let #[errorbar] := (← packages wire "vastitas_errorbar") | throw <| IO.userError "not 1 item"
  expect! nature["dependencies"] ==
      json% [{"alias": "dimension_library", "target": $(dimension["source"])},
       {"alias": "errorbar_library", "target": $(errorbar["source"])},
       {"alias": "model_library", "target": $(model["source"])}]
  -- No std package depends on nature or on its dimension package.
  for name in #["vastitas_std", "vastitas_geometry", "vastitas_differential"] do
    for package in ← packages wire name do
      for dependency in ← package["dependencies"].items do
        expect! dependency["target"] != nature["source"], name
        expect! dependency["target"] != dimension["source"], name

/-- The Euclidean metric of the chart read as (Length, Time) is rejected:
dx² has dimension L² and dt² has dimension T² (C17). The plain std metric
with its evidence and `sharp` stays valid. -/
@[test] def euclid_under_length_and_time_is_rejected_naming_l2_and_t2 : IO Unit := do
  let euclid := "indexed metric E: MetricForm<C> = euclidean;
indexed evidence EInvertible = nondegenerate(E);
indexed primitive sharp_e = sharp(Cotangent, Tangent, using = E, evidence = EInvertible);"
  success (← check (← fixture (← with' euclid)))
  let stderr ← rejects
      (← with'
          s!"{euclid}\nindexed physical PE: PhysicalMetric<C> = interpret(E, reading = phys, euclidean);")
      "E_DIMENSION"
  let message := messageText stderr
  expect! message.contains "L^2" && message.contains "T^2", stderr

/-- A magnitude mismatch and a scale of the wrong dimension are rejected, and
dx² − c²dt² with a speed scale c is accepted (C18). The mismatch has
consistent dimensions, (1/2)·t0⁻² = 1/8 in place of 1/4, so only the
magnitude check rejects it. -/
@[test] def scaled_interpretations_must_match_the_metric_and_its_dimensions : IO Unit := do
  let stderr ← rejects
      (← with'
          "indexed physical Off: PhysicalMetric<C> = interpret(G, reading = phys, gram((l0^-2, 0), (0, frac(1, 2) * t0^-2)));")
      "E_DIMENSION"
  let message := messageText stderr
  expect! message.contains "Off" && message.contains "the magnitude 1/8" &&
        message.contains "has 1/4 there",
    stderr
  let stderr ← rejects
      (← with'
          "indexed scale t3 = 3 of Time;\nindexed physical Wrong: PhysicalMetric<C> = interpret(G, reading = phys, gram((t3^-2, 0), (0, t0^-2)));")
      "E_DIMENSION"
  expect! stderr.contains "Wrong", stderr
  let minkowski ← with'
      ("use nature::dimension::Speed;\n" ++ "indexed scale c = 3 of Speed;\n" ++ "indexed metric M: MetricForm<C> = gram((1, 0), (0, -9));\n" ++ "indexed physical PM: PhysicalMetric<C> = interpret(M, reading = phys, gram((1, 0), (0, -1 * c^2)));")
  success (← check (← fixture minkowski))

/-- Kinds are nominal: `normalized` with a `Wavelength` scale on the `Length`
coordinate is rejected although the dimensions agree, and so is a `Torque`
scale on an `Energy` coordinate (C19). -/
@[test] def normalized_needs_the_kind_of_each_coordinate : IO Unit := do
  success
      (← check
          (← fixture
              (← with'
                  "indexed physical PN: PhysicalMetric<C> = interpret(G, reading = phys, normalized(x: l0, t: t0));")))
  let stderr ← rejects
      (← with'
          ("use nature::dimension::Wavelength;\n" ++ "indexed scale w0 = 3 of Wavelength;\n" ++ "indexed physical PW: PhysicalMetric<C> = interpret(G, reading = phys, normalized(x: w0, t: t0));"))
      "E_DIMENSION"
  expect! stderr.contains "Wavelength", stderr
  let energy :=
      "use nature::dimension::Energy;\n" ++ "use nature::dimension::Torque;\n" ++ "indexed affine Q(SmoothR) = Affine(1)[e];\n" ++ "indexed metric GQ: MetricForm<Q> = gram((1));\n" ++ "indexed reading energy: Reading<Q> = (e: Energy);\n" ++ "indexed scale e0 = 1 of Energy;\n" ++ "indexed scale tau = 1 of Torque;\n"
  success
      (← check
          (← fixture
              (← with'
                  s!"{energy}indexed physical PQ: PhysicalMetric<Q> = interpret(GQ, reading = energy, normalized(e: e0));")))
  let stderr ← rejects
      (← with'
          s!"{energy}indexed physical PT: PhysicalMetric<Q> = interpret(GQ, reading = energy, normalized(e: tau));")
      "E_DIMENSION"
  expect! stderr.contains "Torque", stderr

/-- The LLVM module of the program is byte identical with and without its
nature declarations, and without the nature package at all (C17). -/
@[test] def generated_code_is_byte_identical_without_the_nature_declarations : IO Unit := do
  let generated := fun (s : Scratch) => do
    let emitted ← lowered (← request s)
    return emitted.ir
  let withNature ← fixture MAIN
  let source ← generated withNature
  let without ← fixture (← checkedReplace MAIN NATURE "")
  expect! source == (← generated without)
  -- Without the dependency on nature and its imports.
  let imports :=
      String.join ((MAIN.textLines.filter (·.startsWith "use nature::")).map
          (fun line => s!"{line}\n")).toList
  expect! imports.textLines.size == 4
  let alone ← fixture (← checkedReplace (← checkedReplace MAIN NATURE "") imports "")
  discard <| alone.write "app/Vastitas.toml"
      (← checkedReplace APP_MANIFEST "nature = { path = \"../nature\" }\n" "")
  let wire ← request alone
  expect! (← packages wire "vastitas_nature").isEmpty
  expect! (← packages wire "vastitas_dimension").isEmpty
  expect! source == (← generated alone)
  expect! (← run withNature) == gradient
  expect! (← run alone) == gradient

/-- The module exports exactly the two families, the three base dimensions
and the seven quantity kinds, and nothing else (C21). It is the root module
of the package `vastitas_dimension`, and the one module of the root of
`nature` re-exports it as `nature::dimension`, next to `nature::model` and
`nature::errorbar` (Stage 6, #841). -/
@[test] def dimension_module_exports_exactly_its_names : IO Unit := do
  let wire ← request (← fixture MAIN)
  let #[nature] := (← packages wire "vastitas_nature") | throw <| IO.userError "not 1 item"
  let #[package] := (← packages wire "vastitas_dimension") | throw <| IO.userError "not 1 item"
  let #[root] ← nature["modules"].items | throw <| IO.userError s!"{nature.compress}"
  let #[dimension] ← package["modules"].items | throw <| IO.userError s!"{package.compress}"
  expect! root["path"] == json% []
  expect! dimension["path"] == json% []
  let imports ← Place.of root["imports"]
  (← imports.items).forM removeSpans
  expect! (← imports.get) ==
      json% [{"path": ["dimension_library"], "alias": "dimension", "public": true},
       {"path": ["model_library"], "alias": "model", "public": true},
       {"path": ["errorbar_library"], "alias": "errorbar", "public": true}]
  for items in #["functions", "generics", "methods"] do
    expect! root[items] == json% [], items
  for items in #["imports", "functions", "generics", "methods"] do
    expect! dimension[items] == json% [], items
  expect! dimension["public"] == true
  expect! (root["indexed_declarations"].items?.map (·.size)).getD 0 == 0
  let declarations ← (← dimension["indexed_declarations"].items).mapM (fun (d : Json) => do
        expect! d["public"] == true, s!"{d.compress}"
        return ((← d["name"].text), (← d["kind"].text)))
  expect! declarations ==
      #[
        ("Reading", "family"),
        ("PhysicalMetric", "family"),
        ("L", "base_dimension"),
        ("T", "base_dimension"),
        ("M", "base_dimension"),
        ("Length", "quantity"),
        ("Time", "quantity"),
        ("Mass", "quantity"),
        ("Speed", "quantity"),
        ("Wavelength", "quantity"),
        ("Energy", "quantity"),
        ("Torque", "quantity")]
  -- The families index std's smooth affine objects.
  let families := ((← dimension["indexed_declarations"].items).take 2).map withoutSpans
  let object :=
      json% [{"kind": "object",
        "domain": {"path": ["std", "geometry", "smooth", "affine", "CInfAffine"]}}]
  for (family, representation) in families.zip #["reading", "physical_metric"] do
    expect! family["parameters"] == object, s!"{family.compress}"
    expect! family["representation"] == representation, s!"{family.compress}"
    expect! family["constraints"] == json% [{"kind": "canonical", "object": 0}]
  -- The package declares no reading, scale, interpretation or metric: those
  -- are the application's.
  let kinds := declarations.map (fun (_, kind) => kind)
  for kind in #["reading", "scale", "physical_metric", "metric", "frame"] do
    expect! !kinds.contains kind, kind
  for name in #["Dimension", "Velocity", "Ratio", "Angle", "Celsius", "Metre"] do
    let stderr ← rejects (← with' s!"use nature::dimension::{name};") "E_NAME"
    expect! stderr.contains s!"undefined name '{name}'", stderr

/-- The Stage 6 skeleton (#841): `nature::model` exports exactly the family
`Model` and `nature::errorbar` exactly the families `Calibration`,
`Dataset` and `Comparison`. Each is the root module of a package of its
own that depends on std alone, and each family indexes std's smooth
affine objects, canonically. The kernel accepts the families, and a
program that depends on `nature` and declares none of their declarations
checks. -/
@[test] def model_and_errorbar_modules_export_exactly_their_families : IO Unit := do
  let wire ← request (← fixture MAIN)
  let #[std] := (← packages wire "vastitas_std") | throw <| IO.userError "not 1 item"
  let object :=
      json% [{"kind": "object",
        "domain": {"path": ["std", "geometry", "smooth", "affine", "CInfAffine"]}}]
  for (name, families) in #[
    ("vastitas_model", #[("Model", "model")]),
    ("vastitas_errorbar",
     #[("Calibration", "calibration"), ("Dataset", "dataset"), ("Comparison", "comparison")])] do
    let #[package] := (← packages wire name) | throw <| IO.userError "not 1 item"
    expect! package["dependencies"] == json% [{"alias": "std", "target": $(std["source"])}], name
    let #[module] ← package["modules"].items | throw <| IO.userError s!"{package.compress}"
    expect! module["path"] == json% [], name
    expect! module["public"] == true, name
    for items in #["imports", "functions", "generics", "methods"] do
      expect! module[items] == json% [], s!"{name}: {items}"
    let declarations := (← module["indexed_declarations"].items).map withoutSpans
    let expected := families.map (fun (family, representation) =>
              json% {"name": $(family), "kind": "family", "public": true, "parameters": $(object), "constraints": [{"kind": "canonical", "object": 0}], "representation": $(representation)})
    expect! declarations == expected, name
  -- The families resolve through the root of nature, and no other name
  -- does: the conventions, models and data are the application's.
  success (← check (← fixture (← with' ("use nature::model::Model;
" ++ "use nature::errorbar::Calibration;
" ++ "use nature::errorbar::Dataset;
" ++ "use nature::errorbar::Comparison;"))))
  for name in #[
    "model::hbar_one",
    "model::Convention",
    "errorbar::measured",
    "errorbar::Measured"] do
    let leaf ← (name.pieces "::").back?.must
    let stderr ← rejects (← with' s!"use nature::{name};") "E_NAME"
    expect! stderr.contains s!"undefined name '{leaf}'", s!"{name}: {stderr}"

/-- The module is reachable by item imports, full paths, an alias and a
plain `use nature::dimension;`, since `dimension` is an ordinary name
(#778). `dim`, the geometric operation, is no alias. -/
@[test] def the_dimension_module_is_reachable_by_items_paths_and_an_alias : IO Unit := do
  success
      (← check
          (← fixture
              (← with'
                  ("use nature::dimension as units;\n" ++ "indexed scale s1 = 1 of units::Length;\n" ++ "indexed scale s2 = 2 of nature::dimension::Mass;"))))
  success
      (← check
          (← fixture
              (← with'
                  ("use nature::dimension;\n" ++ "indexed scale s1 = 1 of dimension::Length;"))))
  discard <| rejects (← with' "use nature::dimension as dim;") "E_RESERVED"

/-- A std manifest that depends on nature forms a cycle, since nature depends
on std (C20; `scripts/check_boundaries.py` rejects the edge by itself). -/
@[test] def a_std_manifest_that_depends_on_nature_forms_a_cycle : IO Unit := do
  let s ← fixture MAIN
  let manifest ← checkedReplace (← read (s.path / "stdlib/src/geometry/Vastitas.toml"))
      "[dependencies]\n" "[dependencies]\nnature = { path = \"../../../nature\" }\n"
  discard <| s.write "stdlib/src/geometry/Vastitas.toml" manifest
  discard <| expectCode (← check s) "E_CYCLE"

end Vastitas.Test.NatureDimension
