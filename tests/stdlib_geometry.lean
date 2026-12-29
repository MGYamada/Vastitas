import tests.common

namespace Vastitas.Test.StdlibGeometry

open Lean (Json toJson)
open System (FilePath)

def LIBRARY : IO (Array (String × String)) :=
  return #[
    ("mod.vast", (← read "stdlib/src/geometry/mod.vast")),
    ("scheme/mod.vast", (← read "stdlib/src/geometry/scheme/mod.vast")),
    ("scheme/affine/mod.vast", (← read "stdlib/src/geometry/scheme/affine/mod.vast")),
    ("smooth/mod.vast", (← read "stdlib/src/geometry/smooth/mod.vast")),
    ("smooth/affine/mod.vast", (← read "stdlib/src/geometry/smooth/affine/mod.vast")),
    ("metric/mod.vast", (← read "stdlib/src/geometry/metric/mod.vast")),
    ("frame/mod.vast", (← read "stdlib/src/geometry/frame/mod.vast"))]

def MANIFEST : IO String := read "stdlib/src/geometry/Vastitas.toml"

/-- The `std::differential` package, which the `std` entrypoint re-exports. -/
def DIFFERENTIAL : IO (Array (String × String)) :=
  return #[
    ("Vastitas.toml", (← read "stdlib/src/differential/Vastitas.toml")),
    ("mod.vast", (← read "stdlib/src/differential/mod.vast"))]

/-- The `std::linalg` package, which the `std` entrypoint re-exports. -/
def LINALG : IO (Array (String × String)) :=
  return #[
    ("Vastitas.toml", (← read "stdlib/src/linalg/Vastitas.toml")),
    ("mod.vast", (← read "stdlib/src/linalg/mod.vast")),
    ("spectral/mod.vast", (← read "stdlib/src/linalg/spectral/mod.vast"))]

def DEMO : IO String := read "examples/packages/stdlib/stdlib-geometry/main.vast"

/-- A copy of the geometry package under another version: a package's identity
is its name and version, so a copy with both equal is `E_DUPLICATE` (#1046). -/
def otherVersion : IO String := do
  checkedReplace (← MANIFEST) "version = \"0.1.0\"" "version = \"0.2.0\""

def fixture (source : String) (rewrite : String → String) : IO Scratch := do
  prepareStdlibPackage
  let s ← Scratch.empty "stdlib geometry"
  discard <| s.write "geo/Vastitas.toml" (rewrite (← MANIFEST))
  for (name, source) in ← LIBRARY do
    discard <| s.write s!"geo/{name}" (rewrite source)
  s.copySources ((← root) / "stdlib/target/package") "standard" #[]
  for (name, source) in ← DIFFERENTIAL do
    let source := source.replace "\"../geometry\"" "\"../geo\""
    discard <| s.write s!"differential/{name}" (rewrite source)
  for (name, source) in ← LINALG do
    let source := source.replace "\"../geometry\"" "\"../geo\""
    discard <| s.write s!"linalg/{name}" (rewrite source)
  s.copySources ((← root) / "stdlib/src/algebra") "algebra" #[]
  s.copySources ((← root) / "stdlib/src/category") "category" #[]
  discard <| s.write "standard/Vastitas.toml"
      "[package]\nedition = \"2026\"\nname='vastitas_std'\nversion='0.1.0'\nroot='lib.vast'\n[dependencies]\ngeometry_library={path='../geo'}\ndifferential_library={path='../differential'}\nlinalg_library={path='../linalg'}\ncategory_library={path='../category'}\nalgebra_library={path='../algebra'}\n"
  discard <| s.write "app/Vastitas.toml"
      "[package]\nedition = \"2026\"\nname='app'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\nstd={path='../standard'}\ngeo={path='../geo'}\nsame={path='../geo'}\n"
  discard <| s.write "app/main.vast" (source ++ "\nuse std::algebra::field::QQ;\n")
  return s

def check (s : Scratch) : IO Output := do
  s.checkManifest "app/Vastitas.toml"

def reject (source : String) (code : String) : IO Unit := do
  let result ← check (← fixture source id)
  expect! !result.success, s!"accepted {source}"
  discard <| expectCode result code

def nativeResult (s : Scratch) (expected : Run) : IO Unit := do
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == expected

/-- The program checks, builds and exits with 42, writing nothing. -/
def native (s : Scratch) : IO Unit := do
  nativeResult s (exits 42)

@[test] def pointed_and_smooth_workflows_migrate_without_erasing_abstract_annotations : IO Unit := do
  nativeResult (← fixture (← read "examples/packages/stdlib/stdlib-geometry/pointed/main.vast") id)
      (shows #["scheme::dim(Y) = 3"])
  nativeResult (← fixture (← read "examples/packages/stdlib/stdlib-geometry/smooth/main.vast") id)
      (shows #["smooth::dim(X) = 2"])

@[test] def legacy_examples_with_import_use_the_declared_stdlib_profile : IO Unit := do
  nativeResult (← fixture (← read "examples/book/geometry/pointed.vast") id) (exits 0)
  nativeResult (← fixture (← read "examples/book/geometry/smooth.vast") id) (exits 0)

@[test] def legacy_and_declared_types_share_endpoints_packages_and_primitives : IO Unit := do
  native (← fixture r#"
fn act(X: Scheme, S: Scheme, f: geo::Morphism<X, X>, p: Point<X, S>) -> geo::Point<X, S> {
    apply(f, p)
}
fn main() -> Int {
    let X: Scheme = geo::scheme::Affine(42);
    let S = Base(QQ);
    let p = act(X, S, id(X), geo::scheme::origin(X));
    let boxed: geo::Pointed<geo::scheme::Scheme, std::algebra::field::QQ> = pack { scheme: X, point: p };
    unpack boxed as { witness: Y, fields: [q] };
    let again: Pointed<Scheme, QQ> = pack geo::Pointed<geo::scheme::Scheme, std::algebra::field::QQ> { witness: Y, fields: [apply(geo::scheme::id(Y), q)] };
    unpack again as { scheme: Z, point: z };
    int(geo::scheme::dim(Z))
}
"#
          id)

@[test] def legacy_profile_paths_can_be_coherently_renamed : IO Unit := do
  nativeResult (← fixture (← read "examples/book/geometry/pointed.vast") fun text =>
    (((text.replace "Scheme" "Space").replace "GridQQ" "GridRational").replace "Point" "Position").replace "Morphism" "Arrow") (exits 0)

@[test] def the_export_selects_a_user_coefficient_module_by_identity : IO Unit := do
  let source := r#"use std::algebra::field::Scalars as K;
fn main() -> Int {
    let X = Affine(K, 42);
    let p: Point<X, Base(K)> = origin(X);
    int(dim(X))
}"#
  let s ← fixture source fun text =>
    (text.replace "use algebra::field::QQ;" "use algebra::field::Scalars as QQ;").replace
      "algebra::field::QQ" "algebra::field::Scalars"
  let field ← read (s.path / "algebra/field/mod.vast")
  discard <| s.write "algebra/field/mod.vast" (field ++ "\npub mod Scalars { pub indexed marker Coeff; }\n")
  native s
  discard <| s.write "app/main.vast" (source.replace "field::Scalars" "field::QQ")
  discard <| expectCode (← check s) "E_RING"

@[test] def legacy_geometry_inside_independent_lambdas_is_checked : IO Unit := do
  native (← fixture r#"
fn run(f: Fn<Nat, Int>, n: Nat) -> Int { f(n) }
fn main() -> Int {
    run(fn(n: Nat) -> Int { let X: Scheme = Affine(QQ, n); int(dim(X)) }, 42)
}
"#
          id)
  reject
      "fn main() -> Int { let X = Affine(QQ, 2); let f = fn(n: Int) -> Int { let p: Point<X, Base(QQ)> = origin(X); n }; 0 }"
      "E_CAPTURE"
  reject
      "fn unused(f: Fn<Int, Int>) -> Int { let X = Affine(QQ, 2); let Y = Affine(QQ, 2); let p = apply(id(X), origin(Y)); f(0) } fn main() -> Int { 0 }"
      "E_ENDPOINT"

@[test] def legacy_alias_branches_and_anonymous_outer_endpoints_survive_library_lowering : IO Unit := do
  native (← fixture r#"
fn main() -> Int {
    let X = Affine(QQ, 42);
    let Y = X;
    let Z = if false { X } else { Y };
    let p: Point<Z, Base(QQ)> = apply(compose(id(X), id(Y)), origin(X));
    let anonymous = origin(Affine(QQ, 2));
    let kept = { anonymous };
    let boxed = pack { scheme: Z, point: p };
    unpack boxed as { scheme: W, point: q };
    int(dim(W))
}
"#
          id)

@[test] def legacy_endpoint_base_and_scope_failures_preserve_existing_output : IO Unit := do
  let cases :=
      #[
        ("let X = Affine(QQ, 2); let Y = Affine(QQ, 2); let p = apply(id(X), origin(Y));",
         "E_ENDPOINT"),
        ("let X = Affine(QQ, 2); let Y = Affine(QQ, 2); let f = compose(id(X), id(Y));",
         "E_ENDPOINT"),
        ("let X = Affine(QQ, 2); let p: Point<X, Base(CInfReal)> = origin(X);", "E_BASE"),
        ("let X = Affine(QQ, 2); let p: Point<X, QQ> = origin(X);", "E_TYPE"),
        ("let X = Affine(QQ, 2); let S = Affine(QQ, 0); let p: Point<X, S> = origin(X);", "E_TYPE"),
        ("let X = Affine(QQ, 2); let Y = Affine(QQ, 2); let p = pack { scheme: X, point: origin(Y) };",
         "E_ENDPOINT"),
        ("let p = { let X = Affine(QQ, 2); origin(X) };", "E_ESCAPE"),
        ("let f = { let X = Affine(QQ, 2); id(X) };", "E_ESCAPE"),
        ("let p = { let X = Affine(QQ, 2); let a = pack { scheme: X, point: origin(X) }; unpack a as { scheme: Y, point: q }; q };",
         "E_ESCAPE"),
        ("let X = Affine(QQ, 2); let a: Pointed<CInfScheme, CInfReal> = pack { scheme: X, point: origin(X) };",
         "E_TYPE"),
        ("let X = Affine(QQ, 2); let Y = same_object(X); let p: Point<Y, Base(QQ)> = origin(X);",
         "E_TYPE"),
        ("let X = Affine(QQ, 2); let a = pack { scheme: X, point: origin(X) }; unpack a as { scheme: Y, point: p }; unpack a as { scheme: Z, point: q }; let bad: Point<Y, Base(QQ)> = q;",
         "E_TYPE"),
        ("let X = Affine(QQ, 2); let Y = Affine(QQ, 2); let Z = if true { X } else { Y }; let p: Point<Z, Base(QQ)> = origin(X);",
         "E_TYPE")]
  for (body, code) in cases do
    let s ← fixture s!"fn same_object(X: Scheme) -> Scheme \{ X } fn main() -> Int \{ {body} 0 }" id
    discard <| s.write "program" "preserve this output"
    for mode in #["check", "build"] do
      let mut command ← cli
      command := command.within s.path |>.args #[mode, "--manifest-path", "app/Vastitas.toml"]
      if mode == "build" then
        command := command.args #["-o", "program"]
      let output ← command.output
      expect! !output.success, s!"accepted {body}"
      let error := output.err
      expect! error.contains s!": {code}: ", error
      expect! (← IO.FS.readBinFile (s.path / "program")) == "preserve this output".toUTF8

@[test] def missing_or_ambiguous_profiles_do_not_supply_legacy_meaning : IO Unit := do
  let source := "fn main() -> Int { let X = Affine(QQ, 42); int(dim(X)) }"
  let s ← fixture source id
  discard <| s.write "geo/Vastitas.toml" (← ((← MANIFEST).pieces "[geometry_compat]")[0]?.must)
  expect! !(← check s).success
  discard <| s.write "app/main.vast"
      "fn main() -> Int { let X = geo::scheme::Affine(42); int(geo::scheme::dim(X)) }"
  native s
  discard <| s.write "geo/Vastitas.toml" (← MANIFEST)
  discard <| s.write "other/Vastitas.toml" (← otherVersion)
  for (name, source) in ← LIBRARY do
    discard <| s.write s!"other/{name}" source
  let manifest := (← read (s.path / "app/Vastitas.toml")) ++ "other={path='../other'}\n"
  discard <| s.write "app/Vastitas.toml" manifest
  -- two independent libraries work through explicit names
  native s
  discard <| s.write "app/main.vast" (source ++ "\nuse std::algebra::field::QQ;\n")
  let output ← check s
  expect! !output.success
  expect! output.err.contains "exactly one"

/-- What `DEMO` writes: the sum of the dimensions of its two objects. -/
def demo : Run :=
  shows #["std::arithmetic::generic::add(int(scheme::dim(X)), int(smooth::dim(Y))) = 42"]

@[test] def ordinary_and_smooth_stdlib_packages_preserve_points_and_run : IO Unit := do
  nativeResult (← fixture (← DEMO) id) demo
  nativeResult (← fixture ((← DEMO).replace "scheme::apply" "same::scheme::apply") id) demo

@[test] def coherent_renaming_retains_contracts_without_privileged_geometry_names : IO Unit := do
  let rename := fun (text : String) =>
    ((((text.replace
                        "Scheme" "Space").replace "GridQQ" "GridRational").replace "CInfReal"
                "SmoothScalar").replace "Point" "Position").replace "Morphism" "Arrow"
  nativeResult (← fixture (rename (← DEMO)) rename) demo

/-- The primary message of a rejected check, after its location and code. -/
def endpointMessage (source : String) (rewrite : String → String) : IO String := do
  let stderr ← expectCode (← check (← fixture source rewrite)) "E_ENDPOINT"
  let (_, message) ← ((← stderr.textLines[0]?.must).splitOnce? ": E_ENDPOINT: ").must
  return message

@[test] def library_primitives_explain_rejections_through_their_actual_binding : IO Unit := do
  let crossed := fun (callee : String) =>
    s!"fn main() -> Int \{ let X = geo::scheme::Affine(3); let Y = geo::scheme::Affine(3); let p = {callee}(geo::scheme::id(Y), geo::scheme::origin(X)); 0 }"
  let expected := fun (name : String) =>
    s!"{name} requires a point with target Y (the map's source), but the supplied point has target X"
  for callee in #["apply", "geo::apply", "geo::scheme::apply", "same::scheme::apply"] do
    expect! (← endpointMessage (crossed callee) id) == expected "apply"
  -- A renamed declaration is explained by its own binding, also when the
  -- legacy profile selects it for `apply(...)`.
  let renamed := fun (text : String) =>
    ((text.replace "primitive apply = apply(" "primitive follow = apply(").replace "super::apply;"
            "super::follow;").replace "\"self::apply\"" "\"self::follow\""
  for callee in #["apply", "geo::scheme::follow"] do
    expect! (← endpointMessage (crossed callee) renamed) == expected "follow"
  -- Family failures use the library's own family names.
  let respelledFamilies := fun (text : String) =>
    (text.replace "Point" "Position").replace "Morphism" "Arrow"
  expect! (← endpointMessage
          "fn main() -> Int { let X = Affine(QQ, 2); let p = apply(origin(X), origin(X)); 0 }"
          respelledFamilies) ==
      "apply requires a map of family Arrow, but the supplied map has family Position"
  expect! (← endpointMessage
          "fn main() -> Int { let X = geo::scheme::Affine(2); if geo::scheme::affine::same(geo::scheme::id(X), geo::scheme::id(X)) { 1 } else { 0 } }"
          id) ==
      "same requires a first map of family Over, but the supplied first map has family Morphism"
  -- A coefficient failure is named as such, under any coherent spelling.
  let source :=
      "fn main() -> Int { let X = geo::scheme::Affine(2); let d = geo::smooth::dim(X); 0 }"
  expect! (← endpointMessage source id) ==
      "dim requires an object with coefficient marker CInfReal, but the supplied object X has coefficient marker field::QQ::Coeff"
  let respelled := fun (text : String) =>
    ((text.replace "Scheme" "Space").replace "CInfReal" "SmoothScalar").replace "GridQQ" "GridRational"
  expect! (← endpointMessage (respelled source) respelled) ==
      "dim requires an object with coefficient marker SmoothScalar, but the supplied object X has coefficient marker field::QQ::Coeff"

@[test] def domains_coefficients_and_base_objects_are_separate : IO Unit := do
  reject
      "fn main() -> Int { let X: Object<geo::scheme::Scheme, std::algebra::field::QQ> = geo::smooth::Affine(2); 0 }"
      "E_TYPE"
  reject
      "fn main() -> Int { let X = geo::scheme::Affine(2); let p: geo::Point<X, std::algebra::field::QQ> = geo::scheme::origin(X); 0 }"
      "E_TYPE"
  reject
      "fn main() -> Int { let X = geo::scheme::Affine(2); let Y = geo::smooth::Affine(2); let p: geo::Point<X, Y> = geo::scheme::origin(X); 0 }"
      "E_TYPE"
  reject "fn main() -> Int { let X = geo::scheme::Affine(2); let d = geo::smooth::dim(X); 0 }"
      "E_ENDPOINT"

@[test] def generated_objects_and_opened_witnesses_do_not_collapse : IO Unit := do
  reject
      "fn main() -> Int { let X = geo::scheme::Affine(2); let Y = geo::scheme::Affine(2); let p = geo::scheme::origin(X); let q: geo::Point<Y, geo::scheme::BaseQQ> = p; 0 }"
      "E_TYPE"
  reject
      "fn main() -> Int { let a = geo::scheme::pointed(2); let b = geo::scheme::pointed(2); unpack a as { witness: X, fields: [p] }; unpack b as { witness: Y, fields: [q] }; let wrong: geo::Point<Y, geo::scheme::BaseQQ> = p; 0 }"
      "E_TYPE"

def openedObjectSource (module : String) (domain : String) (marker : String) (base : String)
    (body : String) : String :=
  ((s!"use std::geometry::{module} as g;\n\
         fn open(packed: g::Pointed<g::{domain}, {marker}>) -> Object<g::{domain}, {marker}> \{\n\
         unpack packed as \{ witness: Y, fields: [p] }; Y\n\
         }\nfn main() -> Int \{ {body} }".replace "DOMAIN" domain).replace "MARKER" marker).replace "BASE" base

def capturedWire (s : Scratch) : IO Json := do
  -- The library declares Stage 2 presented affine geometry, so its
  -- closure uses the current schema epoch (#533).
  s.captured "app/Vastitas.toml" currentProtocol

@[test] def opened_objects_survive_blocks_in_both_geometry_modules : IO Unit := do
  for (module, domain, marker, base) in #[
    ("scheme", "Scheme", "std::algebra::field::QQ", "BaseQQ"),
    ("smooth", "CInfScheme", "g::CInfReal", "BaseSmooth")] do
    let source := openedObjectSource module domain marker base r#"
    let packed = g::pointed(41);
    let Z = { unpack packed as { witness: Y, fields: [p] }; Y };
    let Alias = Z;
    let q: g::Point<Alias, g::BASE> = g::apply(g::id(Z), g::origin(Z));
    let repacked = {
        unpack packed as { witness: W, fields: [r] };
        pack g::Pointed<g::DOMAIN, MARKER> { witness: W, fields: [g::apply(g::id(W), r)] }
    };
    unpack repacked as { witness: R, fields: [s] };
    let RAlias = R;
    let kept: g::Point<RAlias, g::BASE> = s;
    let A = open(g::pointed(0));
    let B = open(g::pointed(1));
    int(g::dim(Z) + g::dim(R) + g::dim(A) + g::dim(B))
"#
    let s ← fixture source id
    nativeResult s (exits 83)
    let wire ← capturedWire s
    for mode in #["check", "check-entry"] do
      let response ← kernel wire mode
      expect! response["ok"] == true, s!"{response.compress}"

@[test] def opened_objects_do_not_export_dependent_fields_or_merge_identities : IO Unit := do
  let cases :=
      #[
        ("let escaped = { unpack packed as { witness: Y, fields: [p] }; p };", "E_ESCAPE"),
        ("let escaped = { unpack packed as { witness: Y, fields: [p] }; g::id(Y) };", "E_ESCAPE"),
        ("let Z = { unpack packed as { witness: Y, fields: [p] }; Y }; let W = { unpack packed as { witness: X, fields: [q] }; X }; let wrong: g::Point<W, g::BASE> = g::origin(Z);",
         "E_TYPE"),
        ("let A = open(packed); let B = open(packed); let wrong: g::Point<B, g::BASE> = g::origin(A);",
         "E_TYPE"),
        ("let Z = { unpack packed as { witness: Y, fields: [p] }; Y }; let X = g::Affine(2); let wrong: g::Point<X, g::BASE> = g::origin(Z);",
         "E_TYPE"),
        ("let Z = { unpack packed as { witness: Y, fields: [p] }; Y }; unpack packed as { witness: W, fields: [q] }; let wrong = pack g::Pointed<g::DOMAIN, MARKER> { witness: Z, fields: [q] };",
         "E_ENDPOINT")]
  for (module, domain, marker, base) in #[
    ("scheme", "Scheme", "std::algebra::field::QQ", "BaseQQ"),
    ("smooth", "CInfScheme", "g::CInfReal", "BaseSmooth")] do
    for (body, code) in cases do
      let source :=
          openedObjectSource module domain marker base s!"let packed = g::pointed(2); {body} 0"
      let s ← fixture source id
      discard <| s.write "program" "preserve this output"
      for mode in #["check", "build"] do
        let mut command ← cli
        command := command.within s.path |>.args #[mode, "--manifest-path", "app/Vastitas.toml"]
        if mode == "build" then
          command := command.args #["-o", "program"]
        let output ← command.output
        expect! !output.success, s!"accepted {source}"
        discard <| expectCode output code
        expect! (← IO.FS.readBinFile (s.path / "program")) == "preserve this output".toUTF8
      let wire ← capturedWire s
      for mode in #["check", "check-entry"] do
        let response ← kernel wire mode
        assertWireRejected response code

@[test] def legacy_opened_objects_remain_first_class : IO Unit := do
  for (domain, marker) in #[("Scheme", "QQ"), ("CInfScheme", "CInfReal")] do
    let source := s!"
fn make(n: Nat) -> Pointed<{domain}, {marker}> \{
    let X = Affine({marker}, n);
    pack \{ scheme: X, point: origin(X) }
}
fn open(packed: Pointed<{domain}, {marker}>) -> {domain} \{
    unpack packed as \{ scheme: Y, point: p }; Y
}
fn main() -> Int \{
    let packed = make(41);
    let Z = \{ unpack packed as \{ scheme: Y, point: p }; Y };
    let Alias = Z;
    let q: Point<Alias, Base({marker})> = apply(id(Z), origin(Z));
    let A = open(make(1));
    int(dim(Z) + dim(A))
}
"
    -- Both the flat unit with the legacy geometry and the explicit stdlib
    -- adapter.
    Test.native source #[] (exits 42) "opened-object.vast"
    native (← fixture source id)
    let mismatched :=
        source.replace "let A = open(make(1));"
            s!"let A = open(packed); let B = open(packed); let bad: Point<B, Base({marker})> = origin(A);"
    discard <| Test.reject mismatched "E_TYPE" "opened-object.vast"
    reject mismatched "E_TYPE"

@[test] def presented_affine_geometry_is_usable_from_the_library : IO Unit := do
  -- An application declares morphisms over the library's presented objects:
  -- two D-valued points of the line differ, yet agree on the closed point.
  let source := r#"
use geo::scheme::affine as affine;
use geo::scheme::affine::Over;
use geo::scheme::affine::SpecQQ;
use geo::scheme::affine::Line;
use geo::scheme::affine::DualNumbers;
indexed morphism p: Over<DualNumbers, Line, SpecQQ> = pullback(t -> e);
indexed morphism q: Over<DualNumbers, Line, SpecQQ> = pullback(t -> 0);
indexed morphism closed: Over<SpecQQ, DualNumbers, SpecQQ> = pullback(e -> 0);
fn main() -> Int {
    if affine::same(p(), q()) {
        1
    } else if affine::same(affine::compose(p(), closed()), affine::compose(q(), closed())) {
        42
    } else {
        2
    }
}
"#
  expect! (← (← fixture source id).checkBuildAndRun "app/Vastitas.toml") == exits 42
  -- The library's objects keep their identity: a copy of `Line` is not `Line`.
  reject
      (source.replace "indexed morphism q: Over<DualNumbers, Line, SpecQQ> = pullback(t -> 0);"
          "indexed affine Copy(geo::scheme::affine::AffineQQ) = spec[t] over SpecQQ;\nindexed morphism q: Over<DualNumbers, Copy, SpecQQ> = pullback(t -> 0);")
      "E_ENDPOINT"
  -- Neither the Stage 1 `Scheme` base nor a `CInfScheme` object is a
  -- presented affine object, so neither can index `Over`.
  for object in #["geo::scheme::BaseQQ", "geo::smooth::BaseSmooth"] do
    reject
        s!"fn probe(arrow: geo::scheme::affine::Over<geo::scheme::affine::Line, {object}, geo::scheme::affine::SpecQQ>) -> Int \{ 0 }\nfn main() -> Int \{ 42 }"
        "E_TYPE"

@[test] def copying_the_library_package_does_not_copy_its_nominal_identity : IO Unit := do
  let s ← fixture
      "fn main() -> Int { let X: Object<geo::scheme::Scheme, std::algebra::field::QQ> = other::scheme::Affine(2); 0 }"
      id
  discard <| s.write "other/Vastitas.toml" (← otherVersion)
  for (name, source) in ← LIBRARY do
    discard <| s.write s!"other/{name}" source
  let path := s.path / "app/Vastitas.toml"
  let manifest := (← read path) ++ "other={path='../other'}\n"
  discard <| s.write "app/Vastitas.toml" manifest
  let result ← check s
  expect! !result.success
  discard <| expectCode result "E_TYPE"

@[test] def geometry_and_arithmetic_share_one_checked_closure : IO Unit := do
  let s ← fixture
      "fn main() -> Int { let X = geo::scheme::Affine(20); arithmetic::arithmetic::generic::add(int(geo::scheme::dim(X)), 22) }"
      id
  let path := s.path / "app/Vastitas.toml"
  let manifest := (← read path) ++ "arithmetic={path='../standard'}\n"
  discard <| s.write "app/Vastitas.toml" manifest
  native s

@[test] def dependent_morphism_calls_retain_the_point_test_object_through_repacking : IO Unit := do
  let source := r#"
fn act(X: Object<geo::scheme::Scheme, std::algebra::field::QQ>, Y: Object<geo::scheme::Scheme, std::algebra::field::QQ>, S: Object<geo::scheme::Scheme, std::algebra::field::QQ>, f: geo::Morphism<X, Y>, p: geo::Point<X, S>) -> geo::Point<Y, S> {
    geo::apply(f, p)
}
fn main() -> Int {
    let X = geo::scheme::Affine(42);
    let S = geo::scheme::base();
    let p = act(X, X, S, geo::scheme::id(X), geo::scheme::origin(X));
    let packed = pack geo::Pointed<geo::scheme::Scheme, std::algebra::field::QQ> { witness: X, fields: [p] };
    unpack packed as { witness: Y, fields: [q] };
    int(geo::scheme::dim(Y))
}
"#
  native (← fixture source id)

@[test] def classification_does_not_manufacture_missing_implementation_capabilities : IO Unit := do
  for capabilities in #["origin", "dim", ""] do
    let result ← check (← fixture "fn main() -> Int { 42 }" (·.replace "capabilities(origin, dim)" s!"capabilities({capabilities})"))
    expect! !result.success, s!"accepted incomplete implementation: {capabilities}"
    discard <| expectCode result "E_TYPE"

@[test] def public_reexports_retain_family_and_arithmetic_function_identity : IO Unit := do
  let s ← fixture r#"
use std::geometry::scheme as scheme;
use std::geometry::smooth as smooth;
fn main() -> Int {
    let X = scheme::Affine(20);
    let p: geo::Point<X, scheme::BaseQQ> = scheme::origin(X);
    let q: smooth::Point<X, scheme::BaseQQ> = same::scheme::apply(scheme::id(X), p);
    let sum = if true { std::arithmetic::integers::int_add } else { arithmetic::arithmetic::integers::int_add };
    sum(int(scheme::dim(X)), 22)
}
"#
      id
  let manifest := (← read (s.path / "app/Vastitas.toml")) ++ "arithmetic={path='../standard'}\n"
  discard <| s.write "app/Vastitas.toml" manifest
  native s

@[test] def private_support_and_future_geometry_namespaces_are_not_public : IO Unit := do
  reject "pub use geo::Objects as Exposed; fn main() -> Int { 0 }" "E_VISIBILITY"
  for module in #["complex", "symplectic", "variety", "kahler"] do
    reject s!"use std::geometry::{module} as future; fn main() -> Int \{ 0 }" "E_NAME"
  reject "fn std::arithmetic::generic::add(x: Int, y: Int) -> Int { 0 } fn main() -> Int { 0 }"
      "E_OWNER"

@[test] def original_arithmetic_entrypoint_still_accepts_legacy_geometry : IO Unit := do
  let s ← Scratch.empty "legacy std geometry"
  discard <| s.write "app/Vastitas.toml"
      s!"[package]\nedition = \"2026\"\nname='app'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\nstd=\{path='{(← root) / "stdlib"}'}\n"
  discard <| s.write "app/main.vast"
      "use std::algebra::field::QQ; fn main() -> Int { let X = Affine(QQ, 20); std::arithmetic::generic::add(int(dim(X)), 22) }"
  native s

@[test] def kernel_reconstructs_module_visibility_and_geometry_contracts_from_wire : IO Unit := do
  let s ← fixture (← DEMO) id
  let original ← capturedWire s
  expect! (← kernel original "check")["ok"] == true
  expect! (← kernel original "check-entry")["ok"] == true
  let geo ← ((← original["packages"].items).findIdx?
      (fun (p : Json) => p["name"] == "vastitas_geometry")).must
  let scheme ← ((← original["packages"][geo]["modules"].items).findIdx?
      (fun (m : Json) => m["path"] == json% ["scheme"])).must
  for (mutation, code) in #[
    ("private module", "E_VISIBILITY"),
    ("wrong base", "E_TYPE"),
    ("forged owner", "E_PROTOCOL"),
    ("missing capability", "E_TYPE")] do
    let raw ← Place.of original
    let module := raw["packages"][geo]["modules"][scheme]
    match mutation with
    | "private module" => module["public"].set (json% false)
    | "wrong base" =>
      let origin ← (← (← module["indexed_declarations"].items).findM? (fun d => do return (← d["name"].get) == Json.str "origin")).must
      origin["binding"]["base_object"]["path"].set (json% ["package", "smooth", "BaseSmooth"])
    | "forged owner" => module["indexed_declarations"][0]["owner"].set (json% "stdlib")
    | _ =>
      let implementation ← (← (← module["indexed_declarations"].items).findM? (fun d => do return (← d["name"].get) == Json.str "GridQQ")).must
      implementation["capabilities"].set (json% [])
    for mode in #["check", "check-entry"] do
      assertWireRejected (← kernel (← raw.get) mode) code

/-- The compiler locates each role using its TOML value in the declaring
manifest. The checker names only the package label and role (#704, #730). -/
@[test] def an_invalid_export_names_its_package_its_manifest_and_the_entry : IO Unit := do
  for (key, before, after, code, reason) in #[
    ("scheme.origin",
     "origin = \"self::scheme::origin\"",
     "origin = \"self::scheme::dim\"",
     "E_TYPE",
     " does not match its declared finite contracts: `scheme.origin` names `vastitas_geometry::scheme::dim`, which does not fit that entry"),
    ("scheme.base_object",
     "base_object = \"self::scheme::BaseQQ\"",
     "base_object = \"self::smooth::BaseSmooth\"",
     "E_TYPE",
     " does not match its declared finite contracts: `scheme.base_object` names `vastitas_geometry::smooth::BaseSmooth`, which does not fit that entry"),
    ("smooth.marker",
     "marker = \"self::smooth::CInfReal\"",
     "marker = \"algebra::field::QQ\"",
     "E_TYPE",
     " does not match its declared finite contracts: `scheme.marker` and `smooth.marker` name one marker, `vastitas_algebra::field::QQ::Coeff`"),
    ("point",
     "point = \"self::Point\"",
     "point = \"self::Morphism\"",
     "E_TYPE",
     " does not match its declared finite contracts: `point` names `vastitas_geometry::Morphism`, which does not fit that entry"),
    ("smooth.identity",
     "identity = \"self::smooth::id\"",
     "identity = \"self::smooth::Missing\"",
     "E_NAME",
     ", entry `smooth.identity`: undefined name 'Missing' in this module"),
    ("apply",
     "apply = \"self::apply\"",
     "apply = \"self::scheme\"",
     "E_TYPE",
     ", entry `apply`: expected an indexed declaration"),
    ("scheme.dimension",
     "dimension = \"self::scheme::dim\"",
     "dimension = \"self::scheme::Missing\"",
     "E_NAME",
     ", entry `scheme.dimension`: undefined name 'Missing' in this module")] do
    let manifest ← checkedReplace (← MANIFEST) before after
    let s ← fixture "fn main() -> Int { 42 }" id
    discard <| s.write "geo/Vastitas.toml" manifest
    let error ← expectCode (← check s) code
    let line := (← ((← MANIFEST).splitOnce? before).must).1.textLines.size + 1
    let column := (← (after.offset? '"').must) + 1
    let response ← kernel (← capturedWire s) "check"
    assertWireRejected response code
    expect! response["diagnostics"][0]["geometry_entry"] ==
        json% {"source": "vastitas_geometry@0.1.0/Vastitas.toml", "key": $(key)}
    let root ← IO.FS.realPath s.path
    let expected :=
        s!"{root / "geo/Vastitas.toml"}:{line}:{column}: {code}: the geometry compatibility export of package `vastitas_geometry` (vastitas_geometry@0.1.0/Vastitas.toml){reason}\n"
    expect! error == expected, after

@[test] def geometry_export_positions_follow_toml_values_not_path_text : IO Unit := do
  let s ← fixture "fn main() -> Int { 42 }" id
  let manifest :=
      (← checkedReplace (← MANIFEST) "origin = \"self::scheme::origin\""
              "# λ and a decoy: origin = \"self::scheme::Missing\"\n  'origin'  =  \"self::scheme::\\u004dissing\"").replace
          "\n" "\r\n"
  discard <| s.write "geo/Vastitas.toml" manifest
  let error ← expectCode (← check s) "E_NAME"
  let line := (← (manifest.textLines.findIdx? (·.contains "'origin'")).must) + 1
  expect! error.contains s!"geo/Vastitas.toml:{line}:16: E_NAME", error
  expect! error.contains "scheme.origin", error

@[test] def raw_compatibility_roles_and_misplaced_exports_are_rejected : IO Unit := do
  let s ← fixture (← read "examples/book/geometry/pointed.vast") id
  let original ← capturedWire s
  expect! (← kernel original "check")["ok"] == true
  let geo ← ((← original["packages"].items).findIdx?
      (fun (p : Json) => p["name"] == "vastitas_geometry")).must
  for (mutation, code) in #[
    ("missing profile", "E_TYPE"),
    ("wrong base", "E_TYPE"),
    ("wrong origin", "E_TYPE"),
    ("same marker", "E_TYPE"),
    ("wrong point", "E_TYPE"),
    ("unknown field", "E_PROTOCOL"),
    ("dimension spelling", "E_PROTOCOL"),
    ("null profile", "E_PROTOCOL")] do
    let raw ← Place.of original
    let package := raw["packages"][geo]
    match mutation with
    | "missing profile" => discard <| package.erase "geometry_compat"
    | "wrong base" =>
      package["geometry_compat"]["scheme"]["base_object"].set (json% "self::smooth::BaseSmooth")
    | "wrong origin" =>
      package["geometry_compat"]["scheme"]["origin"].set (json% "self::scheme::dim")
    | "same marker" => package["geometry_compat"]["smooth"]["marker"].set (json% "algebra::field::QQ")
    | "wrong point" => package["geometry_compat"]["point"].set (json% "self::Morphism")
    | "unknown field" => package["geometry_compat"]["trusted"].set (json% true)
    -- The wire spells the slot of `dim(…)` `dim`; the manifest's key
    -- `dimension` is no wire field.
    | "dimension spelling" =>
      let setting := package["geometry_compat"]["scheme"]
      let slot ← setting.erase "dim"
      setting["dimension"].set (← slot.must)
    | _ => package["geometry_compat"].set Json.null
    for mode in #["check", "check-entry"] do
      assertWireRejected (← kernel (← raw.get) mode) code
  -- An export belongs to a package, not to the envelope.
  let flat ← Place.of (← request "fn main() -> Int { 42 }" "flat.vast")
  flat["geometry_compat"].set original["packages"][geo]["geometry_compat"]
  assertWireRejected (← kernel (← flat.get) "check-entry") "E_PROTOCOL"

end Vastitas.Test.StdlibGeometry
