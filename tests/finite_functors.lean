import tests.common

/-! A named finite functor is independently checked even when no body uses it. -/
namespace Vastitas.Test.FiniteFunctors

open Lean (Json toJson)
open System (FilePath)

def CLOSURE : IO String := read "examples/packages/finite-functor/src/main.vast"

def CHAIN : IO String := read "tests/fixtures/finite-chain.vast"

def S3 : IO String := read "examples/packages/finite-category/src/main.vast"

def MANIFEST : String := "app/Vastitas.toml"

def localClosure : IO String := do
  checkedReplace (← CLOSURE) "use std::category::Functor as Mapping;"
      "indexed schema Mapping = finite_functor;"

def declaration (wire : Place) (name : String) : IO Place := do
  (← (← wire["packages"][0]["modules"][0]["indexed_declarations"].items).findM?
      (fun d => do return (← d["name"].get) == Json.str name)).must

@[test] def functor_grammar_rejects_unknown_schemas_and_wrong_argument_counts : IO Unit := do
  let scratch ← Scratch.empty "finite functor grammar"
  for (from', to) in #[
    ("Mapping = finite_functor;", "Mapping = finite_mapping;"),
    ("finite_functor(C, C, onObj, onArr)", "finite_functor(C, C, onObj)"),
    ("finite_functor(C, C, onObj, onArr)", "finite_functor(C, C, onObj, onArr, ids)")] do
    scratch.writePackage "app" (← checkedReplace (← localClosure) from' to) ""
    let error ← expectCode (← scratch.checkManifest MANIFEST) "E_PARSE"
    expect! error.contains "main.vast:", error

@[test] def closure_endofunctor_checks_executes_and_preserves_all_path_spans : IO Unit := do
  let scratch ← Scratch.empty "finite closure"
  let source ← localClosure
  scratch.writePackage "app" source ""
  let wire ← Place.of (← scratch.captured MANIFEST 10)
  let offset ← (← wire["root_source"]["offset"].get).nat
  expect! (← (← declaration wire "Mapping")["schema_kind"].get) == Json.str "finite_functor"
  let instance' ← declaration wire "Closure"
  expect! (← instance'["kind"].get) == Json.str "instance"
  expect! ((← instance'.get).get? "graph").isNone
  let fields ← instance'["functor"].get
  expect! (← fields.fields).size == 4
  for (reference, expected) in #[
    ((← instance'["schema"].get), "Mapping"),
    (fields["source"], "C"),
    (fields["target"], "C"),
    (fields["objects"], "onObj"),
    (fields["arrows"], "onArr")] do
    expect! reference["path"] == json% [$(expected)]
    let start := (← reference["span"]["start"].nat) - offset
    let end' := (← reference["span"]["end"].nat) - offset
    expect! source.cut start end' == expected
  expect! fields["source"]["span"] != fields["target"]["span"]
  prepareStdlibPackage
  let example' := (← root) / "examples/packages/finite-functor/Vastitas.toml"
  expect! (← scratch.checkBuildAndRun example'.toString) == exits 0
  wire["packages"][0]["modules"][0]["indexed_declarations"].reverse
  let result ← kernel (← wire.get) "check-entry"
  expect! result["ok"] == true, s!"{result.compress}"

@[test] def object_and_arrow_projections_cross_distinct_nominal_categories : IO Unit := do
  let lib :=
      ((← ((← CHAIN).splitOnce? "fn main").must).1.replace "indexed finite"
              "pub indexed finite").replace "indexed instance C" "pub indexed instance C"
  let lib := s!"{lib}pub indexed instance Twin : Small = finite_graph(Obj, Arr, s, t, ids, comp);"
  let app := "use lib::C as Input;
indexed instance Forget : Mapping = finite_functor(Input, Terminal, onObj, onArr);
indexed schema Mapping = finite_functor;
indexed schema Small = finite_category;
indexed instance Terminal : Small = finite_graph(Apex, Identity, src, dst, ids, comp);
indexed finite Apex { pt; }
indexed finite Identity { id; }
indexed table src(Identity) -> Apex { (id) => pt; }
indexed table dst(Identity) -> Apex { (id) => pt; }
indexed table ids(Apex) -> Identity { (pt) => id; }
indexed table comp(Identity, Identity) -> Identity where composable(src, dst) { (id, id) => id; }
indexed table onObj(Input::objects) -> Apex { (lo) => pt; (hi) => pt; }
indexed table onArr(Input::arrows) -> Identity { (leftId) => id; (up) => id; (rightId) => id; }
fn atApex(x: lib::Obj<>) -> Apex<> { finite::lookup::<Forget::objects>(x) }
fn atIdentity(f: lib::Arr<>) -> Identity<> { finite::lookup::<Forget::arrows>(f) }
fn atHom(arrow: Hom<Input, lib::Obj::lo, lib::Obj::hi>) -> Hom<Terminal, Apex::pt, Apex::pt> {
    finite::lookup::<Forget::arrows>(arrow)
}
fn main() -> Int {
    if atApex(lib::Obj::hi) == Apex::pt && atIdentity(lib::Arr::up) == Identity::id &&
       atHom(Input::up) == Terminal::id { 42 } else { 1 }
}"
  let scratch ← Scratch.empty "finite functor to terminal category"
  scratch.writePackage "lib" lib ""
  scratch.writePackage "app" app "lib={path='../lib'}"
  expect! (← scratch.checkBuildAndRun MANIFEST) == exits 42
  for (from', to, code) in #[
    ("functor(Input, Terminal", "functor(Terminal, Input", "E_FUNCTOR"),
    ("atHom(Input::up)", "atHom(lib::Twin::up)", "E_TYPE"),
    ("atHom(Input::up)", "atHom(Input::leftId)", "E_TYPE"),
    ("Hom<Terminal, Apex::pt, Apex::pt>", "Hom<Input, lib::Obj::lo, lib::Obj::hi>", "E_TYPE"),
    ("Forget::arrows>(arrow)", "Forget::objects>(arrow)", "E_TYPE"),
    ("functor(Input, Terminal", "functor(lib::Twin, Terminal", "E_TYPE"),
    ("atApex(lib::Obj::hi)", "atApex(Apex::pt)", "E_TYPE"),
    ("-> Identity<> { finite::lookup", "-> lib::Arr<> { finite::lookup", "E_TYPE")] do
    discard <| scratch.write "app/main.vast" (← checkedReplace app from' to)
    discard <| expectCode (← scratch.checkManifest MANIFEST) code

@[test] def exported_functor_projects_its_private_tables_from_the_defining_package : IO Unit := do
  let lib :=
      ((← ((← localClosure).splitOnce? "fn closeObject").must).1.replace "indexed finite"
              "pub indexed finite").replace "indexed instance Closure"
          "pub indexed instance Closure"
  let app := "use lib::Closure as F;
indexed finite Bit { off; on; }
indexed table onObj(Bit) -> Bit { (off) => off; (on) => on; }
fn main() -> Int {
    if finite::lookup::<F::objects>(lib::Obj::lo) == lib::Obj::hi &&
       finite::lookup::<F::arrows>(lib::Arr::up) == lib::Arr::rightId { 42 } else { 1 }
}"
  let scratch ← Scratch.empty "imported finite functor"
  scratch.writePackage "lib" lib ""
  scratch.writePackage "app" app "lib={path='../lib'}"
  expect! (← scratch.checkBuildAndRun MANIFEST) == exits 42
  discard <| scratch.write "app/main.vast" (← checkedReplace app "F::objects" "lib::onObj")
  discard <| expectCode (← scratch.checkManifest MANIFEST) "E_VISIBILITY"

@[test] def unused_functor_checks_signatures_endpoints_identity_and_composition : IO Unit := do
  let scratch ← Scratch.empty "unused finite functor laws"
  let source ← localClosure
  let closure := (← (source.splitOnce? "fn closeObject").must).1
  let group := (← ((← S3).splitOnce? "fn composeArrow").must).1
  -- Inversion in S3 preserves endpoints and identities, but reverses composition.
  let inversion := "indexed schema Mapping = finite_functor;
indexed table onObj(Obj) -> Obj { (o) => o; }
indexed table invert(Arr) -> Arr {
    (p012) => p012; (p021) => p021; (p102) => p102;
    (p120) => p201; (p201) => p120; (p210) => p210;
}
indexed instance F : Mapping = finite_functor(S3, S3, onObj, invert);"
  let s3 := s!"{group}{inversion}"
  for (source, reason) in #[
    ((← checkedReplace closure "(up) => rightId;" "(up) => up;"), "endpoint"),
    ((← checkedReplace closure "onObj, onArr" "onArr, onObj"), "nominal"),
    ((← checkedReplace closure " : Mapping" " : Small"), "schema"),
    ((← checkedReplace closure "onObj(Obj)" "onObj(Twin)").replace "indexed finite Obj"
         "indexed finite Twin { lo; hi; }\nindexed finite Obj",
     "nominal"),
    ((← checkedReplace s3 "(p012) => p012;" "(p012) => p021;"), "identit"),
    (s3, "composition")] do
    scratch.writePackage "app" s!"{source}\nfn main() -> Int \{ 0 }" ""
    let error ← expectCode (← scratch.checkManifest MANIFEST) "E_FUNCTOR"
    expect! error.contains reason, error

@[test] def raw_functor_rejects_forged_paths_and_ambiguous_constructor_records : IO Unit := do
  let scratch ← Scratch.empty "finite functor forged wire"
  scratch.writePackage "app" (← localClosure) ""
  let wire ← Place.of (← scratch.captured MANIFEST 10)
  let graph ← (← declaration wire "C")["graph"].get
  for (field, path) in #[("source", "Obj"), ("target", "Mapping"), ("arrows", "s")] do
    let tampered ← Place.of (← wire.get)
    (← declaration tampered "Closure")["functor"][field]["path"].set (json% [$(path)])
    for mode in #["check", "check-entry"] do
      assertWireRejected (← kernel (← tampered.get) mode) "E_FUNCTOR"
  let ambiguous ← Place.of (← wire.get)
  (← declaration ambiguous "Closure")["graph"].set graph
  let neither ← Place.of (← wire.get)
  discard <| (← declaration neither "Closure").erase "functor"
  let unknown ← Place.of (← wire.get)
  (← declaration unknown "Closure")["functor"]["trusted"].set (json% true)
  for malformed in #[ambiguous, neither, unknown] do
    assertWireRejected (← kernel (← malformed.get) "check-entry") "E_PROTOCOL"

@[test] def vacuous_maps_from_empty_category_accept_but_cannot_be_reversed : IO Unit := do
  let source := s!"{(← CHAIN)}
indexed finite EObj \{}
indexed finite EArr \{}
indexed table es(EArr) -> EObj \{}
indexed table et(EArr) -> EObj \{}
indexed table eids(EObj) -> EArr \{}
indexed table ecomp(EArr, EArr) -> EArr where composable(es, et) \{}
indexed instance Empty : Small = finite_graph(EObj, EArr, es, et, eids, ecomp);
indexed schema Mapping = finite_functor;
indexed table onObj(EObj) -> Obj \{}
indexed table onArr(EArr) -> Arr \{}
indexed instance F : Mapping = finite_functor(Empty, C, onObj, onArr);"
  let scratch ← Scratch.empty "empty category functor"
  scratch.writePackage "app" source ""
  success (← scratch.checkManifest MANIFEST)
  let reverse :=
      ((source.replace "onObj(EObj) -> Obj" "onObj(Obj) -> EObj").replace "onArr(EArr) -> Arr"
              "onArr(Arr) -> EArr").replace "functor(Empty, C" "functor(C, Empty"
  discard <| scratch.write "app/main.vast" reverse
  discard <| expectCode (← scratch.checkManifest MANIFEST) "E_FINITE_TABLE"

@[test] def changing_to_an_equivalent_category_instance_invalidates_the_functor_revision : IO Unit := do
  let scratch ← Scratch.empty "finite functor revision"
  let source :=
      s!"{(← localClosure)}\nindexed instance D : Small = finite_graph(Obj, Arr, s, t, ids, comp);"
  scratch.writePackage "app" source ""
  let original ← scratch.captured MANIFEST 10
  let evidence ← kernel original "function-revision"
  expect! evidence["ok"] == true, s!"{evidence.compress}"
  discard <| scratch.write "app/main.vast" (← checkedReplace source "functor(C, C," "functor(C, D,")
  let other ← Place.of (← scratch.captured MANIFEST 10)
  let result ← kernel (← other.get) "check"
  expect! result["ok"] == true, s!"{result.compress}"
  other["expected_function_revision"].set evidence["function_revision"]
  assertWireRejected (← kernel (← other.get) "check-entry") "E_FUNCTION_REVISION"

end Vastitas.Test.FiniteFunctors
