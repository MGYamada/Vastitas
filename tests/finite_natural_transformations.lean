import tests.common

/-! Finite naturality is checked from the selected functors and component table. -/
namespace Vastitas.Test.FiniteNaturalTransformations

open Lean (Json toJson)
open System (FilePath)

def EXAMPLE : IO String := read "examples/packages/finite-natural-transformation/src/main.vast"

def S3 : IO String := read "examples/packages/finite-category/src/main.vast"

def MANIFEST : String := "app/Vastitas.toml"

def localSource : IO String := do
  return (((← EXAMPLE).replace "use std::category::Category;"
                  "indexed schema Category = finite_category;").replace
              "use std::category::Functor;" "indexed schema Functor = finite_functor;").replace
          "use std::category::NatTrans;" "indexed schema NatTrans = finite_nat_trans;"

def decl (wire : Place) (name : String) : IO Place := do
  (← (← wire["packages"][0]["modules"][0]["indexed_declarations"].items).findM?
      (fun d => do return (← d["name"].get) == Json.str name)).must

@[test] def closure_unit_uses_the_standard_schema_and_retains_component_path_spans : IO Unit := do
  let p ← Scratch.empty "natural transformation example"
  prepareStdlibPackage
  let example' := (← root) / "examples/packages/finite-natural-transformation/Vastitas.toml"
  expect! (← p.checkBuildAndRun example'.toString) == exits 0
  let source ← localSource
  p.writePackage "app" source ""
  let wire ← Place.of (← p.captured MANIFEST 10)
  let offset ← (← wire["root_source"]["offset"].get).nat
  expect! (← (← decl wire "NatTrans")["schema_kind"].get) == Json.str "finite_nat_trans"
  let eta ← decl wire "Eta"
  expect! (← eta["kind"].get) == Json.str "instance"
  expect! (← (pure ((← eta.get).get? "graph").isNone) <&&> (return ((← eta.get).get?
      "functor").isNone))
  let fields ← eta["transformation"].get
  expect! (← fields.fields).size == 3
  for (path, name) in #[
    ((← eta["schema"].get), "NatTrans"),
    (fields["source"], "Id"),
    (fields["target"], "Closure"),
    (fields["components"], "etaAt")] do
    expect! path["path"] == json% [$(name)]
    let at' := fun (key : String) => do return (← path["span"][key].nat) - offset
    expect! source.cut (← at' "start") (← at' "end") == name
  wire["packages"][0]["modules"][0]["indexed_declarations"].reverse
  expect! (← kernel (← wire.get) "check-entry")["ok"] == true

@[test] def nominal_parallel_functors_and_component_types_are_required_even_when_unused : IO Unit := do
  let source ← localSource
  let declarations := (← (source.splitOnce? "fn componentAt").must).1
  let fixture := s!"{declarations}
indexed instance D : Category = finite_graph(Obj, Arr, s, t, ids, comp);
indexed finite Twin \{ lo; hi; }
fn main() -> Int \{ 0 }"
  let p ← Scratch.empty "invalid component source"
  for (from', to, reason) in #[
    ("finite_functor(C, C, closeObj",
     "finite_functor(D, C, closeObj",
     "same nominal source and target"),
    ("finite_functor(C, C, closeObj",
     "finite_functor(C, D, closeObj",
     "same nominal source and target"),
    ("Eta : NatTrans", "Eta : Functor", "schema"),
    ("finite_nat_trans(Id, Closure",
     "finite_nat_trans(C, Closure",
     "source must name a finite functor"),
    ("etaAt(Obj)", "etaAt(Twin)", "nominal source object"),
    ("(lo) => up; (hi) => rightId;", "(lo) => leftId; (hi) => rightId;", "incorrect endpoints")] do
    p.writePackage "app" (← checkedReplace fixture from' to) ""
    let error ← expectCode (← p.checkManifest MANIFEST) "E_NAT_TRANS"
    expect! error.contains reason, error
  for replacement in #[
    "finite_nat_trans(Id, Closure)",
    "finite_nat_trans(Id, Closure, etaAt, s)"] do
    p.writePackage "app"
        (← checkedReplace fixture "finite_nat_trans(Id, Closure, etaAt)" replacement) ""
    discard <| expectCode (← p.checkManifest MANIFEST) "E_PARSE"

@[test] def conjugation_in_s3_distinguishes_both_sides_of_the_naturality_equation : IO Unit := do
  let group := (← ((← S3).splitOnce? "fn composeArrow").must).1
  -- h = p120; G(f) = h f h⁻¹ gives G(f) h = h f for every f in S3.
  let source := s!"{group}
indexed schema Mapping = finite_functor;
indexed table obj(Obj) -> Obj \{ (o) => o; }
indexed table same(Arr) -> Arr \{
    (p012) => p012; (p021) => p021; (p102) => p102;
    (p120) => p120; (p201) => p201; (p210) => p210;
}
indexed table conjugate(Arr) -> Arr \{
    (p012) => p012; (p021) => p210; (p102) => p021;
    (p120) => p120; (p201) => p201; (p210) => p102;
}
indexed instance F : Mapping = finite_functor(S3, S3, obj, same);
indexed instance G : Mapping = finite_functor(S3, S3, obj, conjugate);
indexed schema Transformation = finite_nat_trans;
indexed instance H : Transformation = finite_nat_trans(F, G, h);
indexed table h(Obj) -> Arr \{ (o) => p120; }
fn main() -> Int \{ if finite::lookup::<H::components>(Obj::o) == Arr::p120 \{ 42 } else \{ 1 } }"
  let p ← Scratch.empty "noncommutative naturality"
  p.writePackage "app" source ""
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  for other in #["finite_nat_trans(F, F, h)", "finite_nat_trans(G, F, h)"] do
    discard <| p.write "app/main.vast" (← checkedReplace source "finite_nat_trans(F, G, h)" other)
    let error ← expectCode (← p.checkManifest MANIFEST) "E_NAT_TRANS"
    expect! error.contains "naturality", error
  discard <| p.write "app/main.vast" source
  let wire ← Place.of (← p.captured MANIFEST 10)
  -- Recreate the ill-commuting Id ⇒ Id square directly in untrusted wire.
  (← decl
          wire "H")["transformation"]["target"]["path"].set (json% ["F"])
  for mode in #["check", "check-entry"] do
    assertWireRejected (← kernel (← wire.get) mode) "E_NAT_TRANS"

@[test] def component_projection_across_categories_uses_the_defining_packages_private_table : IO Unit := do
  let source ← localSource
  let declarations :=
      (← (source.splitOnce? "indexed instance Eta").must).1.replace "indexed finite Arr"
          "pub indexed finite Arr"
  let lib := s!"{declarations}
pub indexed finite UObj \{ pt; }
indexed finite UArr \{ triv; }
indexed table us(UArr) -> UObj \{ (triv) => pt; }
indexed table uid(UObj) -> UArr \{ (pt) => triv; }
indexed table uc(UArr, UArr) -> UArr where composable(us, us) \{ (triv, triv) => triv; }
indexed instance UnitCat : Category = finite_graph(UObj, UArr, us, us, uid, uc);
indexed table lowObj(UObj) -> Obj \{ (pt) => lo; }
indexed table lowArr(UArr) -> Arr \{ (triv) => leftId; }
indexed table highObj(UObj) -> Obj \{ (pt) => hi; }
indexed table highArr(UArr) -> Arr \{ (triv) => rightId; }
indexed instance Low : Functor = finite_functor(UnitCat, C, lowObj, lowArr);
indexed instance High : Functor = finite_functor(UnitCat, C, highObj, highArr);
pub indexed instance Shift : NatTrans = finite_nat_trans(Low, High, arrowAt);
indexed table arrowAt(UObj) -> Arr \{ (pt) => up; }"
  let app := "use lib::Shift as E;
indexed finite Local { pt; }
indexed table arrowAt(Local) -> Local { (pt) => pt; }
fn main() -> Int { if finite::lookup::<E::components>(lib::UObj::pt) == lib::Arr::up { 42 } else { 1 } }"
  let p ← Scratch.empty "exported natural transformation"
  p.writePackage "lib" lib ""
  p.writePackage "app" app "lib={path='../lib'}"
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  for (from', to, code) in #[
    ("E::components", "lib::arrowAt", "E_VISIBILITY"),
    ("lib::UObj::pt", "Local::pt", "E_TYPE"),
    ("E::components", "E::objects", "E_NAT_TRANS")] do
    discard <| p.write "app/main.vast" (← checkedReplace app from' to)
    discard <| expectCode (← p.checkManifest MANIFEST) code

@[test] def malformed_or_forged_transformation_records_fail_without_output : IO Unit := do
  let p ← Scratch.empty "malformed transformation"
  p.writePackage "app" (← localSource) ""
  let wire ← Place.of (← p.captured MANIFEST 10)
  let graph ← (← decl wire "C")["graph"].get
  let functor ← (← decl wire "Closure")["functor"].get
  for (field, record) in #[("graph", graph), ("functor", functor)] do
    let copy ← Place.of (← wire.get)
    (← decl
            copy "Eta")[field].set record
    assertWireRejected (← kernel (← copy.get) "check-entry") "E_PROTOCOL"
  for (field, path) in #[("source", "NatTrans"), ("target", "C"), ("components", "sameObj")] do
    let copy ← Place.of (← wire.get)
    (← decl
            copy "Eta")["transformation"][field]["path"].set (json% [$(path)])
    assertWireRejected (← kernel (← copy.get) "check-entry") "E_NAT_TRANS"
  (← decl
          wire "Eta")["transformation"]["natural"].set (json% true)
  assertWireRejected (← kernel (← wire.get) "check-entry") "E_PROTOCOL"

@[test] def replay_rejects_an_equal_component_table_with_a_new_nominal_owner : IO Unit := do
  let source :=
      s!"{(← localSource)}\nindexed table etaBt(Obj) -> Arr \{ (lo) => up; (hi) => rightId; }"
  let p ← Scratch.empty "natural transformation revision"
  p.writePackage "app" source ""
  let old ← kernel (← p.captured MANIFEST 10) "function-revision"
  expect! old["ok"] == true, s!"{old.compress}"
  discard <| p.write "app/main.vast" (← checkedReplace source "Closure, etaAt)" "Closure, etaBt)")
  let changed ← Place.of (← p.captured MANIFEST 10)
  let accepted ← kernel (← changed.get) "check"
  expect! accepted["ok"] == true, s!"{accepted.compress}"
  changed["expected_function_revision"].set old["function_revision"]
  assertWireRejected (← kernel (← changed.get) "check-entry") "E_FUNCTION_REVISION"

end Vastitas.Test.FiniteNaturalTransformations
