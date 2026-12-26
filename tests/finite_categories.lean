import tests.common

/-! Finite category instances go through the public parser and independent checker. -/
namespace Vastitas.Test.FiniteCategories

open Lean (Json toJson)
open System (FilePath)

def S3 : IO String := read "examples/packages/finite-category/src/main.vast"

def CHAIN : IO String := read "tests/fixtures/finite-chain.vast"

@[test] def s3_and_partial_composition_check_independently : IO Unit := do
  for source in #[(← S3), (← CHAIN)] do
    let p ← Scratch.empty "finite category"
    p.writePackage "app" source ""
    let wire ← p.captured "app/Vastitas.toml" 10
    let result ← kernel wire "check"
    expect! result["ok"] == true, s!"{result.compress}"
    let forged ← Place.of wire
    let inst ← (← (← forged["packages"][0]["modules"][0]["indexed_declarations"].items).findM?
        (fun d => do return (← d["kind"].get) == Json.str "instance")).must
    inst["schema"].set (← inst["graph"]["objects"].get)
    let result ← kernel (← forged.get) "check-entry"
    assertWireRejected result "E_CATEGORY"

@[test] def wrong_composition_law_and_wrong_sparse_domain_reject : IO Unit := do
  for (bad, code, reason) in #[
    ((← S3).replace "(p021, p021) => p012" "(p021, p021) => p021", "E_CATEGORY", "associativity"),
    ((← CHAIN).replace "(rightId, up) => up;" "(up, rightId) => up;",
     "E_FINITE_TABLE",
     "not composable"),
    ((← CHAIN).replace "(rightId, up) => up;" "(rightId, up) => rightId;",
     "E_CATEGORY",
     "identity law"),
    ((← CHAIN).replace "(hi) => rightId;" "(hi) => leftId;", "E_CATEGORY", "incorrect endpoints"),
    (((← CHAIN).replace "indexed schema Small"
             "indexed finite Other { lo; hi; }\nindexed schema Small").replace "finite_graph(Obj,"
         "finite_graph(Other,",
     "E_CATEGORY",
     "nominal endpoints")] do
    expect! (← (pure (bad != (← S3))) <&&> (return bad != (← CHAIN)))
    let p ← Scratch.empty "finite category law"
    p.writePackage "app" bad ""
    let wire ← p.captured "app/Vastitas.toml" 10
    let result ← kernel wire "check"
    assertWireRejected result code
    expect! (← result["diagnostics"][0]["message"].text).contains reason, s!"{result.compress}"

@[test] def category_projections_follow_the_instance_owner_and_remain_checked : IO Unit := do
  let lib :=
      (((← CHAIN).replace "indexed schema Small" "pub indexed schema Small").replace
              "indexed instance C" "pub indexed instance C").replace "fn main() -> Int { 0 }" ""
  let app := "use lib::C as Chosen;
indexed finite Obj { shadow; }
indexed table reflect(Chosen::objects) -> Chosen::objects { (lo) => hi; (hi) => lo; }
indexed instance Clone : lib::Small = finite_graph(Chosen::objects, Chosen::arrows, Chosen::source, Chosen::target, Chosen::identities, Chosen::composition);
fn main() -> Int { 0 }"
  let p ← Scratch.empty "finite projections"
  p.writePackage "lib" lib ""
  p.writePackage "app" app "lib={path='../lib'}"
  success (← p.checkManifest "app/Vastitas.toml")
  let wire ← p.captured "app/Vastitas.toml" 10
  for mode in #["check", "check-entry"] do
    let result ← kernel wire mode
    expect! result["ok"] == true, s!"{result.compress}"
  let forged ← Place.of wire
  let projected ← (← (← (← (← forged["packages"].items).flatMapM
              (fun pkg => pkg["modules"].items)).flatMapM
          (fun m => m["indexed_declarations"].items)).findM?
      (fun decl => do return (← decl["name"].get) == Json.str "Clone")).must
  projected["graph"]["comp"].set (← projected["graph"]["ids"].get)
  assertWireRejected (← kernel (← forged.get) "check") "E_CATEGORY"
  -- The underlying object carrier is private; exporting an instance does
  -- not grant the caller direct namespace visibility or write authority.
  for (bad, code) in #[
    (app.replace "table reflect(Chosen::objects)" "table reflect(lib::Obj)", "E_VISIBILITY"),
    (app.replace "Chosen::identities" "Chosen::unknown", "E_CATEGORY"),
    (app.replace "Chosen::composition" "Clone::composition", "E_CYCLE"),
    (app.replace "use lib::C as Chosen;"
         "indexed instance Chosen : lib::Small = finite_graph(Clone::objects, Clone::arrows, Clone::source, Clone::target, Clone::identities, Clone::composition);",
     "E_CYCLE")] do
    p.writePackage "app" bad "lib={path='../lib'}"
    let result ← kernel (← p.captured "app/Vastitas.toml" 10) "check"
    assertWireRejected result code

@[test] def a_projection_can_refer_to_a_later_instance : IO Unit := do
  let p ← Scratch.empty "finite projection independent of declaration order"
  let forward := "indexed table reflect(C::objects) -> C::objects { (lo) => hi; (hi) => lo; }\n"
  p.writePackage "app" s!"{forward}{(← CHAIN)}" ""
  let result ← kernel (← p.captured "app/Vastitas.toml" 10) "check"
  expect! result["ok"] == true, s!"{result.compress}"

@[test] def concrete_hom_checks_category_and_endpoints_on_the_native_path : IO Unit := do
  let lib :=
      ((← CHAIN).replace "indexed instance C" "pub indexed instance C").replace
          "fn main() -> Int { 0 }" ""
  let app := "use lib::C as M;
fn keep(f: Hom<M, M::objects::lo, M::objects::hi>) -> Hom<M, M::objects::lo, M::objects::hi> { f }
fn main() -> Int { if keep(M::up) == M::up { 42 } else { 1 } }"
  let p ← Scratch.empty "finite hom across a private carrier"
  p.writePackage "lib" lib ""
  p.writePackage "app" app "lib={path='../lib'}"
  expect! (← p.checkBuildAndRun "app/Vastitas.toml") == exits 42

def changeIndex (value : Place) : IO Bool := do
  let some hom ← value.first? (·["kind"] == "finite_hom") | return false
  hom["source"]["path"].set (json% ["Obj", "hi"])
  return true

@[test] def concrete_hom_rejects_wrong_endpoints_raw_tags_and_identical_graph_clones : IO Unit := do
  let base := (← CHAIN).replace "fn main() -> Int { 0 }" "
indexed instance D : Small = finite_graph(Obj, Arr, s, t, ids, comp);
fn keep(f: Hom<C, Obj::lo, Obj::hi>) -> Hom<C, Obj::lo, Obj::hi> { f }
fn main() -> Int { if keep(C::up) == C::up { 42 } else { 1 } }"
  let p ← Scratch.empty "finite hom nominal indices"
  for (from', to) in #[
    ("keep(C::up)", "keep(C::leftId)"),
    ("keep(C::up)", "keep(D::up)"),
    ("keep(C::up)", "keep(Arr::up)"),
    ("keep(C::up)", "keep(0)"),
    ("keep(C::up)", "keep(C::missing)"),
    ("Hom<C, Obj::lo, Obj::hi>", "Hom<C, Obj::hi, Obj::lo>"),
    ("Hom<C, Obj::lo, Obj::hi>", "Hom<C, Obj::lo, Obj::missing>"),
    ("Hom<C, Obj::lo, Obj::hi>", "Hom<C, Arr::up, Obj::hi>"),
    ("Hom<C, Obj::lo, Obj::hi>", "Hom<Small, Obj::lo, Obj::hi>")] do
    p.writePackage "app" (base.replace from' to) ""
    discard <| expectCode (← p.checkManifest "app/Vastitas.toml") "E_TYPE"
  p.writePackage "app" base ""
  let wire ← Place.of (← p.captured "app/Vastitas.toml" 10)
  expect! (← changeIndex wire)
  for mode in #["check", "check-entry"] do
    assertWireRejected (← kernel (← wire.get) mode) "E_TYPE"

/-- Two objects, their identities and `parallel` arrows from `a` to `b`. The
law check costs composable pairs times arrows, 2(m+1)(m+2) for m parallel
arrows, against the 1,000,000-unit elaboration budget. -/
def parallelArrows (parallel : Nat) : String :=
  let arrows := String.join ((Array.range parallel).map (fun i => s!"f{i};")).toList
  let ends := fun (obj : String) =>
    String.join ((Array.range parallel).map (fun i => s!"(f{i}) => {obj};")).toList
  let comp :=
      String.join ((Array.range parallel).map
          (fun i => s!"(f{i}, lo) => f{i}; (hi, f{i}) => f{i};")).toList
  s!"indexed finite Obj \{ a; b; }
indexed finite Arr \{ lo; hi; {arrows} }
indexed table s(Arr) -> Obj \{ (lo) => a; (hi) => b; {ends "a"} }
indexed table t(Arr) -> Obj \{ (lo) => a; (hi) => b; {ends "b"} }
indexed table ids(Obj) -> Arr \{ (a) => lo; (b) => hi; }
indexed table comp(Arr, Arr) -> Arr where composable(s, t) \{ (lo, lo) => lo; (hi, hi) => hi; {comp} }
indexed schema Small = finite_category;
indexed instance C : Small = finite_graph(Obj, Arr, s, t, ids, comp);
fn main() -> Int \{ 0 }"

@[test] def law_work_is_bounded_before_the_laws_are_enumerated : IO Unit := do
  let p ← Scratch.empty "finite category law budget"
  -- 705 parallel arrows cost 2 * 706 * 707 = 998,284 units; 706 cost
  -- 2 * 707 * 708 = 1,001,112. With 2,000 arrows even the composable pairs
  -- exceed the budget, so the table check stops before forming them.
  p.writePackage "app" (parallelArrows 705) ""
  let wire ← p.captured "app/Vastitas.toml" 10
  expect! (← kernel wire "check")["ok"] == true
  for (parallel, reason) in #[
    (706, "finite category law checks exceed the bounded profile"),
    (1998, "finite composability check exceeds the profile")] do
    p.writePackage "app" (parallelArrows parallel) ""
    let wire ← p.captured "app/Vastitas.toml" 10
    for mode in #["check", "check-entry"] do
      let result ← kernel wire mode
      assertWireRejected result "E_LIMIT"
      let message ← result["diagnostics"][0]["message"].text
      expect! message.contains reason, s!"{parallel}: {result.compress}"

end Vastitas.Test.FiniteCategories
