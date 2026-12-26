import tests.common

namespace Vastitas.Test.FiniteOpposite

open Lean (Json toJson)
open System (FilePath)

def S3 : IO String := read "llvm/fixtures/opposite-s3/main.vast"

def CHAIN : IO String := read "tests/fixtures/finite-chain.vast"

def MANIFEST : String := "app/Vastitas.toml"

@[test] def nested_opposites_select_the_composition_order_at_the_named_depth : IO Unit := do
  let p ← Scratch.empty "nested opposite views"
  p.copyStdlib stdlibPackages #[]
  let mut views := ""
  let mut parent := "S3"
  for depth in [1:18 + 1] do
    let name := s!"View{depth}"
    views := views ++ s!"indexed instance {name} : Category = Opposite<{parent}>;\n"
    parent := name
  let source ← checkedReplace (← S3)
      "indexed instance R : Category = Opposite<S3>;\nindexed instance RR : Category = Opposite<R>;"
      views
  let source := (source.replace "RR::" "View18::").replace "R::" "View17::"
  let source ← checkedReplace source "finite_functor(R, S3" "finite_functor(View17, S3"
  p.writePackage "app" source "std={path='../stdlib'}"
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  -- Skipping one link flips both downstream views. All arrows still have
  -- the same endpoints, but inversion ceases to preserve composition.
  discard <| p.write "app/main.vast"
      (← checkedReplace source "View9 : Category = Opposite<View8>"
          "View9 : Category = Opposite<View7>")
  expect! (← expectCode (← p.checkManifest MANIFEST) "E_FUNCTOR").contains "composition"

@[test] def inversion_uses_the_covariant_functor_checker_on_the_opposite_of_s3 : IO Unit := do
  let p ← Scratch.empty "noncommuting opposite"
  p.copyStdlib stdlibPackages #[]
  let source ← checkedReplace (← S3) "mapped == Arr::p201"
      "mapped == Arr::p201 && finite::lookup::<Inversion::arrows>(R::p120) == S3::p201"
  p.writePackage "app" source "std={path='../stdlib'}"
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  let ir ← (← p.command "check" MANIFEST).args
          #[
            "--llvm-preview",
            "--target-triple",
            "x86_64-unknown-linux-gnu",
            "--data-layout",
            "e-p:64:64"]
      |>.output
  success ir
  expect! (← utf8 ir.stdout).contains "define i32 @main() {"
  do
    let result ← (← p.command "build" MANIFEST).args #["--llvm-preview", "-o", "opposite"] |>.output
    success result
    expect! (← (Command.new (p.path / "opposite")).output).code == some 42
  -- A graph slot accepts a table ID. Dropping the orientation at this
  -- boundary would turn an opposite composition into its original operation.
  let copy :=
      "indexed instance Copy : Category = finite_graph(R::objects, R::arrows, R::source, R::target, R::identities, R::composition);"
  let raw := (← S3).replace "fn main()" s!"{copy}\nfn main()"
  discard <| p.write "app/main.vast" raw
  expect! (← expectCode (← p.checkManifest MANIFEST) "E_CATEGORY").contains "named view"
  discard <| p.write "app/main.vast" (raw.replace copy (copy.replace "R::" "RR::"))
  success (← p.checkManifest MANIFEST)
  -- Every S3 arrow has the same endpoints. Each mutation must fail the composition law.
  for changed in #[
    (← checkedReplace (← S3) "finite_functor(R, S3" "finite_functor(S3, S3"),
    (← checkedReplace (← S3) "(p120) => p201; (p201) => p120;"
        "(p120) => p120; (p201) => p201;")] do
    discard <| p.write "app/main.vast" changed
    expect! (← expectCode (← p.checkManifest MANIFEST) "E_FUNCTOR").contains "composition"

@[test] def the_opposite_swaps_endpoints_and_keeps_the_selected_category_nominal : IO Unit := do
  let p ← Scratch.empty "opposite of a chain"
  let decls := (← ((← CHAIN).splitOnce? "fn main").must).1
  let source := s!"{decls}
indexed instance R : Small = Opposite<C>;
indexed schema MapOf = finite_functor;
indexed schema Cell = finite_nat_trans;
indexed schema Iso = finite_iso;
indexed table objId(Obj) -> Obj \{ (lo) => lo; (hi) => hi; }
indexed table arrId(Arr) -> Arr \{ (up) => up; (leftId) => leftId; (rightId) => rightId; }
indexed instance IdR : MapOf = finite_functor(R, R, objId, arrId);
indexed instance UnitR : Cell = finite_nat_trans(IdR, IdR, R::identities);
indexed table L() -> Obj \{ () => lo; }
indexed table LId() -> Arr \{ () => leftId; }
indexed instance Trivial : Iso = finite_iso(R, L, L, LId, LId);
fn up() -> Hom<R, R::objects::hi, Obj::lo> \{ R::up }
fn main() -> Int \{
    let transported = finite::lookup::<IdR::arrows>(up());
    let result = finite::lookup::<R::composition>(up(), R::rightId);
    if transported == R::up && result == R::up && finite::lookup::<R::source>(Arr::up) == Obj::hi &&
       finite::lookup::<R::target>(Arr::up) == Obj::lo &&
       finite::lookup::<UnitR::components>(Obj::hi) == Arr::rightId &&
       finite::lookup::<Trivial::inverse>() == R::leftId \{ 42 } else \{ 7 }
}"
  p.writePackage "app" source ""
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  for (from', to, code) in #[
    ("R::objects::hi, Obj::lo", "Obj::lo, Obj::hi", "E_TYPE"),
    ("IdR::arrows>(up())", "IdR::arrows>(C::up)", "E_TYPE"),
    ("up(), R::rightId", "up(), C::rightId", "E_TYPE"),
    ("Opposite<C>", "Opposite<R>", "E_CYCLE"),
    ("Opposite<C>", "Opposite<Arr>", "E_CATEGORY"),
    ("indexed instance R : Small",
     "indexed schema Other = finite_category;\nindexed instance R : Other",
     "E_CATEGORY")] do
    discard <| p.write "app/main.vast" (← checkedReplace source from' to)
    discard <| expectCode (← p.checkManifest MANIFEST) code
  discard <| p.write "app/main.vast" source
  let wire ← p.captured MANIFEST 10
  let revision := (← kernel wire "function-revision")["function_revision"]
  let forged ← Place.of wire
  let view ← (← (← forged["packages"][0]["modules"][0]["indexed_declarations"].items).findM?
      (fun d => do return (← d["name"].get) == Json.str "R")).must
  view["trusted_laws"].set (json% true)
  assertWireRejected (← kernel (← forged.get) "check-entry") "E_PROTOCOL"
  let changed :=
      (← checkedReplace source "indexed instance R :"
              "indexed instance D : Small = finite_graph(Obj, Arr, s, t, ids, comp);\nindexed instance R :").replace
          "Opposite<C>" "Opposite<D>"
  discard <| p.write "app/main.vast" changed
  let wire ← Place.of (← p.captured MANIFEST 10)
  expect! (← kernel (← wire.get) "check")["ok"] == true
  wire["expected_function_revision"].set revision
  assertWireRejected (← kernel (← wire.get) "check-entry") "E_FUNCTION_REVISION"

end Vastitas.Test.FiniteOpposite
