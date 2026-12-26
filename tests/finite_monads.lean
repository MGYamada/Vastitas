import tests.common

/-! A finite monad retains both natural transformations as part of its structure. -/
namespace Vastitas.Test.FiniteMonads

open Lean (Json toJson)
open System (FilePath)

def EXAMPLE : IO String := read "examples/packages/finite-monad/src/main.vast"

def MANIFEST : String := "app/Vastitas.toml"

def C2 : String := "indexed schema Cat = finite_category;
indexed schema Map = finite_functor;
indexed schema Transformation = finite_nat_trans;
indexed schema Structure = finite_monad;
indexed finite Obj { o; }
indexed finite Arr { e; s; }
indexed table pt(Arr) -> Obj { (e) => o; (s) => o; }
indexed table identity(Obj) -> Arr { (o) => e; }
indexed table group(Arr, Arr) -> Arr where composable(pt, pt) {
    (e, e) => e; (e, s) => s; (s, e) => s; (s, s) => e;
}
indexed instance C : Cat = finite_graph(Obj, Arr, pt, pt, identity, group);
indexed table sameObj(Obj) -> Obj { (o) => o; }
indexed table sameArr(Arr) -> Arr { (e) => e; (s) => s; }
indexed instance T : Map = finite_functor(C, C, sameObj, sameArr);
indexed table involution(Obj) -> Arr { (o) => s; }
indexed instance Trivial : Transformation = finite_nat_trans(T, T, identity);
indexed instance Twist : Transformation = finite_nat_trans(T, T, involution);
indexed instance A : Structure = finite_monad(C, T, Trivial, Trivial);
indexed instance B : Structure = finite_monad(C, T, Twist, Twist);"

def localExample : IO String := do
  let mut source ← EXAMPLE
  for (name, kind) in #[
    ("Category", "finite_category"),
    ("Functor", "finite_functor"),
    ("NatTrans", "finite_nat_trans"),
    ("Monad", "finite_monad")] do
    source :=
        (← checkedReplace source s!"use std::category::{name};" s!"indexed schema {name} = {kind};")
  return source

@[test] def kleisli_callback_and_forwarded_operand_execute_both_producer_results : IO Unit := do
  let work ← Scratch.empty "native Kleisli producers"
  let packages := #["llvm/fixtures/kleisli-callback", "llvm/fixtures/kleisli-forward"]
  work.copyStdlib stdlibPackages #[]
  for package in #["monad", (← packages[0]?.must), (← packages[1]?.must)] do
    work.copySources ((← root) / package) package #[]
  let path := "llvm/fixtures/kleisli-callback/main.vast"
  let original ← read (work.path / path)
  let alternative ← checkedReplace original "Obj::o> { C::s }" "Obj::o> { C::e }"
  let backends := #[#[], #["--llvm-preview"]]
  for (source, expected) in #[(original, 42), (alternative, 7)] do
    discard <| work.write path source
    for (index, package) in packages.enumerated do
      let manifest := s!"{package}/Vastitas.toml"
      let receipt := work.path / s!"revision-{index}.json"
      let build := fun (flags : Array String) => do
        (← work.command "build" manifest).args flags
            |>.arg "--expect-function-revision"
            |>.arg receipt
            |>.args #["-o", "native"]
            |>.output
      if (← receipt.pathExists) then
        for flags in backends do
          discard <| expectCode (← build flags) "E_FUNCTION_REVISION"
      let revision ← (← work.command "check" manifest).arg "--print-function-revision" |>.output
      success revision
      IO.FS.writeBinFile receipt revision.stdout
      for flags in backends do
        success (← build flags)
        expect! (← (Command.new (work.path / "native")).output).code == some expected,
          s!"{package} {repr flags}"

@[test] def static_hom_callables_keep_their_declaring_package_and_fiber : IO Unit := do
  let (chain, _) ← ((← read "tests/fixtures/finite-chain.vast").splitOnce? "fn main").must
  let public' :=
      (chain.replace "indexed instance C :" "pub indexed instance C :").replace "indexed finite Obj"
          "pub indexed finite Obj"
  let models := s!"{public'}
        fn upArrow() -> Hom<C, Obj::lo, Obj::hi> \{ C::up }
        pub fn provider() -> Fn<(), Hom<C, Obj::lo, Obj::hi>> \{ upArrow }
        pub fn run(k: Fn<(), Hom<C, Obj::lo, Obj::hi>>) -> Hom<C, Obj::lo, Obj::hi> \{ k() }
        pub fn applyArrow(k: Fn<Hom<C, Obj::lo, Obj::hi>, Hom<C, Obj::lo, Obj::hi>>,
            f: Hom<C, Obj::lo, Obj::hi>) -> Hom<C, Obj::lo, Obj::hi> \{ k(f) }"
  let app := s!"{chain}
        use models::Obj as Vertices;
        fn localArrow() -> Hom<C, Obj::lo, Obj::hi> \{ C::up }
        fn main() -> Int \{
            let k: Fn<(), Hom<models::C, Vertices::lo, Vertices::hi>> = models::provider();
            let identity = fn(f: Hom<models::C, Vertices::lo, Vertices::hi>)
                -> Hom<models::C, Vertices::lo, Vertices::hi> \{ f };
            if models::applyArrow(identity, models::run(k)) == models::C::up \{ 42 } else \{ 7 }
        }"
  let p ← Scratch.empty "nominal Hom callback"
  p.writePackage "models" models ""
  p.writePackage "app" app "models={path='../models'}"
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  let wire ← Place.of (← p.captured MANIFEST 10)
  let run ← (← (← (← (← wire["packages"].items).flatMapM
              (fun package => package["modules"].items)).flatMapM
          (fun module => module["functions"].items)).findM?
      (fun f => do return (← f["name"].get) == Json.str "run")).must
  let result := run["params"][0]["ty"]["return_type"]
  expect! (← result["target"]["path"].get) == json% ["Obj", "hi"]
  result["target"]["path"].set (json% ["Obj", "lo"])
  assertWireRejected (← kernel (← wire.get) "check") "E_TYPE"
  for (from', to) in #[
    ("models::provider()", "localArrow"),
    ("Vertices::hi>>", "Vertices::lo>>"),
    ("Fn<(), Hom<models::C", "Fn<Unit, Hom<models::C")] do
    discard <| p.write "app/main.vast" (← checkedReplace app from' to)
    discard <| expectCode (← p.checkManifest MANIFEST) "E_TYPE"

@[test] def nested_callbacks_with_an_empty_hom_result_are_audited_without_a_sample_arrow : IO Unit := do
  let (chain, _) ← ((← read "tests/fixtures/finite-chain.vast").splitOnce? "fn main").must
  let source := s!"{chain}
        fn run(k: Fn<(), Hom<C, Obj::hi, Obj::lo>>) -> Hom<C, Obj::hi, Obj::lo> \{ k() }
        fn nested(g: Fn<(), Fn<(), Hom<C, Obj::hi, Obj::lo>>>) -> Hom<C, Obj::hi, Obj::lo> \{
            run(g())
        }
        fn main() -> Int \{ 42 }"
  let p ← Scratch.empty "empty Hom result in a nested callable"
  p.writePackage "app" source ""
  success (← p.checkManifest MANIFEST)
  discard <| p.write "app/main.vast" (← checkedReplace source "run(g())" "C::up")
  discard <| expectCode (← p.checkManifest MANIFEST) "E_TYPE"

@[test] def kleisli_projections_use_the_visible_monad_and_its_private_maps : IO Unit := do
  let declarations ← localExample
  let models :=
      (((← (declarations.splitOnce? "pub fn unitAt").must).1.replace "indexed finite Obj"
                  "pub indexed finite Obj").replace "indexed instance C :"
              "pub indexed instance C :").replace "indexed instance M :" "pub indexed instance M :"
  let library := s!"{models}
        indexed instance Hidden : Monad = finite_monad(C, Closure, Eta, Mu);
        pub fn first<Mdl: Monad, X: Obj<Mdl::category>>()
            -> Hom<Mdl::category, X, Mdl::T<X>> \{ finite::lookup::<Mdl::unit>(X) }"
  let app := "use models::C;
        use models::Obj;
        indexed finite Arr { trap; }
        indexed table closeArr(Arr) -> Arr { (trap) => trap; }
        fn mapped(f: Hom<models::M::category, Obj::lo, Obj::hi>)
              -> Hom<models::M::category, models::M::T<Obj::lo>, models::M::T<Obj::hi>> {
            finite::lookup::<models::M::arrows>(f)
        }
        fn main() -> Int {
            let u = models::first::<models::M, Obj::lo>();
            if u == C::up && mapped(u) == C::rightId { 42 } else { 1 }
        }"
  let p ← Scratch.empty "private Kleisli projections"
  p.writePackage "models" library ""
  p.writePackage "app" app "models={path='../models'}"
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  for (from', to) in #[
    ("models::M::arrows", "models::closeArr"),
    ("models::M::T<Obj::lo>", "models::Hidden::T<Obj::lo>"),
    ("::<models::M, Obj::lo>", "::<models::Hidden, Obj::lo>")] do
    discard <| p.write "app/main.vast" (← checkedReplace app from' to)
    discard <| expectCode (← p.checkManifest MANIFEST) "E_VISIBILITY"

@[test] def kleisli_inference_cannot_recover_a_monad_from_a_hom_or_an_expected_type : IO Unit := do
  let source := s!"{C2}
        fn current<M: Structure, X: Obj<M::category>>()
            -> Hom<M::category, X, M::T<X>> \{ finite::lookup::<M::unit>(X) }
        fn keep<M: Structure, X: Obj<M::category>, Y: Obj<M::category>>(
            f: Hom<M::category, X, Y>) -> Hom<M::category, X, Y> \{ f }
        fn main() -> Int \{
            let a: Hom<C,Obj::o,Obj::o> = current::<A,Obj::o>();
            let b: Hom<C,Obj::o,Obj::o> = current::<B,Obj::o>();
            if a == C::e && keep::<B,Obj::o,Obj::o>(b) == C::s \{ 0 } else \{ 1 }
        }"
  let p ← Scratch.empty "ambiguous Kleisli indices"
  p.writePackage "app" source ""
  expect! (← p.checkBuildAndRun MANIFEST) == exits 0
  for (from', to) in #[
    ("current::<A,Obj::o>()", "current()"),
    ("keep::<B,Obj::o,Obj::o>(b)", "keep(b)"),
    ("current::<A,Obj::o>()", "current::<C,Obj::o>()")] do
    discard <| p.write "app/main.vast" (← checkedReplace source from' to)
    discard <| expectCode (← p.checkManifest MANIFEST) "E_TYPE"

def decl (wire : Place) (name : String) : IO Place := do
  (← (← wire["packages"][0]["modules"][0]["indexed_declarations"].items).findM?
      (fun d => do return (← d["name"].get) == Json.str name)).must

@[test] def closure_monad_exercises_both_projections_and_preserves_four_named_paths : IO Unit := do
  let p ← Scratch.empty "closure monad"
  prepareStdlibPackage
  let manifest := (← root) / "examples/packages/finite-monad/Vastitas.toml"
  expect! (← p.checkBuildAndRun manifest.toString) == exits 0
  let source ← localExample
  p.writePackage "app" source ""
  let wire ← Place.of (← p.captured MANIFEST 10)
  let offset ← (← wire["root_source"]["offset"].get).nat
  expect! (← (← decl wire "Monad")["schema_kind"].get) == Json.str "finite_monad"
  let m ← decl wire "M"
  expect! (← m["kind"].get) == Json.str "instance"
  expect! (← #["graph", "functor", "transformation"].allM
      (fun key => do return ((← m.get).get? key).isNone))
  let fields ← m["monad"].get
  expect! (← fields.fields).size == 4
  for (field, name) in #[
    ("category", "C"),
    ("functor", "Closure"),
    ("unit", "Eta"),
    ("multiplication", "Mu")] do
    let path := fields[field]
    expect! path["path"] == json% [$(name)]
    let at' := fun (key : String) => do return (← path["span"][key].nat) - offset
    expect! source.cut (← at' "start") (← at' "end") == name
  wire["packages"][0]["modules"][0]["indexed_declarations"].reverse
  let result ← kernel (← wire.get) "check-entry"
  expect! result["ok"] == true, s!"{result.compress}"

@[test] def exact_target_unit_identity_and_squared_functor_source_are_independently_required : IO Unit := do
  let source :=
      s!"{(← localExample)}\nindexed instance Other : Category = finite_graph(Obj, Arr, s, t, ids, comp);"
  let p ← Scratch.empty "invalid monad"
  -- Each replacement still leaves lawful named functors and natural transformations.
  for (from', to) in #[
    ("finite_monad(C, Closure", "finite_monad(Other, Closure"),
    ("M : Monad", "M : NatTrans"),
    ("Closure, Eta, Mu)", "Closure, Mu, Mu)"),
    ("Closure, Eta, Mu)", "Closure, Eta, Eta)"),
    ("finite_nat_trans(Id, Closure, etaAt)", "finite_nat_trans(Id, Twice, etaAt)"),
    ("finite_nat_trans(Twice, Closure, muAt)", "finite_nat_trans(Twice, Twice, muAt)")] do
    p.writePackage "app" (← checkedReplace source from' to) ""
    discard <| expectCode (← p.checkManifest MANIFEST) "E_MONAD"
  p.writePackage "app"
      (← checkedReplace source "finite_monad(C, Closure, Eta, Mu)" "finite_monad(C, Closure, Eta)")
      ""
  discard <| expectCode (← p.checkManifest MANIFEST) "E_PARSE"

@[test] def two_structures_on_one_endofunctor_select_distinct_units_and_multiplications : IO Unit := do
  let p ← Scratch.empty "two monads on same functor"
  let app := s!"{C2}
fn main() -> Int \{
    if finite::lookup::<A::unit>(Obj::o) == Arr::e &&
       finite::lookup::<A::multiplication>(Obj::o) == Arr::e &&
       finite::lookup::<B::unit>(Obj::o) == Arr::s &&
       finite::lookup::<B::multiplication>(Obj::o) == Arr::s \{ 42 } else \{ 1 }
}"
  p.writePackage "app" app ""
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  for (eta, mu) in #[("Trivial", "Twist"), ("Twist", "Trivial")] do
    let bad ← checkedReplace app "T, Twist, Twist)" s!"T, {eta}, {mu})"
    discard <| p.write "app/main.vast" bad
    let error ← expectCode (← p.checkManifest MANIFEST) "E_MONAD"
    expect! error.contains "unit", error

@[test] def a_natural_multiplication_can_fail_the_associativity_diagram : IO Unit := do
  -- Adjoin an absorbing zero to C2. T sends every arrow to e; consequently
  -- μ Tμ is s·e = s, whereas μ μ_T is s·s = e. The unit laws also fail.
  let declarations :=
      ((((← (C2.splitOnce?
                          "indexed instance T").must).1.replace "Arr { e; s; }"
                      "Arr { e; s; zero; }").replace "(s) => o;" "(s) => o; (zero) => o;").replace
              "(s, s) => e;" "(s, s) => e; (s, zero) => zero; (e, zero) => zero;
            (zero, s) => zero; (zero, e) => zero; (zero, zero) => zero;").replace "(s) => s;"
          "(s) => s; (zero) => zero;"
  let source := s!"{declarations}
indexed instance Id : Map = finite_functor(C, C, sameObj, sameArr);
indexed table collapse(Arr) -> Arr \{ (e) => e; (s) => e; (zero) => e; }
indexed instance T : Map = finite_functor(C, C, sameObj, collapse);
indexed table etaAt(Obj) -> Arr \{ (o) => zero; }
indexed table muAt(Obj) -> Arr \{ (o) => s; }
indexed instance Eta : Transformation = finite_nat_trans(Id, T, etaAt);
indexed instance Mu : Transformation = finite_nat_trans(T, T, muAt);
fn main() -> Int \{
    if finite::lookup::<Mu::components>(Obj::o) == Arr::s &&
       finite::lookup::<T::arrows>(Arr::s) == Arr::e &&
       finite::lookup::<C::composition>(C::s, C::e) != finite::lookup::<C::composition>(C::s, C::s)
       \{ 42 } else \{ 1 } }"
  let p ← Scratch.empty "nonassociative natural multiplication"
  p.writePackage "app" source ""
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  discard <| p.write "app/main.vast"
      s!"{source}\nindexed instance M : Structure = finite_monad(C, T, Eta, Mu);"
  discard <| expectCode (← p.checkManifest MANIFEST) "E_MONAD"

@[test] def monad_projection_resolves_components_in_the_transformations_defining_package : IO Unit := do
  let lib :=
      (((← (C2.splitOnce? "indexed instance A").must).1.replace "indexed finite"
                  "pub indexed finite").replace "indexed instance C"
              "pub indexed instance C").replace "indexed instance T" "pub indexed instance T"
  let p ← Scratch.empty "monad projection owner"
  p.writePackage "lib" lib ""
  let app := "use lib::C as C;
use lib::T as T;
use lib::Twist as W;
indexed schema MSchema = finite_monad;
indexed instance M : MSchema = finite_monad(C, T, W, W);
indexed finite Bit { o; }
indexed table involution(Bit) -> Bit { (o) => o; }
fn main() -> Int { if finite::lookup::<M::multiplication>(lib::Obj::o) == lib::Arr::s &&
finite::lookup::<M::unit>(lib::Obj::o) == lib::Arr::s { 42 } else { 1 } }"
  p.writePackage "app" app "lib={path='../lib'}"
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  for (from', to, code) in #[
    ("M::unit", "lib::involution", "E_VISIBILITY"),
    ("M::unit", "M::components", "E_MONAD"),
    ("M::unit>(lib::Obj::o)", "M::unit>(Bit::o)", "E_TYPE")] do
    discard <| p.write "app/main.vast" (← checkedReplace app from' to)
    discard <| expectCode (← p.checkManifest MANIFEST) code

@[test] def forged_fields_and_stale_revisions_cannot_select_a_different_monad : IO Unit := do
  let p ← Scratch.empty "monad wire"
  let app := s!"{C2}\nfn main() -> Int \{ 0 }"
  p.writePackage "app" app ""
  let wire ← Place.of (← p.captured MANIFEST 10)
  let evidence ← kernel (← wire.get) "function-revision"
  expect! evidence["ok"] == true, s!"{evidence.compress}"
  for (field, path) in #[
    ("category", "T"),
    ("functor", "Trivial"),
    ("unit", "T"),
    ("multiplication", "identity")] do
    let bad ← Place.of (← wire.get)
    (← decl
            bad "B")["monad"][field]["path"].set (json% [$(path)])
    assertWireRejected (← kernel (← bad.get) "check-entry") "E_MONAD"
  for (field, name) in #[("graph", "C"), ("functor", "T"), ("transformation", "Twist")] do
    let both ← Place.of (← wire.get)
    let other ← (← decl both name)[field].get
    (← decl
            both "B")[field].set other
    assertWireRejected (← kernel (← both.get) "check-entry") "E_PROTOCOL"
  (← decl
          wire "B")["monad"]["associative"].set (json% true)
  assertWireRejected (← kernel (← wire.get) "check-entry") "E_PROTOCOL"
  discard <| p.write "app/main.vast"
      (← checkedReplace app "T, Twist, Twist)" "T, Trivial, Trivial)")
  let other ← Place.of (← p.captured MANIFEST 10)
  let accepted ← kernel (← other.get) "check"
  expect! accepted["ok"] == true, s!"{accepted.compress}"
  other["expected_function_revision"].set evidence["function_revision"]
  assertWireRejected (← kernel (← other.get) "check-entry") "E_FUNCTION_REVISION"

@[test] def closure_kleisli_operations_bind_to_the_selected_revision : IO Unit := do
  let p ← Scratch.empty "public closure Kleisli"
  prepareStdlibPackage
  let manifest := (← root) / "examples/packages/finite-kleisli/Vastitas.toml"
  let manifest := manifest.toString
  expect! (← p.checkBuildAndRun manifest) == exits 0
  let wire ← Place.of (← p.captured manifest 10)
  let response ← kernel (← wire.get) "function-revision"
  expect! response["ok"] == true, s!"{response.compress}"
  let revision := response["function_revision"]
  for (function, objects) in #[
    ("unit", #["lo"]),
    ("bind", #["lo", "lo", "hi"]),
    ("compose", #["lo", "lo", "hi"]),
    ("lift", #["hi", "hi"])] do
    let symbols := (← revision["pure"]["symbols"].items).filter (fun (s : Json) =>
              s["id"]["name"] == function && s["specialization"]["finite_indices"].isArray)
    expect! symbols.size == 1, s!"{repr symbols}"
    expect! (← symbols[0]?.must)["id"]["package"]["name"] == "vastitas_monad"
    expect! (← symbols[0]?.must)["id"]["module"] == json% ["kleisli"]
    let indices ← (← symbols[0]?.must)["specialization"]["finite_indices"].items
    expect! (← indices[0]?.must)["monad"]["name"] == "M"
    expect! (← indices[0]?.must)["monad"]["package"]["name"] == "finite_kleisli_example"
    expect! indices.size == objects.size + 1
    for (index, object) in (indices.drop 1).zip objects do
      expect! index["object"] == object
      expect! index["category"]["name"] == "C"
  wire["expected_function_revision"].set revision
  expect! (← kernel (← wire.get) "check")["function_revision_matched"] == true
  let bind ← (← (← wire["expected_function_revision"]["pure"]["symbols"].items).findM?
      (fun s => do
        (pure ((← s["id"]["name"].get) ==
            Json.str
                "bind")) <&&> (return (← s["specialization"]["finite_indices"].get).isArray))).must
  bind["specialization"]["finite_indices"][0]["monad"]["name"].set (json% "Closure")
  assertWireRejected (← kernel (← wire.get) "check-entry") "E_FUNCTION_REVISION"

@[test] def only_category_exports_the_schema_and_only_kleisli_exports_the_operations : IO Unit := do
  let source ← read "examples/packages/finite-kleisli/src/main.vast"
  let p ← Scratch.empty "Kleisli namespace"
  p.copyStdlib stdlibPackages #[]
  p.copySources ((← root) / "monad") "monad" #[]
  p.writePackage "app" source "std={path='../stdlib'}\nmonad={path='../monad'}"
  success (← p.checkManifest MANIFEST)
  for name in #["unit", "bind", "compose", "lift"] do
    for prefix' in #["monad", "std::monad", "std::monad::kleisli"] do
      let misplaced ← checkedReplace source s!"monad::kleisli::{name}::" s!"{prefix'}::{name}::"
      discard <| p.write "app/main.vast" misplaced
      discard <| expectCode (← p.checkManifest MANIFEST) "E_NAME"
  for (path, code) in #[
    ("monad::Monad", "E_NAME"),
    ("monad::kleisli::Monad", "E_VISIBILITY"),
    ("std::monad::Monad", "E_NAME")] do
    let misplaced ← checkedReplace source "use std::category::Monad;" s!"use {path};"
    discard <| p.write "app/main.vast" misplaced
    discard <| expectCode (← p.checkManifest MANIFEST) code
  p.writePackage "app" (← EXAMPLE) "std={path='../stdlib'}"
  let stdOnly ← p.captured MANIFEST 10
  let pkgs ← stdOnly["packages"].items
  let names ← pkgs.mapM (fun pkg => pkg["name"].text)
  expect! names.contains "vastitas_category"
  expect! !names.contains "vastitas_monad"
  let accepted ← kernel stdOnly "check"
  expect! accepted["ok"] == true, s!"{accepted.compress}"
  discard <| p.write "app/main.vast" source
  discard <| expectCode (← p.checkManifest MANIFEST) "E_NAME"

@[test] def kleisli_specializations_distinguish_two_monads_on_one_functor : IO Unit := do
  let p ← Scratch.empty "two selected Kleisli structures"
  p.copyStdlib stdlibPackages #[]
  p.copySources ((← root) / "monad") "monad" #[]
  let declarations ← checkedReplace C2 "indexed schema Structure = finite_monad;"
      "use std::category::Monad as Structure;"
  let program := s!"{declarations}
indexed instance KA : monad::kleisli::Kleisli = finite_kleisli(A);
indexed instance KB : monad::kleisli::Kleisli = finite_kleisli(B);
indexed instance TA : monad::kleisli::KleisliTriple = finite_kleisli_triple(A);
indexed instance TB : monad::kleisli::KleisliTriple = finite_kleisli_triple(B);
fn main() -> Int \{
    let e = C::e;
    let a = monad::kleisli::bind::<KA,Obj::o,Obj::o,Obj::o>(e,e);
    let b = monad::kleisli::bind::<TB,Obj::o,Obj::o,Obj::o>(e,e);
    let ae = monad::kleisli::extend::<TA,Obj::o,Obj::o>(e);
    let be = monad::kleisli::extend::<KB,Obj::o,Obj::o>(e);
    if a == e && b == C::s && ae == e && be == C::s &&
       monad::kleisli::extend::<TB,Obj::o,Obj::o>(C::s) == e &&
       monad::kleisli::unit::<TA,Obj::o>() == e &&
       monad::kleisli::unit::<KB,Obj::o>() == C::s \{ 0 } else \{ 1 }
}"
  p.writePackage "app" program "std={path='../stdlib'}\nmonad={path='../monad'}"
  expect! (← p.checkBuildAndRun MANIFEST) == exits 0
  let response ← kernel (← p.captured MANIFEST 10) "function-revision"
  expect! response["ok"] == true, s!"{response.compress}"
  for name in #["bind", "unit", "extend"] do
    let mut owners :=
        ((← response["function_revision"]["pure"]["symbols"].items).filter
                (fun (s : Json) => s["id"]["name"] == name)).filterMap
            (·["specialization"]["finite_indices"][0]["monad"]["name"].text?)
    owners := owners.sorted
    expect! owners == #["A", "B"]
  do
    success
        (← (← p.command "build" MANIFEST).args #["--llvm-preview", "-o", "two-monads"] |>.output)
    let status ← (Command.new (p.path / "two-monads")).output
    expect! status.code == some 0

@[test] def concrete_kleisli_hom_pulls_back_the_target_along_the_selected_object_map : IO Unit := do
  let example' ← localExample
  let (declarations, _) ← (example'.splitOnce? "pub fn unitAt").must
  let source := s!"{declarations}
indexed schema KShape = finite_kleisli(Monad);
indexed schema TShape = finite_kleisli_triple(Monad);
indexed instance K : KShape = finite_kleisli(M);
indexed instance V : TShape = finite_kleisli_triple(M);
indexed instance Action : Functor = finite_functor(C, C, Closure::objects, K::arrows);
indexed instance ViewUnit : NatTrans = finite_nat_trans(Id, Closure, K::unit);
indexed instance ViewMu : NatTrans = finite_nat_trans(Twice, Closure, V::multiplication);
fn underlying(f: Hom<K, K::objects::lo, K::objects::lo>) -> Hom<C, Obj::lo, Obj::hi> \{ f }
fn recover(f: Hom<C, Obj::lo, Obj::hi>) -> Hom<K, Obj::lo, Obj::lo> \{ f }
fn mapped(f: Hom<K::category, Obj::lo, Obj::hi>)
    -> Hom<V::category, K::T<Obj::lo>, V::T<Obj::hi>> \{ finite::lookup::<K::arrows>(f) }
fn main() -> Int \{
    let other: Hom<K, Obj::hi, Obj::lo> = C::rightId;
    if underlying(recover(C::up)) == C::up && other == C::rightId && mapped(C::up) == C::rightId &&
       finite::lookup::<Action::arrows>(Arr::up) == Arr::rightId &&
       finite::lookup::<K::unit>(Obj::lo) == finite::lookup::<ViewUnit::components>(Obj::lo) &&
       finite::lookup::<V::unit>(Obj::lo) == Arr::up &&
       finite::lookup::<K::multiplication>(Obj::lo) == finite::lookup::<ViewMu::components>(Obj::lo) &&
       finite::lookup::<V::multiplication>(Obj::lo) == Arr::rightId \{ 42 } else \{ 1 }
}"
  let p ← Scratch.empty "Kleisli hom endpoints"
  p.writePackage "app" source ""
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  for (from', to) in #[
    ("recover(C::up)", "recover(C::leftId)"),
    ("Obj::lo> = C::rightId", "Obj::lo> = C::up"),
    ("Hom<K, Obj::lo, Obj::lo>", "Hom<V, Obj::lo, Obj::lo>")] do
    discard <| p.write "app/main.vast" (← checkedReplace source from' to)
    discard <| expectCode (← p.checkManifest MANIFEST) "E_TYPE"

@[test] def derived_view_declarations_require_the_exact_kind_schema_and_direct_monad : IO Unit := do
  let source := s!"{C2}
indexed schema Other = finite_monad;
indexed instance Foreign : Other = finite_monad(C, T, Trivial, Trivial);
indexed schema KShape = finite_kleisli(Structure);
indexed schema TShape = finite_kleisli_triple(Structure);
indexed instance K : KShape = finite_kleisli(A);
indexed instance V : TShape = finite_kleisli_triple(A);
fn main() -> Int \{ 0 }"
  let p ← Scratch.empty "Kleisli view declaration validation"
  p.writePackage "app" source ""
  success (← p.checkManifest MANIFEST)
  let wire ← p.captured MANIFEST 10
  for (from', to) in #[
    ("finite_kleisli(Structure)", "finite_kleisli(Map)"),
    ("finite_kleisli_triple(Structure)", "finite_kleisli_triple(A)"),
    ("K : KShape", "K : TShape"),
    ("V : TShape", "V : KShape"),
    ("finite_kleisli(A)", "finite_kleisli(Foreign)"),
    ("finite_kleisli_triple(A)", "finite_kleisli_triple(Foreign)"),
    ("finite_kleisli(A)", "finite_kleisli(V)"),
    ("finite_kleisli_triple(A)", "finite_kleisli_triple(K)")] do
    discard <| p.write "app/main.vast" (← checkedReplace source from' to)
    discard <| expectCode (← p.checkManifest MANIFEST) "E_KLEISLI"
  -- Send the unmodified physical source to the public kernel along with a forged declaration.
  for (name, slot, replacement) in #[
    ("KShape", "/monad_schema", "Cat"),
    ("TShape", "/monad_schema", "KShape"),
    ("K", "/schema", "TShape"),
    ("V", "/schema", "KShape"),
    ("K", "/kleisli/monad", "Foreign"),
    ("V", "/kleisli_triple/monad", "K")] do
    let forged ← Place.of wire
    let path ← (← decl forged name).pointer slot
    let span ← path["span"].get
    path["path"].set (json% [$(replacement)])
    let rejected ← kernel (← forged.get) "check-entry"
    assertWireRejected rejected "E_KLEISLI"
    expect! rejected["diagnostics"][0]["span"] == span, s!"{name} {slot}"
  let mixed ← Place.of wire
  let triple ← (← decl mixed "V")["kleisli_triple"].get
  (← decl
          mixed "K")["kleisli_triple"].set triple
  assertWireRejected (← kernel (← mixed.get) "check-entry") "E_PROTOCOL"
  let missing ← Place.of wire
  discard <| (← decl missing "KShape").erase "monad_schema"
  assertWireRejected (← kernel (← missing.get) "check-entry") "E_PROTOCOL"

@[test] def distinct_views_of_one_monad_share_specialization_and_reject_stale_public_revision : IO Unit := do
  let source := s!"{C2}
indexed schema KShape = finite_kleisli(Structure);
indexed instance K1 : KShape = finite_kleisli(A);
indexed instance K2 : KShape = finite_kleisli(A);
fn selected<M: Structure, X: Obj<M::category>>() -> Hom<M::category, X, M::T<X>> \{
    finite::lookup::<M::unit>(X)
}
fn main() -> Int \{ if selected::<K1,Obj::o>() == C::e \{ 42 } else \{ 1 } }"
  let p ← Scratch.empty "same Monad distinct view revisions"
  p.writePackage "app" source ""
  let first ← kernel (← p.captured MANIFEST 10) "function-revision"
  expect! first["ok"] == true, s!"{first.compress}"
  let secondSource ← checkedReplace source "::<K1," "::<K2,"
  discard <| p.write "app/main.vast" secondSource
  let wire ← Place.of (← p.captured MANIFEST 10)
  let second ← kernel (← wire.get) "function-revision"
  expect! second["ok"] == true, s!"{second.compress}"
  let changedSource ← checkedReplace secondSource "K2 : KShape = finite_kleisli(A)"
      "K2 : KShape = finite_kleisli(B)"
  discard <| p.write "app/main.vast" changedSource
  let changedWire ← Place.of (← p.captured MANIFEST 10)
  let changed ← kernel (← changedWire.get) "function-revision"
  expect! changed["ok"] == true, s!"{changed.compress}"
  let specializations ← #[first, second, changed].mapM (fun (accepted : Json) => do
        let matches' := (← accepted["function_revision"]["pure"]["symbols"].items).filter (fun (s : Json) =>
                  s["id"]["name"] == "selected" && s["specialization"]["finite_indices"].isArray)
        expect! matches'.size == 1
        return (← matches'[0]?.must)["specialization"])
  expect! (← specializations[0]?.must) == (← specializations[1]?.must)
  for (specialization, monad) in specializations.zip #["A", "A", "B"] do
    expect! specialization["finite_indices"][0]["monad"]["name"] == monad
  expect! first["function_revision"] != second["function_revision"]
  wire["expected_function_revision"].set second["function_revision"]
  expect! (← kernel (← wire.get) "check")["function_revision_matched"] == true
  let forged ← Place.of (← wire.get)
  let operand := (← decl forged "K2")["kleisli"]["monad"]
  let span ← operand["span"].get
  operand["path"].set (json% ["B"])
  let rejected ← kernel (← forged.get) "check-entry"
  assertWireRejected rejected "E_FINITE_SOURCE"
  expect! rejected["diagnostics"][0]["span"] == span
  wire["expected_function_revision"].set first["function_revision"]
  assertWireRejected (← kernel (← wire.get) "check-entry") "E_FUNCTION_REVISION"
  changedWire["expected_function_revision"].set second["function_revision"]
  for mode in #["check", "check-entry"] do
    assertWireRejected (← kernel (← changedWire.get) mode) "E_FUNCTION_REVISION"
  changedWire["expected_function_revision"].set changed["function_revision"]
  expect! (← kernel (← changedWire.get) "check-entry")["function_revision_matched"] == true

def s3KleisliProgram (opposite : Bool) : IO String := do
  let permutations ← read "examples/packages/finite-category/src/main.vast"
  let (graph, _) ← (permutations.splitOnce? "fn composeArrow").must
  -- The digits encode the images of 0, 1, 2. Compute each expected tag
  -- independently of both the fixture's 36 rows and the two library bodies.
  let product := fun (after : Array Nat) (before : Array Nat) => do
    let #[x, y, z] ← before.mapM (fun i => after[i]?.must) | throw <| IO.userError "not 3 items"
    return s!"p{x}{y}{z}"
  let f := #[0, 2, 1]
  let g := #[1, 0, 2]
  let (category, declaration, gf, fg) ← if opposite then
      pure
          ("R",
           "indexed instance R : GroupCategory = Opposite<S3>;",
           (← product f g),
           (← product g f))
    else
      pure
          ("S3", "", (← product g f), (← product f g))
  expect! gf != fg
  return s!"{graph}
{declaration}
use std::category::Functor;
use std::category::NatTrans;
use std::category::Monad;
indexed table sameObject(Obj) -> Obj \{ (o) => o; }
indexed table sameArrow(Arr) -> Arr \{
    (p012) => p012; (p021) => p021; (p102) => p102;
    (p120) => p120; (p201) => p201; (p210) => p210;
}
indexed instance Identity : Functor = finite_functor({category}, {category}, sameObject, sameArrow);
indexed instance Trivial : NatTrans = finite_nat_trans(Identity, Identity, ids);
indexed instance M : Monad = finite_monad({category}, Identity, Trivial, Trivial);
fn firstArrow() -> Hom<{category},Obj::o,Obj::o> \{ {category}::p021 }
fn secondArrow() -> Hom<{category},Obj::o,Obj::o> \{ {category}::p102 }
fn firstFactory() -> Fn<(),Hom<{category},Obj::o,Obj::o>> \{ firstArrow }
fn secondFactory() -> Fn<(),Hom<{category},Obj::o,Obj::o>> \{ secondArrow }
fn main() -> Int \{
    let f = {category}::p021;
    let g = {category}::p102;
    let seqFG = monad::kleisli::bind::<M,Obj::o,Obj::o,Obj::o>(f,g);
    let seqGF = monad::kleisli::bind::<M,Obj::o,Obj::o,Obj::o>(g,f);
    let afterFG = monad::kleisli::compose::<M,Obj::o,Obj::o,Obj::o>(f,g);
    let afterGF = monad::kleisli::compose::<M,Obj::o,Obj::o,Obj::o>(g,f);
    let direct = monad::kleisli::bind::<M,Obj::o,Obj::o,Obj::o>(f,secondArrow);
    let left = monad::kleisli::compose::<M,Obj::o,Obj::o,Obj::o>(firstArrow,g);
    let right = monad::kleisli::compose::<M,Obj::o,Obj::o,Obj::o>(f,secondArrow);
    let both = monad::kleisli::compose::<M,Obj::o,Obj::o,Obj::o>(secondFactory(),firstFactory());
    if seqFG == {category}::{gf} && seqGF == {category}::{fg} && afterFG == {category}::{fg} && afterGF == {category}::{gf}
        && direct == seqFG && left == afterFG && right == afterFG && both == afterGF \{ 42 } else \{ 1 }
}"

def runS3KleisliLlvm (p : Scratch) : IO Unit := do
  success (← (← p.command "build" MANIFEST).args #["--llvm-preview", "-o", "s3"] |>.output)
  let status ← (Command.new (p.path / "s3")).output
  expect! status.code == some 42

@[test] def kleisli_bind_and_compose_preserve_noncommuting_s3_order : IO Unit := do
  let program ← s3KleisliProgram false
  let p ← Scratch.empty "noncommuting Kleisli arrows"
  p.copyStdlib stdlibPackages #[]
  p.copySources ((← root) / "monad") "monad" #[]
  p.writePackage "app" program "std={path='../stdlib'}\nmonad={path='../monad'}"
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  let preview ← (← p.command "check" MANIFEST).args
          #[
            "--llvm-preview",
            "--target-triple",
            "aarch64-apple-darwin",
            "--data-layout",
            "e-m:o-i64:64-n32:64-S128"]
      |>.output
  success preview
  let ll ← utf8 preview.stdout
  -- Each table is a constant array, and a read selects its row by the bounds.
  expect! ll.contains " = private unnamed_addr constant ["
  expect! ll.count " = getelementptr i32, ptr @vq_t" == ll.count " = select i1 "
  let checked ← kernel (← p.captured MANIFEST 10) "function-revision"
  let pure := checked["function_revision"]["pure"]
  let sites ← pure["finite_forwards"].items
  expect! sites.size == 4
  -- The linker preserves Core order for these seven reachable definitions.
  let reachable : String → Array String := fun
    | "app" => #["main", "firstArrow", "secondArrow", "firstFactory", "secondFactory"]
    | "vastitas_monad" => #["bind", "compose"]
    | _ => #[]
  let linked := ((← pure["symbols"].items).filterMap fun (s : Json) => do
    let name ← s["id"]["name"].text?
    guard <| (reachable (← s["id"]["package"]["name"].text?)).contains name
    return (← s["core"].nat?, name)).sorted
  expect! linked.size == 7
  let id := fun name => (linked.findIdx? (fun (_, n) => n == name)).must
  let (_, main) ← (ll.splitOnce? s!"define internal i32 @vq_f{(← id "main")}() \{\n").must
  let calls ← ((← (main.splitOnce? "\n}").must).1.textLines.filterMap (·.splitOnce? " @vq_f")).mapM
      (fun (_, callee) => do (← (callee.splitOnce? "(").must).1.toNat?.must)
  let last ← #["secondFactory", "firstFactory", "secondArrow", "firstArrow", "compose"].mapM id
  expect! calls.toList.drop (calls.size - last.size) == last.toList, s!"{repr calls} {repr linked}"
  runS3KleisliLlvm p

@[test] def opposite_monad_reverses_s3_products_and_preserves_the_category_owner : IO Unit := do
  let p ← Scratch.empty "opposite Kleisli arrows"
  p.copyStdlib stdlibPackages #[]
  p.copySources ((← root) / "monad") "monad" #[]
  let dependencies := "std={path='../stdlib'}\nmonad={path='../monad'}"
  p.writePackage "app" (← s3KleisliProgram false) dependencies
  let direct ← kernel (← p.captured MANIFEST 10) "function-revision"
  expect! direct["ok"] == true
  let opposite ← s3KleisliProgram true
  discard <| p.write "app/main.vast" opposite
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  runS3KleisliLlvm p
  let wire ← Place.of (← p.captured MANIFEST 10)
  wire["expected_function_revision"].set direct["function_revision"]
  assertWireRejected (← kernel (← wire.get) "check-entry") "E_FUNCTION_REVISION"
  for (from', to, code) in #[
    ("let f = R::p021", "let f = S3::p021", "E_TYPE"),
    ("finite_monad(R,", "finite_monad(S3,", "E_MONAD")] do
    discard <| p.write "app/main.vast" (← checkedReplace opposite from' to)
    discard <| expectCode (← p.checkManifest MANIFEST) code

@[test] def opposite_monad_uses_reversed_hom_endpoints : IO Unit := do
  let (chain, _) ← ((← read "tests/fixtures/finite-chain.vast").splitOnce? "fn main").must
  let source := s!"{chain}
use std::category::Functor;
use std::category::NatTrans;
use std::category::Monad;
indexed instance R : Small = Opposite<C>;
indexed table sameObj(Obj) -> Obj \{ (lo) => lo; (hi) => hi; }
indexed table sameArr(Arr) -> Arr \{ (leftId) => leftId; (up) => up; (rightId) => rightId; }
indexed instance T : Functor = finite_functor(R, R, sameObj, sameArr);
indexed instance N : NatTrans = finite_nat_trans(T, T, ids);
indexed instance M : Monad = finite_monad(R, T, N, N);
fn identityOn<B: Monad, X: Obj<B::category>>() -> Hom<B::category,X,X> \{
    finite::lookup::<B::category::identities>(X)
}
fn followArrow(f: Hom<R,Obj::hi,Obj::lo>) -> Hom<R,Obj::hi,Obj::lo> \{
    monad::kleisli::bind::<M,Obj::hi,Obj::lo,Obj::lo>(f, R::leftId)
}
fn main() -> Int \{ if followArrow(R::up) == R::up && identityOn::<M,Obj::lo>() == R::leftId \{ 42 } else \{ 1 } }"
  let p ← Scratch.empty "opposite Monad endpoints"
  p.copyStdlib stdlibPackages #[]
  p.copySources ((← root) / "monad") "monad" #[]
  p.writePackage "app" source "std={path='../stdlib'}\nmonad={path='../monad'}"
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  discard <| p.write "app/main.vast"
      (← checkedReplace source "followArrow(R::up)" "followArrow(R::rightId)")
  discard <| expectCode (← p.checkManifest MANIFEST) "E_TYPE"

@[test] def direct_function_producing_a_represented_arrow_precedes_bind_and_compose_in_llvm : IO Unit := do
  let (declarations, _) ← ((← EXAMPLE).splitOnce? "pub fn unitAt").must
  let source := s!"{declarations}
fn continuation() -> Hom<C, Obj::lo, Obj::hi> \{ C::up }
fn main() -> Int \{
    let p = C::up;
    let b = monad::kleisli::bind::<M,Obj::lo,Obj::lo,Obj::hi>(p, continuation());
    let c = monad::kleisli::compose::<M,Obj::lo,Obj::lo,Obj::hi>(continuation(), p);
    if b == C::up && c == C::up \{ 42 } else \{ 1 }
}"
  let p ← Scratch.empty "direct function producing a Kleisli arrow"
  p.copyStdlib stdlibPackages #[]
  p.copySources ((← root) / "monad") "monad" #[]
  p.writePackage "app" source "std={path='../stdlib'}\nmonad={path='../monad'}"
  let checked ← (← p.command "check" MANIFEST).arg "--print-function-revision" |>.output
  success checked
  let revision ← parseBytes checked.stdout
  -- The package linker numbers retained definitions in their original Core order.
  let mut selected := #[]
  for symbol in ← revision["pure"]["symbols"].items do
    let id := symbol["id"]
    let name ← id["name"].text
    match ((← id["package"]["name"].text), name) with
    | ("app", "main") | ("app", "continuation") => expect! id["module"] == json% []
    | ("vastitas_monad", "bind") | ("vastitas_monad", "compose") =>
      expect! id["module"] == json% ["kleisli"]
      expect! symbol["specialization"]["finite_indices"][0]["monad"]["name"] == "M"
    | _ => continue
    selected := selected.push ((← symbol["core"].nat), name)
  selected := selected.sorted
  expect! selected.size == 4
  let linked := fun name => do
    return s!"vq_f{(← (selected.findIdx? (fun (_, n) => n == name)).must)}"
  let preview ← (← p.command "check" MANIFEST).args
          #[
            "--llvm-preview",
            "--target-triple",
            "aarch64-apple-darwin",
            "--data-layout",
            "e-m:o-i64:64-n32:64-S128"]
      |>.output
  success preview
  let ll ← utf8 preview.stdout
  expect! ll.count "define internal i32 @vq_f" == selected.size
  let main ← linked "main"
  expect! ll.contains s!"%status = call i32 @{main}()"
  let (_, body) ← (ll.splitOnce? s!"define internal i32 @{main}() \{\n").must
  let (body, _) ← (body.splitOnce? "\n}").must
  let calls ← (body.textLines.filter (·.contains "call ")).mapM (fun line => do
        let (result, call) ← (line.trimmed.splitOnce? " = call i32 @").must
        let (callee, arguments) ← (call.splitOnce? "(").must
        let args ← (((← (arguments.before? ")").must).trimmed.pieces ',').filter (fun operand => !operand.isEmpty)).mapM (fun operand => (operand.trimmed.after? "i32 ").must)
        return (result, callee, args))
  let #[first, bind, second, compose] := calls | throw <| IO.userError s!"unexpected LLVM calls in main: {repr calls}"
  expect! #[first.2.1, bind.2.1, second.2.1, compose.2.1] ==
      #[
        (← linked "continuation"),
        (← linked "bind"),
        (← linked "continuation"),
        (← linked "compose")]
  expect! first.2.2.isEmpty && second.2.2.isEmpty
  let #[pRef, afterP] := bind.2.2 | throw <| IO.userError s!"unexpected bind operands: {repr bind}"
  expect! afterP == first.1
  expect! compose.2.2 == #[second.1, pRef]
  do
    success (← (← p.command "build" MANIFEST).args #["--llvm-preview", "-o", "direct"] |>.output)
    let status ← (Command.new (p.path / "direct")).output
    expect! status.code == some 42

@[test] def finite_callable_methods_are_audited_before_selection : IO Unit := do
  let p ← Scratch.empty "unused finite forwarding methods"
  p.copyStdlib stdlibPackages #[]
  p.copySources ((← root) / "monad") "monad" #[]
  let module ← read "monad/src/kleisli/mod.vast"
  let path := "monad/src/kleisli/mod.vast"
  let source := "fn main() -> Int { 42 }"
  p.writePackage "app" source "monad={path='../monad'}"
  success (← p.checkManifest MANIFEST)
  let wire ← Place.of (← p.captured MANIFEST 10)
  let both ← (← (← (← (← wire["packages"].items).flatMapM
              (fun package => package["modules"].items)).flatMapM
          (fun module => module["functions"].items)).findM? (fun f => do
        (pure ((← f["name"].get) == Json.str "compose")) <&&> (return (← (← f["params"].get).items).all (·["ty"]["return_type"].isObject)))).must
  let args := both["body"]["result"]["args"]
  expect! (← args.items).size == 2
  args.swap 0 1
  assertWireRejected (← kernel (← wire.get) "check") "E_TYPE"
  for (from', to, code) in #[
    ("(g(), f())", "(g(), g())", "E_TYPE"),
    ("(g(), f())", "(g, f())", "E_TYPE"),
    ("compose::<M, X, Y, Z>(g(), f())", "compose::<M, X, Z, Y>(g(), f())", "E_TYPE"),
    ("compose::<M, X, Y, Z>(g(), f())", "bind::<M, X, Y, Z>(g(), f())", "E_OWNER"),
    ("k: Fn<(), Hom<M::category, X, M::T<Y>>>",
     "k: Fn<Unit, Hom<M::category, X, M::T<Y>>>",
     "E_TYPE")] do
    discard <| p.write path (← checkedReplace module from' to)
    discard <| expectCode (← p.checkManifest MANIFEST) code
  -- Source order does not grant ownership to the first declared method.
  let (head, methods) ← (module.splitOnce? "pub fn bind").must
  let (base, methods) ← (methods.splitOnce? "pub fn bind").must
  let (forward, tail) ← (methods.splitOnce? "pub fn compose").must
  discard <| p.write path s!"{head}pub fn bind{forward}pub fn bind{base}pub fn compose{tail}"
  success (← p.checkManifest MANIFEST)
  discard <| p.write path s!"{module}\npub fn bind{forward}"
  discard <| expectCode (← p.checkManifest MANIFEST) "E_DUPLICATE"

@[test] def kleisli_forwarding_requires_declared_positions_and_exact_producer_fibers : IO Unit := do
  let p ← Scratch.empty "real closure bound to a producer"
  p.copyStdlib stdlibPackages #[]
  p.copySources ((← root) / "monad") "monad" #[]
  let (decls, _) ← ((← EXAMPLE).splitOnce? "pub fn unitAt").must
  let source := s!"{decls}
fn upArrow() -> Hom<C,Obj::lo,Obj::hi> \{ C::up }
fn otherArrow() -> Hom<C,Obj::hi,Obj::hi> \{ C::rightId }
fn withArg(x: Hom<C,Obj::lo,Obj::hi>) -> Hom<C,Obj::lo,Obj::hi> \{ x }
fn main() -> Int \{
    let b = monad::kleisli::bind::<M,Obj::lo,Obj::lo,Obj::hi>(C::up,upArrow);
    if b == C::up \{ 42 } else \{ 1 }
}"
  p.writePackage "app" source "std={path='../stdlib'}\nmonad={path='../monad'}"
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  for args in #["(C::up,otherArrow)", "(C::up,withArg)", "(upArrow,C::up)"] do
    discard <| p.write "app/main.vast" (← checkedReplace source "(C::up,upArrow)" args)
    discard <| expectCode (← p.checkManifest MANIFEST) "E_TYPE"

end Vastitas.Test.FiniteMonads
