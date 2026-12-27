import tests.common

/-! Physical method bodies and the revision that installs them. -/
namespace Vastitas.Test.EditMethodBodies

open Lean (Json toJson)
open System (FilePath)

def SCALAR : String := r#"
fn choose(x, y) domain((Int, Int));
fn choose(x: Number, y: Number) -> Int { 0017 }
fn choose(x: Bool, y: Bool) -> Int { 301 }
contribution winner : choose {
    fn choose(x: Int, y: Int) -> Int {
        let times: Fn<(Int,), Int>= fn(t: Int) -> Int { t * 2 };
        let a = (((std::operator::add)))(x, y,);
        let p = (fn(t: Int) -> Int { -t })(001);
        let u: Unit = {};
        if !((x == y) || false) { { times(a) + p } }
        else if x <= y && true { x } else { y }
    }
}
contribution spare : choose {
    fn choose(x: Int, y: Int) -> Int { x + y * 2 }
}
assemble choose { apply winner; }
fn main() -> Int { choose(40, 2) }
"#

def rejected (wire : Json) : IO Unit := do
  for action in #["check", "check-entry"] do
    assertWireRejected (← kernel wire action) "E_ASSEMBLY"

@[test] def edits_bind_the_selected_fallback_and_unapplied_method_bodies : IO Unit := do
  let s ← Scratch.empty "method body source"
  s.writePackage "app" SCALAR ""
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 83
  let wire ← s.captured "app/Vastitas.toml" currentProtocol
  for (before, after) in #[
    ("0017", "0018"),
    ("301", "302"),
    ("(x, y,)", "(y, x,)"),
    ("{ -t }", "{  t }"),
    ("x <= y", "x >= y"),
    ("{ { times(a) + p } }", "{ { times(a) - p } }"),
    ("001)", "002)"),
    ("Unit = {}", "Unit = ()"),
    ("Int) -> Int { t * 2 }", "Int) -> Int { t + 2 }"),
    ("x + y * 2", "x - y * 2")] do
    expect! SCALAR.count before == 1
    expect! before.utf8ByteSize == after.utf8ByteSize
    let bad ← Place.of wire
    bad["root_source"]["text"].set (toJson (SCALAR.replace before after))
    rejected (← bad.get)
  -- Same tokens, same leaf and enclosing spans, different association.
  let bad ← Place.of wire
  let result := bad["packages"][0]["modules"][0]["contributions"][1]["methods"][0]["body"]["result"]
  let (x, y, two) :=
      ((← result["left"].get), (← result["right"]["left"].get), (← result["right"]["right"].get))
  let span ← Place.of x["span"]
  span["end"].set y["span"]["end"]
  result["op"].set (json% "*")
  result["left"].set
      (json% {"kind": "binary", "op": "+", "left": $(x), "right": $(y), "span": $((← span.get))})
  result["right"].set two
  rejected (← bad.get)
  let bad ← Place.of wire
  bad["packages"][0]["modules"][0]["methods"].swap 0 1
  rejected (← bad.get)
  let bad ← Place.of wire
  discard <| bad["packages"][0]["modules"][0]["methods"].remove 1
  rejected (← bad.get)

@[test] def a_method_token_error_reports_the_dependency_file_position : IO Unit := do
  let wire ← Place.of (← parseJson (← read "tests/fixtures/edit-recipients.json"))
  let file ← (← (← wire["root_source"]["files"].items).findM?
      (fun file => do return (← file["path"].get) == Json.str "addon@0.1.0/main.vast")).must
  let text ← (← file["text"].get).text
  let index := (← (text.offset? "x + y").must) + 2
  let before := text.cut 0 index
  let start := (← (← file["offset"].get).nat) + index
  let span :=
      json% {"start": $(start),
       "end": $(start + 1),
       "line": $(before.textLines.size),
       "column": $((← (before.pieces '\n').back?.must).characters.size + 1)}
  file["text"].set (toJson (text.replaceFirst "x + y" "x - y"))
  for action in #["check", "check-entry"] do
    let response ← kernel (← wire.get) action
    assertWireRejected response "E_ASSEMBLY"
    expect! response["diagnostics"][0]["span"] == span, s!"{response.compress}"

@[test] def contributed_method_reads_indexed_pack_unpack_and_nominal_types : IO Unit := do
  let s ← Scratch.empty "indexed edit body"
  s.writePackage "app" r#"
mod geo;
fn inspect(n) domain((Nat));
fn inspect(n: Number) -> Int { 0 }
contribution geometry : inspect {
  fn inspect(n: Nat) -> Int {
    let X: Object<geo::Scheme, geo::RationalBase> = geo::affine(n);
    let packed = pack geo::Pointed<geo::Scheme, geo::RationalBase,> {
      witness: X, fields: [geo::origin(X),], };
    unpack packed as { witness: Y, fields: [p,], };
    let q: geo::Point<Y, geo::Base>= geo::apply(geo::identity(Y), p);
    int(geo::dim(Y))
  }
}
assemble inspect { apply geometry; }
fn main() -> Int { let n: Nat = 42; inspect(n) }
"#
      ""
  discard <| s.write "app/geo.vast" (← read "examples/packages/geometry/indexed/geo.vast")
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  let wire ← Place.of (← s.captured "app/Vastitas.toml" currentProtocol)
  let physical ← (← wire["root_source"]["text"].get).text
  wire["root_source"]["text"].set (toJson (physical.replace "int(geo::dim(Y))" "int(geo::dim(X))"))
  rejected (← wire.get)

@[test] def contributed_finite_calls_keep_index_paths_and_lookup_operands : IO Unit := do
  let fixture ← read "examples/packages/finite-kleisli/src/main.vast"
  let (category, _) ← (fixture.splitOnce? "fn mappedUp").must
  let source := s!"{category}{r#"
fn probe(flag) domain((Bool));
fn probe(flag: Any) -> Int { 0 }
contribution checked : probe {
  fn probe(flag: Bool) -> Int {
    let f: Hom<M::category, M::T<Obj::lo>, M::T<Obj::hi>> = (finite::lookup::<M::arrows>(C::up));
    let u = monad::kleisli::unit::<Triple, Obj::lo,>();
    let g = monad::kleisli::bind::<K, Obj::lo, Obj::lo, Obj::hi,>(u, C::up,);
    if f == C::rightId && g == C::up { 42 } else { 1 }
  }
}
assemble probe { apply checked; }
fn main() -> Int { probe(true) }
"#}"
  let s ← Scratch.empty "finite method source"
  s.copyStdlib stdlibPackages #[]
  s.copySources ((← root) / "monad") "monad" #[]
  s.writePackage "app" source "std={path='../stdlib'}\nmonad={path='../monad'}"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  let wire ← s.captured "app/Vastitas.toml" currentProtocol
  for (original, changed) in #[
    ("M::T<Obj::hi>", "M::T<Obj::lo>"),
    ("M::arrows>(C::up)", "M::arrows>(C::lo)"),
    ("Obj::hi,>(u, C::up,)", "Obj::lo,>(u, C::up,)")] do
    let bad ← Place.of wire
    let text := source.replace original changed
    expect! text != source
    expect! text.utf8ByteSize == source.utf8ByteSize
    bad["root_source"]["text"].set (toJson text)
    rejected (← bad.get)

@[test] def a_defining_method_checks_legacy_pack_pairs_and_static_function_values : IO Unit := do
  let s ← Scratch.empty "defining body syntax"
  s.writePackage "app" r#"
mod ops { pub fn twice(t: Int) -> Int { t + t } }
fn inspect(flag) domain((Bool));
fn inspect(flag: Bool) -> Int {
    let X: Scheme = Affine(RationalBase, 21);
    let p: Point<X, Base(RationalBase)> = origin(X);
    let f: Morphism<X, X> = id(X);
    let parcel: Pointed<Scheme, RationalBase>= pack { scheme: X, point: apply(f, p), };
    unpack parcel as { scheme: Y, point: q, };
    let cb: Fn<Int, Int> = ops::twice;
    let pairValue: Pair<Int> = pair(cb(int(dim(Y))), 0);
    pair_first(pairValue)
}
assemble inspect {}
fn main() -> Int { inspect(true) }
"#
      ""
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  let wire ← s.captured "app/Vastitas.toml" currentProtocol
  for (old, new) in #[("cb(int(dim(Y)))", "cb(int(dim(X)))"), ("ops::twice;", "ops::other;")] do
    let bad ← Place.of wire
    let source ← wire["root_source"]["text"].text
    bad["root_source"]["text"].set (toJson (source.replace old new))
    rejected (← bad.get)

@[test] def unedited_package_families_bind_domains_contracts_visibility_and_bodies : IO Unit := do
  let source := r#"
pub fn choose(arg,) domain((Int,), (Bool,),);
fn choose(x: Any) -> Int { 17 }
fn choose(x: Int) requires (HasEq,) -> Int { x + 1 }
fn choose(x: Int) -> Int requires (HasEq) domain((Int,),);
fn choose(x: Bool) -> Int;
pub fn convert(x: Bool) -> Int { 3 }
pub fn convert(x: Int) -> Int { 4 }
fn main() -> Int { choose(38) + convert(true) }
"#
  let s ← Scratch.empty "family files"
  s.writePackage "app" source ""
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  let wire ← s.captured "app/Vastitas.toml" currentProtocol
  let reordered ← Place.of wire
  reordered["packages"][0]["modules"][0]["methods"].reverse
  for action in #["check", "check-entry"] do
    expect! (← kernel (← reordered.get) action)["ok"] == true
  reordered["root_source"]["text"].set (toJson (source.replace "{ 17 }" "{ 71 }"))
  rejected (← reordered.get)
  for (from', to) in #[
    ("arg,", "foo,"),
    ("(Int,), (Bool,),", "(Nat,), (Bool,),"),
    ("omain((Int,),);", "omain((Nat,),);"),
    ("{ 17 }", "{ 71 }"),
    ("{ x + 1 }", "{ x - 1 }"),
    ("{ 4 }", "{ 5 }"),
    ("pub fn convert(x: Int)", "    fn convert(x: Int)")] do
    expect! source.count from' == 1
    expect! from'.utf8ByteSize == to.utf8ByteSize
    let bad ← Place.of wire
    bad["root_source"]["text"].set (toJson (source.replace from' to))
    rejected (← bad.get)
  let bad ← Place.of wire
  discard <| bad["packages"][0]["modules"][0]["abstract_methods"].pop
  rejected (← bad.get)
  let bad ← Place.of wire
  let implied := bad["packages"][0]["modules"][0]["abstract_methods"][1]["domain"][0][0]["span"]
  let oldColumn ← (← implied["column"].get).nat
  implied["column"].set (toJson (oldColumn + 1))
  rejected (← bad.get)
  let bad ← Place.of wire
  let inferred ← (← (← bad["packages"][0]["modules"][0]["generics"].items).findM?
      (fun g => do return (← g["name"].get) == Json.str "convert")).must
  inferred["params"][0]["name"].set (json% "other")
  rejected (← bad.get)

@[test] def flat_libraries_bind_inferred_methods_to_their_own_file : IO Unit := do
  let s ← Scratch.empty "flat family files"
  let entry := "fn main() -> Int { choose(40) }"
  discard <| s.write "entry.vast" entry
  let library ← s.write "overload.vast" "fn choose(x: Int) -> Int { x + 2 }"
  let unused ← s.write "other.vast" "// β\nfn choose(b: Bool) -> Int { 71 }"
  native entry #[library, unused] (exits 42) "flat.vast"
  let mut capture ← s.cli
  capture := capture.args #["check", "entry.vast", "--lib", "overload.vast", "--lib", "other.vast"]
  let wire ← capturedWire capture currentProtocol
  expect! (← kernel wire "check")["ok"] == true
  for (source, old, new) in #[("overload.vast", "+", "-"), ("other.vast", "71", "72")] do
    let bad ← Place.of wire
    let row ← (← (← bad["root_source"]["files"].items).findM?
        (fun f => do return (← (← f["path"].get).text).endsWith source)).must
    let original ← (← row["text"].get).text
    let start := (← (← row["offset"].get).nat) + (← (original.offset? old).must)
    row["text"].set (toJson (original.replace old new))
    for action in #["check", "check-entry"] do
      let response ← kernel (← bad.get) action
      assertWireRejected response "E_ASSEMBLY"
      expect! response["diagnostics"][0]["span"]["start"] == start

@[test] def omitting_a_whole_dispatch_family_cannot_turn_its_bodies_into_singletons : IO Unit := do
  let entry := "fn main() -> Int { 42 }"
  for declarations in #[
    "fn unused(x: Int) -> Int { 1 } fn unused(b: Bool) -> Int { 2 }",
    "fn unused(x: Number) -> Int { 1 }",
    "fn unused(x: Int) -> Int requires (HasEq) { x }",
    "fn unused(x) domain();"] do
    let wire ← Place.of (← request s!"{entry} {declarations}" "omitted.vast")
    expect! (← kernel (← wire.get) "check")["ok"] == true
    let module := flatModule wire
    module["generics"].set (json% [])
    module["methods"].set (json% [])
    rejected (← wire.get)
  let s ← Scratch.empty "omitted family across files"
  discard <| s.write "main.vast" entry
  discard <| s.write "first.vast" "fn unused(x: Int) -> Int { x }"
  discard <| s.write "second.vast" "fn unused(b: Bool) -> Bool { b }"
  let mut capture ← s.cli
  capture := capture.args #["check", "main.vast", "--lib", "first.vast", "--lib", "second.vast"]
  let wire ← Place.of (← capturedWire capture currentProtocol)
  expect! (← kernel (← wire.get) "check")["ok"] == true
  let module := flatModule wire
  module["generics"].set (json% [])
  module["methods"].set (json% [])
  rejected (← wire.get)

end Vastitas.Test.EditMethodBodies
