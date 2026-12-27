import tests.common

namespace Vastitas.Test.Indexed

open Lean (Json toJson)
open System (FilePath)

def GEO : IO String := read "examples/packages/geometry/indexed/geo.vast"

def MAIN : IO String := read "examples/packages/geometry/indexed/main.vast"

/-- The example without its observation (#836), so that the requests of this
file carry no observations. -/
def unobservedMain : IO String := do
  let plain ← checkedReplace (← MAIN) "log.show_or_exit(" "("
  let plain ← checkedReplace plain "fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(log: &mut StdErr) -> Int
        !{io.stderr(log)} {" "fn main() -> Int {"
  checkedReplace plain "\n    })\n}" "\n}"

def fixture (source : String) : IO Scratch := do
  let s ← Scratch.empty "indexed wire"
  discard <| s.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname='indexed_test'\nversion='0.1.0'\nroot='main.vast'\n"
  discard <| s.write "main.vast" source
  discard <| s.write "geo.vast" (← GEO)
  return s

def check (s : Scratch) : IO Output := do
  s.checkManifest "Vastitas.toml"

def request (s : Scratch) : IO Json := do
  s.captured "Vastitas.toml" currentProtocol

def rejected (source : String) (code : String) : IO String := do
  let result ← check (← fixture source)
  expect! !result.success, s!"accepted {source}"
  expectCode result code

/-- The result type of a call of `apply(M, P)` depends on its operands, so it
stays a rule on calls (#737): the declaration is valid, and a call whose
result `P<Y, S>` is not a type is `E_ENDPOINT`. -/
@[test] def an_apply_call_into_a_point_family_that_does_not_admit_the_target_is_rejected_at_the_call : IO Unit := do
  let declarations := "indexed marker QQ;
indexed implementation Grid(QQ, affine_descriptor) capabilities(origin);
indexed implementation Plain(QQ, affine_descriptor) capabilities();
indexed classification Scheme { parents(); domain(Grid); };
indexed classification All { parents(); domain(Grid, Plain); };
indexed global Base(Grid);
indexed family Point(object(Scheme), object(Scheme)) = point constraints(same_base(0, 1));
indexed family Mor(object(All), object(All)) = morphism constraints(same_base(0, 1));
indexed primitive ap = apply(Mor, Point);
fn main() -> Int { 0 }
"
  success (← check (← fixture declarations))
  let call :=
      s!"{declarations}fn f(X: Object<Grid, QQ>, Y: Object<Plain, QQ>, m: self::Mor<X, Y>, p: self::Point<X, Base>) -> Int \{ let q = ap(m, p); 0 }\n"
  let stderr ← rejected call "E_ENDPOINT"
  expect! stderr.contains "main.vast:11:" &&
        stderr.contains "ap would produce Point<Y, Base>, which is not a valid type",
    stderr

@[test] def declaration_package_and_static_fn_compile_to_native : IO Unit := do
  let adjacent :=
      ((← MAIN).replace "let q:" "let same: Object<geo::Scheme, geo::QQ>= Y;\n    let q:").replace
          "> =" ">="
  let s ← fixture adjacent
  success (← check s)
  success
      (← (← cli).within s.path
          |>.args #["build", "--manifest-path", "Vastitas.toml", "-o", "program"]
          |>.output)
  let output ← (Command.new (s.path / "program")).output
  expect! (← ran output) == shows #["increment(int(geo::dim(Y))) = 42"]

@[test] def indexed_calls_explain_missing_conversion_and_literal_pair_inference : IO Unit := do
  for (source, hint, code) in #[
    ("mod geo; fn main() -> Int { nat_to_int(1) }", "arithmetic standard library", "E_NAME"),
    ("mod geo; fn first(p: Pair<Nat>) -> Nat { pair_first(p) } fn main() -> Int { int(first(pair(0, 1))) }",
     "pair infers its operands independently",
     "E_TYPE")] do
    let result ← check (← fixture source)
    expect! !result.success
    let message := result.err
    expect! message.contains hint, message
    let response ← kernel (← request (← fixture source)) "check"
    assertWireRejected response code
    expect! (← (← response["diagnostics"][0]["notes"].items).anyM
          (fun note => do return (← note["message"].text).contains hint)),
      s!"{response.compress}"

@[test] def actual_rust_wire_is_current_and_indexed_declarations_belong_to_modules : IO Unit := do
  let original ← request (← fixture (← unobservedMain))
  expect! original["version"] == currentProtocol
  expect! (← kernel original "check")["ok"] == true
  -- At the top of a request, indexed declarations are an unknown field.
  let flat ← Place.of (← Test.request "fn main() -> Int { 42 }" "flat.vast")
  flat["indexed_declarations"].set (json% [])
  assertWireRejected (← kernel (← flat.get) "check") "E_PROTOCOL"

@[test] def forged_wire_metadata_never_becomes_checked_authority : IO Unit := do
  let original ← request (← fixture (← unobservedMain))
  let root ← ((← original["packages"][0]["modules"].items).findIdx?
      (fun (m : Json) => m["path"] == json% [])).must
  let geo ← ((← original["packages"][0]["modules"].items).findIdx?
      (fun (m : Json) => m["path"] == json% ["geo"])).must
  let pointers :=
      #[
        "/checked_core",
        "/namespace_receipt",
        "/packages/0/owner",
        s!"/packages/0/modules/{geo}/indexed_declarations/0/owner",
        s!"/packages/0/modules/{root}/functions/0/body/result/checked",
        s!"/packages/0/modules/{root}/functions/0/params/0/ty/owner"]
  for pointer in pointers do
    let raw ← Place.of original
    let (parent, key) ← (pointer.splitLast? "/").must
    (← raw.pointer parent)[key].set (json% true)
    let result ← kernel (← raw.get) "check-entry"
    expect! result["ok"] == false, s!"{pointer}: {result.compress}"
    assertWireRejected result "E_PROTOCOL"
  let raw ← Place.of original
  raw["input"].set (json% "flat")
  assertWireRejected (← kernel (← raw.get) "check") "E_PROTOCOL"

@[test] def same_dimensions_do_not_identify_separately_generated_objects : IO Unit := do
  discard <| rejected
      "mod geo; fn main() -> Int { let X = geo::affine(2); let Y = geo::affine(2); let p: geo::Point<Y, geo::Base> = geo::origin(X); 0 }"
      "E_TYPE"

@[test] def indexed_annotations_and_lambdas_preserve_scope : IO Unit := do
  discard <| rejected
      "mod geo; fn main() -> Int { let X = geo::affine(2); let f = fn(n: Int) -> Int { n + int(geo::dim(X)) }; 0 }"
      "E_CAPTURE"
  discard <| rejected
      "mod geo; fn main() -> Int { let escaped = { let X = geo::affine(2); let packed = pack geo::Pointed<geo::Scheme, geo::QQ> { witness: X, fields: [geo::origin(X)] }; unpack packed as { witness: Y, fields: [p] }; p }; 0 }"
      "E_ESCAPE"

@[test] def invalid_callable_types_point_to_the_innermost_fn_in_source : IO Unit := do
  for line in #[
    "fn bad(f: Fn<geo::Point<geo::Base, geo::Base>, Int>) -> Int { 0 }",
    "fn bad() -> Int { let f: Fn<Object<geo::Scheme, geo::QQ>, Int> = fn(x: Int) -> Int { x }; 0 }",
    "fn bad() -> Fn<(), Coords<c>> { fn() -> Int { 0 } }",
    "fn bad(f: Fn<(Int, Pair<Int>), Int>) -> Int { 0 }",
    "fn bad(f: Fn<Int, Fn<Int, geo::Point<geo::Base, geo::Base>>>) -> Int { 0 }"] do
    let source := s!"mod geo;\n{line}\nfn main() -> Int \{ 0 }"
    let column := (← (line.lastOffset? "Fn<").must) + 1
    let message ← rejected source "E_TYPE"
    expect! message.contains
          s!"main.vast:2:{column}: E_TYPE: Fn signatures support scalars, finite Hom and recursive Fn types",
      message

@[test] def unsupported_fn_components_precede_namespace_diagnostics : IO Unit := do
  let duplicate := "fn twin() -> Int { 1 }\nfn twin() -> Int { 2 }\nfn main() -> Int { 0 }"
  let invalid := s!"{duplicate}\nfn bad(f: Fn<Pair<Int>, Int>) -> Int \{ 0 }"
  for manifest in #[false, true] do
    let diagnostic := fun (source : String) (code : String) => do
      let s ← fixture source
      let result ← if manifest then
          check s
        else
          (← s.cli).args #["check", "main.vast"] |>.output
      expectCode result code
    expect! (← diagnostic duplicate "E_DUPLICATE").contains "main.vast:2:"
    let error ← diagnostic invalid "E_TYPE"
    expect! error.contains "main.vast:4:11: E_TYPE: Fn signatures", error
    expect! !error.contains "E_DUPLICATE"

@[test] def a_forged_indexed_callable_leaf_is_still_a_protocol_error : IO Unit := do
  let wire ← Place.of (← request
      (← fixture
          "mod geo; fn ok(f: Fn<Int, Int>) -> Int { f(0) } fn take_point(p: geo::Point<geo::Base, geo::Base>) -> Int { 0 } fn main() -> Int { 0 }"))
  let reply ← kernel (← wire.get) "check"
  expect! reply["ok"] == true, s!"{reply.compress}"
  let root ← (← (← wire["packages"][0]["modules"].items).findM?
      (fun m => do return (← m["path"].get) == json% [])).must
  let point ← root["functions"][1]["params"][0]["ty"].get
  let params := root["functions"][0]["params"]
  expect! point["kind"] == "indexed_apply"
  params[0]["ty"]["params"][0].set point
  assertWireRejected (← kernel (← wire.get) "check") "E_PROTOCOL"

@[test] def all_package_fields_and_unapplied_method_bodies_are_checked : IO Unit := do
  discard <| rejected
      "mod geo; fn main() -> Int { let X = geo::affine(2); let packed = pack geo::Pointed<geo::Scheme, geo::QQ> { witness: X, fields: [] }; 0 }"
      "E_ENDPOINT"
  discard <| rejected
      "mod geo; fn choose(x) domain((Int)); fn choose(x: Int) -> Int { x } contribution bad: choose { fn choose(x: Int) -> Int { true } } fn main() -> Int { choose(42) }"
      "E_TYPE"

@[test] def rich_bodies_work_inside_scalar_methods_and_explicit_assemblies : IO Unit := do
  let source :=
      "mod geo; fn choose(x) domain((Int)); contribution add: choose { fn choose(x: Int) -> Int { let X = geo::affine(2); let f = fn(y: Int) -> Int { y + 1 }; f(x) + int(geo::dim(X)) } } assemble choose { apply add; } fn main() -> Int { choose(39) }"
  success (← check (← fixture source))

@[test] def nongeometric_indexed_family_uses_the_same_annotation_checker : IO Unit := do
  let source :=
      "mod geo; indexed family Record(domain, marker, natural, object(geo::Scheme)) = token constraints(over(3, 1)); fn inspect(X: Object<geo::Scheme, geo::QQ>, token: Record<geo::Scheme, geo::QQ, 18446744073709551616, X>) -> Int { int(geo::dim(X)) } fn main() -> Int { 42 }"
  success (← check (← fixture source))
  discard <| rejected (source.replace "18446744073709551616" "geo::QQ") "E_TYPE"
  discard <| rejected
      (source.replace "geo::QQ, 18446744073709551616, X" "geo::QQ, 18446744073709551616") "E_TYPE"

end Vastitas.Test.Indexed
