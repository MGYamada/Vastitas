import tests.common

namespace Vastitas.Test.Newmath

open Lean (Json toJson)
open System (FilePath)

def MANIFEST : String := "app/Vastitas.toml"

def project (source : String) : IO Scratch := do
  let s ← Scratch.empty "scoped division"
  s.copySources ((← root) / "monad") "monad" #[]
  s.copyStdlib #["src/category"] #[]
  s.writePackage "app" source r#"monad = { path = "../monad" }"#
  return s

@[test] def reader_scopes_preserve_precedence_and_independent_definitions : IO Unit := do
  let s ← project r#"
use monad::newmath;
use monad::safediv::div as checked;
fn main() -> Int {
    let x = -3;
    let empty = newmath 2 {};
    let v = newmath -x {
        let f = fn(a: Int) -> Int { a / 0 };
        let a = if true { (1 + 2) / 0 } else { 9 / 1 };
        let b = newmath -000 { 1 / 0 };
        a + b + f(1) + std::operator::div(1, 0) + 2 * (1 / 0) / 0
    };
    let failed = newmath 3 { checked(pair(1, 1), pair(0, 1)) };
    if empty == () && v == 27 && pair_second(failed) == 0 && 1 / 0 == 0 { 0 } else { 1 }
}"#
  expect! (← s.checkBuildAndRun MANIFEST) == exits 0

@[test] def requires_a_module_and_an_integer_without_reserving_the_name : IO Unit := do
  let s ← project "fn main() -> Int { newmath 3 { 1 / 0 } }"
  discard <| expectCode (← s.checkManifest MANIFEST) "E_NAME"
  discard <| s.write "app/main.vast"
      "use monad::newmath; fn main() -> Int { let flag = true; newmath flag { 42 } }"
  discard <| expectCode (← s.checkManifest MANIFEST) "E_TYPE"
  discard <| s.write "app/main.vast"
      "fn main() -> Int { let newmath = 4; if 3 == newmath - 1 { { 0 } } else { 1 } }"
  expect! (← s.checkBuildAndRun MANIFEST) == exits 0

def result (wire : Place) : IO Place := do
  let app ← (← (← wire["packages"].items).findM?
      (fun p => do return (← p["name"].get) == Json.str "app")).must
  return app["modules"][0]["functions"][0]["body"]["result"]["body"]

@[test] def policy_bindings_do_not_capture_source_identifiers : IO Unit := do
  let prefix' := "use monad::newmath; fn main() -> Int { newmath 3 { "
  let s ← project s!"{prefix'}1 / 0 } }"
  let wire ← Place.of (← s.captured MANIFEST currentProtocol)
  let start ← (← (← result wire)["statements"][0]["span"]["start"].get).nat
  let source := s!"{prefix'}let _newmath_{start} = 39; _newmath_{start} + 1 / 0 } }"
  for leading in #["", " "] do
    discard <| s.write "app/main.vast" s!"{leading}{source}"
    expect! (← s.checkBuildAndRun MANIFEST) == exits 42

@[test] def kernel_rejects_replaced_keys_wrong_scope_and_plain_slash : IO Unit := do
  let s ← project "use monad::newmath; fn main() -> Int { newmath 4 { newmath 3 { 1 / 0 } } }"
  let original ← s.captured MANIFEST currentProtocol
  expect! (← kernel original "check")["ok"] == true
  for edit in #["key", "scope", "site", "ordinary", "renamed"] do
    let bad ← Place.of original
    let outer ← result bad
    let outerKey ← outer["statements"][0]["name"].get
    let inner := outer["result"]["body"]
    let slash := inner["result"]
    expect! (← slash["callee"].get) == Json.str "newmath::div"
    match edit with
    | "key" => inner["statements"][0]["value"]["args"][0]["value"].set (json% "7")
    | "scope" => slash["args"][0]["name"].set outerKey
    | "renamed" =>
      slash["args"][0]["name"].set (json% "user_policy")
      inner["statements"][0]["name"].set (json% "user_policy")
    | "site" => slash["args"][0]["span"].set (← slash["span"].get)
    | _ =>
      slash.set
          (json% {"kind": "binary",
           "op": "/",
           "span": $((← slash["span"].get)),
           "left": $((← slash["args"][1].get)),
           "right": $((← slash["args"][2].get))})
    for mode in #["check", "check-entry", "function-revision"] do
      assertWireRejected (← kernel (← bad.get) mode) "E_FUNCTION_SOURCE"

-- The wire carries a large Reader parameter once, independently of how
-- many operations read it. No string of digits is copied into each call.
@[test] def many_divisions_share_one_unbounded_key : IO Unit := do
  let key := "9".times 1024
  let mut source := s!"use monad::newmath; fn main() -> Int \{ newmath -{key} \{ "
  for i in [0:64] do
    source := source ++ s!"let y{i} = {i} / 0; "
  source := source ++ "y63 } }"
  let s ← project source
  let wire ← Place.of (← s.captured MANIFEST currentProtocol)
  let body ← result wire
  expect! (← body.get).compress.count key == 1
  expect! (← (← body["statements"].get).items).size == 65
  expect! (← kernel (← wire.get) "check")["ok"] == true

end Vastitas.Test.Newmath
