import tests.common

namespace Vastitas.Test.StructuredAssemble

open Lean (Json toJson)
open System (FilePath)

@[test] def published_examples_lower_to_their_original_authority_traces : IO Unit := do
  let f := json% {"op": "seal", "target": ["base", "choose"]}
  let cases :=
      #[
        ("edit-borrow",
         json% [{"op": "borrow", "grant": ["base", "integers"], "loan": "edit"},
          {"op": "apply", "contribution": ["addon", "sum"], "loan": "edit"},
          {"op": "return", "loan": "edit"},
          $(f)]),
        ("edit-authority",
         json% [{"op": "borrow", "grant": ["base", "outer"], "loan": "parent"},
          {"op": "reborrow", "delegation": ["addon", "inner"], "parent": "parent", "loan": "child"},
          {"op": "apply", "contribution": ["addon", "ops", "sum"], "loan": "child"},
          {"op": "return", "loan": "child"},
          {"op": "return", "loan": "parent"},
          {"op": "transfer", "declaration": ["base", "handoff"]},
          {"op": "apply", "contribution": ["addon", "boolean"], "loan": null},
          $(f)])]
  for (example', expected) in cases do
    let s ← examplePackage "authority goldens" s!"examples/packages/authority/{example'}" #[]
    let raw ← s.captured "app/Vastitas.toml" currentProtocol
    let actual ← Place.of (← ((← (← raw["packages"].items).flatMapM
            (fun p => p["modules"].items)).findSome? (·.get? "assembly")).must)["events"]
    removeSpans actual
    expect! (← actual.get) == expected, example'

-- These families have identical signatures and different defining owners:
-- only the declaration resolved by the block path may be edited.
def fixture (blocks : String) : IO Scratch := do
  let s ← Scratch.empty "per-family assemble"
  for pkg in #["left", "right"] do
    s.writePackage pkg
        "pub fn f(x) domain((Int)); fn f(x: Int) -> Int { x } pub grant g : f to app { domain (Int); }"
        ""
  s.writePackage "app" s!"use left::f as via; {blocks} fn main() -> Int \{ via(42) }"
      "left={path='../left'}\nright={path='../right'}"
  return s

@[test] def assembly_binds_the_resolved_family_even_without_installing_a_method : IO Unit := do
  let s ← fixture "assemble via { borrow left::g {} } assemble right::f {}"
  success (← s.checkManifest "app/Vastitas.toml")
  let wire ← Place.of (← s.captured "app/Vastitas.toml" currentProtocol)
  let modules ← (← wire["packages"].items).flatMapM (·["modules"].items)
  let assembled ← modules.findM? fun module => return (← module["assembly"].get).isObject
  let assembly := (← assembled.must)["assembly"]
  -- The borrow and its return are valid alone, as are the two seals. The
  -- independent checker still rejects the forged cross-family grouping.
  assembly["events"][0]["grant"].set (json% ["right", "g"])
  for mode in #["check", "check-entry"] do
    assertWireRejected (← kernel (← wire.get) mode) "E_ASSEMBLY"
  discard <| expectCode
      (← (← fixture "assemble via { borrow right::g {} } assemble right::f {}").checkManifest
          "app/Vastitas.toml") "E_ASSEMBLY"
  discard <| expectCode
      (← (← fixture "assemble via {} assemble left::f {}").checkManifest "app/Vastitas.toml")
      "E_ASSEMBLY"

@[test] def a_granted_singleton_can_be_extended_through_its_alias : IO Unit := do
  let s ← Scratch.empty "structured singleton extension"
  s.writePackage "lib"
      "pub fn choose(x: Int) -> Int { 0 } pub grant ordered : choose to ext { domain (Int); }" ""
  s.writePackage "ext"
      "pub contribution inc : lib::choose { fn lib::choose(x: Int) requires (HasOrder) -> Int { x + 1 } }"
      "lib={path='../lib'}"
  s.writePackage "app"
      "use lib::choose as via; assemble via { borrow lib::ordered { apply ext::inc; } } fn main() -> Int { via(41) }"
      "lib={path='../lib'}\next={path='../ext'}"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42

@[test] def a_reexport_preserves_the_unedited_singleton_family_identity : IO Unit := do
  let s ← Scratch.empty "reexported singleton seal"
  s.writePackage "lib" "pub fn choose(x: Int) -> Int { x }" ""
  s.writePackage "relay" "pub use lib::choose as forwarded;" "lib={path='../lib'}"
  let deps := "lib={path='../lib'}\nrelay={path='../relay'}"
  s.writePackage "app" "assemble relay::forwarded {} fn main() -> Int { lib::choose(42) }" deps
  success (← s.checkManifest "app/Vastitas.toml")
  discard <| s.write "app/main.vast"
      "assemble relay::forwarded {} assemble lib::choose {} fn main() -> Int { lib::choose(42) }"
  discard <| expectCode (← s.checkManifest "app/Vastitas.toml") "E_ASSEMBLY"

@[test] def a_higher_order_singleton_seals_by_its_defining_owner : IO Unit := do
  let s ← Scratch.empty "higher order singleton seal"
  s.writePackage "lib" "pub fn twice(f: Fn<Int, Int>, x: Int) -> Int { f(f(x)) }" ""
  let source :=
      "use lib::twice as run; assemble run {} fn inc(x: Int) -> Int { x + 1 } fn main() -> Int { run(inc, 40) }"
  s.writePackage "app" source "lib={path='../lib'}"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  discard <| s.write "app/main.vast" s!"{source} assemble lib::twice \{}"
  discard <| expectCode (← s.checkManifest "app/Vastitas.toml") "E_ASSEMBLY"

@[test] def a_grant_through_many_aliases_selects_the_current_assembly : IO Unit := do
  let s ← Scratch.empty "function family alias chain"
  let mut library := "pub fn choose(x: Int) -> Int { x } pub use choose as link300;\n"
  for index in (Array.range 300).reverse do
    library := library ++ s!"pub use link{index + 1} as link{index};\n"
  library := library ++ "pub grant write : link0 to ext { domain (Int); }"
  s.writePackage "lib" library ""
  s.writePackage "ext"
      "pub contribution shifted : lib::link0 { fn lib::link0(x: Int) requires (HasOrder) -> Int { x + 1 } }"
      "lib={path='../lib'}"
  let caller :=
      "use lib::link0 as selected; fn callback() -> Fn<Int, Int> { selected } fn main() -> Int { callback()(41) }"
  let manifest := "lib={path='../lib'}\next={path='../ext'}"
  s.writePackage "app" s!"{caller} assemble selected \{}" manifest
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 41
  discard <| s.write "app/main.vast"
      s!"{caller} assemble selected \{ borrow lib::write \{ apply ext::shifted; } }"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42

@[test] def independently_replays_source_operands_labels_and_closing_braces : IO Unit := do
  let s ← fixture "assemble via { borrow left::g {} } assemble right::f {}"
  let raw ← s.captured "app/Vastitas.toml" currentProtocol
  -- Package order does not choose the root identity.
  let index ← ((← raw["packages"].items).findIdx?
      (fun (p : Json) => p["source"] == raw["root"])).must
  let path := s!"/packages/{index}/modules/0/assembly"
  let a ← raw.pointer path
  let items ← a["source"].items
  expect! (← items[0]?.must)["kind"] == "family"
  expect! (← items[1]?.must)["kind"] == "borrow"
  expect! (← items[1]?.must)["label"].isNull
  expect! (← items[2]?.must)["kind"] == "close"
  for mode in #["check", "check-entry"] do
    expect! (← kernel raw mode)["ok"] == true
    for (at', replacement) in #[
      -- Each of the changed traces has legal authority on its own.
      ("events/2/target", json% ["left", "f"]),
      ("events/1/span", (← items[3]?.must)["span"]),
      ("source/0/target", json% ["right", "f"]),
      ("source/1/label", json% "different")
    ] do
      let stale ← Place.of raw
      (← stale.pointer s!"{path}/{at'}").set replacement
      assertWireRejected (← kernel (← stale.get) mode) "E_ASSEMBLY"
    let absent ← Place.of raw
    discard <| (← absent.pointer path).erase "source"
    assertWireRejected (← kernel (← absent.get) mode) "E_PROTOCOL"
  let changed ← Place.of raw
  (← changed.pointer path)["source"][1]["label"].set (json% "named")
  (← changed.pointer path)["events"][0]["loan"].set (json% "named")
  (← changed.pointer path)["events"][1]["loan"].set (json% "named")
  for mode in #["check", "check-entry", "function-revision"] do
    assertWireRejected (← kernel (← changed.get) mode) "E_ASSEMBLY"
  -- The same label edit made in the physical file supplies matching spans
  -- and commands, but requires its own function revision.
  let original ← raw["root_source"]["text"].text
  discard <| s.write "app/main.vast"
      (original.replace "borrow left::g {" "borrow left::g as named {")
  let fresh ← Place.of (← s.captured "app/Vastitas.toml" currentProtocol)
  expect! (← kernel (← fresh.get) "check")["ok"] == true
  fresh["expected_function_revision"].set (← kernel raw "function-revision")["function_revision"]
  assertWireRejected (← kernel (← fresh.get) "check") "E_FUNCTION_REVISION"

@[test] def an_implicit_loan_skips_an_explicit_label_in_a_later_family : IO Unit := do
  let s ← fixture
      "assemble via { borrow left::g {} } assemble right::f { borrow right::g as loan_0_g {} }"
  let wire ← Place.of (← s.captured "app/Vastitas.toml" currentProtocol)
  expect! (← kernel (← wire.get) "check")["ok"] == true
  let root ← (← (← (← wire["packages"].get).items).findIdxM?
      (fun (p : Json) => do return p["source"] == (← wire["root"].get))).must
  let events := wire["packages"][root]["modules"][0]["assembly"]["events"]
  expect! (← events[0]["loan"].get) == Json.str "loan_1_g"
  expect! (← events[1]["loan"].get) == Json.str "loan_1_g"
  expect! (← events[3]["loan"].get) == Json.str "loan_0_g"
  expect! (← events[4]["loan"].get) == Json.str "loan_0_g"
  -- Both borrows still return the matching loan, but the first pair no
  -- longer uses the label that the source expansion determines.
  for event in (← events.items).take 2 do
    event["loan"].set (json% "fresh")
  assertWireRejected (← kernel (← wire.get) "check-entry") "E_ASSEMBLY"

@[test] def entry_bytes_bind_every_assembly_even_if_the_entire_trace_is_removed : IO Unit := do
  let s ← fixture ""
  let source :=
      "// β assemble via {}\r\nuse left::f as via;\n\u3000assemble via { // }\r\n  borrow left::g {}\n}\nfn main() -> Int { via(42) }"
  discard <| s.write "app/main.vast" source
  let raw ← s.captured "app/Vastitas.toml" currentProtocol
  expect! raw["root_source"]["text"] == source
  let base ← raw["root_source"]["offset"].nat
  expect! base > 0
  let pkg ← ((← raw["packages"].items).findIdx? (fun (p : Json) => p["source"] == raw["root"])).must
  let path := s!"/packages/{pkg}/modules/0"
  let a := (← raw.pointer path)["assembly"]
  let header := a["source"][0]["span"]
  expect! header["line"] == 3
  expect! header["column"] == 2
  expect! (← header["start"].nat) - base == (← (source.offset? "assemble via { //").must)
  for mode in #["check", "check-entry"] do
    expect! (← kernel raw mode)["ok"] == true
    let missing ← Place.of raw
    discard <| (← missing.pointer path).erase "assembly"
    assertWireRejected (← kernel (← missing.get) mode) "E_ASSEMBLY"
    let location ← Place.of raw
    location["root_source"]["offset"].set (toJson (base + 1))
    assertWireRejected (← kernel (← location.get) mode) "E_PROTOCOL"
    discard <| missing.erase "root_source"
    assertWireRejected (← kernel (← missing.get) mode) "E_PROTOCOL"

partial def rebase (value : Place) (base : Nat) : IO Unit := do
  let span := value["span"]
  if (← span.get).isObject then
    for key in #["start", "end"] do span[key].set (toJson ((← (← span[key].get).nat) - base))
  for part in ← value.parts do rebase part base

@[test] def protected_flat_entry_starts_at_zero_and_cannot_supply_edit_authority : IO Unit := do
  let raw ← Place.of (← request "fn main() -> Int { 0 }" "flat.vast")
  expect! (← raw["root_source"]["offset"].get) == toJson 0
  raw["root_source"]["offset"].set 1
  assertWireRejected (← kernel (← raw.get) "check") "E_PROTOCOL"
  -- Keep the file, structured commands and authority events consistent.
  -- Only the protected flat package identity prevents this empty seal.
  let s ← Scratch.empty "flat assemble"
  s.writePackage "app" "pub fn main() -> Int { 0 } assemble main {}" ""
  let package ← Place.of (← s.captured "app/Vastitas.toml" currentProtocol)
  expect! (← kernel (← package.get) "check")["ok"] == true
  let base ← (← package["root_source"]["offset"].get).nat
  let flat ← Place.of (← request "fn main() -> Int { 0 }" "flat.vast")
  let assembly := package["packages"][0]["modules"][0]["assembly"]
  rebase assembly base
  flat["packages"][0]["modules"][0]["assembly"].set (← assembly.take)
  flat["root_source"]["text"].set (← package["root_source"]["text"].take)
  let response ← kernel (← flat.get) "check"
  assertWireRejected response "E_ASSEMBLY"
  expect! (← response["diagnostics"][0]["message"].text).contains "package source file"

@[test] def an_assembled_branch_returns_the_integer_from_the_taken_arm : IO Unit := do
  let scratch ← Scratch.empty "assembled branch"
  let source ← read "llvm/fixtures/ConditionalMethod.vast"
  scratch.writePackage "branch_method" source ""
  for (program, expected) in #[
    (source, 43),
    ((← checkedReplace source "choose(true," "choose(false,"), 237),
    ((← checkedReplace source "apply conditional;" ""), 237)] do
    discard <| scratch.write "branch_method/main.vast" program
    expect! (← scratch.checkBuildAndRun "branch_method/Vastitas.toml") == exits expected

end Vastitas.Test.StructuredAssemble
