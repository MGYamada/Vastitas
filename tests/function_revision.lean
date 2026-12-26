import tests.common

namespace Vastitas.Test.FunctionRevision

open Lean (Json toJson)
open System (FilePath)

def revision (input : Json) : IO Json := do
  let response ← kernel input "function-revision"
  expect! response["ok"] == true, s!"{response.compress}"
  (response.get? "function_revision").must

def pin (input : Json) (revision : Json) : IO Json := do
  let pinned ← Place.of input
  pinned["expected_function_revision"].set revision
  pinned.get

@[test] def adding_and_reordering_flat_methods_preserves_the_singleton_owner_and_selected_body : IO Unit := do
  let s ← Scratch.empty "flat family identity"
  discard <| s.write "main.vast" "fn main() -> Int { let f = choose; f(41) }"
  discard <| s.write "integer.vast" "fn choose(x: Int) -> Int { x + 1 }"
  discard <| s.write "logical.vast" "fn choose(x: Bool) -> Int { 77 }"
  let capture := fun (libraries : Array String) => do
    let mut cmd ← s.cli
    cmd := cmd.args #["check", "main.vast"]
    for library in libraries do
      cmd := cmd.args #["--lib", library]
    capturedWire cmd currentProtocol
  let family := fun (receipt : Json) => do
    let found := (← receipt["families"].items).filter fun (item : Json) => item["id"]["name"] == "choose"
    let #[item] := found | throw <| IO.userError s!"{found.size} families"
    return item
  let singleton ← revision (← capture #["integer.vast"])
  let initial ← family singleton
  discard <| initial["definition"].int
  let previous ← Place.of singleton
  for libs in #[#["integer.vast", "logical.vast"], #["logical.vast", "integer.vast"]] do
    let input ← capture libs
    let current ← revision input
    let overloaded ← family current
    expect! overloaded["id"] == initial["id"]
    expect! (← overloaded["dispatch"].items).size == 2
    let calls ← current["pure"]["dispatch_calls"].items
    let #[call] := calls | throw <| IO.userError s!"expected one call through f: {repr calls}"
    expect! call["id"] == initial["id"]
    if let some priorCall := (← previous["pure"]["dispatch_calls"].get).get? 0 then
      expect! call["key"] == priorCall["key"]
    let row ← ((← overloaded["dispatch"].items).find?
        (fun (row : Json) => row["key"] == call["key"])).must
    let ordinal ← call["method"].nat
    expect! row["selected"]["ordinal"] == ordinal
    expect! row["selected"]["definition"] == call["definition"]
    let origin ← row["selected"]["origin"]["ordinary"].nat
    let method := input["packages"][0]["modules"][0]["methods"][origin]
    expect! method["params"][0]["ty"]["name"] == "Int"
    let file ← ((← input["root_source"]["files"].items).find?
        (fun (file : Json) => file["path"] == "integer.vast")).must
    expect! method["span"]["start"] == file["offset"]
    assertWireRejected (← kernel (← pin input (← previous.get)) "check") "E_FUNCTION_REVISION"
    previous.set current

@[test] def assembled_owners_come_from_their_physical_package_manifests : IO Unit := do
  let raw ← capturedWire
      (← manifestCommand "check" ((← root) / "llvm/fixtures/borrowed-operator/Vastitas.toml"))
      currentProtocol
  let evidence ← revision raw
  let llvm := llvmCheck
  let expected ← read "llvm/src/borrowed-operator.ll"
  expect! (← kernelWithArgs (← pin raw evidence) llvm)["llvm"]["ir"] == expected
  for (i, pkg) in (← raw["packages"].items).enumerated do
    let path ← pkg["source"].text
    for (field, replacement) in #[("name", "other"), ("version", "0.2.0")] do
      let changed ← Place.of raw
      changed["packages"][i][field].set (toJson replacement)
      for args in #[
        #["check"],
        #["check-entry"],
        #["function-revision"],
        llvm,
        #["llvm-build", llvmTriple, llvmLayout]] do
        let response ← kernelWithArgs (← changed.get) args
        assertWireRejected response "E_PROTOCOL"
        expect! (← response["diagnostics"][0]["message"].text).contains path
        expect! (response.get? "function_revision").isNone && (response.get? "llvm").isNone
  -- Releasing the defining package under a new version preserves its code and
  -- its chosen method's ordinal, but changes the family ID in the revision.
  let changed ← Place.of raw
  let pkg ← (← (← changed["packages"].items).findM?
      (fun p => do return (← p["name"].get) == Json.str "edit_base")).must
  pkg["version"].set (json% "0.2.0")
  let path ← pkg["source"].get
  let file ← (← (← changed["root_source"]["files"].items).findM?
      (fun f => do return (← f["path"].get) == path)).must
  file["text"].set (← checkedReplace (← (← file["text"].get).text) "0.1.0" "0.2.0")
  let revised ← revision (← changed.get)
  let call := revised["pure"]["dispatch_calls"][0]
  expect! call["id"]["package"]["version"] == "0.2.0"
  expect! call["method"] == evidence["pure"]["dispatch_calls"][0]["method"]
  expect! (← kernelWithArgs (← pin (← changed.get) revised) llvm)["llvm"]["ir"] == expected
  assertWireRejected (← kernelWithArgs (← pin (← changed.get) evidence) llvm) "E_FUNCTION_REVISION"

@[test] def selected_contribution_and_core_symbol_share_one_exact_revision : IO Unit := do
  let s ← Scratch.empty "exact family revision"
  let base := "pub fn choose(x: Int) -> Int { 0 } pub grant write : choose to ext { domain (Int); }"
  s.writePackage "base" base ""
  s.writePackage "ext"
      "pub contribution shifted : base::choose { fn base::choose(x: Int) requires (HasOrder) -> Int { x + 1 } }"
      "base={path='../base'}"
  let main :=
      "use base::choose as pick; assemble pick { borrow base::write { apply ext::shifted; } } fn get() -> Fn<Int, Int> { pick } fn main() -> Int { get()(41) }"
  s.writePackage "app" main "base={path='../base'}\next={path='../ext'}"
  let raw ← s.captured "app/Vastitas.toml" currentProtocol
  let evidence ← revision raw
  expect! evidence["input"] == raw
  let choose ← ((← evidence["families"].items).find?
      (fun (f : Json) => f["id"]["name"] == "choose")).must
  let call ← (← evidence["pure"]["dispatch_calls"].items)[0]?.must
  expect! choose["id"]["package"]["name"] == "base"
  expect! choose["id"] == call["id"]
  let row := choose["dispatch"][0]
  expect! row["key"] == call["key"]
  expect! row["selected"]["ordinal"] == call["method"]
  expect! row["selected"]["origin"]["contribution"]["name"] == "shifted"
  let symbol := evidence["pure"]["symbols"][(← call["core"].nat)]
  expect! symbol["specialization"]["definition"] == row["selected"]["definition"]
  expect! symbol["id"] == choose["id"]
  expect! evidence["resource_values"].isNull
  for mode in #["check", "check-entry"] do
    expect! (← kernel (← pin raw evidence) mode)["function_revision_matched"] == true
    for (pointer, fake) in #[
      ("/pure/dispatch_calls/0/id/name", json% "pick"),
      ("/pure/dispatch_calls/0/method", json% 999),
      ("/pure/dispatch_calls/0/core", json% 999),
      ("/pure/dispatch_calls/0/key", json% [0]),
      ("/schema", json% 10)] do
      let changed ← Place.of evidence
      (← changed.pointer pointer).set fake
      assertWireRejected (← kernel (← pin raw (← changed.get)) mode) "E_FUNCTION_REVISION"
  -- Same selected method, same byte offsets, different nonwinning body.
  discard <| s.write "base/main.vast" (base.replace "{ 0 }" "{ 3 }")
  let other ← s.captured "app/Vastitas.toml" currentProtocol
  expect! (← revision other)["pure"]["dispatch_calls"] == evidence["pure"]["dispatch_calls"]
  assertWireRejected (← kernel (← pin other evidence) "check") "E_FUNCTION_REVISION"
  discard <| s.write "base/main.vast" base
  discard <| s.write "app/main.vast" (main.replace "borrow base::write { apply ext::shifted; }" "")
  let other ← s.captured "app/Vastitas.toml" currentProtocol
  let selected ← revision other
  expect! selected["pure"]["dispatch_calls"] != evidence["pure"]["dispatch_calls"]
  assertWireRejected (← kernel (← pin other evidence) "check-entry") "E_FUNCTION_REVISION"

@[test] def resource_values_cannot_replay_another_specialization_table : IO Unit := do
  let s ← Scratch.empty "resource function revisions"
  s.writePackage "app"
      "fn offset(x: Int) -> Int { x + 1 } resource fn main() -> Int { value { offset(41) } }" ""
  let raw ← s.captured "app/Vastitas.toml" currentProtocol
  let evidence ← revision raw
  expect! (← evidence["resource_values"]["symbols"].items).size > 1
  expect! (← kernel (← pin raw evidence) "check-entry")["function_revision_matched"] == true
  let forged ← Place.of evidence
  forged["resource_values"].set evidence["pure"]
  assertWireRejected (← kernel (← pin raw (← forged.get)) "check-entry") "E_FUNCTION_REVISION"

end Vastitas.Test.FunctionRevision
