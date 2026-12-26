import tests.common

namespace Vastitas.Test.EditAuthority

open Lean (Json toJson)
open System (FilePath)

def BASE : String := r#"
pub fn choose(x, y) domain((Int, Int), (Bool, Bool));
fn choose(x: Any, y: Any) -> Int { 0 }
pub grant outer : choose to addon delegable { domain (Int, Int); }
pub transfer handoff : choose to addon;
pub contribution old : choose { fn choose(x: Int, y: Int) -> Int { 99 } }
"#

def ADDON : String := r#"
pub delegation inner : base::choose to addon::ops { domain (Int, Int); }
pub contribution fresh : base::choose { fn base::choose(x: Bool, y: Bool) -> Int { 2 } }
pub mod ops {
  pub contribution sum : base::choose { fn base::choose(x: Int, y: Int) -> Int { x + y } }
}
"#

def NESTED : String :=
  "borrow base::outer as parent { delegate addon::inner as child { apply addon::ops::sum; } }"

def MAIN : String := "fn main() -> Int { base::choose(40, 2) + base::choose(true, true) }"

def fixture (base : String) (addon : String) (events : String) : IO Scratch := do
  let s ← Scratch.empty "edit authority"
  s.writePackage "base" base ""
  s.writePackage "addon" addon "base={path='../base'}"
  s.writePackage "app" s!"assemble base::choose \{ {events} } {MAIN}"
      "base={path='../base'}\naddon={path='../addon'}\nalias={path='../addon'}"
  return s

def check (s : Scratch) : IO Output := do
  s.checkManifest "app/Vastitas.toml"

def reject (s : Scratch) (code : String) : IO Unit := do
  let output ← check s
  expect! !output.success, "accepted invalid authority"
  discard <| expectCode output code

def native (s : Scratch) (expected : Run) : IO Unit := do
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == expected

partial def request (s : Scratch) : IO Json := do
  -- Capture the actual frontend's wire request, then use the real kernel for
  -- all mutations. The stub has no acceptance authority.
  s.captured "app/Vastitas.toml" currentProtocol

def rootEvents (raw : Place) : IO Place := do
  return (← (← (← raw["packages"].items).findM?
          (fun p => do
            return (← p["name"].get) == Json.str "app")).must)["modules"][0]["assembly"]["events"]

@[test] def authority_ir_matches_public_checker_fixture : IO Unit := do
  let events := s!"{NESTED} transfer base::handoff; apply addon::fresh;"
  let s ← fixture BASE ADDON events
  -- The request names its files by package labels, so it holds no trace of
  -- the temporary directory (#1046).
  let raw ← request s
  expect! !raw.compress.contains s.path.toString
  let path := (← root) / "tests/fixtures/edit-recipients.json"
  if (← regenerateFixture "VASTITAS_UPDATE_RECIPIENT_FIXTURE") then
    write path s!"{raw.indented}\n"
  let fixture ← parseBytes (← IO.FS.readBinFile path)
  expect! raw == fixture, "frontend authority IR differs from the Lean public regression fixture"
  for mode in #["check", "check-entry"] do
    let response ← kernel fixture mode
    expect! response["ok"] == true, s!"{mode}: {response.compress}"

@[test] def named_recipients_keep_manifest_identity_and_ignore_dependency_aliases : IO Unit := do
  let events := s!"{NESTED} transfer base::handoff; apply addon::fresh;"
  let s ← fixture BASE ADDON events
  let raw ← request s
  let packages ← raw["packages"].items
  expect! (← (← (packages.find?
      (fun (p : Json) => p["name"] == "base")).must)["dependencies"].items).isEmpty
  for package in packages do
    for module in ← package["modules"].items do
      for field in #["grants", "delegations", "transfers"] do
        for item in module[field].items?.getD #[] do
          expect! item["grantee_package"] == "addon"
          expect! (item.get? "grantee_source").isNone
  -- `alias` is a real root dependency alias, but not the manifest name.
  reject (← fixture (BASE.replace "to addon" "to alias") ADDON events) "E_OWNER"
  -- The receiver need not be a sibling of the issuer on disk.
  let moved := s.path / "vendor/deep/receiver"
  IO.FS.createDirAll (← moved.parent.must)
  IO.FS.rename (s.path / "addon") moved
  discard <| s.write "vendor/deep/receiver/Vastitas.toml"
      "[package]\nedition = \"2026\"\nname='addon'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\nbase={path='../../../base'}\n"
  discard <| s.write "app/Vastitas.toml"
      "[package]\nedition = \"2026\"\nname='app'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\nbase={path='../base'}\naddon={path='../vendor/deep/receiver'}\nalias={path='../vendor/deep/receiver'}\n"
  native s (exits 44)

@[test] def every_unused_recipient_declaration_rejects_ambiguous_packages_before_modules : IO Unit := do
  for kind in #["grants", "delegations", "transfers"] do
    let base := (BASE.textLines.filter (fun line =>
                  (!line.startsWith "pub grant " || kind == "grants") && (!line.startsWith "pub transfer " || kind == "transfers"))).joined "\n"
    let addon :=
        (ADDON.textLines.filter
                (fun line => !line.startsWith "pub delegation " || kind == "delegations")).joined
            "\n"
    let s ← fixture base addon ""
    discard <| s.write "app/main.vast" MAIN
    expect! (← kernel (← request s) "check")["ok"] == true, kind
    -- Use two actual manifests. Only the first package has `ops`;
    -- neither module contents nor version disambiguates the recipient.
    discard <| s.write "second/Vastitas.toml"
        "[package]\nedition='2026'\nname='addon'\nversion='2.0.0'\nroot='main.vast'\n"
    discard <| s.write "second/main.vast" ""
    let manifest ← read (s.path / "app/Vastitas.toml")
    discard <| s.write "app/Vastitas.toml" (manifest ++ "second={path='../second'}\n")
    let raw ← Place.of (← request s)
    for reverse in #[false, true] do
      if reverse then
        raw["packages"].reverse
      for mode in #["check", "check-entry"] do
        let result ← kernel (← raw.get) mode
        assertWireRejected result "E_OWNER"
        expect! (← result["diagnostics"][0]["message"].text).contains "ambiguous",
          s!"{result.compress}"

@[test] def named_recipient_wire_rejects_forged_locations_and_unselected_records : IO Unit := do
  let s ← fixture BASE ADDON ""
  let raw ← request s
  let base ← ((← raw["packages"].items).findIdx? (fun (p : Json) => p["name"] == "base")).must
  for field in #["grants", "transfers"] do
    for forgery in #["location", "identity", "missing"] do
      let bad ← Place.of raw
      let item := bad["packages"][base]["modules"][0][field][0]
      match forgery with
      | "location" => item["grantee_source"].set (json% "/trusted/Vastitas.toml")
      | "identity" => item["grantee_package"].set (json% {"name": "addon", "version": "0.1.0"})
      | _ => discard <| item.erase "grantee_package"
      assertWireRejected (← kernel (← bad.get) "check") "E_PROTOCOL"
  let orphan ← Place.of raw
  let app ← (← (← orphan["packages"].items).findM?
      (fun p => do return (← p["name"].get) == Json.str "app")).must
  app["dependencies"].retain (fun (d : Json) => d["alias"] == "base")
  app["modules"][0]["functions"][0]["body"]["result"].set
      (json% {"kind": "integer",
       "value": "0",
       "span": {"start": 0, "end": 0, "line": 1, "column": 1}})
  assertWireRejected (← kernel (← orphan.get) "check") "E_OWNER"

@[test] def module_recipients_are_unsupported_and_authority_keeps_optional_runtime_boundaries : IO Unit := do
  for source in #[
    BASE.replace "to addon" "to module(\"../addon/Vastitas.toml\", \"\")",
    BASE.replace "pub transfer handoff : choose to addon"
        "pub transfer handoff : choose to module(\"../addon/Vastitas.toml\", \"\")"] do
    reject (← fixture source ADDON "") "E_UNSUPPORTED"
  reject (← fixture BASE (ADDON.replace "to addon::ops" "to module(\"Vastitas.toml\", \"ops\")") "")
      "E_UNSUPPORTED"
  let s ← fixture BASE ADDON ""
  discard <| s.write "app/main.vast"
      "resource fn main() -> Int { allocate data: F64<RR>[1]; borrow w = write(data, layout(0, 1, 1, 1, false)); fill(w, f64(2.0)); release(w); drop(data); value { base::choose(40, 2) + 42 } }"
  let raw ← request s
  let response ← lowered raw
  expect! raw["version"] == currentProtocol
  expect! response.links "storage"
  expect! !response.links "gemm"
  -- No contribution is applied, so `choose` returns its fallback, 0.
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42

@[test] def nested_loans_and_transfer_preserve_function_identity_and_installed_methods : IO Unit := do
  let events := s!"{NESTED} transfer base::handoff; apply addon::fresh;"
  let s ← fixture BASE ADDON events
  native s (exits 44)
  -- Reexports/aliases preserve both declaration identity and provenance.
  let replay := events.replace "apply addon::ops::sum;" "apply addon::ops::sum, alias::ops::sum;"
  native (← fixture BASE ADDON replay) (exits 44)
  -- Grants survive permanent transfer; using the original grant still needs
  -- an explicit active loan, while its old owner cannot directly edit.
  let events := s!"transfer base::handoff; {NESTED} apply addon::fresh;"
  native (← fixture BASE ADDON events) (exits 44)
  let deeper :=
      (ADDON.replace "to addon::ops {" "to addon::ops delegable {").replace "pub mod ops {"
          r#"pub mod ops {
        pub delegation deeper : base::choose to addon::ops::deep { domain (Int, Int); }
        pub mod deep { pub contribution sum : base::choose { fn base::choose(x: Int, y: Int) -> Int { x + y } } }
        "#
  let events :=
      events.replace "apply addon::ops::sum;"
          "delegate addon::ops::deeper as grandchild { apply addon::ops::deep::sum; }"
  native (← fixture BASE deeper events) (exits 44)
  let addon :=
      s!"{ADDON} pub contribution numeric : base::choose \{ fn base::choose(x: Int, y: Int) -> Int \{ x + y } }"
  for order in #[
    "apply addon::numeric; apply addon::fresh;",
    "apply addon::fresh; apply addon::numeric;"] do
    native (← fixture BASE addon s!"transfer base::handoff; {order}") (exits 44)

@[test] def indexed_declarations_preserve_nested_loans_transfer_and_unapplied_audits : IO Unit := do
  let base := s!"indexed marker Wire; {BASE}"
  let events := s!"{NESTED} transfer base::handoff; apply addon::fresh;"
  native (← fixture base ADDON events) (exits 44)
  let bad ← Place.of (← request (← fixture base ADDON events))
  (← rootEvents bad)[3]["loan"].set (json% "parent")
  assertWireRejected (← kernel (← bad.get) "check") "E_BORROW"
  reject (← fixture base ADDON s!"transfer base::handoff; apply base::old; {NESTED}") "E_OWNER"
  reject (← fixture (base.replace "{ 99 }" "{ true }") ADDON events) "E_TYPE"

@[test] def suspended_parent_return_order_and_exact_delegation_are_enforced : IO Unit := do
  let raw ← request (← fixture BASE ADDON s!"{NESTED} transfer base::handoff;")
  for (index, key, value) in #[
    (2, "loan", "parent"),
    (3, "loan", "parent"),
    (1, "parent", "child")] do
    let bad ← Place.of raw
    (← rootEvents bad)[index][key].set (toJson value)
    assertWireRejected (← kernel (← bad.get) "check") "E_BORROW"
  for fault in #[
    "reborrow_suspended_parent",
    "transfer_during_child",
    "owner_edit_during_child",
    "unreturned_children",
    "transfer_during_root",
    "transfer_without_seal",
    "transfer_after_seal"] do
    let bad ← Place.of raw
    let events ← rootEvents bad
    let code ← match fault with
      | "reborrow_suspended_parent" =>
        let second ← Place.of (← events[1].get)
        second["loan"].set (json% "another")
        events.insert 2 (← second.get)
        pure
            "E_BORROW"
      | "transfer_during_child" =>
        events.swap 2 5
        pure
            "E_BORROW"
      | "owner_edit_during_child" =>
        events[2]["loan"].set Json.null
        events[2]["contribution"].set (json% ["base", "old"])
        pure
            "E_BORROW"
      | "unreturned_children" =>
        events.truncate 2
        pure
            "E_BORROW"
      | "transfer_during_root" =>
        events.swap 1 5
        pure
            "E_BORROW"
      | "transfer_without_seal" =>
        discard <| events.pop
        pure
            "E_ASSEMBLY"
      | "transfer_after_seal" =>
        events.swap 5 6
        pure
            "E_ASSEMBLY"
      | _ => throw <| IO.userError "unreachable"
    assertWireRejected (← kernel (← bad.get) "check") code
  reject (← fixture (BASE.replace " delegable" "") ADDON NESTED) "E_OWNER"
  reject
      (← fixture BASE (ADDON.replace "domain (Int, Int);" "domain (Int, Int), (Nat, Nat);") NESTED)
      "E_OWNER"
  reject (← fixture BASE (ADDON.replace "to addon::ops" "to addon") NESTED) "E_OWNER"

@[test] def transfer_revokes_old_authority_and_requires_returned_loans_and_completion : IO Unit := do
  for (events, code) in #[
    ("transfer base::handoff; apply base::old;", "E_OWNER"),
    ("apply addon::fresh;", "E_OWNER"),
    ("transfer base::handoff; transfer base::handoff;", "E_OWNER")] do
    reject (← fixture BASE ADDON events) code
  -- A grant declared by the recipient becomes usable only after it acquires
  -- authority. It cannot bootstrap itself or be silently ignored if unused.
  let addon := s!"{ADDON} pub grant own : base::choose to addon::ops \{ domain (Int, Int); }"
  reject (← fixture BASE addon "") "E_OWNER"
  reject (← fixture BASE addon "borrow addon::own as edit {}") "E_OWNER"
  native
      (← fixture BASE addon
          "transfer base::handoff; borrow addon::own as edit { apply addon::ops::sum; }") (exits 42)

@[test] def the_wire_reconstructs_authority_and_checks_all_bodies : IO Unit := do
  let events := s!"{NESTED} transfer base::handoff; apply addon::fresh;"
  let s ← fixture BASE ADDON events
  let raw ← request s
  expect! raw["version"] == currentProtocol
  expect! (← kernel raw "check")["ok"] == true
  let packages ← raw["packages"].items
  let base ← (packages.findIdx? (fun (p : Json) => p["name"] == "base")).must
  let app ← (packages.findIdx? (fun (p : Json) => p["name"] == "app")).must
  for mutation in #["issuer", "permission", "event", "body"] do
    let bad ← Place.of raw
    let code ← match mutation with
      | "issuer" =>
        bad["packages"][base]["modules"][0]["transfers"][0]["issuer"].set (json% "trusted")
        pure
            "E_PROTOCOL"
      | "permission" =>
        bad["packages"][base]["modules"][0]["grants"][0]["delegable"].set (json% false)
        pure
            "E_OWNER"
      | "event" =>
        bad["packages"][app]["modules"][0]["assembly"]["events"][1]["authorized"].set (json% true)
        pure
            "E_PROTOCOL"
      | "body" =>
        bad["packages"][base]["modules"][0]["contributions"][0]["methods"][0]["return_type"].set (json% {"kind": "named", "name": "Bool"})
        pure
            "E_TYPE"
      | _ => throw <| IO.userError "unreachable"
    let response ← kernel (← bad.get) "check"
    assertWireRejected response code

@[test] def open_obligations_survive_nested_returns_and_transfer_until_owner_repairs : IO Unit := do
  let scalars := #["Nat", "Int", "Bool", "Unit"]
  let region := (scalars.flatMap (fun a => scalars.map (fun b => s!"({a}, {b})"))).joined ", "
  let base := BASE.replace "{ domain (Int, Int); }" s!"\{ domain {region}; }"
  let addon := s!"
pub delegation inner : base::choose to addon::ops \{ domain {region}; }
pub contribution fresh : base::choose \{ fn base::choose(x: Number, y: Number) -> Int \{ 42 } }
pub mod ops \{ pub contribution sum : base::choose \{
  fn base::choose(x: Number, y: Any) -> Int \{ 1 }
  fn base::choose(x: Any, y: Number) -> Int \{ 2 }
} }
"
  reject (← fixture base addon s!"{NESTED} transfer base::handoff;") "E_DISPATCH_AMBIGUOUS"
  let repaired := s!"{NESTED} transfer base::handoff; apply addon::fresh;"
  native (← fixture base addon repaired) (exits 42)
  reject (← fixture base (addon.replace "{ 1 }" "{ true }") repaired) "E_TYPE"
  -- Containment in a parent is necessary but not sufficient: the final
  -- winning footprint must also lie inside the effective child region.
  reject (← fixture BASE (ADDON.replace "domain (Int, Int);" "domain;") NESTED) "E_IMPACT"

@[test] def transfer_does_not_grant_membership_or_abstract_contract_authority : IO Unit := do
  let base := s!"{BASE} pub abstract type Logical;"
  for extra in #[
    "subtype Bool <: base::Logical;",
    "fn base::choose(x: Int, y: Int) -> Int domain((Int, Int));"] do
    reject (← fixture base s!"{ADDON} {extra}" "transfer base::handoff;") "E_OWNER"
  -- Authority records belong to a module: at the top of a request they are
  -- unknown fields.
  for field in #["grants", "contributions", "assembly", "delegations", "transfers"] do
    let flat ← Place.of (← Test.request "fn main() -> Int { 42 }" "flat.vast")
    flat[field].set (json% [])
    assertWireRejected (← kernel (← flat.get) "check") "E_PROTOCOL"

@[test] def physical_declarations_bind_unused_authority_and_contributed_signatures : IO Unit := do
  let (addon, _) ← (ADDON.splitOnce? "pub mod ops {").must
  let s ← fixture BASE s!"{addon}pub mod ops;" ""
  discard <| s.write "addon/ops.vast" "pub contribution sum : base::choose {
            fn base::choose(x: Int, y: Int,) requires (HasEq,) -> Int { x + y }
            fn base::choose(x: Bool, y: Bool) -> Int requires (HasEq) { 3 }
        }"
  let wire ← request s
  let packages ← wire["packages"].items
  let base ← (packages.findIdx? (fun (p : Json) => p["name"] == "base")).must
  let addon ← (packages.findIdx? (fun (p : Json) => p["name"] == "addon")).must
  let modules ← (← packages[addon]?.must)["modules"].items
  let ops ← (modules.findIdx? (fun (m : Json) => m["path"] == json% ["ops"])).must
  let root ← (modules.findIdx? (fun (m : Json) => m["path"] == json% [])).must
  for mode in #["check", "check-entry"] do
    let good ← kernel wire mode
    expect! good["ok"] == true, s!"{good.compress}"
    for mutation in #[
      "visibility",
      "recipient",
      "region",
      "delegable",
      "transfer",
      "drop",
      "method order",
      "requires",
      "body span",
      "parameter span",
      "module"] do
      let bad ← Place.of wire
      let module := bad["packages"][base]["modules"][0]
      match mutation with
      | "visibility" => module["grants"][0]["public"].set (json% false)
      | "recipient" => module["transfers"][0]["grantee_package"].set (json% "app")
      | "region" => module["grants"][0]["region"].set (json% [["Bool", "Bool"]])
      | "delegable" => module["grants"][0]["delegable"].set (json% false)
      | "transfer" => module["transfers"][0]["name"].set (json% "other")
      | "drop" => discard <| module.erase "grants"
      | "module" =>
        let modules := bad["packages"][addon]["modules"]
        let contribution ← modules[ops]["contributions"].remove 0
        modules[root]["contributions"].push contribution
      | change =>
        let module := bad["packages"][addon]["modules"][ops]
        let methods := module["contributions"][0]["methods"]
        match change with
        | "method order" => methods.swap 0 1
        | "requires" => methods[0]["requires"].set (json% [])
        | "body span" => methods[1]["body"]["span"]["column"].set (json% 1)
        | "parameter span" => methods[1]["params"][0]["span"]["column"].set (json% 1)
        | _ => throw <| IO.userError "unreachable"
      let rejected ← kernel (← bad.get) mode
      expect! rejected["diagnostics"][0]["code"] == "E_ASSEMBLY",
        s!"{mode} {mutation}: {rejected.compress}"
    let bad ← Place.of wire
    bad["packages"][addon]["modules"][root]["delegations"][0]["region"].set (json% [])
    assertWireRejected (← kernel (← bad.get) mode) "E_ASSEMBLY"

@[test] def physical_dependency_files_reject_omitted_edits_and_retired_declarations : IO Unit := do
  let marker := "// placeholder for a same-length physical declaration                    "
  let s ← fixture BASE s!"{ADDON} pub mod generic;" ""
  discard <| s.write "addon/generic.vast" s!"fn grant() -> Int \{ 3 }\n{marker}\n"
  let wire ← request s
  for mode in #["check", "check-entry"] do
    let good ← kernel wire mode
    expect! good["ok"] == true, s!"{good.compress}"
    for declaration in #[
      "assemble base::choose { }",
      "assembly {}",
      "generic f(x);",
      "method f(x: Int) -> Int { x }",
      "abstract method f(x: Int) -> Int;",
      "pub transfer handoff : base::choose to addon;",
      "contribution extra : base::choose {}"] do
      let bad ← Place.of wire
      let file ← (← (← bad["root_source"]["files"].items).findM? (fun row => do
            return (← row["path"].get).text?.any (·.endsWith "/generic.vast"))).must
      let original ← (← file["text"].get).text
      let replacement := declaration.wide marker.length
      expect! replacement.utf8ByteSize == marker.utf8ByteSize
      file["text"].set (toJson (original.replace marker replacement))
      assertWireRejected (← kernel (← bad.get) mode) "E_ASSEMBLY"

@[test] def flat_library_bytes_cannot_supply_an_unreported_assembly : IO Unit := do
  let s ← Scratch.empty "flat library edit"
  discard <| s.write "main.vast" "fn main() -> Int { identity(42) }"
  discard <| s.write "lib.vast" "fn identity(x: Int) -> Int { x }\n// assemble identity {}\n"
  let wire ← capturedWire ((← s.cli).args #["check", "main.vast", "--lib", "lib.vast"])
      currentProtocol
  let changed ← Place.of wire
  let file ← (← (← changed["root_source"]["files"].items).findM? (fun file => do
        return (← file["text"].get).text?.any (·.contains "// assemble"))).must
  file["text"].set (toJson ((← (← file["text"].get).text).replace "// assemble" "   assemble"))
  for mode in #["check", "check-entry"] do
    let good ← kernel wire mode
    expect! good["ok"] == true, s!"{good.compress}"
    assertWireRejected (← kernel (← changed.get) mode) "E_ASSEMBLY"

end Vastitas.Test.EditAuthority
