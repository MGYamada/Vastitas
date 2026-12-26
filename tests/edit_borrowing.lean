import tests.common

namespace Vastitas.Test.EditBorrowing

open Lean (Json toJson)
open System (FilePath)

def BASE : String := r#"
pub fn choose(x, y) domain((Int, Int));
fn choose(x: Number, y: Number) -> Int { 0 }
pub grant integers : choose to addon { domain (Int, Int); }
pub grant second : choose to addon { domain (Int, Int); }
"#

def ADDON : String :=
  "pub contribution sum : base::choose { fn base::choose(x: Int, y: Int) -> Int { x + y } }"

def EVENTS : String := "borrow base::integers as edit { apply addon::sum; }"

def fixture (base : String) (addon : String) (events : String) : IO Scratch := do
  let s ← Scratch.empty "edit borrowing"
  s.writePackage "base" base ""
  s.writePackage "addon" addon "base={path='../base'}"
  s.writePackage "app"
      s!"assemble base::choose \{ {events} } fn main() -> Int \{ base::choose(40, 2) }"
      "base={path='../base'}\naddon={path='../addon'}\ndiamond={path='../addon'}"
  return s

def check (s : Scratch) : IO Output := do
  s.checkManifest "app/Vastitas.toml"

def rejects (s : Scratch) (code : String) : IO Unit := do
  let output ← check s
  expect! !output.success, s!"accepted {code}"
  discard <| expectCode output code

@[test] def external_edit_and_diamond_replay_execute_once : IO Unit := do
  let events := EVENTS.replace "apply addon::sum;" "apply addon::sum, diamond::sum;"
  let s ← fixture BASE ADDON events
  success (← check s)
  success
      (← (← cli).within s.path
          |>.args #["build", "--manifest-path", "app/Vastitas.toml", "-o", "program"]
          |>.output)
  let output ← (Command.new (s.path / "program")).output
  expect! (← ran output) == exits 42

def capturedProgram (s : Scratch) : IO Json := do
  let wire ← Place.of (← s.captured "app/Vastitas.toml" currentProtocol)
  wire["packages"].sortBy fun package => #["app", "addon", "base"].idxOf (package["name"].text?.getD "")
  wire.get

def rawProgram : IO Json := do
  capturedProgram (← fixture BASE ADDON EVENTS)

@[test] def loans_are_exclusive_and_grants_do_not_activate_edit_authority : IO Unit := do
  rejects (← fixture BASE ADDON "apply addon::sum;") "E_OWNER"
  rejects
      (← fixture BASE ADDON
          "borrow base::integers as a { apply addon::sum; } borrow base::second as b { apply addon::sum; }")
      "E_PROVENANCE"
  -- These ill-scoped traces have no structured source spelling. Start with
  -- an accepted public request and replace only the event sequence.
  let raw ← rawProgram
  let events ← raw["packages"][0]["modules"][0]["assembly"]["events"].items
  let (open', apply, close, seal') :=
      ((← events[0]?.must), (← events[1]?.must), (← events[2]?.must), (← events[3]?.must))
  let absent ← Place.of apply
  absent["loan"].set (json% "absent")
  let other ← Place.of open'
  other["loan"].set (json% "other")
  for (forged, code) in #[
    (json% [$(open'), $((← other.get)), $(close), $(seal')], "E_BORROW"),
    (json% [$((← absent.get)), $(seal')], "E_BORROW"),
    (json% [$(open'), $(seal')], "E_BORROW"),
    (json% [$(open'), $(close), $(close), $(seal')], "E_BORROW"),
    (json% [$(open')], "E_BORROW"),
    (json% [$(open'), $(apply), $(close)], "E_ASSEMBLY"),
    (json% [$(seal'), $(open')], "E_ASSEMBLY"),
    (json% [$(open'), $(close), $(apply), $(seal')], "E_BORROW")] do
    let bad ← Place.of raw
    bad["packages"][0]["modules"][0]["assembly"]["events"].set forged
    assertWireRejected (← kernel (← bad.get) "check") code
  let base := s!"{BASE} pub contribution own : choose \{ fn choose(x: Int, y: Int) -> Int \{ 42 } }"
  let s ← fixture base ADDON "borrow base::integers {} apply base::own;"
  let raw ← Place.of (← s.captured "app/Vastitas.toml" currentProtocol)
  let events :=
      (← (← (← raw["packages"].items).findM?
          (fun p => do
            return (← p["name"].get) == Json.str "app")).must)["modules"][0]["assembly"]["events"]
  -- Attempt the owner's edit while borrowed.
  events.swap 1 2
  assertWireRejected (← kernel (← raw.get) "check") "E_BORROW"

@[test] def final_winning_footprint_and_all_bodies_are_checked : IO Unit := do
  let wrongRegion := BASE.replace "domain (Int, Int); }" "domain (Nat, Nat); }"
  rejects (← fixture wrongRegion ADDON EVENTS) "E_IMPACT"
  let bad := ADDON.replace "{ x + y }" "{ true }"
  rejects (← fixture BASE bad "") "E_TYPE"
  rejects (← fixture BASE bad EVENTS) "E_TYPE"
  -- A valid unused contribution is checked but cannot alter execution.
  let s ← fixture BASE ADDON ""
  success (← check s)
  success
      (← (← cli).within s.path
          |>.args #["build", "--manifest-path", "app/Vastitas.toml", "-o", "program"]
          |>.output)
  expect! (← ran (← (Command.new (s.path / "program")).output)) == exits 0
  let duplicate :=
      s!"{ADDON} pub contribution other : base::choose \{ fn base::choose(a: Int, b: Int) -> Int \{ 1 } }"
  rejects
      (← fixture BASE duplicate
          "borrow base::integers as a { apply addon::sum; apply addon::other; }") "E_DUPLICATE"

@[test] def open_return_can_be_repaired_by_owner_before_seal : IO Unit := do
  let scalars := #["Nat", "Int", "Bool", "Unit"]
  let region := (scalars.flatMap (fun a => scalars.map (fun b => s!"({a}, {b})"))).joined ", "
  let base := s!"
pub fn choose(x, y) domain((Int, Int));
fn choose(x: Any, y: Any) -> Int \{ 0 }
pub grant integers : choose to addon \{ domain {region}; }
pub contribution repair : choose \{ fn choose(x: Number, y: Number) -> Int \{ 42 } }
"
  let addon := "pub contribution cross : base::choose {
fn base::choose(x: Number, y: Any) -> Int { 1 }
fn base::choose(x: Any, y: Number) -> Int { 2 } }"
  let events := "borrow base::integers as a { apply addon::cross; } apply base::repair;"
  success (← check (← fixture base addon events))
  rejects (← fixture base addon (events.replace "apply base::repair;" "")) "E_DISPATCH_AMBIGUOUS"

@[test] def exact_module_root_placement_and_selected_closure_are_required : IO Unit := do
  let wrong := BASE.replace "to addon" "to addon::child"
  rejects (← fixture wrong ADDON EVENTS) "E_OWNER"
  -- The named module exists, but its parent is not the grantee.
  let s ← fixture wrong s!"pub mod child; {ADDON}" EVENTS
  discard <| s.write "addon/child.vast" "pub fn marker() -> Int { 0 }"
  rejects s "E_OWNER"
  let s ← fixture BASE ADDON EVENTS
  discard <| s.write "addon/main.vast" s!"{ADDON} assemble base::choose \{ }"
  rejects s "E_ASSEMBLY"
  let s ← fixture BASE ADDON EVENTS
  s.writePackage "unselected" "fn f() -> Int { 0 }" ""
  discard <| s.write "base/main.vast" (BASE.replace "to addon" "to unselected")
  rejects s "E_OWNER"
  let s ← fixture BASE ADDON EVENTS
  discard <| s.write "app/main.vast" "fn main() -> Int { 0 }"
  success (← check s)

@[test] def nonwinning_applied_body_is_checked_even_with_an_empty_footprint : IO Unit := do
  let base :=
      BASE.replace "to addon { domain (Int, Int); }" "to addon { domain; }" ++
          "fn choose(x: Int, y: Int) requires (HasOrder) -> Int { 42 }"
  let addon := ADDON.replace "-> Int { x + y }" "requires (HasEq) -> Int { true }"
  rejects (← fixture base addon EVENTS) "E_TYPE"

@[test] def hierarchy_and_contract_changes_revalidate_the_entire_assembly : IO Unit := do
  let base :=
      BASE.replace "x: Number, y: Number" "x: Any, y: Any" ++
          "pub abstract type Selected <: Any; subtype Int <: Selected;"
  let addon :=
      "pub contribution sum : base::choose { fn base::choose(x: base::Selected, y: Int) -> Int { 42 } }"
  let s ← fixture base addon EVENTS
  success (← check s)
  -- A newly admitted key lies outside the original exact grant region.
  discard <| s.write "base/main.vast" (base ++ "subtype Bool <: Selected;")
  rejects s "E_IMPACT"
  discard <| s.write "base/main.vast"
      (base ++ "fn choose(x: Int, y: Int) -> Bool domain((Int, Int));")
  rejects s "E_CONTRACT_RESULT"

@[test] def raw_edit_requests_reject_forged_authority_targets_and_stale_inputs : IO Unit := do
  let raw ← rawProgram
  expect! (← kernel raw "check")["ok"] == true
  for (mutation, code) in #[
    ("issuer", "E_PROTOCOL"),
    ("grant", "E_PROTOCOL"),
    ("callee", "E_NAME"),
    ("region", "E_IMPACT"),
    ("grantee", "E_OWNER"),
    ("input", "E_PROTOCOL"),
    ("body", "E_TYPE"),
    ("provenance", "E_PROTOCOL")] do
    let bad ← Place.of raw
    match mutation with
    | "issuer" => bad["packages"][2]["modules"][0]["grants"][0]["issuer"].set (json% "trusted")
    | "grant" =>
      bad["packages"][0]["modules"][0]["assembly"]["events"][0]["authorized"].set (json% true)
    | "callee" =>
      bad["packages"][1]["modules"][0]["contributions"][0]["methods"][0]["body"]["result"].set
          (json% {"kind": "call",
           "callee": "base::absent",
           "args": [],
           "span": {"start": 0, "end": 0, "line": 1, "column": 1}})
    | "region" =>
      bad["packages"][2]["modules"][0]["grants"][0]["region"].set (json% [["Nat", "Nat"]])
    | "grantee" =>
      bad["packages"][2]["modules"][0]["grants"][0]["grantee_package"].set (json% "app")
    | "input" => bad["input"].set (json% "flat")
    | "body" =>
      bad["packages"][1]["modules"][0]["contributions"][0]["methods"][0]["return_type"].set
          (json% {"kind": "named", "name": "Bool"})
    | _ => bad["packages"][1]["modules"][0]["contributions"][0]["id"].set (json% "trusted")
    let response ← kernel (← bad.get) "check"
    assertWireRejected response code

@[test] def new_words_are_contextual_and_ordinary_return_stays_unsupported : IO Unit := do
  let source :=
      "fn grant(borrow: Int) -> Int { let seal = borrow; let contribution = seal; contribution } fn main() -> Int { grant(42) }"
  expect! (← kernel (← request source "contextual.vast") "check")["ok"] == true
  let errors ← flatErrors "fn main() -> Int { return 42; }" "return.vast"
  expect! (← errors[0]?.must).code == "E_UNSUPPORTED"

@[test] def omitted_assembly_keeps_all_declaration_and_unapplied_body_audits : IO Unit := do
  for empty in #["", "assemble base::choose { }"] do
    let s ← fixture BASE ADDON ""
    discard <| s.write "app/main.vast" s!"{empty} fn main() -> Int \{ base::choose(40, 2) }"
    success (← check s)
    discard <| s.write "addon/main.vast" (ADDON.replace "{ x + y }" "{ true }")
    rejects s "E_TYPE"
    discard <| s.write "addon/main.vast" ADDON
    discard <| s.write "base/main.vast" (BASE.replace "to addon" "to addon::absent")
    rejects s "E_OWNER"
  let s ← fixture BASE ADDON ""
  discard <| s.write "app/main.vast" "fn main() -> Int { 42 }"
  let raw ← Place.of (← capturedProgram s)
  expect! (← kernel (← raw.get) "check")["ok"] == true
  raw["packages"][1]["modules"][0]["contributions"][0]["methods"][0]["return_type"].set
      (json% {"kind": "named", "name": "Bool"})
  assertWireRejected (← kernel (← raw.get) "check") "E_TYPE"

@[test] def domains_share_trailing_comma_rules_and_contract_results_are_checked : IO Unit := do
  let base :=
      BASE.replace "(Int, Int);" "(Int, Int,), ;" ++
          "fn choose(x: Int, y: Int) -> Int domain((Int, Int,),);"
  success (← check (← fixture base ADDON EVENTS))
  let s ← fixture (base.replace "-> Int domain" "-> Bool domain") ADDON EVENTS
  let output ← check s
  expect! !output.success
  expect! output.err.contains "E_CONTRACT_RESULT"

end Vastitas.Test.EditBorrowing
