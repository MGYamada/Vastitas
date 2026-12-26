import tests.common

/-! Selector-only abstract declarations cross the wire and independent Lean checks. -/
namespace Vastitas.Test.AbstractTypes

open Lean (Json toJson)
open System (FilePath)

def NUMERIC : String := "abstract type Numeric; subtype Nat <: Numeric; subtype Int <: Numeric;"

def reject (source : String) (code : String) : IO Unit := do
  discard <| Test.reject source code "abstract.vast"

def packageCheck (s : Scratch) : IO Output := do
  s.checkManifest "app/Vastitas.toml"

@[test] def inherited_memberships_require_every_ancestor_owners_support : IO Unit := do
  let s ← Scratch.empty "inherited authority"
  s.writePackage "lib" "pub abstract type Small <: Number; subtype Int <: Small;
pub fn choose(x) domain((Nat), (Int));
fn choose(x: Number) -> Int { 2 }
fn choose(x: Small) -> Int { 1 }" ""
  s.writePackage "app" "" "lib={path='../lib'}"
  for (members, accepted) in #[("Int", true), ("Nat", false)] do
    discard <| s.write "app/main.vast" s!"use lib::Small as Alias;
abstract type Middle <: Alias; abstract type Tiny <: Middle;
subtype {members} <: Tiny;
fn main() -> Int \{ lib::choose(1) }"
    let result ← packageCheck s
    if accepted then
      success result
    else
      discard <| expectCode result "E_OWNER"
  -- Same package still has separate module owners. A public alias cannot
  -- authorize new membership; existing ancestor support does permit reuse.
  for (scalar, accepted) in #[("Int", true), ("Nat", false)] do
    discard <| s.write "app/main.vast" s!"mod owner \{ pub abstract type A; subtype Int <: A; }
use owner::A as Exported;
mod peer \{ abstract type B <: super::Exported; subtype {scalar} <: B; }
fn main() -> Int \{ 0 }"
    let result ← packageCheck s
    expect! result.success == accepted, result.err
    if !accepted then
      discard <| expectCode result "E_OWNER"
  -- Unauthorized memberships cannot introduce new ambiguity or enlarge a
  -- contract's domain behind the owner's back.
  s.writePackage "lib" "pub abstract type Small <: Number; subtype Int <: Small;
pub abstract type Other; subtype Nat <: Other;
pub fn choose(x) domain((Int));
fn choose(x: Small) -> Int domain((Small));
fn choose(x: Small) -> Int { 1 }
fn choose(x: Other) -> Bool { true }" ""
  discard <| s.write "app/main.vast"
      "abstract type Attack <: lib::Small; subtype Nat <: Attack; fn main() -> Int { 0 }"
  let result ← packageCheck s
  discard <| expectCode result "E_OWNER"

@[test] def raw_indirect_membership_authority_is_recomputed_after_input_changes : IO Unit := do
  let s ← Scratch.empty "inherited membership wire"
  let app := "abstract type Child <: (lib::Parent); subtype Int <: Child;"
  let library := "pub abstract type Parent; subtype Int <: Parent;"
  s.writePackage "app" app "lib={path='../lib'}"
  s.writePackage "lib" library ""
  let capture := fun () => s.captured "app/Vastitas.toml" currentProtocol
  let raw ← Place.of (← capture ())
  let packageIndex := fun name => do
    ((← (← raw["packages"].get).items).findIdx? (fun (p : Json) => p["name"] == name)).must
  let appIndex ← packageIndex "app"
  let libIndex ← packageIndex "lib"
  expect! (← kernel (← raw.get) "check")["ok"] == true
  raw["packages"][appIndex]["modules"][0]["subtypes"][0]["scalar"].set (json% "Nat")
  assertWireRejected (← kernel (← raw.get) "check") "E_OWNER"
  raw["packages"][libIndex]["modules"][0]["subtypes"][0]["scalar"].set (json% "Nat")
  assertWireRejected (← kernel (← raw.get) "check") "E_HIERARCHY_SOURCE"
  discard <| s.write "app/main.vast" (app.replace "Int" "Nat")
  discard <| s.write "lib/main.vast" (library.replace "Int" "Nat")
  let raw ← Place.of (← capture ())
  expect! (← kernel (← raw.get) "check")["ok"] == true
  raw["packages"][libIndex]["modules"][0]["subtypes"].set (json% [])
  assertWireRejected (← kernel (← raw.get) "check") "E_OWNER"

@[test] def unused_selector_parents_and_memberships_replay_at_their_physical_tokens : IO Unit := do
  let s ← Scratch.empty "unused selector hierarchy"
  s.writePackage "app" "mod axes; fn main() -> Int { 0 }" ""
  let source :=
      "// λ\r\npub abstract type Axis;\nabstract type Axis2;\nabstract type Plane <: (Axis, Axis2);\nsubtype Int <: Plane;"
  discard <| s.write "app/axes.vast" source
  let raw ← s.captured "app/Vastitas.toml" currentProtocol
  let modules ← raw["packages"][0]["modules"].items
  let module ← (modules.findIdx? (fun (m : Json) => m["path"] == json% ["axes"])).must
  expect! (← kernel raw "check")["ok"] == true
  let base := s!"/packages/0/modules/{module}"
  let parent := s!"{base}/abstract_types/2/parents/0"
  let membership := s!"{base}/subtypes/0"
  for (path, changed, line) in #[
    (s!"{base}/abstract_types/0/public", json% false, 2),
    (s!"{parent}/path", json% ["Any"], 4),
    (s!"{parent}/span/column", json% 1, 4),
    (s!"{membership}/scalar", json% "Nat", 5),
    (s!"{membership}/target/path", json% ["Axis"], 5),
    (s!"{base}/subtypes", json% [], 5)] do
    let tampered ← Place.of raw
    (← tampered.pointer path).set changed
    let result ← kernel (← tampered.get) "check"
    assertWireRejected result "E_HIERARCHY_SOURCE"
    expect! result["diagnostics"][0]["span"]["line"] == line
  -- With no function, manifest or edit declaration, a flat file containing
  -- just this unused selector must still contribute to the inventory.
  let flat ← Place.of (← request "abstract type Alone;" "alone.vast")
  expect! (← kernel (← flat.get) "check")["ok"] == true
  (flatModule flat)["abstract_types"].set (json% [])
  assertWireRejected (← kernel (← flat.get) "check") "E_HIERARCHY_SOURCE"
  let split ← Place.of (← request "abstract type X <: (Any);" "split.vast")
  split["root_source"]["text"].set (json% "abstract type X < :(Any);")
  assertWireRejected (← kernel (← split.get) "check") "E_HIERARCHY_SOURCE"

@[test] def hierarchy_errors_point_to_source_declarations_and_flat_selectors_share_path_checks : IO Unit := do
  let source := "\n\nabstract type A <: B;\nabstract type B <: A;"
  let response ← kernel (← request source "hierarchy.vast") "check"
  expect! response["diagnostics"][0]["span"]["line"] == 3
  expect! !(← response["diagnostics"][0]["notes"].items).isEmpty
  let response ← kernel
      (← request "\nabstract type A <: Number;\nsubtype Bool <: A;" "hierarchy.vast") "check"
  expect! response["diagnostics"][0]["span"]["line"] == 3
  expect! !(← response["diagnostics"][0]["notes"].items).isEmpty
  for source in #[
    "fn f(x) domain(); fn f(x: lib::A) -> Int { 0 }",
    "fn f(x) domain(); fn f(x: lib::A) -> Int domain();",
    "fn f(x) domain(); fn f(x: Pointed::A) -> Int { 0 }",
    "fn f(x) domain(); fn f(x: Nat::A) -> Int { 0 }",
    "abstract type A <: lib::B;",
    "abstract type A; subtype Int <: lib::A;"] do
    let error ← flatErrors source "flat.vast"
    expect! (← error[0]?.must).code == "E_NAME"
    expect! (← error[0]?.must).message.contains "qualified type paths require package input"
  -- In a package the first segment may be a type name too. The path resolves
  -- as any other.
  for path in #["lib::A", "Pointed::A", "Nat::generic::A"] do
    let s ← Scratch.empty "selector path"
    s.writePackage "app" s!"fn f(x: {path}) -> Int \{ 0 } fn main() -> Int \{ 0 }" ""
    discard <| expectCode (← s.checkManifest "app/Vastitas.toml") "E_NAME"

@[test] def nominal_inheritance_and_same_inhabitants_do_not_collapse_selectors : IO Unit := do
  let declarations :=
      #[
        "abstract type General;",
        "abstract type Specific <: General;",
        "subtype Int <: Specific;",
        "abstract type Variety;",
        "abstract type Manifold;"]
  for reversed in #[false, true] do
    let mut items := declarations
    if reversed then
      items := items.reverse
    let source := s!"{items.joined "\n"}
fn choose(x) domain((Int));
fn choose(x: General) -> Int \{ 0 }
fn choose(x: Specific) -> Int \{ 42 }
fn main() -> Int \{ let f = fn(x: Int) -> Int \{ choose(x) }; f(1) }"
    native source #[] (exits 42) "abstract.vast"
  reject "abstract type Left; abstract type Right; subtype Int <: Left; subtype Int <: Right;
fn choose(x) domain((Int));
fn choose(x: Left) -> Int { 1 }
fn choose(x: Right) -> Int { 2 }" "E_DISPATCH_AMBIGUOUS"

@[test] def multiple_inheritance_preserves_nominal_capability_product_order : IO Unit := do
  let source := "abstract type Left; abstract type Right; abstract type Both <: (Left, Right);
subtype Nat <: Both; subtype Int <: Left; subtype Bool <: Right;
fn choose(x) domain((Nat), (Int), (Bool));
fn choose(x: Left) -> Int { 0 }
fn choose(x: Right) -> Int { 0 }
fn choose(x: Both) -> Int { 42 }
fn main() -> Int { let n: Nat = 1; choose(n) }"
  native source #[] (exits 42) "abstract.vast"
  let crossed := s!"{NUMERIC}
fn choose(x) domain((Int));
fn choose(x: Numeric) -> Int \{ 1 }
fn choose(x: Any) requires (HasOrder) -> Int \{ 2 }"
  reject crossed "E_DISPATCH_AMBIGUOUS"
  native s!"{crossed}
fn choose(x: Numeric) requires (HasOrder) -> Int \{ 42 }
fn main() -> Int \{ choose(1) }" #[] (exits 42) "abstract.vast"

@[test] def malformed_hierarchies_and_memberships_are_rejected_even_without_generics : IO Unit := do
  for (source, code) in #[
    ("abstract type A <: B; abstract type B <: A;", "E_HIERARCHY"),
    ("abstract type A <: A;", "E_HIERARCHY"),
    ("abstract type A <: Missing;", "E_NAME"),
    ("abstract type A <: Int;", "E_TYPE"),
    ("abstract type A <: (Any, Any);", "E_DUPLICATE"),
    ("abstract type A; subtype Int <: A; subtype Int <: A;", "E_DUPLICATE"),
    ("abstract type A; subtype A <: A;", "E_TYPE"),
    ("abstract type A <: Number; subtype Bool <: A;", "E_HIERARCHY"),
    ("subtype Bool <: Number;", "E_OWNER"),
    ("abstract type A; subtype Int <: Missing;", "E_NAME")] do
    reject source code
    let response ← kernel (← request source "abstract.vast") "check"
    expect! response["ok"] == false, s!"{source}: {response.compress}"
    assertWireRejected response code
  let allowed := String.join ((Array.range 58).map (fun i => s!"abstract type A{i};\n")).toList
  success (← check allowed "abstract.vast")
  reject (allowed ++ "abstract type Overflow;") "E_LIMIT"

@[test] def selectors_do_not_create_value_types_or_change_body_audits : IO Unit := do
  for source in #[
    s!"{NUMERIC} fn f(x: Int) -> Int \{ let y: Numeric = x; 0 }",
    s!"{NUMERIC} fn f(x: Fn<Numeric, Int>) -> Int \{ 0 }"] do
    reject source "E_UNSUPPORTED"
  let forged ← Place.of (← request s!"{NUMERIC} fn f(x: Int) -> Int \{ 0 }" "abstract.vast")
  -- The decoder admits only a concrete scalar type for a parameter.
  (flatModule forged)["functions"][0]["params"][0]["ty"]["name"].set (json% "Numeric")
  assertWireRejected (← kernel (← forged.get) "check") "E_PROTOCOL"
  for source in #[
    s!"{NUMERIC} fn f(x) domain((Numeric));",
    s!"{NUMERIC} fn f(x) domain(); fn f(x: Numeric) -> Nat \{ x }",
    s!"{NUMERIC} fn f(x) domain((Nat)); fn f(x: Numeric) -> Int \{ x } fn f(x: Nat) -> Int \{ int(x) }"] do
    reject source "E_TYPE"
  reject
      s!"{NUMERIC} fn f(x) domain((Nat)); fn f(x: Numeric) -> Int \{ 0 } fn main() -> Int \{ f(0) }"
      "E_DISPATCH_DOMAIN"

@[test] def abstract_declarations_reject_claimed_owners_and_malformed_records : IO Unit := do
  let raw ← request s!"{NUMERIC} fn main() -> Int \{ 42 }" "abstract.vast"
  expect! raw["version"] == currentProtocol
  expect! (raw.get? "input").isNone
  expect! (← kernel raw "check")["ok"] == true
  for mutation in #["input", "owner", "path", "span"] do
    let bad ← Place.of raw
    match mutation with
    | "input" => bad["input"].set (json% "flat")
    | "owner" => (flatModule bad)["abstract_types"][0]["owner"].set (json% "trusted")
    | "path" => (flatModule bad)["subtypes"][0]["target"]["path"].set (json% [])
    | _ => (flatModule bad)["abstract_types"][0]["span"]["line"].set (json% 0)
    assertWireRejected (← kernel (← bad.get) "check") "E_PROTOCOL"

@[test] def package_aliases_preserve_nominal_identity_and_exact_module_membership_authority : IO Unit := do
  let s ← Scratch.empty "abstract packages"
  s.writePackage "lib"
      "pub mod types { pub abstract type Numeric; subtype Int <: Numeric; } pub use types::Numeric as Exported;"
      ""
  let app :=
      "use dep::Exported as N; fn f(x) domain((Int)); fn f(x: N) -> Int { 42 } fn main() -> Int { f(1) }"
  s.writePackage "app" app "dep={path='../lib'}"
  success (← packageCheck s)
  success
      (← (← cli).within s.path
          |>.args #["build", "--manifest-path", "app/Vastitas.toml", "-o", "program"]
          |>.output)
  let out ← (Command.new (s.path / "program")).output
  expect! (← ran out) == exits 42
  for source in #[
    s!"{app} subtype Nat <: N;",
    "mod a { pub abstract type A; mod child { subtype Int <: super::A; } }"] do
    discard <| s.write "app/main.vast" source
    let output ← packageCheck s
    expect! !output.success
    discard <| expectCode output "E_OWNER"
  discard <| s.write "app/main.vast"
      "mod a { abstract type Hidden; } fn f(x) domain(); fn f(x: a::Hidden) -> Int { 0 }"
  let output ← packageCheck s
  discard <| expectCode output "E_VISIBILITY"

@[test] def raw_package_ir_cannot_forge_membership_authority_visibility_or_winners : IO Unit := do
  let s ← Scratch.empty "nominal authority"
  s.writePackage "lib" "pub abstract type Numeric; subtype Int <: Numeric;" ""
  s.writePackage "app"
      "fn f(x) domain((Int)); fn f(x: lib::Numeric) -> Int { 42 } fn main() -> Int { f(1) }"
      "lib={path='../lib'}"
  let raw ← s.captured "app/Vastitas.toml" currentProtocol
  expect! (← kernel raw "check")["ok"] == true
  let packages ← raw["packages"].items
  let lib ← (packages.findIdx? (fun (p : Json) => p["name"] == "lib")).must
  let app ← (packages.findIdx? (fun (p : Json) => p["name"] == "app")).must
  let unauthorized ← Place.of raw
  let membership ← Place.of (← unauthorized["packages"][lib]["modules"][0]["subtypes"][0].get)
  membership["target"]["path"].set (json% ["lib", "Numeric"])
  unauthorized["packages"][app]["modules"][0]["subtypes"].set (json% [$((← membership.get))])
  assertWireRejected (← kernel (← unauthorized.get) "check") "E_OWNER"
  let hidden ← Place.of raw
  hidden["packages"][lib]["modules"][0]["abstract_types"][0]["public"].set (json% false)
  assertWireRejected (← kernel (← hidden.get) "check") "E_VISIBILITY"
  for field in #["owner", "selected", "hierarchy"] do
    let forged ← Place.of raw
    forged["packages"][app]["modules"][0]["methods"][0][field].set (json% "trusted")
    assertWireRejected (← kernel (← forged.get) "check") "E_PROTOCOL"

end Vastitas.Test.AbstractTypes
