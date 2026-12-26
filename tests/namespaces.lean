import tests.common

/-! Adversarial package requests bypass the Rust namespace frontend entirely. -/
namespace Vastitas.Test.Namespaces

open Lean (Json toJson)
open System (FilePath)

def LIBRARY : String := "pub fn value() -> Int { 42 }"

def span : Json := json% {"start": 0, "end": 1, "line": 1, "column": 1}

def requestWith (alias : String) (library : String) : IO Json := do
  let scratch ← Scratch.empty "physical namespace request"
  scratch.writePackage "lib" library ""
  scratch.writePackage "app" s!"fn main() -> Int \{ {alias}::value() }" s!"{alias}=\{path='../lib'}"
  let wire ← Place.of (← scratch.captured "app/Vastitas.toml" currentProtocol)
  wire["packages"].sortBy (·["name"].text?.getD "")
  wire.get

def request : IO Json := do
  requestWith "lib" LIBRARY

def module (source : String) : IO Json := do
  let request ← Place.of (← Test.request source "raw.vast")
  let flat := flatModule request
  return json% {"path": [],
       "public": true,
       "span": $(span),
       "imports": [],
       "functions": $((← flat["functions"].get)),
       "generics": $((← flat["generics"].get)),
       "methods": $((← flat["methods"].get))}

def check (raw : Json) : IO Json := do
  let response ← kernel raw "check"
  expect! response["version"] == raw["version"]
  return response

def rejects (raw : Json) (code : String) : IO Unit := do
  let response ← check raw
  assertWireRejected response code

@[test] def package_order_and_aliases_preserve_resolution : IO Unit := do
  let raw ← Place.of (← request)
  expect! (← check (← raw.get))["ok"] == true
  raw["packages"].reverse
  expect! (← check (← raw.get))["ok"] == true
  -- A coherent alias change updates its physical spelling and envelope together.
  let renamed ← requestWith "renamed" LIBRARY
  expect! (← check renamed)["ok"] == true
  raw["packages"][1]["dependencies"][0]["alias"].set (json% "alt")
  raw["packages"][1]["modules"][0]["functions"][0]["body"]["result"]["callee"].set
      (json% "alt::value")
  rejects (← raw.get) "E_MANIFEST_SOURCE"
  let scratch ← Scratch.empty "physical call through a dependency alias"
  scratch.writePackage "lib" LIBRARY ""
  scratch.writePackage "app" "fn main() -> Int { lib::value() }"
      "lib={path='../lib'}\nalt={path='../lib'}"
  let twoAliases ← Place.of (← scratch.captured "app/Vastitas.toml" currentProtocol)
  expect! (← check (← twoAliases.get))["ok"] == true
  let app ← (← (← twoAliases["packages"].items).findM?
      (fun pkg => do return (← pkg["name"].get) == Json.str "app")).must
  app["modules"][0]["functions"][0]["body"]["result"]["callee"].set (json% "alt::value")
  rejects (← twoAliases.get) "E_FUNCTION_SOURCE"

@[test] def forged_owner_dependency_visibility_and_reference_are_rejected : IO Unit := do
  let base ← request
  let raw ← Place.of base
  raw["packages"][1]["modules"][0]["functions"][0]["owner"].set (json% "app")
  rejects (← raw.get) "E_PROTOCOL"
  let raw ← Place.of base
  raw["packages"][0]["dependencies"][0]["target"].set (json% "missing")
  rejects (← raw.get) "E_NAME"
  let raw ← Place.of base
  raw["packages"][1]["modules"][0]["functions"][0]["public"].set (json% false)
  rejects (← raw.get) "E_VISIBILITY"
  let raw ← Place.of base
  raw["packages"][0]["modules"][0]["functions"][0]["body"]["result"]["callee"].set
      (json% "lib::missing")
  rejects (← raw.get) "E_NAME"

@[test] def imports_do_not_grant_method_ownership : IO Unit := do
  let raw ← Place.of (← request)
  let declarations ← module "fn choose() domain(()); fn choose() -> Int { 1 }"
  raw["packages"][1]["modules"][0]["generics"].set declarations["generics"]
  let method ← Place.of declarations["methods"][0]
  method["name"].set (json% "lib::choose")
  raw["packages"][0]["modules"][0]["methods"].set (json% [$((← method.get))])
  rejects (← raw.get) "E_OWNER"

@[test] def unused_dependency_functions_remain_checked : IO Unit := do
  let raw ← Place.of (← request)
  raw["packages"][1]["modules"][0]["functions"].push
      (← module "fn unused() -> Int { 0 }")["functions"][0]
  raw["packages"][1]["modules"][0]["functions"][1]["body"]["result"].set
      (json% {"kind": "boolean", "value": true, "span": $(span)})
  rejects (← raw.get) "E_TYPE"

@[test] def many_declarations_share_indexed_resolution_and_retain_visibility : IO Unit := do
  let mut source := s!"{LIBRARY}\n"
  for i in [0:1500] do
    source := source ++ s!"fn check{i}() -> Int \{ let local = value(); local }\n"
  let raw ← Place.of (← requestWith "lib" source)
  expect! (← check (← raw.get))["ok"] == true
  -- Reordering the declaration table cannot change identity or visibility.
  raw["packages"][1]["modules"][0]["functions"].reverse
  expect! (← check (← raw.get))["ok"] == true
  raw["packages"][1]["modules"][0]["functions"][1500]["public"].set (json% false)
  rejects (← raw.get) "E_VISIBILITY"

def moduleAt (request : Place) (path : Array String) : IO Place := do
  (← (← request["packages"][0]["modules"].items).findM?
      (fun m => do return (← m["path"].get) == toJson path)).must

@[test] def an_import_cannot_redirect_an_unchanged_call_to_another_function : IO Unit := do
  let scratch ← Scratch.empty "physical import path"
  let source := "mod defs;\nuse defs::left as picked;\nfn main() -> Int { picked() }"
  scratch.writePackage "choice" source ""
  discard <| scratch.write "choice/defs.vast"
      "pub fn left() -> Int { 42 }\npub fn next() -> Int { 7 }"
  let manifest := "choice/Vastitas.toml"
  let first ← scratch.captured manifest currentProtocol
  discard <| scratch.write "choice/main.vast" (source.replace "::left" "::next")
  let second ← scratch.captured manifest currentProtocol
  let llvmCheck := #["llvm-check", "aarch64-apple-darwin", "e-m:o-i64:64-n32:64-S128"]
  let before ← kernelWithArgs first llvmCheck
  let after ← kernelWithArgs second llvmCheck
  expect! before["ok"] == true, s!"{before.compress}"
  expect! after["ok"] == true, s!"{after.compress}"
  expect! before["llvm"]["ir"] != after["llvm"]["ir"]
  let stale ← Place.of second
  stale["root_source"].set first["root_source"]
  let llvmBuild := #["llvm-build", (← llvmCheck[1]?.must), (← llvmCheck[2]?.must)]
  for args in #[#["check"], #["check-entry"], #["function-revision"], llvmCheck, llvmBuild] do
    let rejected ← kernelWithArgs (← stale.get) args
    assertWireRejected rejected "E_IMPORT_SOURCE"
    let span := rejected["diagnostics"][0]["span"]
    expect! (span["line"].nat?, span["column"].nat?) == (some 2, some 11)
    expect! (rejected.get? "llvm").isNone

@[test] def unused_reexports_replay_their_alias_visibility_module_and_full_span : IO Unit := do
  let scratch ← Scratch.empty "physical reexport"
  let source :=
      "mod defs; mod inner { pub use super::defs::left as public_name; use super::defs::right; }\nfn main() -> Int { 7 }"
  scratch.writePackage "choice" source ""
  discard <| scratch.write "choice/defs.vast"
      "pub fn left() -> Int { 42 } pub fn right() -> Int { 7 }"
  let original ← scratch.captured "choice/Vastitas.toml" currentProtocol
  expect! (← kernel original "check")["ok"] == true
  for (from', to) in #[
    ("as public_name", "as public_mark"),
    ("pub use", "    use"),
    ("use super::defs::right;", "                       ")] do
    let changed ← Place.of original
    changed["root_source"]["text"].set (toJson (← checkedReplace source from' to))
    assertWireRejected (← kernel (← changed.get) "check-entry") "E_IMPORT_SOURCE"
  let omitted ← Place.of original
  discard <| (← moduleAt omitted #["inner"])["imports"].pop
  assertWireRejected (← kernel (← omitted.get) "function-revision") "E_IMPORT_SOURCE"
  let span ← Place.of original
  (← moduleAt span #["inner"])["imports"][0]["span"]["column"].set (json% 1)
  assertWireRejected (← kernel (← span.get) "check") "E_IMPORT_SOURCE"
  let renamed ← Place.of original
  (← moduleAt renamed #["inner"])["imports"][1]["alias"].set (json% "other")
  assertWireRejected (← kernel (← renamed.get) "check") "E_IMPORT_SOURCE"

@[test] def assembled_family_aliases_bind_the_written_import_even_for_an_identical_target : IO Unit := do
  let source ← read "llvm/fixtures/borrowed-operator/main.vast"
  let manifest :=
      s!"{(← read "examples/packages/authority/edit-borrow/app/Vastitas.toml")}peer = \{ path = \"../lib\" }\n"
  let scratch ← examplePackage "two names for one borrowed family"
      "examples/packages/authority/edit-borrow"
      #[("app/main.vast", source), ("app/Vastitas.toml", manifest)]
  let original ← scratch.captured "app/Vastitas.toml" currentProtocol
  let revision ← kernel original "function-revision"
  expect! revision["ok"] == true
  let llvm := #["llvm-build", "aarch64-apple-darwin", "e-m:o-i64:64-n32:64-S128"]
  let before ← kernelWithArgs original llvm
  expect! before["ok"] == true, s!"{before.compress}"
  discard <| scratch.write "app/main.vast" (← checkedReplace source "use base::" "use peer::")
  let changed ← Place.of (← scratch.captured "app/Vastitas.toml" currentProtocol)
  let after ← kernelWithArgs (← changed.get) llvm
  expect! after["ok"] == true, s!"{after.compress}"
  expect! before["llvm"]["ir"] == after["llvm"]["ir"]
  let mixed ← Place.of (← changed.get)
  mixed["root_source"].set original["root_source"]
  assertWireRejected (← kernelWithArgs (← mixed.get) llvm) "E_IMPORT_SOURCE"
  changed["expected_function_revision"].set revision["function_revision"]
  assertWireRejected (← kernelWithArgs (← changed.get) llvm) "E_FUNCTION_REVISION"

@[test] def an_implicit_indexed_name_cannot_become_an_explicit_reserved_alias : IO Unit := do
  let scratch ← Scratch.empty "written indexed import alias"
  let source :=
      "pub indexed finite Point { x; }\nmod exposed { pub use super::Point         ; } fn main() -> Int { 7 }"
  scratch.writePackage "choice" source ""
  let original ← Place.of (← scratch.captured "choice/Vastitas.toml" currentProtocol)
  expect! (← kernel (← original.get) "check")["ok"] == true
  let explicit := source.replace "Point         ;" "Point as Point;"
  expect! source.utf8ByteSize == explicit.utf8ByteSize
  discard <| scratch.write "choice/main.vast" explicit
  discard <| expectCode (← scratch.checkManifest "choice/Vastitas.toml") "E_RESERVED"
  original["root_source"]["text"].set (toJson explicit)
  let rejected ← kernel (← original.get) "check"
  assertWireRejected rejected "E_RESERVED"
  expect! rejected["diagnostics"][0]["span"]["column"] == 39

@[test] def inline_and_external_modules_replay_their_declarations_in_the_parent_file : IO Unit := do
  let scratch ← Scratch.empty "module declaration origins"
  let source := "pub mod ext;\nmod outer { pub mod nested {} }\nfn main() -> Int { 7 }"
  scratch.writePackage "choice" source ""
  discard <| scratch.write "choice/ext.vast" "pub fn value() -> Int { 42 }"
  let original ← scratch.captured "choice/Vastitas.toml" currentProtocol
  expect! (← kernel original "check")["ok"] == true
  for (path, from', to) in #[
    (#["ext"], "pub mod ext;", "    mod ext;"),
    (#["outer", "nested"], "pub mod nested", "    mod nested")] do
    let changed ← Place.of original
    let decl ← (← moduleAt changed path)["span"].get
    changed["root_source"]["text"].set (toJson (← checkedReplace source from' to))
    let rejected ← kernel (← changed.get) "check-entry"
    assertWireRejected rejected "E_MODULE_SOURCE"
    expect! rejected["diagnostics"][0]["span"]["start"] == decl["start"]
    let shortened ← Place.of original
    (← moduleAt shortened path)["span"]["end"].set decl["start"]
    assertWireRejected (← kernel (← shortened.get) "function-revision") "E_MODULE_SOURCE"
  let omitted ← Place.of original
  omitted["packages"][0]["modules"].retain
      (fun (m : Json) => m["path"] != json% ["outer", "nested"])
  assertWireRejected (← kernel (← omitted.get) "check") "E_MODULE_SOURCE"

end Vastitas.Test.Namespaces
