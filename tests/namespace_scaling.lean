import tests.common

namespace Vastitas.Test.NamespaceScaling

open Lean (Json toJson)
open System (FilePath)

partial def source (imports : Nat) (references : Nat) : String := Id.run do
  let mut source := ""
  for i in [0:imports] do
    source := source ++ s!"use self::a{i + 1} as a{i};\n"
  source := source ++ s!"fn a{imports}(x: Int) -> Int \{ x + 1 }\nfn main() -> Int \{\n"
  for i in [0:references] do
    source := source ++ s!"let v{i} = a0(41);\n"
  source := source ++ s!"v{references - 1}\n}\n"
  return source

def fixture (source : String) : IO Scratch := do
  let s ← Scratch.empty "namespace scaling"
  discard <| s.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname='scale'\nversion='0.1.0'\nroot='main.vast'\n"
  discard <| s.write "main.vast" source
  return s

def check (s : Scratch) : IO Output := do
  (← manifestCommand "check" (s.path / "Vastitas.toml")).output

@[test] def long_import_chains_preserve_static_targets_and_unused_body_checks : IO Unit := do
  for (imports, references) in #[(250, 1), (500, 1), (1000, 1), (600, 300)] do
    let source := source imports references
    let s ← fixture source
    success (← check s)
    if references == 300 then
      success
          (← (← cli).args #["build", "--manifest-path"]
              |>.arg (s.path / "Vastitas.toml")
              |>.arg "-o"
              |>.arg (s.path / "program")
              |>.output)
      let output ← (Command.new (s.path / "program")).output
      expect! (← ran output) == exits 42
      discard <| s.write "main.vast" (source ++ "fn unused() -> Int { true }\n")
      let output ← check s
      expect! !output.success
      discard <| expectCode output "E_TYPE"

@[test] def long_cycles_and_resolution_depth_still_fail_closed : IO Unit := do
  let cyclic := (source 1000 1).replace "fn a1000(x: Int) -> Int { x + 1 }" "use self::a0 as a1000;"
  for (source, code) in #[(cyclic, "E_CYCLE"), (source 1500 1, "E_LIMIT")] do
    let output ← check (← fixture source)
    expect! !output.success
    discard <| expectCode output code

def assertLimit (s : Scratch) (message : String) : IO Unit := do
  let output ← check s
  let stderr := output.err
  expect! !output.success, stderr
  assertFirstCode stderr "E_LIMIT"
  expect! stderr.contains message, stderr

@[test] def separate_modules_share_the_import_validation_budget : IO Unit := do
  let mut source := ""
  for module in #["left", "right"] do
    source := source ++ s!"mod {module} \{\n"
    for i in [0:1050] do
      source := source ++ s!"use self::a{i + 1} as a{i};\n"
    source := source ++ "fn a1050() -> Int { 42 }\n}\n"
  source := source ++ "fn main() -> Int { 42 }\n"
  -- The existing positive control admits a complete 1,000-link chain.
  for profile in #[
    "",
    "indexed marker BudgetMarker;\n",
    "resource fn spare() -> Unit { value { () } }\n"] do
    let package ← fixture s!"{profile}{source}"
    assertLimit package "program-wide namespace import validation"

@[test] def alias_queries_in_unused_functions_share_the_request_budget : IO Unit := do
  let mut program := source 600 1
  let mut body := ""
  for i in [0:100] do
    body := body ++ s!"let v{i} = a0(41);\n"
  for i in [0:24] do
    program := program ++ s!"fn f{i}() -> Int \{\n{body}v99\n}\n"
  let s ← fixture program
  assertLimit s "program-wide namespace resolution"
  let previous ← s.write "program" "previous output"
  let output ← (← cli).args #["build", "--manifest-path"]
      |>.arg (s.path / "Vastitas.toml")
      |>.arg "-o"
      |>.arg previous
      |>.output
  let stderr := output.err
  expect! !output.success, stderr
  assertFirstCode stderr "E_LIMIT"
  expect! (← IO.FS.readBinFile previous) == "previous output".toUTF8

/-- `count` unused functions of an indexed package, each with 100 references
that resolve an alias through a chain of 600 imports. -/
def aliasHeavyIndexed (count : Nat) : String := Id.run do
  let mut program := s!"indexed marker BudgetMarker;\n{source 600 1}"
  let mut body := ""
  for i in [0:100] do
    body := body ++ s!"let v{i} = a0(41);\n"
  for i in [0:count] do
    program := program ++ s!"fn f{i}() -> Int \{\n{body}v99\n}\n"
  return program

-- #533: the kernel runs the pure passes of a program without resource
-- functions once and charges them once. Near the program-wide namespace
-- budget it accepts this indexed program with 12 of these functions and
-- rejects it with 13.
@[test] def indexed_programs_charge_their_pure_passes_once_in_the_namespace_budget : IO Unit := do
  for (count, accepted) in #[(12, true), (13, false)] do
    let request ← (← fixture (aliasHeavyIndexed count)).captured "Vastitas.toml" currentProtocol
    let response ← kernel request "check"
    if accepted then
      expect! response["ok"] == true, s!"{count}: {response.compress}"
    else
      assertWireRejected response "E_LIMIT"
      let message ← response["diagnostics"][0]["message"].text
      expect! message.contains "program-wide namespace resolution", s!"{count}: {message}"

-- A root with many dependencies that all depend on one shared package. Each
-- manifest is loaded once, with a constant-time loaded-package lookup (#532).
@[test] def wide_diamond_dependency_closures_load_shared_packages_once : IO Unit := do
  let width := 1000
  let s ← Scratch.empty "diamond scaling"
  let manifest := fun (name : String) (dependencies : String) =>
    s!"[package]\nedition = \"2026\"\nname='{name}'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\n{dependencies}"
  discard <| s.write "shared/Vastitas.toml" (manifest "shared" "")
  discard <| s.write "shared/main.vast" "pub fn one() -> Int { 1 }\n"
  let mut dependencies := ""
  for i in [0:width] do
    discard <| s.write s!"d{i}/Vastitas.toml"
        (manifest s!"d{i}" "shared = { path = '../shared' }\n")
    discard <| s.write s!"d{i}/main.vast" s!"pub fn value() -> Int \{ shared::one() + {i} }\n"
    dependencies := dependencies ++ s!"d{i} = \{ path = '../d{i}/.' }\n"
  discard <| s.write "app/Vastitas.toml" (manifest "app" dependencies)
  discard <| s.write "app/main.vast"
      s!"fn main() -> Int \{ d0::value() + d{width - 1}::value() - {width - 41} }\n"
  let start ← IO.monoMsNow
  success
      (← (← cli).args #["build", "--manifest-path"]
          |>.arg (s.path / "app/Vastitas.toml")
          |>.arg "-o"
          |>.arg (s.path / "program")
          |>.output)
  IO.eprintln s!"built a {width}-wide diamond in {repr ((← IO.monoMsNow) - start)}"
  let output ← (Command.new (s.path / "program")).output
  expect! (← ran output) == exits 42

end Vastitas.Test.NamespaceScaling
