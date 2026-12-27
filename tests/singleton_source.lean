import tests.common

/-! Physical origins of ordinary singleton functions, even without a caller. -/
namespace Vastitas.Test.SingletonSource

open Lean (Json toJson)
open System (FilePath)

@[test] def unused_singletons_replay_bodies_signatures_visibility_and_spans_in_their_module : IO Unit := do
  let scratch ← Scratch.empty "physical singleton functions"
  let manifest := "app/Vastitas.toml"
  scratch.writePackage "app" "mod defs; fn main() -> Int { 7 }" ""
  let source := "// λ\r\npub fn first(b: Bool, q: Bool) -> Bool { b }"
  discard <| scratch.write "app/defs.vast" source
  let original ← scratch.captured manifest currentProtocol
  expect! (← kernel original "check")["ok"] == true
  for (from', to) in #[("{ b }", "{ q }"), ("q: Bool", "q: Unit"), ("pub fn", "    fn")] do
    discard <| scratch.write "app/defs.vast" (← checkedReplace source from' to)
    let other ← scratch.captured manifest currentProtocol
    expect! (← kernel other "check")["ok"] == true
    let forged ← Place.of original
    forged["root_source"].set other["root_source"]
    for mode in #["check", "check-entry", "function-revision"] do
      let error ← kernel (← forged.get) mode
      assertWireRejected error "E_FUNCTION_SOURCE"
      expect! error["diagnostics"][0]["span"]["line"] == 2
      if from' == "{ b }" then
        expect! error["diagnostics"][0]["span"]["column"] ==
            toJson ((← ((← source.textLines.back?.must).offset? "b }").must) + 1)
  let missing ← Place.of original
  let definitions ← (← (← missing["packages"][0]["modules"].items).findM?
      (fun m => do return (← m["path"].get) == json% ["defs"])).must
  definitions["functions"].set (json% [])
  assertWireRejected (← kernel (← missing.get) "check-entry") "E_FUNCTION_SOURCE"
  let moved ← Place.of original
  let root ← (← (← moved["packages"][0]["modules"].items).findM?
      (fun m => do return (← m["path"].get) == json% [])).must
  root["functions"][0]["body"]["result"]["span"]["column"].set (json% 1)
  assertWireRejected (← kernel (← moved.get) "function-revision") "E_FUNCTION_SOURCE"

@[test] def raw_flat_singletons_require_the_physical_show_initializer_and_the_same_expression : IO Unit := do
  let source := "fn main() -> StdIO<Int> { StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let value = log.show_or_exit(7); value }) }"
  let observed ← request source "main.vast"
  expect! (← kernel observed "check")["ok"] == true
  let omitted ← Place.of observed
  discard <| (flatModule omitted)["functions"][0].erase "observations"
  let stale ← Place.of observed
  stale["root_source"]["text"].set (toJson (source.replace "log.show_or_exit(7)" "                (7)"))
  let changed ← Place.of observed
  changed["root_source"]["text"].set (toJson (source.replace "log.show_or_exit(7)" "log.show_or_exit(8)"))
  for invalid in #[omitted, stale, changed] do
    for mode in #["check", "check-entry"] do
      assertWireRejected (← kernel (← invalid.get) mode) "E_FUNCTION_SOURCE"

@[test] def empty_singleton_requirements_replay_on_each_side_of_the_arrow : IO Unit := do
  for header in #["fn first(b: Bool) requires() -> Bool", "fn first(b: Bool) -> Bool requires()"] do
    let source := s!"{header} \{ b } fn main() -> Int \{ if first(true) \{ 42 } else \{ 7 } }"
    let raw ← request source "main.vast"
    expect! (← kernel raw "check")["ok"] == true
    let forged ← Place.of raw
    forged["root_source"]["text"].set (toJson (source.replace "requires()" "requires(X)"))
    assertWireRejected (← kernel (← forged.get) "check-entry") "E_ASSEMBLY"

@[test] def lean_singleton_regressions_replay_the_original_frontend_inputs : IO Unit := do
  let cases ← parseJson (← read "tests/fixtures/singleton-source.json")
  for (name, expected) in ← cases.fields do
    let source ← expected["root_source"]["text"].text
    if expected["root"] == "vastitas:compat:flat" then
      let filename ← expected["file"].text
      expect! (← request source filename) == expected, name
    else
      -- A label `name@version/path` names the file `path` of the
      -- package, which the fixture keeps in the directory `name`.
      let scratch ← Scratch.empty "singleton kernel fixture"
      let onDisk := fun (label : String) => do
        let (package, path) ← (label.splitOnce? "/").must
        return s!"{(← (package.splitOnce? "@").must).1}/{path}"
      for file in ← expected["root_source"]["files"].items do
        let path ← onDisk (← file["path"].text)
        discard <| scratch.write path (file["text"].text?.getD source)
      let relative ← onDisk (← expected["root"].text)
      expect! (← scratch.captured relative currentProtocol) == expected, name
    let result ← kernel expected "check"
    expect! result["ok"] == true, s!"{name}: {result.compress}"

@[test] def flat_main_belongs_to_the_entry_file_on_every_kernel_route : IO Unit := do
  let scratch ← Scratch.empty "flat main and library"
  let entry := "fn main() -> Int { 42 }"
  let library := "fn next() -> Int { 7 }"
  discard <| scratch.write "root.vast" entry
  discard <| scratch.write "lib.vast" library
  let mut command ← scratch.cli
  command := command.args #["check", "root.vast", "--lib", "lib.vast"]
  let original ← capturedWire command currentProtocol
  -- Move the name in both files and the decoded functions. Every span, body
  -- and file offset still agrees. Only the physical origin of main changes.
  let entry := entry.replace "main" "next"
  let library := library.replace "next" "main"
  let moved ← Place.of original
  moved["root_source"]["text"].set (toJson entry)
  let files := moved["root_source"]["files"]
  let physicalLib ← (← (← files.items).findM?
      (fun f => do return (← f["path"].get) == Json.str "lib.vast")).must
  physicalLib["text"].set (toJson library)
  let functions := (flatModule moved)["functions"]
  functions[0]["name"].set (json% "next")
  functions[1]["name"].set (json% "main")
  let mainSpan ← functions[1]["span"].get
  discard <| scratch.write "root.vast" entry
  discard <| scratch.write "lib.vast" library
  let output ← (← scratch.cli).args #["check", "root.vast", "--lib", "lib.vast"] |>.output
  discard <| expectCode output "E_LIBRARY"
  expect! output.err.contains "lib.vast:1:1"
  let triple := "aarch64-apple-darwin"
  let layout := "e-m:o-i64:64-n32:64-S128"
  for args in #[
    #["check"],
    #["check-entry"],
    #["function-revision"],
    #["llvm-check", triple, layout],
    #["llvm-build", triple, layout]] do
    let valid ← kernelWithArgs original args
    expect! valid["ok"] == true, s!"{repr args}: {valid.compress}"
    let result ← kernelWithArgs (← moved.get) args
    assertWireRejected result "E_LIBRARY"
    expect! result["diagnostics"][0]["span"] == mainSpan
    expect! (result.get? "llvm").isNone

@[test] def complete_llvm_requires_valid_physical_item_boundaries : IO Unit := do
  let source := "//AAA\nfn main() -> Int { 42 }\n//BBB\n"
  let project ← Scratch.empty "physical module items"
  project.writePackage "app" source ""
  let manifest := "app/Vastitas.toml"
  let flat ← request source "entry.vast"
  let package ← project.captured manifest currentProtocol
  let triple := "x86_64-unknown-linux-gnu"
  let layout := "e-p:64:64"
  for wire in #[flat, package] do
    let original ← kernelWithArgs wire #["llvm-check", triple, layout]
    expect! original["ok"] == true, s!"{original.compress}"
    expect! (← original["llvm"]["ir"].text).contains "@main"
    for (comment, replacement, line) in #[
      ("//AAA", "oops;", 1),
      ("//BBB", "oops;", 3),
      ("//BBB", "pub  ", 3),
      ("//BBB", ";    ", 3)] do
      let changed ← Place.of wire
      changed["root_source"]["text"].set (toJson (source.replace comment replacement))
      for args in #[
        #["check"],
        #["check-entry"],
        #["function-revision"],
        #["llvm-check", triple, layout],
        #["llvm-build", triple, layout]] do
        let response ← kernelWithArgs (← changed.get) args
        assertWireRejected response "E_MODULE_SOURCE"
        let span := response["diagnostics"][0]["span"]
        expect! span["line"] == line
        expect! span["column"] == 1
        expect! (response.get? "llvm").isNone

@[test] def physical_indexed_headers_include_unreferenced_external_declarations : IO Unit := do
  let project ← Scratch.empty "indexed declarations in an external module"
  project.writePackage "app" "mod defs; fn main() -> Int { 42 }" ""
  let source := "indexed marker First      ;\n// indexed marker Ghost;\n"
  discard <| project.write "app/defs.vast" source
  let wire ← project.captured "app/Vastitas.toml" currentProtocol
  expect! (← kernel wire "check")["ok"] == true
  for (from', to, line) in #[
    ("marker First", "marker Other", 1),
    ("marker First", "xxxxxx First", 1),
    ("First      ;", "First = bad;", 1),
    ("// indexed", "   indexed", 2)] do
    let changed ← Place.of wire
    let file ← (← (← changed["root_source"]["files"].items).findM?
        (fun f => do return (← f["text"].get).text? == some source)).must
    file["text"].set (toJson (← checkedReplace source from' to))
    let response ← kernel (← changed.get) "function-revision"
    assertWireRejected response "E_MODULE_SOURCE"
    expect! response["diagnostics"][0]["span"]["line"] == line

@[test] def indexed_global_replays_its_selected_implementation_and_path_span : IO Unit := do
  let project ← Scratch.empty "physical global implementation"
  let source :=
      "indexed marker Coeff;\n" ++ "indexed implementation LeftA(Coeff, scalar_base(smooth, real)) capabilities();\n" ++ "indexed implementation Right(Coeff, scalar_base(scheme, real)) capabilities();\n" ++ "indexed global Chosen(LeftA);\n" ++ "fn main() -> Int { 42 }\n"
  let manifest := "app/Vastitas.toml"
  project.writePackage "app" source ""
  let left ← project.captured manifest currentProtocol
  project.writePackage "app" (source.replace "Chosen(LeftA)" "Chosen(Right)") ""
  let right ← project.captured manifest currentProtocol
  let triple := "x86_64-unknown-linux-gnu"
  let layout := "e-p:64:64"
  for wire in #[left, right] do
    let checked ← kernelWithArgs wire #["llvm-check", triple, layout]
    expect! checked["ok"] == true, s!"{checked.compress}"
  let stale ← Place.of left
  stale["root_source"].set right["root_source"]
  let moved ← Place.of left
  let decl ← (← (← moved["packages"][0]["modules"][0]["indexed_declarations"].items).findM?
      (fun d => do return (← d["name"].get) == Json.str "Chosen")).must
  expect! (← decl["implementation"]["path"].get) == json% ["LeftA"]
  decl["implementation"]["span"]["column"].set (json% 24)
  for wire in #[(← stale.get), (← moved.get)] do
    for args in #[
      #["check"],
      #["check-entry"],
      #["function-revision"],
      #["llvm-check", triple, layout],
      #["llvm-build", triple, layout]] do
      let checked ← kernelWithArgs wire args
      assertWireRejected checked "E_MODULE_SOURCE"
      let span := checked["diagnostics"][0]["span"]
      expect! span["line"] == 4
      expect! span["column"] == 23
      expect! (checked.get? "llvm").isNone

@[test] def inline_modules_and_empty_flat_libraries_check_item_boundaries : IO Unit := do
  let project ← Scratch.empty "boundaries of nested and empty source files"
  let inline := "mod inner {\n //AAA\n}\nfn main() -> Int { 42 }"
  project.writePackage "app" inline ""
  let package ← Place.of (← project.captured "app/Vastitas.toml" currentProtocol)
  expect! (← kernel (← package.get) "check")["ok"] == true
  package["root_source"]["text"].set (toJson (inline.replace "//AAA" "oops;"))
  discard <| project.write "root.vast" "fn main() -> Int { 42 }"
  discard <| project.write "lib.vast" "\n //AAA\n"
  let mut command ← project.cli
  command := command.args #["check", "root.vast", "--lib", "lib.vast"]
  let flat ← Place.of (← capturedWire command currentProtocol)
  expect! (← kernel (← flat.get) "check")["ok"] == true
  let library ← (← (← flat["root_source"]["files"].items).findM?
      (fun f => do return (← f["path"].get) == Json.str "lib.vast")).must
  library["text"].set (json% "\n oops;\n")
  for changed in #[package, flat] do
    let response ← kernel (← changed.get) "check"
    assertWireRejected response "E_MODULE_SOURCE"
    expect! response["diagnostics"][0]["span"]["line"] == 2
    expect! response["diagnostics"][0]["span"]["column"] == 2

end Vastitas.Test.SingletonSource
