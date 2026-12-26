import tests.common

/-! Edition 2026 finite declarations, including independent rejection of bad wire. -/
namespace Vastitas.Test.FiniteTables

open Lean (Json toJson)
open System (FilePath)

def MAIN : String :=
  "indexed table swap(Bit) -> Bit { (off) => on; (on) => off; }\nindexed finite Bit { off; on; }\nindexed finite Empty {}\nindexed finite Labels { Nat; }\nindexed table vacuous(Bit, Empty) -> Empty {}\nindexed table point() -> Bit { () => off; }\nfn main() -> Int { 42 }"

@[test] def forward_references_and_degenerate_products_are_checked_on_wire : IO Unit := do
  let s ← Scratch.empty "finite tables"
  s.writePackage "app" MAIN ""
  let raw ← s.captured "app/Vastitas.toml" 10
  let response ← kernel raw "check"
  expect! response["ok"] == true, s!"{response.compress}"
  let declarations := raw["packages"][0]["modules"][0]["indexed_declarations"]
  let table ← ((← declarations.items).findIdx? (fun (d : Json) => d["name"] == "swap")).must
  let root := s!"/packages/0/modules/0/indexed_declarations/{table}"
  let rows := (← raw.pointer root)["rows"]
  let span := rows[0]["value"]["span"]
  let base ← declarations[table]["span"]["start"].nat
  expect! MAIN.cut ((← span["start"].nat) - base) ((← span["end"].nat) - base) == "on"
  for (suffix, replacement) in #[
    ("rows/0/value/name", json% "outside"),
    ("rows/1/key/0/name", json% "off"),
    ("rows/1/key", json% []),
    ("rows", json% [$(rows[0])])] do
    let changed ← Place.of raw
    (← changed.pointer s!"{root}/{suffix}").set replacement
    let error ← kernel (← changed.get) "check-entry"
    assertWireRejected error "E_FINITE_TABLE"

@[test] def unknown_output_points_to_original_tag : IO Unit := do
  let s ← Scratch.empty "finite tag error"
  s.writePackage "app" (MAIN.replaceFirst "=> on;" "=> nowhere;") ""
  let output ← s.checkManifest "app/Vastitas.toml"
  expect! !output.success
  let error := output.err
  let column := (← (MAIN.offset? "=> on;").must) + 4
  expect! error.contains s!"main.vast:1:{column}: E_FINITE_TABLE", error

@[test] def finite_declarations_match_their_files_even_when_the_other_table_is_valid : IO Unit := do
  let s ← Scratch.empty "physical finite rows"
  let source := "// λ\r\npub indexed finite Bit { lo; hi; }\n\
        pub indexed table point() -> Bit { () => hi; }\n\
        pub indexed table id(Bit,) -> Bit { (lo,) => lo; (hi,) => hi; }"
  s.writePackage "app" "mod bits; fn main() -> Int { 7 }" ""
  discard <| s.write "app/bits.vast" source
  let original ← s.captured "app/Vastitas.toml" 10
  for changed in #[
    source.replace "() => hi;" "() => lo;",
    source.replace "{ lo; hi; }" "{ hi; lo; }",
    source.replace "pub indexed table id" "    indexed table id"] do
    discard <| s.write "app/bits.vast" changed
    let other ← s.captured "app/Vastitas.toml" 10
    expect! (← kernel other "check")["ok"] == true
    let inconsistent ← Place.of original
    inconsistent["root_source"].set other["root_source"]
    for mode in #["check", "function-revision", "check-entry"] do
      let error ← kernel (← inconsistent.get) mode
      assertWireRejected error "E_FINITE_SOURCE"
      if changed.contains "() => lo;" then
        let line ← changed.textLines[2]?.must
        expect! error["diagnostics"][0]["span"]["line"] == 3
        expect! error["diagnostics"][0]["span"]["column"] ==
            toJson ((← (line.offset? "lo;").must) + 1)
  let shifted ← Place.of original
  let module ← (← (← shifted["packages"][0]["modules"].items).findM?
      (fun m => do return (← m["path"].get) == json% ["bits"])).must
  let decls := module["indexed_declarations"]
  let point ← (← (← decls.items).findM?
      (fun d => do return (← d["name"].get) == Json.str "point")).must
  point["rows"][0]["span"]["column"].set (json% 1)
  let error ← kernel (← shifted.get) "check"
  assertWireRejected error "E_FINITE_SOURCE"
  expect! error["diagnostics"][0]["span"]["line"] == 3
  let omitted ← Place.of original
  for m in ← omitted["packages"][0]["modules"].items do
    m["indexed_declarations"].set (json% [])
  assertWireRejected (← kernel (← omitted.get) "check") "E_FINITE_SOURCE"

@[test] def category_and_monad_fields_match_the_selected_source_operands : IO Unit := do
  let s ← Scratch.empty "physical finite instances"
  let src := s!"{(← read "llvm/fixtures/ClosureUnit.vast")}\nfn main() -> Int \{ 7 }"
  s.writePackage "app" src ""
  let raw ← s.captured "app/Vastitas.toml" 10
  expect! (← kernel raw "check")["ok"] == true
  for (from', to) in #[
    ("finite_category;", "finite_functor ;"),
    ("composable(s, t)", "composable(t, s)"),
    ("finite_graph(Obj, Arr, s, t", "finite_graph(Obj, Arr, t, s"),
    ("Closure::objects", "Closure::arrows "),
    ("Closure, Eta, Mu", "Closure, Mu, Eta")] do
    expect! from'.utf8ByteSize == to.utf8ByteSize
    expect! src.contains from'
    let different ← Place.of raw
    different["root_source"]["text"].set (toJson (src.replaceFirst from' to))
    assertWireRejected (← kernel (← different.get) "check-entry") "E_FINITE_SOURCE"

@[test] def changing_a_physical_nullary_table_changes_the_llvm_case_and_revision : IO Unit := do
  let s ← Scratch.empty "finite table LLVM"
  let source := "indexed finite Bit { lo; hi; }\nindexed table point() -> Bit { () => hi; }\n\
        fn main() -> Int { if finite::lookup::<point>() == Bit::hi { 42 } else { 7 } }"
  let manifest := "app/Vastitas.toml"
  s.writePackage "app" source ""
  let revision ← (← s.command "check" manifest).arg "--print-function-revision" |>.output
  expect! revision.success
  let saved := s.path / "revision.json"
  IO.FS.writeBinFile saved revision.stdout
  let preview := fun () => do
    let mut cmd ← s.command "check" manifest
    cmd := cmd.args
        #[
          "--llvm-preview",
          "--target-triple",
          "x86_64-unknown-linux-gnu",
          "--data-layout",
          "e-m:e-i64:64-n8:16:32:64-S128"]
    return cmd
  let high ← (← preview ()).arg "--expect-function-revision" |>.arg saved |>.output
  discard <| s.write "app/main.vast" (source.replace "=> hi;" "=> lo;")
  let stale ← (← preview ()).arg "--expect-function-revision" |>.arg saved |>.output
  discard <| expectCode stale "E_FUNCTION_REVISION"
  let low ← (← preview ()).output
  expect! high.success && low.success
  let high ← utf8 high.stdout
  let row := "; table\n@vq_t0 = private unnamed_addr constant [2 x i32] [i32 1, i32 4294967295]\n"
  expect! high.count row == 1, high
  let changed := high.replace row (row.replace "[i32 1," "[i32 0,")
  expect! changed.toUTF8 == low.stdout

end Vastitas.Test.FiniteTables
