import tests.common

namespace Vastitas.Test.FunctionRevisionCli

open Lean (Json toJson)
open System (FilePath)

@[test] def build_rechecks_the_captured_assembly_and_preserves_output_on_mismatch : IO Unit := do
  let s ← Scratch.empty "revision replay"
  s.writePackage "base" "pub fn f(x: Int) -> Int { x } pub grant edit : f to ext { domain (Int); }"
      ""
  s.writePackage "ext"
      "pub contribution inc : base::f { fn base::f(x: Int) requires (HasOrder) -> Int { x + 1 } }"
      "base={path='../base'}"
  let source :=
      "use base::f as chosen; assemble chosen { borrow base::edit { apply ext::inc; } } fn main() -> Int { chosen(41) }"
  s.writePackage "app" source "base={path='../base'}\next={path='../ext'}"
  let manifest := "app/Vastitas.toml"
  let printed ← (← s.command "check" manifest).arg "--print-function-revision" |>.output
  success printed
  let revision ← parseBytes printed.stdout
  expect! revision["schema"] == 1
  IO.FS.writeBinFile (s.path / "r.json") printed.stdout
  let replay := fun () => do
    (← s.command
                "build" manifest).args #["--expect-function-revision", "r.json", "-o", "prog"]
        |>.output
  success (← replay ())
  expect! (← (Command.new (s.path / "prog")).output).code == some 42
  let oldBinary ← IO.FS.readBinFile (s.path / "prog")
  discard <| s.write "app/main.vast" (source.replace "apply ext::inc;" "")
  discard <| expectCode (← replay ()) "E_FUNCTION_REVISION"
  expect! oldBinary == (← IO.FS.readBinFile (s.path / "prog"))

@[test] def malformed_or_aliased_revision_files_cannot_replace_inputs : IO Unit := do
  let s ← Scratch.empty "bad revision"
  discard <| s.write "main.vast" "fn main() -> Int { 0 }"
  let receipt ← s.write "r.json" "{}"
  symlink receipt (s.path / "out")
  discard <| expectCode
      (← (← s.cli).args #["build", "main.vast", "-o", "out", "--expect-function-revision", "r.json"]
          |>.output) "E_OUTPUT"
  expect! (← read receipt) == "{}"
  for (text, code) in #[
    ("{}", "E_FUNCTION_REVISION"),
    ("{},\"packages\":[]", "E_FUNCTION_REVISION"),
    ("{\"schema\":1,\"schema\":1}", "E_PROTOCOL")] do
    discard <| s.write "r.json" text
    discard <| expectCode
        (← (← s.cli).args #["check", "main.vast", "--expect-function-revision", "r.json"] |>.output)
        code

@[test] def nested_accepted_terms_roundtrip_without_decoding_the_receipt_in_rust : IO Unit := do
  let s ← Scratch.empty "deep revision"
  let args := "f(".times 61 ++ "1" ++ ")".times 61
  discard <| s.write "main.vast" s!"fn f(x: Int) -> Int \{ x } fn main() -> Int \{ {args} }"
  let result ← (← s.cli).args #["check", "main.vast", "--print-function-revision"] |>.output
  success result
  IO.FS.writeBinFile (s.path / "r.json") result.stdout
  success
      (← (← s.cli).args #["check", "main.vast", "--expect-function-revision", "r.json"] |>.output)

@[test] def unchanged_llvm_bytes_do_not_authorize_an_edited_library_or_manifest : IO Unit := do
  let s ← Scratch.empty "physical revision"
  let entry := "fn main() -> Int { helper(21) }"
  let helper := "fn helper(x: Int) -> Int { x + x } // λ1"
  discard <| s.write "main.vast" entry
  discard <| s.write "lib.vast" helper
  let flat := #["main.vast", "--lib", "lib.vast"]
  s.writePackage "pkg" "pub fn main() -> Int { dep::helper(21) }" "dep={path='../dep'}"
  s.writePackage "dep" s!"pub {helper}" ""
  let manifest := #["--manifest-path", "pkg/Vastitas.toml"]
  let run := fun (inputs : Array String) (options : Array String) => do
    (← s.cli).arg "check" |>.args inputs |>.args options |>.output
  let preview :=
      #[
        "--llvm-preview",
        "--target-triple",
        "aarch64-apple-darwin",
        "--data-layout",
        "e-m:o-i64:64-n32:64-S128"]
  for (inputs, file, original, changed) in #[
    (flat, "lib.vast", helper, helper.replace "λ1" "λ2"),
    (manifest, "dep/main.vast", s!"pub {helper}", s!"pub {helper}".replace "λ1" "λ2"),
    (manifest,
     "dep/Vastitas.toml",
     (← read (s.path / "dep/Vastitas.toml")) ++ "\n# revision A",
     (← read (s.path / "dep/Vastitas.toml")) ++ "\n# revision B")] do
    discard <| s.write file original
    let receipt ← run inputs #["--print-function-revision"]
    success receipt
    discard <| s.write "receipt.json" (← utf8 receipt.stdout)
    let before ← run inputs preview
    success before
    let mut replay := preview
    replay := replay ++ #["--expect-function-revision", "receipt.json"]
    success (← run inputs replay)
    discard <| s.write file changed
    let after ← run inputs preview
    success after
    expect! before.stdout == after.stdout, file
    let rejected ← run inputs replay
    discard <| expectCode rejected "E_FUNCTION_REVISION"
    expect! rejected.stdout.isEmpty

@[test] def different_non_utf8_library_paths_have_distinct_revisions : IO Unit := do
  -- macOS refuses such names.
  if System.Platform.isOSX then return
  let s ← Scratch.empty "native path bytes"
  discard <| s.write "main.vast" "fn main() -> Int { helper() }"
  let first := "lib-".toUTF8.push 0xff ++ ".vast".toUTF8
  let second := "lib-".toUTF8.push 0xfe ++ ".vast".toUTF8
  discard <| s.write "helper" "fn helper() -> Int { 42 }"
  for path in #[first, second] do
    success (← (Command.new "cp").within s.path |>.arg "helper" |>.raw path |>.output)
  let run := fun (path : ByteArray) (opts : Array String) => do
    (← s.cli).args #["check", "main.vast", "--lib"] |>.raw path |>.args opts |>.output
  let receipt ← run first #["--print-function-revision"]
  success receipt
  let value ← parseBytes receipt.stdout
  expect! value["input"]["root_source"]["files"][1]["path"] == toJson (first.data.map (·.toNat))
  IO.FS.writeBinFile (s.path / "r.json") receipt.stdout
  success (← run first #["--expect-function-revision", "r.json"])
  discard <| expectCode (← run second #["--expect-function-revision", "r.json"])
      "E_FUNCTION_REVISION"

end Vastitas.Test.FunctionRevisionCli
