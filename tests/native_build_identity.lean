import tests.common

/-! A build must use a checked LLVM artifact from the matching kernel. A
matching identity does not authorize the retired source or runtime fields. -/
namespace Vastitas.Test.NativeBuildIdentity

open Lean (Json toJson)
open System (FilePath)

@[test] def llvm_build_is_independent_of_runtime_sources_in_the_selected_root : IO Unit := do
  let s ← Scratch.empty "LLVM kernel identity"
  let input ← s.write "main.vast" "fn main() -> Int { 42 }"
  let root := s.path / "unrelated kernel"
  discard <| s.write "unrelated kernel/lakefile.lean" "this file must never run"
  discard <| s.write "unrelated kernel/VastitasKernel/IndexedRuntime.lean" "invalid"
  let result ← (← s.cli).arg "build"
      |>.arg input
      |>.args #["-o", "program"]
      |>.env "VASTITAS_KERNEL" (← kernelPath)
      |>.env "VASTITAS_KERNEL_ROOT" root
      |>.output
  success result
  expect! (← (Command.new (s.path / "program")).output).code == some 42

@[test] def matching_identity_does_not_authorize_legacy_fields_or_another_target : IO Unit := do
  let s ← Scratch.empty "LLVM tamper"
  discard <| s.write "main.vast" "fn main() -> Int { 42 }"
  let program ← s.write "program" "previous"
  -- Mutate a real success response for the actual host and the actual request.
  let shim ← s.write "kernel" r#"#!/bin/sh
set -eu
"$CHECKER" "$@" | python3 -c '
import json, os, sys
result = json.load(sys.stdin)
assert result["ok"]
field = os.environ["FIELD"]
if field in ("layout", "triple", "kind"):
    result["llvm"][field] = "invalid"
else:
    result[field] = False
json.dump(result, sys.stdout)
'
"#
  chmod shim "755"
  for key in #["lean_source", "storage_runtime", "numerical_runtime", "triple", "layout", "kind"] do
    let output ← (← s.cli).args #["build", "main.vast", "-o", "program"]
        |>.env "VASTITAS_KERNEL" shim
        |>.env "CHECKER" (← kernelPath)
        |>.env "FIELD" key
        |>.output
    discard <| expectCode output "E_PROTOCOL"
    expect! (← IO.FS.readBinFile program) == "previous".toUTF8

end Vastitas.Test.NativeBuildIdentity
