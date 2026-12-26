import tests.common

/-! Shared untrusted component schemas are not alternative public envelopes. -/
namespace Vastitas.Test.Storage

open Lean (Json toJson)
open System (FilePath)

def fixture : IO Json := do
  parseJson (← read "tests/fixtures/storage.json")

@[test] def internal_resource_components_cannot_bypass_public_protocol_acceptance : IO Unit := do
  let raw ← request "fn main() -> Int { 0 }" "resource-envelope.vast"
  let changed ← Place.of raw
  changed["resources"].set (← fixture)
  let response ← kernel (← changed.get) "check"
  assertWireRejected response "E_PROTOCOL"
  expect! response["diagnostics"][0]["message"] == "unknown protocol field 'resources'"
  -- Nor in a module.
  let changed ← Place.of raw
  (flatModule changed)["resources"].set (← fixture)
  assertWireRejected (← kernel (← changed.get) "check") "E_PROTOCOL"

end Vastitas.Test.Storage
