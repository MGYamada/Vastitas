import tests.common

/-! Exercise the public std::algebra::group path and the distinction between
a checked inverse pair and the function that selects the pair. -/
namespace Vastitas.Test.StdlibGroup

private def base := "examples/packages/finite-group"
private def demo := s!"{base}/Vastitas.toml"
private def laws := s!"{base}/laws/Vastitas.toml"

private def fixture : IO Scratch := do
  let s ← Scratch.empty "finite groups"
  s.copyStdlib stdlibPackages #[]
  s.copySources ((← root) / base) base #[]
  return s

@[test] def algebra_builds_without_the_std_root_or_category : IO Unit := do
  let s ← Scratch.empty "standalone algebra"
  s.copySources ((← root) / "stdlib/src/algebra") "algebra" #[]
  success (← s.checkManifest "algebra/Vastitas.toml")
  let source ← read "tests/fixtures/finite-group/standalone.vast"
  s.writePackage "app" source "algebra = { path = '../algebra' }"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 0
  -- Adding the category package preserves the selected model. Its own
  -- schema cannot replace group::Model even with the same tables.
  s.copySources ((← root) / "stdlib/src/category") "category" #[]
  s.writePackage "app" source "algebra = { path = '../algebra' }\ncategory = { path = '../category' }"
  success (← s.checkManifest "app/Vastitas.toml")
  let other ← checkedReplace source "Two : group::Model" "Two : category::Category"
  discard <| s.write "app/main.vast" other
  discard <| expectCode (← s.checkManifest "app/Vastitas.toml") "E_TYPE"

@[test] def finite_group_examples_execute_through_std : IO Unit := do
  let s ← fixture
  expect! (← s.checkBuildAndRun demo) == exits 0
  expect! (← s.checkBuildAndRun laws) == exits 0

@[test] def a_shared_carrier_does_not_identify_two_group_models : IO Unit := do
  let s ← fixture
  for name in #["mixed", "raw"] do
    discard <| s.write s!"{base}/main.vast" (← read s!"tests/fixtures/finite-group/{name}.vast")
    discard <| expectCode (← s.checkManifest demo) "E_TYPE"
  -- The identity on the tags fails to send the XOR unit to the XNOR unit.
  let path := s!"{base}/models/src/bits.vast"
  discard <| s.write s!"{base}/main.vast" (← read s!"{base}/main.vast")
  discard <| s.write path (← checkedReplace (← read path)
    "(zero) => one; (one) => zero;" "(zero) => zero; (one) => one;")
  discard <| expectCode (← s.checkManifest demo) "E_FUNCTOR"

@[test] def reversing_composition_does_not_supply_an_inverse : IO Unit := do
  let s ← fixture
  let source ← read "tests/fixtures/finite-group/monoid.vast"
  let claim := "indexed instance Bad : Iso = finite_iso(And, point, point, pickOff, pickOn);"
  discard <| s.write s!"{base}/main.vast" (← checkedReplace source claim "")
  expect! (← s.checkBuildAndRun demo) == exits 0
  discard <| s.write s!"{base}/main.vast" source
  discard <| expectCode (← s.checkManifest demo) "E_ISO"

@[test] def s3_rejects_invalid_products_and_detects_wrong_witness_selection : IO Unit := do
  let s ← fixture
  let path := s!"{base}/models/src/s3.vast"
  let source ← read path
  for (before, after, code) in #[
      ("(p210, p021) => p201;", "", "E_FINITE_TABLE"),
      ("(p210, p021) => p201;", "(p210, p021) => p120;", "E_CATEGORY"),
      ("point, a120, a201", "point, a120, a120", "E_ISO")] do
    discard <| s.write path (← checkedReplace source before after)
    discard <| expectCode (← s.checkManifest laws) code
  -- Each Iso is still valid. The public inverse selects the wrong one.
  discard <| s.write path (← checkedReplace source "I120::inverse" "I012::inverse")
  expect! (← s.checkBuildAndRun laws) == exits 5

end Vastitas.Test.StdlibGroup
