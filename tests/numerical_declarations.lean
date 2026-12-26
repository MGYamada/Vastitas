import tests.common

namespace Vastitas.Test.NumericalDeclarations

open Lean (Json toJson)
open System (FilePath)

def PROFILES : IO String :=
  read "examples/packages/numerical/numerical-declarations/src/profiles/mod.vast"

def fixture (profiles : String) : IO Scratch := do
  let s ← Scratch.empty "numerical declarations"
  discard <| s.write "Vastitas.toml"
      (← read "examples/packages/numerical/numerical-declarations/Vastitas.toml")
  discard <| s.write "src/main.vast"
      (← read "examples/packages/numerical/numerical-declarations/src/main.vast")
  discard <| s.write "src/profiles/mod.vast" profiles
  return s

def check (s : Scratch) : IO Output := do
  s.checkManifest "Vastitas.toml"

def request (s : Scratch) : IO Json := do
  s.captured "Vastitas.toml" currentProtocol

def rejects (source : String) (code : String) : IO Unit := do
  let output ← check (← fixture source)
  expect! !output.success, s!"accepted {source}"
  discard <| expectCode output code

@[test] def declared_numerical_profiles_compose_with_pure_check_build_and_execution : IO Unit := do
  let s ← fixture (← PROFILES)
  success (← check s)
  let output := s.path / "program"
  success
      (← (← cli).within s.path
          |>.args #["build", "--manifest-path", "Vastitas.toml", "-o"]
          |>.arg output
          |>.output)
  let result ← (Command.new output).output
  -- The example's `main` returns 0 (#836).
  expect! (← ran result) == exits 0
  -- An unrelated, unused ordinary body still passes through the full checker.
  discard <| s.write "src/main.vast"
      "mod profiles; fn unused() -> Int { true } fn main() -> Int { 42 }"
  let output ← check s
  expect! !output.success
  discard <| expectCode output "E_TYPE"

@[test] def numerical_declarations_are_accepted_without_any_resource_function : IO Unit := do
  let raw ← request (← fixture (← PROFILES))
  expect! raw["version"] == currentProtocol
  let result ← lowered raw
  expect! !result.links "storage"

@[test] def complete_environment_rejects_wrong_base_coefficient_and_capabilities : IO Unit := do
  for (before, after) in #[
    ("linear_descriptor(SmoothBase, real)", "linear_descriptor(RealCoefficients, real)"),
    ("linear_descriptor(SmoothBase, real)", "linear_descriptor(SmoothScalar, real)"),
    ("scalar_base(smooth, real)", "scalar_base(smooth, complex)"),
    ("linear_descriptor(RealBase, real)", "linear_descriptor(ComplexBase, real)"),
    ("linear_descriptor(ComplexBase, complex)", "linear_descriptor(RealBase, complex)"),
    ("RealSmooth(RealCoefficients", "RealSmooth(ComplexCoefficients"),
    ("capabilities();", "capabilities(origin);"),
    ("scalar_base(scheme, complex)", "scalar_base(scheme, real)")] do
    rejects ((← PROFILES).replace before after) "E_TYPE"
  rejects
      s!"{(← PROFILES)}\npub indexed implementation Unused(RealCoefficients, scalar_base(scheme, complex)) capabilities();"
      "E_TYPE"

/-- A declaration that breaks a rule of the implementations is reported at
that declaration, with the rule that it breaks (#704). The old place was the
first character of the root manifest, with one text for every rule. -/
@[test] def a_broken_implementation_rule_is_reported_at_the_declaration : IO Unit := do
  let P := "numerical_declarations::profiles"
  let withMarker := s!"{(← PROFILES)}\npub indexed marker Other;\n"
  -- `ComplexSmooth` ahead of the implementation of its base.
  let complexFirst ← do
      let line :=
          "pub indexed implementation ComplexSmooth(ComplexCoefficients, linear_descriptor(SmoothBase, complex)) capabilities();\n"
      let rest ← checkedReplace (← PROFILES) line ""
      checkedReplace s!"{line}{rest}" "ComplexSmooth(ComplexCoefficients"
          "ComplexSmooth(RealCoefficients"
  let cases := #[
        ((← PROFILES), "linear_descriptor(SmoothBase, real)", "linear_descriptor(RealCoefficients, real)", "7:5", s!"the base of the `linear_descriptor` implementation `{P}::RealSmooth` must be an `indexed global` of a `scalar_base` implementation, but `{P}::RealCoefficients` is not one"),
        ((← PROFILES), "linear_descriptor(SmoothBase, real)", "linear_descriptor(SmoothScalar, real)", "7:5", s!"the base of the `linear_descriptor` implementation `{P}::RealSmooth` must be an `indexed global` of a `scalar_base` implementation, but `{P}::SmoothScalar` is not one"),
        ((← PROFILES), "scalar_base(smooth, real)", "scalar_base(smooth, complex)", "5:5", s!"the `scalar_base` implementation `{P}::SmoothScalar` has the setting `smooth`, which must have the kind `real`"),
        ((← PROFILES), "linear_descriptor(RealBase, real)", "linear_descriptor(ComplexBase, real)", "12:5", s!"the linear implementation `{P}::RealLinear` over the `scheme` base `{P}::ComplexBase` must have the kind `complex` of the implementation of its base, but it has the kind `real`"),
        ((← PROFILES), "linear_descriptor(ComplexBase, complex)", "linear_descriptor(RealBase, complex)", "16:5", s!"the linear implementation `{P}::ComplexLinear` over the `scheme` base `{P}::RealBase` must have the kind `real` of the implementation of its base, but it has the kind `complex`"),
        (withMarker, "RealLinear(RealCoefficients", "RealLinear(Other", "12:5", s!"the linear implementation `{P}::RealLinear` over the `scheme` base `{P}::RealBase` must have the marker `{P}::RealCoefficients` of the implementation of its base, but it has the marker `{P}::Other`"),
        ((← PROFILES), "RealSmooth(RealCoefficients", "RealSmooth(ComplexCoefficients", "7:5", s!"the `real` linear implementation `{P}::RealSmooth` over the `smooth` base `{P}::SmoothBase` must have the marker `{P}::RealCoefficients` of the implementation of its base, but it has the marker `{P}::ComplexCoefficients`"),
        (complexFirst, "", "", "1:5", s!"the `complex` linear implementation `{P}::ComplexSmooth` over the `smooth` base `{P}::SmoothBase` must have another marker than `{P}::RealCoefficients`, the marker of the implementation of its base"),
        -- The same error where the implementation of the base comes first:
        -- that implementation is the first of two kinds of one marker.
        ((← PROFILES), "ComplexSmooth(ComplexCoefficients", "ComplexSmooth(RealCoefficients", "5:5", s!"the implementations of the marker `{P}::RealCoefficients` must have one coefficient kind, but `{P}::SmoothScalar` has the kind `real` and `{P}::ComplexSmooth` has the kind `complex`"),
        ((← PROFILES), "scalar_base(scheme, complex)", "scalar_base(scheme, real)", "8:5", s!"the implementations of the marker `{P}::ComplexCoefficients` must have one coefficient kind, but `{P}::ComplexSmooth` has the kind `complex` and `{P}::ComplexScalar` has the kind `real`"),
        ((← PROFILES), "linear_descriptor(RealBase, real)) capabilities();", "linear_descriptor(RealBase, real)) capabilities(origin);", "12:5", s!"the `linear_descriptor` implementation `{P}::RealLinear` must have an empty capability list"),
        ((← PROFILES), "scalar_base(scheme, real)) capabilities();", "scalar_base(scheme, real)) capabilities(dim);", "10:5", s!"the `scalar_base` implementation `{P}::RealScalar` must have an empty capability list"),
        ((← PROFILES), "linear_descriptor(RealBase, real)) capabilities();", "linear_descriptor(RealBase, real)) capabilities(origin, origin);", "12:5", s!"the capability list of the implementation `{P}::RealLinear` names a capability twice"),
        ((← PROFILES), "RealLinear(RealCoefficients", "RealLinear(RealScalar", "12:5", s!"the marker of the implementation `{P}::RealLinear` must be an `indexed marker`, but `{P}::RealScalar` is not one"),
        -- Another declaration that the same check rejects has its own place
        -- and its own rule (#736).
        ((← PROFILES), "pub indexed global RealBase(RealScalar);", "pub indexed global RealBase(RealScalar);\nindexed primitive Bad = descriptor(RealSmooth);", "12:1", s!"the implementation `{P}::RealSmooth` of the `descriptor` primitive `{P}::Bad` must have the representation `affine_descriptor`")
      ]
  for (profiles, before, after, place, message) in cases do
    let source ← if before.isEmpty then
        pure
            profiles
      else
        checkedReplace profiles before after
    let output ← check (← fixture source)
    let error ← expectCode output "E_TYPE"
    expect! error.endsWith s!"src/profiles/mod.vast:{place}: E_TYPE: {message}\n",
      s!"{after}: {error}"
    expect! error.textLines.size == 1, error
    expect! !error.contains "Vastitas.toml", error
  -- An implementation that nothing uses counts for the kinds of its marker.
  let unused :=
      s!"{(← PROFILES)}\npub indexed implementation Unused(RealCoefficients, scalar_base(scheme, complex)) capabilities();"
  let error ← expectCode (← check (← fixture unused)) "E_TYPE"
  expect! error.endsWith
        s!"src/profiles/mod.vast:5:5: E_TYPE: the implementations of the marker `{P}::RealCoefficients` must have one coefficient kind, but `{P}::SmoothScalar` has the kind `real` and `{P}::Unused` has the kind `complex`\n",
    error

@[test] def numerical_profiles_do_not_acquire_legacy_geometry_operations : IO Unit := do
  for declaration in #[
    "indexed primitive Bad = descriptor(RealSmooth);",
    "indexed primitive Bad = global(SmoothBase);",
    "indexed family Bad(object(RealSmooth), object(RealSmooth)) = point constraints(same_base(0, 1));",
    "indexed family Bad(object(ComplexLinear), object(ComplexLinear)) = morphism constraints(same_base(0, 1));"] do
    rejects s!"{(← PROFILES)}\n{declaration}" "E_TYPE"

@[test] def raw_wire_cannot_forge_profile_base_or_bypass_representation_schema : IO Unit := do
  let raw ← request (← fixture (← PROFILES))
  let modules ← raw["packages"][0]["modules"].items
  let profileModule ← (modules.findIdx? (fun (m : Json) => m["path"] == json% ["profiles"])).must
  let declarations ← (← modules[profileModule]?.must)["indexed_declarations"].items
  let declaration ← (declarations.findIdx? (fun (d : Json) => d["name"] == "RealSmooth")).must
  let pointer :=
      s!"/packages/0/modules/{profileModule}/indexed_declarations/{declaration}/representation"
  for (representation, code) in #[
    (json% {"linear_descriptor": {"base": {"path": ["RealCoefficients"],
        "span": {"start": 0, "end": 0, "line": 1, "column": 1}},
       "coefficient": "real"}},
     "E_TYPE"),
    (json% {"linear_descriptor": {"base": {"path": ["SmoothBase"],
        "span": {"start": 0, "end": 0, "line": 1, "column": 1}},
       "coefficient": "f64"}},
     "E_PROTOCOL"),
    (json% {"scalar_base": {"setting": "smooth", "coefficient": "real", "checked": true}},
     "E_PROTOCOL"),
    (json% {"scalar_base": {"setting": "scheme", "coefficient": "real"},
      "linear_descriptor": {"base": "SmoothBase", "coefficient": "real"}},
     "E_PROTOCOL")] do
    let changed ← Place.of raw
    (← changed.pointer pointer).set representation
    let result ← kernel (← changed.get) "check-entry"
    assertWireRejected result code

@[test] def base_path_obeys_module_visibility_and_kind_even_when_unused : IO Unit := do
  let s ← fixture ((← PROFILES).replace "pub indexed global SmoothBase" "indexed global SmoothBase")
  discard <| s.write "src/main.vast"
      "mod profiles; indexed implementation Bad(profiles::RealCoefficients, linear_descriptor(profiles::SmoothBase, real)) capabilities(); fn main() -> Int { 0 }"
  let output ← check s
  expect! !output.success
  discard <| expectCode output "E_VISIBILITY"
  rejects
      ((← PROFILES).replace "linear_descriptor(SmoothBase, real)" "linear_descriptor(Absent, real)")
      "E_NAME"

end Vastitas.Test.NumericalDeclarations
