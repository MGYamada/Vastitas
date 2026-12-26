import tests.common

namespace Vastitas.Test.ExactAffineModels

open Lean (Json toJson)
open System (FilePath)

def SOURCE : IO String := read "tests/fixtures/exact-affine-model.vast"

def MANIFEST : String := "app/Vastitas.toml"

/-- The declarations of the module that declares `name`, and its index there. -/
def declaration (modules : Array Place) (name : String) : IO (Place × Nat) := do
  let found ← modules.findSomeM? fun module => do
    let declarations := module["indexed_declarations"]
    let items := (← declarations.get).items?.getD #[]
    return (items.findIdx? fun (d : Json) => d["name"] == name).map (declarations, ·)
  found.mustOr s!"no declaration {name}"

@[test] def rational_coordinates_execute_totalized_real_and_complex_inverse : IO Unit := do
  let p ← Scratch.empty "coordinate meadow"
  let source ← read "examples/packages/coordinate-meadow/src/main.vast"
  p.writePackage "app" source ""
  expect! (← p.checkBuildAndRun MANIFEST) == exits 0

@[test] def exact_affines_select_named_carriers_and_meadows_in_the_public_revision : IO Unit := do
  let p ← Scratch.empty "exact affine model"
  p.writePackage "app" (← SOURCE) ""
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  let wire ← p.captured MANIFEST 10
  let revision := (← kernel wire "function-revision")["function_revision"]
  expect! revision.isObject
  let same ← Place.of wire
  same["expected_function_revision"].set revision
  expect! (← kernel (← same.get) "check")["ok"] == true
  let changed :=
      (← checkedReplace (← SOURCE) "indexed affine Plane"
              "indexed meadow Other = complex_meadow(ComplexCarrier, RR);\nindexed affine Plane").replace
          "Affine(CC, 2)" "Affine(Other, 2)"
  discard <| p.write "app/main.vast" changed
  let other ← Place.of (← p.captured MANIFEST 10)
  expect! (← kernel (← other.get) "check")["ok"] == true
  other["expected_function_revision"].set revision
  assertWireRejected (← kernel (← other.get) "check") "E_FUNCTION_REVISION"
  let forged ← Place.of wire
  let definition :=
      (← (← (← forged["packages"][0]["modules"][0]["indexed_declarations"].items).findM?
          (fun d => do return (← d["name"].get) == Json.str "CC")).must)["definition"]
  definition["is_field"].set (json% true)
  assertWireRejected (← kernel (← forged.get) "check") "E_PROTOCOL"

@[test] def static_model_selection_preserves_the_complete_constant_entry_module : IO Unit := do
  let p ← Scratch.empty "static affine LLVM"
  p.writePackage "app" (← SOURCE) ""
  let preview := fun () => do
    let result ← (← p.command "check" MANIFEST).args
            #[
              "--llvm-preview",
              "--target-triple",
              "x86_64-unknown-linux-gnu",
              "--data-layout",
              "e-p:64:64"]
        |>.output
    success result
    return result.stdout
  let withModels ← preview ()
  expect! (← utf8 withModels).contains "  %b0v0 = sub i32 42, 0 ; status 42\n  ret i32 %b0v0\n}\n"
  discard <| p.write "app/main.vast" "fn main() -> Int { 42 }"
  expect! (← preview ()) == withModels

@[test] def exact_affines_reject_wrong_kinds_dimensions_and_nominal_components : IO Unit := do
  let p ← Scratch.empty "rejected exact affine model"
  p.writePackage "app" (← SOURCE) ""
  for (from', to, error) in #[
    ("complex_pairs(RealCarrier)", "complex_pairs(RR)", "E_EXACT_MODEL"),
    ("real_meadow(RealCarrier)", "real_meadow(ComplexCarrier)", "E_EXACT_MODEL"),
    ("complex_meadow(ComplexCarrier, RR)", "complex_meadow(RealCarrier, RR)", "E_EXACT_MODEL"),
    ("Affine(CC, 2)", "Affine(ComplexCarrier, 2)", "E_EXACT_MODEL"),
    ("Affine(CC, 2)", "Affine(Plane, 2)", "E_EXACT_MODEL"),
    ("2)[z, w]", "1)[z, w]", "E_AFFINE_COORDINATE"),
    ("2)[z, w]", "2)[z, z]", "E_AFFINE_COORDINATE"),
    ("indexed meadow RR = real_meadow(RealCarrier);",
     "indexed carrier Alias = cauchy_qq;\nindexed meadow RR = real_meadow(Alias);",
     "E_EXACT_MODEL")] do
    discard <| p.write "app/main.vast" (← checkedReplace (← SOURCE) from' to)
    discard <| expectCode (← p.checkManifest MANIFEST) error

@[test] def public_check_matches_physical_model_declarations_and_qualified_operand_spans : IO Unit := do
  let p ← Scratch.empty "physical exact models"
  p.writePackage "app"
      "mod fields;\nmod affine { pub indexed affine Plane = Affine(super::fields::CC, 01)[z,]; }\nfn main() -> Int { 0 }"
      ""
  discard <| p.write "app/fields.vast"
      "// 世界 indexed meadow Missing = real_meadow(Bad);\r\npub indexed carrier R = cauchy_qq; pub indexed carrier C = complex_pairs(R);\npub indexed meadow RR = real_meadow(R); pub indexed meadow CC = complex_meadow(C, RR);\npub indexed meadow DD = complex_meadow(C, RR);"
  let wire ← p.captured MANIFEST 10
  expect! (← kernel wire "check")["ok"] == true
  for mutation in #[
    "target",
    "operand span",
    "declaration span",
    "visibility",
    "missing",
    "chart"] do
    let changed ← Place.of wire
    let (declarations, i) ← declaration (← changed["packages"][0]["modules"].items) "Plane"
    let decl := declarations[i]
    match mutation with
    | "target" => decl["definition"]["model"]["path"][2].set (json% "DD")
    | "operand span" => decl["definition"]["model"]["span"]["column"].set (json% 1)
    | "declaration span" => decl["span"]["line"].set (json% 1)
    | "visibility" => decl["public"].set (json% false)
    | "missing" => discard <| declarations.remove i
    | "chart" => decl["definition"]["coordinates"][0].set (json% "w")
    | _ => throw <| IO.userError "unreachable"
    assertWireRejected (← kernel (← changed.get) "check") "E_PROTOCOL"

@[test] def exact_declarations_keep_their_physical_package_and_module : IO Unit := do
  let p ← Scratch.empty "exact declaration owners"
  p.writePackage "dep" "pub indexed carrier Base = cauchy_qq;" ""
  p.writePackage "app"
      "mod outer { pub mod nested; } mod sibling; pub indexed carrier Root = cauchy_qq; fn main() -> Int { 42 }"
      "dep = { path = '../dep' }"
  discard <| p.write "app/outer/nested.vast" "pub indexed carrier Nested = cauchy_qq;"
  discard <| p.write "app/sibling.vast" "mod inner { pub indexed carrier Inner = cauchy_qq; }"
  let wire ← p.captured MANIFEST 10
  let accepted ← kernel wire "check"
  expect! accepted["ok"] == true, s!"{accepted.compress}"
  for (from', to) in #[("Nested", "Inner"), ("Inner", "Root"), ("Base", "Root")] do
    let forged ← Place.of wire
    let modules ← (← forged["packages"].items).flatMapM (·["modules"].items)
    let (source, i) ← declaration modules from'
    let moved ← source.remove i
    (← declaration modules to).1.push moved
    let result ← kernel (← forged.get) "check"
    assertWireRejected result "E_PROTOCOL"
    expect! (← result["diagnostics"][0]["message"].text).contains "physical package or module",
      s!"{result.compress}"

end Vastitas.Test.ExactAffineModels
