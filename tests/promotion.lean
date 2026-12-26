import tests.common

/-! Actual stdlib sources through flat and package inputs, including raw-IR tampering. -/
namespace Vastitas.Test.Promotion

open Lean (Json toJson)
open System (FilePath)

def VALUES : String := "
fn main() -> Int {
    let n: Nat = 123456789012345678901234567890;
    let z: Nat = 0;
    let nn: Pair<Nat> = promote(n, z);
    let ni: Pair<Int> = promote(n, -7);
    let in_: Pair<Int> = promote(-7, n);
    let ii: Pair<Int> = promote(-7, -2);
    let again: Pair<Int> = promote(pair_first(ni), pair_second(ni));
    let identity: Pair<Nat> = promote(pair_first(nn), pair_second(nn));
    if pair_first(nn) == n && pair_second(nn) == z &&
       pair_first(ni) == int(n) && pair_second(ni) == -7 &&
       pair_first(in_) == -7 && pair_second(in_) == int(n) &&
       pair_first(ii) == -7 && pair_second(ii) == -2 &&
       pair_first(again) == pair_first(ni) && pair_second(again) == pair_second(ni) &&
       pair_first(identity) == n && pair_second(identity) == z { 42 } else { -1 }
}"

def Scratch.new (source : String) : IO Scratch := do
  prepareStdlibPackage
  let scratch ← Scratch.empty "promotion"
  let path := scratch.path
  write (path / "flat.vast") source
  write (path / "main.vast") s!"use std::arithmetic::generic::promote;\n{source}"
  write (path / "Vastitas.toml")
      s!"[package]\nedition = \"2026\"\nname='promotion_app'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\nstd=\{path={(Json.str
          ((← root) / "stdlib").toString).compress}}\n"
  return scratch

/-- The compiler in `mode` in this directory, on the package when
`package` and on the flat program otherwise. -/
def compiler (s : Scratch) (mode : String) (package : Bool) : IO Command := do
  let mut command ← s.cli
  command := command.arg mode
  if package then
    command := command.args #["--manifest-path", "Vastitas.toml"]
  else
    command := command.arg "flat.vast"
    for file in #["int", "nat", "generic"] do
      command := command.arg "--lib" |>.arg ((← root) / s!"stdlib/src/arithmetic/{file}.vast")
  return command

def raw (s : Scratch) (package : Bool) : IO Json := do
  let script := s.path / "capture"
  let capture := s.path / "request.json"
  write script "#!/bin/sh\ncat > \"$CAPTURE\"\nexec \"$REAL_KERNEL\" \"$@\" < \"$CAPTURE\"\n"
  chmod script "755"
  success
      (← (← compiler s "check" package).env "VASTITAS_KERNEL" script
          |>.env "REAL_KERNEL" (← kernelPath)
          |>.env "CAPTURE" capture
          |>.output)
  parseBytes (← IO.FS.readBinFile capture)

def checkRaw (raw : Json) : IO Json := do
  kernel raw "check"

def flatEditedRequest (source : String) (edit : Option (String × String)) : IO Json := do
  let scratch ← Scratch.empty "promotion request"
  discard <| scratch.write "promotion-contract.vast" source
  let mut command ← scratch.cli
  command := command.args #["check", "promotion-contract.vast"]
  for name in #["int", "nat", "generic"] do
    let relative := s!"arithmetic/{name}.vast"
    let mut text ← read ((← root) / "stdlib/src" / relative)
    if name == "generic" then
      if let some (before, after) := edit then
        expect! text.count before == 1
        text := text.replace before after
    discard <| scratch.write relative text
    command := command.arg "--lib" |>.arg relative
  capturedWire command currentProtocol

/-- The request that `vastitas check` sends for `source` as the flat input
`promotion-contract.vast`, with the three stdlib arithmetic files as `--lib`
inputs: the one package of a flat unit. Its declarations are in
`common::flat_module`. -/
def flatRequest (source : String) : IO Json := do
  flatEditedRequest source none

def rejects (raw : Json) (code : String) : IO Unit := do
  let result ← checkRaw raw
  assertWireRejected result code

@[test] def promotion_values_types_reversal_and_idempotence_execute_in_both_modes : IO Unit := do
  let scratch ← Scratch.new VALUES
  for package in #[false, true] do
    success (← (← compiler scratch "check" package).output)
    success (← (← compiler scratch "build" package).args #["-o", "program"] |>.output)
    let output ← (Command.new (scratch.path / "program")).output
    expect! (← ran output) == exits 42
  success
      (← (Command.new "python3").arg ((← root) / "scripts/build_stdlib_package.py")
          |>.arg "--check"
          |>.output)

def methods (raw : Place) : IO Place := do
  raw.pointer "/packages/0/modules/0/methods"

@[test] def stdlib_rules_are_independently_checked_and_result_expectations_do_not_select : IO Unit := do
  let scratch ← Scratch.new VALUES
  -- The flat unit is the root module of the one package of its request.
  let raw ← raw scratch false
  let declared ← (← (← methods (← Place.of raw)).get).items
  let indices := (declared.enumerated.filter fun (_, (m : Json)) => m["name"] == "promote").map (·.1)
  expect! indices.size == 4
  for (index, element) in indices.zip #["Nat", "Int", "Int", "Int"] do
    expect! (← (← methods (← Place.of raw))[index]["return_type"].get) ==
        json% {"kind": "pair", "element": $(element)}
  let reordered ← Place.of raw
  (← methods reordered).reverse
  expect! (← checkRaw (← reordered.get))["ok"] == true
  let missing ← Place.of raw
  discard <| (← methods missing).remove (← indices[1]?.must)
  rejects (← missing.get) "E_DISPATCH_COVERAGE"
  let wrong ← Place.of raw
  let second ← indices[1]?.must
  (← methods wrong)[second]["return_type"]["element"].set (json% "Nat")
  rejects (← wrong.get) "E_TYPE"
  for (source, code) in #[
    ("fn bad(n: Nat) -> Pair<Nat> { promote(n, -1) }", "E_TYPE"),
    ("fn bad() -> Pair<Nat> { promote(1, 2) }", "E_TYPE"),
    ("fn bad() -> Int { pair_first(promote(true, false)) }", "E_DISPATCH_DOMAIN")] do
    let scratch ← Scratch.new source
    for package in #[false, true] do
      let output ← (← compiler scratch "check" package).output
      expect! !output.success
      let message := output.err
      assertFirstCode message code

@[test] def package_promote_owner_is_exact_and_imports_only_grant_calls : IO Unit := do
  let scratch ← Scratch.new VALUES
  let raw ← raw scratch true
  let packages ← raw["packages"].items
  let stdIndex ← (packages.findIdx? (fun (p : Json) => p["name"] == "vastitas_std")).must
  let appIndex ← (packages.findIdx? (fun (p : Json) => p["name"] == "promotion_app")).must
  let genericIndex ← ((← (← packages[stdIndex]?.must)["modules"].items).findIdx?
      (fun (m : Json) => m["path"] == json% ["arithmetic", "generic"])).must
  let method := raw["packages"][stdIndex]["modules"][genericIndex]["methods"][0]
  for path in #[#["arithmetic", "generic", "child"], #["arithmetic", "sibling"]] do
    let altered ← Place.of raw
    let method ← Place.of method
    method["name"].set (json% "package::arithmetic::generic::promote")
    altered["packages"][stdIndex]["modules"].push
        (json% {"path": $(path),
         "public": true,
         "span": {"start": 0, "end": 0, "line": 1, "column": 1},
         "imports": [],
         "functions": [],
         "generics": [],
         "methods": [$((← method.get))]})
    rejects (← altered.get) "E_OWNER"
  let external ← Place.of raw
  let method ← Place.of method
  method["name"].set (json% "std::arithmetic::generic::promote")
  external["packages"][appIndex]["modules"][0]["methods"].set (json% [$((← method.get))])
  rejects (← external.get) "E_OWNER"
  write (scratch.path / "main.vast")
      "fn std::arithmetic::generic::promote(x: Int, y: Int) -> Pair<Int> { pair(x, y) }"
  let output ← (← compiler scratch "check" true).output
  expect! !output.success
  discard <| expectCode output "E_OWNER"

@[test] def aliases_reexports_and_reordered_imports_keep_the_same_family : IO Unit := do
  let scratch ← Scratch.new VALUES
  write (scratch.path / "main.vast")
      s!"pub mod facade \{ pub use std::arithmetic::generic::promote as convert; }\nuse facade::convert as promote;\nuse std::arithmetic::generic as arithmetic;\nfn repeated(n: Nat) -> Pair<Int> \{ arithmetic::promote(pair_first(promote(n, n)), -7) }\n{VALUES}"
  success (← (← compiler scratch "check" true).output)
  let raw ← Place.of (← raw scratch true)
  raw["packages"].reverse
  for package in ← raw["packages"].items do
    package["modules"].reverse
    for module in ← package["modules"].items do
      module["imports"].reverse
      module["methods"].reverse
  expect! (← checkRaw (← raw.get))["ok"] == true

@[test] def promotion_families_in_distinct_package_versions_stay_distinct : IO Unit := do
  let scratch ← Scratch.new VALUES
  let stdlib := (← root) / "stdlib"
  let manifest ← read (stdlib / "Vastitas.toml")
  let app ← read (scratch.path / "Vastitas.toml")
  discard <| scratch.write "Vastitas.toml" (app ++ "other={path='other'}\n")
  let other := scratch.path / "other"
  IO.FS.createDirAll (other / "target")
  symlink (stdlib / "src") (other / "src")
  success
      (← (Command.new "cp").arg "-R"
          |>.arg (stdlib / "target/package")
          |>.arg (other / "target")
          |>.output)
  -- A package's identity is its name and version (#1046): the copy with the
  -- same version is the same package from another manifest.
  write (other / "Vastitas.toml") manifest
  let output ← (← compiler scratch "check" true).output
  let error ← expectCode output "E_DUPLICATE"
  expect! error.contains "package vastitas_std 0.1.0 is also loaded from", error
  for version in #["0.2.0", "1.0.0-beta.1"] do
    write (other / "Vastitas.toml") (manifest.replace "0.1.0" version)
    let wire ← raw scratch true
    let packages :=
        (← wire["packages"].items).filter (fun (p : Json) => p["name"] == "vastitas_std")
    expect! packages.size == 2
    expect! (← packages[0]?.must)["source"] != (← packages[1]?.must)["source"]
    expect! packages.any (fun (p : Json) => p["source"] == s!"vastitas_std@{version}/Vastitas.toml")
    -- Both families are checked even though only one is called.
    expect! (← checkRaw wire)["ok"] == true

@[test] def source_children_and_siblings_cannot_extend_the_promote_owner : IO Unit := do
  let scratch ← Scratch.new ""
  let definitions := ((← #["int", "nat", "generic"].mapM (fun name => do
                    read ((← root) / s!"stdlib/src/arithmetic/{name}.vast"))).joined "\n").replace "\nfn promote" "\npub fn promote"
  let body := "(x: Int, y: Int) -> Pair<Int> { pair(x, y) }"
  for (inside, outside) in #[
    (s!"pub mod child \{ fn super::promote{body} }", ""),
    ("", s!"pub mod sibling \{ fn super::generic::promote{body} }")] do
    write (scratch.path / "main.vast")
        s!"pub mod arithmetic \{ pub mod generic \{ {definitions} {inside} } {outside} }"
    let output ← (← compiler scratch "check" true).output
    expect! !output.success
    discard <| expectCode output "E_OWNER"

@[test] def mixed_arithmetic_delegates_to_homogeneous_kernels_in_both_modes : IO Unit := do
  let source := "fn main() -> Int {
        let n: Nat = 20; let m: Nat = 22; let z: Nat = 0;
        let big: Nat = 123456789012345678901234567890;
        let nn: Nat = self::add(n, m); let nm: Nat = maximum(n, m);
        if nn == 42 && nm == m && self::add(n, 22) == 42 && self::add(22, n) == 42 &&
           maximum(n, 22) == 22 && maximum(22, n) == 22 &&
           self::add(n, -7) == 13 && self::add(-7, n) == 13 &&
           maximum(n, -7) == 20 && maximum(-7, n) == 20 &&
           self::add(-7, -2) == -9 && maximum(-7, -2) == -2 &&
           self::add(big, -1) == 123456789012345678901234567889 &&
           maximum(-1, big) == int(big) && self::add(z, 0) == 0 && maximum(z, -1) == 0
        { 42 } else { -1 }
    }"
  let scratch ← Scratch.new source
  write (scratch.path / "main.vast")
      s!"use std::arithmetic::generic::add as promoted_add; use std::arithmetic::generic::maximum;\n{source.replace
          "self::add" "promoted_add"}"
  expect! (← checkRaw (← flatRequest source))["ok"] == true
  for package in #[false, true] do
    success (← (← compiler scratch "check" package).output)
    success (← (← compiler scratch "build" package).args #["-o", "program"] |>.output)
    let output ← (Command.new (scratch.path / "program")).output
    expect! (← ran output) == exits 42

@[test] def promotion_does_not_hide_specialized_cycles_or_bad_applicable_bodies : IO Unit := do
  let declarations :=
      #[
        ("fn cycle(x, y) domain((Nat, Nat), (Nat, Int), (Int, Nat), (Int, Int)); fn cycle(x: Number, y: Number) -> Int { let p = promote(x, y); cycle(pair_first(p), pair_second(p)) }",
         "E_RECURSION"),
        ("fn cycle(x, y) domain((Nat, Int), (Int, Int)); fn cycle(x: Nat, y: Int) -> Int { let p = promote(x, y); cycle(pair_first(p), pair_second(p)) } fn cycle(x: Int, y: Int) -> Int { cycle(x, y) }",
         "E_RECURSION"),
        ("fn helper(x: Int, y: Int) -> Int { cycle(x, y) } fn cycle(x, y) domain((Int, Int)); fn cycle(x: Int, y: Int) -> Int { helper(x, y) }",
         "E_RECURSION"),
        ("fn add(x: Number, y: Number) -> Int { let p = promote(x, y); pair_first(p) }", "E_TYPE"),
        ("fn add(x: Any, y: Any) -> Int { let p = promote(x, y); pair_first(p) }", "E_TYPE"),
        ("fn bad(n: Nat) -> Int { n + 1 }", "E_TYPE")]
  for (source, code) in declarations do
    -- Higher-order presence must not disable unused-instance auditing.
    for extra in #["", "fn unused() -> Int { let f = fn(x: Int) -> Int { x }; f(0) }"] do
      let source := s!"{source}\n{extra}"
      rejects (← flatRequest source) code
      let scratch ← Scratch.new source
      let output ← (← compiler scratch "check" false).output
      expect! !output.success
      discard <| expectCode output code

@[test] def missing_homogeneous_delegation_is_an_error : IO Unit := do
  let base ← flatRequest "fn main() -> Int { 0 }"
  let raw ← Place.of base
  (flatModule raw)["methods"].retain (fun (m : Json) =>
        !(m["name"] == "add" && m["params"][0]["ty"]["name"] == "Int" && m["params"][1]["ty"]["name"] == "Int"))
  rejects (← raw.get) "E_DISPATCH_COVERAGE"
  let raw ← Place.of base
  let add ← (← (← (flatModule raw)["generics"].items).findM?
      (fun g => do return (← g["name"].get) == Json.str "add")).must
  add["domain"].retain
      (fun (key : Json) =>
        key != json% [{"kind": "named", "name": "Int"}, {"kind": "named", "name": "Int"}])
  rejects (← raw.get) "E_DISPATCH_DOMAIN"
  let raw ← Place.of base
  (flatModule raw)["functions"].retain (fun (f : Json) => f["name"] != "int_add")
  rejects (← raw.get) "E_NAME"

/-- The frontend's request for the stdlib arithmetic sources, an empty input
file with the three arithmetic libraries, is the proof fixture
`promotion.json`, from which `VastitasPromotion.IndexedFixture` reflects
the Core of the oracle's promotion theorems.
`VASTITAS_UPDATE_PROMOTION_FIXTURE=1` rewrites it. -/
@[test] def stdlib_ir_matches_proof_fixture : IO Unit := do
  for (name, source) in #[
    ("promotion.json", ""),
    ("promotion-entry.json", "fn main() -> Int { self::add(20, 22) }\n")] do
    let actual ← flatRequest source
    let path := (← root) / "tests/fixtures" / name
    if (← regenerateFixture "VASTITAS_UPDATE_PROMOTION_FIXTURE") then
      write path (actual.compress ++ "\n")
    let expected ← parseBytes (← IO.FS.readBinFile path)
    expect! actual == expected, s!"stdlib frontend request differs from {name}"
    expect! (← checkRaw expected)["ok"] == true

/-- Replacing one declaration with another of the same byte length keeps the
other declarations' global positions. The Lean regression applies these
small deltas to the canonical request and evaluates the resulting Core. -/
@[test] def promotion_policy_mutations_are_real_frontend_requests : IO Unit := do
  let canonical ← flatRequest ""
  let mut cases := #[]
  for (index, before, after) in #[
    (1, "pair(int(left), right)", "pair(000000000, 00000)"),
    (0,
     "fn promote(left: Nat, right: Nat) -> Pair<Nat> {\n    pair(left, right)",
     "fn promote(lo: Nat, hi: Nat) -> Pair<Int> {\n    pair(int(lo), int(hi))")] do
    expect! before.utf8ByteSize == after.utf8ByteSize
    let actual ← flatEditedRequest "" (some (before, after))
    let method := actual["packages"][0]["modules"][0]["methods"][index]
    let replay ← Place.of canonical
    (flatModule replay)["methods"][index].set method
    let files := replay["root_source"]["files"]
    let generic ← (← (← files.items).findM?
        (fun file => do return (← file["path"].get) == Json.str "arithmetic/generic.vast")).must
    generic["text"].set (toJson ((← (← generic["text"].get).text).replace before after))
    expect! (← replay.get) == actual
    expect! (← checkRaw actual)["ok"] == true
    cases :=
        cases.push
            (json% {"index": $(index), "before": $(before), "after": $(after), "method": $(method)})
  let path := (← root) / "tests/fixtures/promotion-policy.json"
  if (← regenerateFixture "VASTITAS_UPDATE_PROMOTION_FIXTURE") then
    write path ((toJson cases).indented ++ "\n")
  let stored ← parseBytes (← IO.FS.readBinFile path)
  expect! toJson cases == stored

end Vastitas.Test.Promotion
