import tests.common

/-! Pair values cross the frontend, independently checked core and native runtime. -/
namespace Vastitas.Test.Pairs

open Lean (Json toJson)
open System (FilePath)

def PAIR_METHODS : String := "
fn choose(x, y) domain((Nat, Nat), (Nat, Int), (Int, Nat), (Int, Int));
fn choose(x: Nat, y: Nat) -> Pair<Nat> { pair(x, y) }
fn choose(x: Nat, y: Int) -> Pair<Int> { pair(int(x), y) }
fn choose(x: Int, y: Nat) -> Pair<Int> { pair(x, int(y)) }
fn choose(x: Int, y: Int) -> Pair<Int> { pair(x, y) }
"

def Scratch.new (source : String) : IO Scratch := do
  let scratch ← Scratch.empty "pairs"
  let path := scratch.path
  write (path / "main.vast") source
  write (path / "Vastitas.toml")
      "[package]\nedition = \"2026\"\nname='pairs'\nversion='0.1.0'\nroot='main.vast'\n"
  return scratch

/-- The compiler in `mode` in this directory, on the package when
`package` and on the flat program otherwise. -/
def compiler (s : Scratch) (mode : String) (package : Bool) : IO Command := do
  let mut command ← s.cli
  command := command.arg mode
  if package then
    command := command.args #["--manifest-path", "Vastitas.toml"]
  else
    command := command.arg "main.vast"
  return command

def request (source : String) : IO Json := do
  Test.request source "pairs.vast"

def backend (raw : Json) : IO Json := do
  kernel raw "check"

def rejects (raw : Json) (code : String) : IO Unit := do
  let result ← backend raw
  assertWireRejected result code

@[test] def pairs_preserve_values_arguments_results_branches_and_lambda_bodies : IO Unit := do
  let scratch ← Scratch.new (← read "examples/book/values/pairs.vast")
  for package in #[false, true] do
    success (← (← compiler scratch "check" package).output)
    success (← (← compiler scratch "build" package).args #["-o", "program"] |>.output)
    let output ← (Command.new (scratch.path / "program")).output
    expect! (← ran output) ==
        shows
            #[
              "reverse(pair(big, zero)) = (0, 123456789012345678901234567890)",
              "choose(false, pair(0, 0), pair(-7, 42)) = (-7, 42)",
              "offset(40) = 42"]
  let firstOrder ← Place.of (← request
      "fn reverse(p: Pair<Int>) -> Pair<Int> { pair(pair_second(p), pair_first(p)) }")
  expect! (← (flatModule firstOrder)["functions"][0]["return_type"].get) ==
      json% {"kind": "pair", "element": "Int"}
  expect! (← backend (← firstOrder.get))["ok"] == true

@[test] def pair_construction_infers_operands_without_conversion_or_expected_type_selection : IO Unit := do
  for (source, code) in #[
    ("fn f() -> Pair<Nat> { pair(1, 2) }", "E_TYPE"),
    ("fn f(n: Nat) -> Pair<Int> { pair(n, 2) }", "E_TYPE"),
    ("fn f() -> Pair<Int> { pair(true, false) }", "E_TYPE"),
    ("fn f() -> Pair<Int> { pair((), ()) }", "E_TYPE"),
    ("fn f() -> Pair<Int> { pair(pair(1, 2), pair(3, 4)) }", "E_TYPE"),
    ("fn f() -> Pair<Int> { let x = Affine(QQ, 1); pair(x, x) }", "E_TYPE"),
    ("fn f() -> Pair<Int> { pair(1) }", "E_ARITY"),
    ("fn f() -> Int { pair_first(1) }", "E_TYPE"),
    ("fn f() -> Int { pair_second(pair(1, 2), 3) }", "E_ARITY"),
    ("fn f(n: Nat) -> Pair<Int> { if true { pair(n, n) } else { pair(1, 2) } }", "E_TYPE"),
    ("fn f() -> Int { let p = fn() -> Pair<Int> { pair(1, 2) }; 0 }", "E_TYPE")] do
    let scratch ← Scratch.new source
    let output ← (← compiler scratch "check" false).output
    expect! !output.success, s!"accepted: {source}"
    let error := output.err
    assertFirstCode error code
    rejects (← request source) code

@[test] def pair_in_a_callable_signature_fails_at_the_source_type_and_on_forged_wire : IO Unit := do
  let scratch ← Scratch.new "fn f(p: Fn<Pair<Int>, Int>) -> Int { 0 }"
  for package in #[false, true] do
    let output ← (← compiler scratch "check" package).output
    let error ← expectCode output "E_TYPE"
    expect! error.contains "main.vast:1:9: E_TYPE", error
  -- The frontend no longer transmits this type. Test the kernel independently.
  let raw ← Place.of (← request "fn f(p: Fn<Int, Int>) -> Int { 0 }")
  expect! (← backend (← raw.get))["ok"] == true
  let param := (flatModule raw)["functions"][0]["params"][0]["ty"]["params"][0]
  expect! (← param.get) == json% {"kind": "named", "name": "Int"}
  param.set (json% {"kind": "pair", "element": "Int"})
  -- A pair decodes as data. The kernel rejects its use in the signature.
  rejects (← raw.get) "E_TYPE"

-- #868: `==` and `!=` between two pairs of one type are `E_OPERATOR`, and the
-- message names the pair type and the comparison of the components that takes
-- their place, in flat and in manifest mode.
@[test] def pair_equality_names_the_pair_type_and_the_component_comparison : IO Unit := do
  for (operator, element, join) in #[("==", "Int", "&&"), ("!=", "Nat", "||")] do
    let source :=
        s!"fn same(a: Pair<{element}>, b: Pair<{element}>) -> Bool \{ a {operator} b }\nfn main() -> Int \{ 0 }"
    let expected :=
        s!"`{operator}` does not compare two values of type Pair<{element}>; compare their components, as in `pair_first(a) {operator} pair_first(b) {join} pair_second(a) {operator} pair_second(b)`"
    let scratch ← Scratch.new source
    for package in #[false, true] do
      let output ← (← compiler scratch "check" package).output
      let message ← expectCode output "E_OPERATOR"
      expect! message.contains "main.vast:1:" && message.contains expected, message
  -- The program of the issue: a shown pair compared with the expected one.
  let scratch ← Scratch.new
      "fn main() -> StdIO<Int> { StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} {\n    let actual: Pair<Int> = log.show_or_exit(pair(33, 2));\n    let expected: Pair<Int> = pair(33, 2);\n    if actual == expected { 0 } else { 1 }\n}) }"
  let output ← (← compiler scratch "check" false).output
  let message ← expectCode output "E_OPERATOR"
  expect! message.contains "main.vast:4:8:" && message.contains "type Pair<Int>", message

@[test] def malformed_pair_types_and_dispatch_uses_are_rejected_independently : IO Unit := do
  for element in #["Bool", "Unit", "Number", "Scheme", "Pair<Int>", "__vastitas_l0"] do
    -- The decoder admits the elements `Nat` and `Int` alone.
    let raw ← Place.of (← request "fn f() -> Pair<Int> { pair(1, 2) }")
    (flatModule raw)["functions"][0]["return_type"]["element"].set (toJson element)
    let result ← backend (← raw.get)
    assertWireRejected result "E_PROTOCOL"
    expect! result["diagnostics"][0]["message"] == "Pair elements must be Nat or Int",
      s!"{element}: {result.compress}"
  let raw ← Place.of (← request "fn f() -> Pair<Int> { pair(1, 2) }")
  (flatModule raw)["functions"][0]["return_type"]["element"].set
      (json% {"kind": "named", "name": "Int"})
  rejects (← raw.get) "E_PROTOCOL"
  -- A pair in a dispatch domain or as a method result is the checker's
  -- `E_TYPE`; a selector's type is a named scalar for the decoder.
  for (field, code) in #[("domain", "E_TYPE"), ("selector", "E_PROTOCOL"), ("result", "E_TYPE")] do
    let raw ← Place.of (← request "fn f(x) domain((Int)); fn f(x: Int) -> Int { 0 }")
    let pair := json% {"kind": "pair", "element": "Int"}
    let module := flatModule raw
    match field with
    | "domain" => module["generics"][0]["domain"][0][0].set pair
    | "selector" => module["methods"][0]["params"][0]["ty"].set pair
    | _ => module["methods"][0]["return_type"].set pair
    rejects (← raw.get) code
  for source in #["fn f(p: Pair<Bool>) -> Int { 0 }", "fn f(p: Pair<Pair<Int>>) -> Int { 0 }"] do
    expect! !(← flatErrors source "pair.vast").isEmpty

@[test] def selected_pair_results_flow_to_projections_and_downstream_dispatch : IO Unit := do
  let caller := "
fn scalar(x) domain((Nat), (Int));
fn scalar(x: Nat) -> Int { int(x) }
fn scalar(x: Int) -> Int { x }
fn main() -> Int {
    let n: Nat = 20;
    let nn: Pair<Nat> = choose(n, n);
    let ni: Pair<Int> = choose(n, -7);
    let in_: Pair<Int> = choose(-7, n);
    let ii: Pair<Int> = choose(-7, 22);
    if scalar(pair_first(nn)) == 20 && pair_second(nn) == n &&
       pair_first(ni) == 20 && pair_second(ni) == -7 &&
       pair_first(in_) == -7 && pair_second(in_) == 20 &&
       pair_first(ii) == -7 && scalar(pair_second(ii)) == 22 { 42 } else { 0 }
}"
  -- Exercise the common lowering with and without function constructs.
  for extra in #[
    "",
    "fn unused() -> Int { let f = fn(x: Int) -> Int { pair_first(choose(x, x)) }; f(1) }"] do
    let source := s!"{PAIR_METHODS}\n{caller}\n{extra}"
    expect! (← backend (← request source))["ok"] == true
    let scratch ← Scratch.new source
    for package in #[false, true] do
      success (← (← compiler scratch "check" package).output)
      success (← (← compiler scratch "build" package).args #["-o", "program"] |>.output)
      let output ← (Command.new (scratch.path / "program")).output
      expect! (← ran output) == exits 42

@[test] def pair_results_do_not_change_selection_or_whole_body_audits : IO Unit := do
  let cases :=
      #[
        (s!"{PAIR_METHODS} fn bad(n: Nat) -> Pair<Nat> \{ choose(n, 2) }", "E_TYPE"),
        (s!"{PAIR_METHODS} fn bad() -> Pair<Nat> \{ choose(1, 2) }", "E_TYPE"),
        (s!"{PAIR_METHODS} fn choose(x: Number, y: Number) -> Pair<Int> \{ pair(x, y) }", "E_TYPE"),
        ("fn g(x) domain((Int)); fn g(x: Int) -> Pair<Int> { pair(x, x) } fn g(x: Any) -> Pair<Int> { pair(x, x) }",
         "E_TYPE"),
        ("fn g(x) domain((Int)); fn g(x: Int) -> Pair<Int> { pair(x, x) } fn g(x: Int) -> Int { x }",
         "E_DUPLICATE"),
        ("fn g(x) domain((Int), (Nat)); fn g(x: Int) -> Pair<Int> { pair(x, x) }",
         "E_DISPATCH_COVERAGE"),
        ("fn g(x, y) domain((Nat, Nat)); fn g(x: Nat, y: Number) -> Pair<Int> { pair(1, 2) } fn g(x: Number, y: Int) -> Int { 0 }",
         "E_DISPATCH_AMBIGUOUS")]
  for (source, expected) in cases do
    for extra in #["", "fn probe() -> Int { let f = fn(x: Int) -> Int { x }; f(0) }"] do
      let source := s!"{source}\n{extra}"
      let response ← backend (← request source)
      expect! response["ok"] == false, s!"{source}: {response.compress}"
      assertWireRejected response expected
      let scratch ← Scratch.new source
      for package in #[false, true] do
        let output ← (← compiler scratch "check" package).output
        expect! !output.success
        discard <| expectCode output expected
  -- A losing method may return a different type when its own body is valid.
  let valid :=
      "fn g(x) domain((Int)); fn g(x: Int) -> Pair<Int> { pair(x, x) } fn g(x: Number) -> Bool { true } fn main() -> Int { pair_first(g(42)) }"
  expect! (← backend (← request valid))["ok"] == true

end Vastitas.Test.Pairs
