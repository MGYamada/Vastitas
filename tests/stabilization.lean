import tests.common

/-! Regressions for the Stage 1 stabilization gate; acceptance and diagnostics
are tested at the actual CLI/wire boundary, including native branch results. -/
namespace Vastitas.Test.Stabilization

open Lean (Json toJson)
open System (FilePath)

@[test] def closed_integer_expression_typing_is_symmetric_without_conversion_or_folding : IO Unit := do
  for extra in #["", "fn unused() -> Int { let g = fn(x: Int) -> Int { x }; g(0) }"] do
    let program :=
        s!"fn left(n: Nat, c: Bool) -> Nat \{ let v = if c \{ 1 + 2 } else \{ n }; v } fn right(n: Nat, c: Bool) -> Nat \{ let v = if c \{ n } else \{ 1 + 2 }; v } fn main() -> Int \{ let n: Nat = 7; if (1 + 2) < n && n > (1 + 2) && (1 + 2) * n == n * (1 + 2) && left(n, true) == 3 && left(n, false) == n && right(n, true) == n && right(n, false) == 3 \{ 42 } else \{ -1 } } {extra}"
    native program #[] (exits 42) "constants.vast"
  discard <| reject "fn f(n: Nat) -> Nat { (-1 + 2) * n }" "E_TYPE" "negative.vast"
  discard <| reject "fn f(n: Nat, i: Int) -> Nat { (i + 2) * n }" "E_TYPE" "variable.vast"
  native "fn main() -> StdIO<Int> { StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let shown: Int = log.show_or_exit((1 - 2) * 3); 0 }) }" #[]
      (shows #["(1 - 2) * 3 = -3"]) "default.vast"

@[test] def else_if_limit_names_the_chain_and_accepts_the_documented_boundary : IO Unit := do
  let source := fun count =>
    s!"fn f(x: Int) -> Int \{ {((Array.range count).map (fun i => s!"if x == {i} \{ {i} }")).joined
        " else "} else \{ -1 } } fn main() -> Int \{ f(7) }"
  native (source 62) #[] (exits 7) "chain.vast"
  let message ← reject (source 63) "E_LIMIT" "chain.vast"
  expect! message.contains "`else if` chain" && message.contains "62", message

@[test] def reserved_control_names_and_missing_unpack_are_explained : IO Unit := do
  for word in #["while", "for", "loop", "mut"] do
    for source in #[
      s!"fn {word}() -> Int \{ 0 }",
      s!"fn f({word}: Int) -> Int \{ 0 }",
      s!"fn f() -> Int \{ let {word} = 0; 0 }"] do
      let error ← (← flatErrors source "names.vast")[0]?.must
      expect! error.code == "E_RESERVED"
      expect! error.message.contains "reserved"
      expect! error.rest.startsWith word
  let message ← reject "fn f(p: Pointed<Scheme, QQ>) -> Int { p as { scheme: X, point: x }; 0 }"
      "E_PARSE" "unpack.vast"
  expect! message.contains "unpack value as", message

@[test] def conversion_and_generative_identity_notes_are_specific : IO Unit := do
  for body in #[
    "let n: Nat = 1; n + 2",
    "let n: Nat = 1; let i: Int = n; i",
    "let n: Nat = 1; twice(n)"] do
    let message ← reject s!"fn twice(x: Int) -> Int \{ x * 2 } fn main() -> Int \{ {body} }"
        "E_TYPE" "conversion.vast"
    expect! message.contains "int(...)", message
  expect! !(← reject "fn f(i: Int) -> Nat { i }" "E_TYPE" "conversion.vast").contains "int(...)"
  for body in #[
    "let p = apply(id(Affine(QQ, 2)), origin(Affine(QQ, 2))); 0",
    "let p = apply(id(space()), origin(space())); 0",
    "let p = pack { scheme: Affine(QQ, 2), point: origin(Affine(QQ, 2)) }; 0"] do
    let message ← reject s!"fn space() -> Scheme \{ Affine(QQ, 2) } fn main() -> Int \{ {body} }"
        "E_ENDPOINT" "identity.vast"
    expect! message.contains "bind the object once", message
  let different ← reject
      "fn space() -> Scheme { Affine(QQ, 2) } fn main() -> Int { let p = apply(id(space()), origin(Affine(QQ, 2))); 0 }"
      "E_ENDPOINT" "identity.vast"
  expect! !different.contains "bind the object once"

@[test] def coverage_notes_identify_candidates_capabilities_and_contract_sources : IO Unit := do
  for (source, reason) in #[
    ("fn f(x) domain((Bool));\nfn f(x: Number) -> Int { 0 }", "selector mismatch"),
    ("fn f(x) domain((Bool));\nfn f(x: Any) requires (HasOrder) -> Int { 0 }",
     "key lacks HasOrder"),
    ("abstract type Logical; subtype Bool <: Logical;\nfn f(x) domain((Int));\nfn f(x: Logical) -> Int domain((Logical));\nfn f(x: Number) -> Int { 0 }",
     "because of this abstract method contract")] do
    let message ← reject source "E_DISPATCH_COVERAGE" "coverage.vast"
    expect! message.contains reason && message.contains "help: declare a method", message
    if reason.contains "contract" then
      expect! message.contains "coverage.vast:3:1: note:", message

@[test] def recursion_names_are_quoted_after_package_resolution_and_specialization : IO Unit := do
  let s ← Scratch.empty "cycle"
  discard <| s.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname='rec'\nversion='0.1.0'\nroot='main.vast'\n"
  discard <| s.write "main.vast" "fn a() -> Int { b() } fn b() -> Int { a() }"
  let output ← (← cli).args #["check", "--manifest-path"]
      |>.arg (s.path / "Vastitas.toml")
      |>.output
  expect! !output.success
  let message := output.err
  expect! message.contains "`rec::a` → `rec::b` → `rec::a`", message
  let message ← reject
      "fn call(f: Fn<Int, Int>, x: Int) -> Int { f(x) } fn spin(x: Int) -> Int { call(spin, x) }"
      "E_RECURSION" "cycle.vast"
  expect! message.contains "`spin` → `call` → `spin`", message

@[test] def unknown_wire_version_is_echoed_with_the_matching_binaries_message : IO Unit := do
  let response ← kernel (json% {"version": 999, "file": "unknown"}) "check"
  expect! response["version"] == 999
  assertWireRejected response "E_PROTOCOL"
  expect! response["diagnostics"][0]["message"] == otherProtocolMessage 999
  let raw ← request "fn main() -> Int { 42 }" "normal.vast"
  expect! (← kernel raw "check")["version"] == currentProtocol
  let output ← kernelBytes "check" "{\"version\":5,".toUTF8
  expect! !output.success
  let response ← parseBytes output.stdout
  expect! response["version"] == currentProtocol
  assertWireRejected response "E_PROTOCOL"

end Vastitas.Test.Stabilization
