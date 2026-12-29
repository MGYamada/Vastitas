import tests.common

/-! End-to-end tests require `lake -d lean-kernel build vastitas-kernel` first. -/
namespace Vastitas.Test.Compiler

open Lean (Json toJson)
open System (FilePath)

/-- The name of each test's source file; it has a space. -/
def FILE : String := "input file.vast"

def check (source : String) : IO Output := do
  Test.check source FILE

def reject (source : String) (code : String) : IO String := do
  Test.reject source code FILE

def native (source : String) (expected : Run) : IO Unit := do
  Test.native source #[] expected FILE

def request (source : String) : IO Json := do
  Test.request source "forged.vast"

/-- The functions of the flat unit's request. -/
def functions (request : Place) : Place := (flatModule request)["functions"]

@[test] def native_pointed_object_survives_return_unpack_and_dependent_call : IO Unit := do
  native (← read "examples/book/geometry/pointed.vast") (exits 0)

@[test] def native_smooth_objects_preserve_their_setting : IO Unit := do
  native (← read "examples/book/geometry/smooth.vast") (exits 0)

@[test] def native_arbitrary_precision_and_forward_calls : IO Unit := do
  native (← read "examples/book/values/arithmetic.vast")
      (shows #["value * 10 = 1234567890123456789012345678900"])

@[test] def native_nat_subtraction_and_unit : IO Unit := do
  native
      "fn empty() -> Unit {} fn main() -> StdIO<Int> { StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let u: Unit = empty(); let n: Nat = 2; let shown = log.show_or_exit(if n - 5 == 0 { -42 } else { 1 }); 0 }) }"
      (shows #["if n - 5 == 0 { -42 } else { 1 } = -42"])

@[test] def aliases_preserve_object_identity : IO Unit := do
  success
      (← check
          "fn main() -> Int { let X = Affine(QQ, 2); let Y = X; let p: Point<Y, Base(QQ)> = origin(X); let q = apply(id(Y), p); 0 }")

@[test] def equal_dimensions_do_not_identify_objects : IO Unit := do
  discard <| reject
      "fn main() -> Int { let X = Affine(QQ, 2); let Y = Affine(QQ, 2); let p: Point<Y, Base(QQ)> = origin(X); 0 }"
      "E_TYPE"

@[test] def mixed_settings_and_wrong_test_objects_are_rejected : IO Unit := do
  discard <| reject "fn main() -> Int { let X: Scheme = Affine(CInfReal, 2); 0 }" "E_TYPE"
  discard <| reject
      "fn main() -> Int { let X = Affine(QQ, 2); let S = Affine(QQ, 0); let p: Point<X, S> = origin(X); 0 }"
      "E_TYPE"
  discard <| reject
      "fn main() -> Int { let X = Affine(QQ, 2); let p: Point<X, Base(CInfReal)> = origin(X); 0 }"
      "E_BASE"

@[test] def dependent_arguments_are_substituted : IO Unit := do
  discard <| reject
      "fn keep(X: Scheme, p: Point<X, Base(QQ)>) -> Point<X, Base(QQ)> { p } fn main() -> Int { let A = Affine(QQ, 2); let B = Affine(QQ, 2); let p = keep(A, origin(B)); 0 }"
      "E_TYPE"
  success
      (← check
          "fn keep(X: Scheme, p: Point<X, Base(QQ)>) -> Point<X, Base(QQ)> { p } fn main() -> Int { let A = Affine(QQ, 2); let p: Point<A, Base(QQ)> = keep(A, origin(A)); 0 }")

@[test] def mismatched_morphism_endpoints_are_rejected : IO Unit := do
  discard <| reject
      "fn main() -> Int { let X = Affine(QQ, 2); let Y = Affine(QQ, 2); let f = compose(id(X), id(Y)); 0 }"
      "E_ENDPOINT"
  discard <| reject
      "fn main() -> Int { let X = Affine(QQ, 2); let Y = Affine(QQ, 2); let p = apply(id(X), origin(Y)); 0 }"
      "E_ENDPOINT"

@[test] def package_cannot_lie_about_its_point_or_base : IO Unit := do
  discard <| reject
      "fn make() -> Pointed<Scheme, QQ> { let X = Affine(QQ, 2); let Y = Affine(QQ, 2); pack { scheme: X, point: origin(Y) } }"
      "E_ENDPOINT"
  discard <| reject
      "fn make() -> Pointed<Scheme, CInfReal> { let X = Affine(QQ, 2); pack { scheme: X, point: origin(X) } }"
      "E_BASE"

@[test] def unsealed_local_point_cannot_escape_a_block : IO Unit := do
  discard <| reject "fn main() -> Int { let p = { let X = Affine(QQ, 2); origin(X) }; 0 }"
      "E_ESCAPE"

@[test] def independent_openings_do_not_share_a_nominal_identity : IO Unit := do
  discard <| reject
      "fn main() -> Int { let X = Affine(QQ, 2); let q = pack { scheme: X, point: origin(X) }; unpack q as { scheme: A, point: a }; unpack q as { scheme: B, point: b }; let p: Point<A, Base(QQ)> = b; 0 }"
      "E_TYPE"

@[test] def scalar_coercions_and_geometry_equality_are_rejected : IO Unit := do
  discard <| reject "fn main() -> Int { let n: Nat = 1; n }" "E_TYPE"
  discard <| reject "fn main() -> Int { let X = Affine(QQ, 1); if X == X { 1 } else { 0 } }"
      "E_OPERATOR"

@[test] def library_check_does_not_require_an_entrypoint_but_build_does : IO Unit := do
  let source := "fn f(x: Int) -> Int { x + 1 }"
  success (← check source)
  discard <| assertRejected (← request source) "E_MAIN"

@[test] def malformed_ir_version_type_binding_and_literal_are_rejected : IO Unit := do
  let original ← request "fn main() -> Int { 1 }"
  let value ← Place.of original
  value["version"].set (json% 1)
  discard <| assertRejected (← value.get) "E_PROTOCOL"
  let value ← Place.of original
  (functions value)[0]["return_type"].set (json% {"kind": "named", "name": "Bool"})
  discard <| assertRejected (← value.get) "E_MAIN"
  let value ← Place.of original
  (functions value)[0]["body"]["result"]["kind"].set (json% "boolean")
  (functions value)[0]["body"]["result"]["value"].set (json% true)
  discard <| assertRejected (← value.get) "E_TYPE"
  let value ← Place.of original
  let result := (functions value)[0]["body"]["result"]
  -- Replace the record so unknown leftover integer fields do not mask the
  -- intended semantic name/recursion diagnostics in these wire regressions.
  result.set (json% {"kind": "variable", "name": "forged", "span": $((← result["span"].get))})
  discard <| assertRejected (← value.get) "E_NAME"
  let value ← Place.of original
  (functions value)[0]["body"]["result"]["value"].set (json% "1); IO.println 99")
  discard <| assertRejected (← value.get) "E_LITERAL"
  let value ← Place.of original
  (functions value)[0]["body"]["result"]["kind"].set (json% "unsupported_operation")
  discard <| assertRejected (← value.get) "E_PROTOCOL"

@[test] def backend_checks_forged_endpoint_annotations_and_recursion : IO Unit := do
  let value ← Place.of (← request
      "fn main() -> Int { let X = Affine(QQ, 2); let Y = Affine(QQ, 2); let p: Point<X, Base(QQ)> = origin(X); 0 }")
  (functions value)[0]["body"]["statements"][2]["annotation"]["target"]["name"].set (json% "Y")
  discard <| assertRejected (← value.get) "E_TYPE"
  let value ← Place.of (← request "fn main() -> Int { 1 }")
  (functions value)[0]["body"]["result"].set
      (json% {"kind": "call",
       "callee": "main",
       "args": [],
       "span": {"start": 0, "end": 1, "line": 1, "column": 1}})
  discard <| assertRejected (← value.get) "E_RECURSION"

@[test] def object_branch_merges_preserve_only_a_shared_identity : IO Unit := do
  success
      (← check
          "fn main() -> Int { let X = Affine(QQ, 2); let Z = if true { X } else { X }; let p: Point<X, Base(QQ)> = origin(Z); 0 }")
  discard <| reject
      "fn main() -> Int { let X = Affine(QQ, 2); let Y = Affine(QQ, 2); let Z = if true { X } else { Y }; let p: Point<X, Base(QQ)> = origin(Z); 0 }"
      "E_TYPE"

@[test] def local_morphisms_cannot_escape_and_unpack_requires_a_package : IO Unit := do
  let message ← reject "fn main() -> Int { let f = { let X = Affine(QQ, 1); id(X) }; 0 }" "E_ESCAPE"
  expect! !message.contains "return its object and point together with pack"
  discard <| reject "fn main() -> Int { unpack 1 as { scheme: X, point: p }; 0 }" "E_TYPE"

@[test] def anonymous_outer_endpoints_remain_in_scope_for_nested_returns : IO Unit := do
  success
      (← check
          "fn main() -> Int { let p = origin(Affine(QQ, 2)); let q = { p }; let r = { q }; let f = id(Affine(CInfReal, 2)); let g = { f }; let h = { g }; 0 }")
  discard <| reject "fn main() -> Int { let p = { origin(Affine(QQ, 2)) }; 0 }" "E_ESCAPE"
  discard <| reject "fn main() -> Int { let f = { id(Affine(CInfReal, 2)) }; 0 }" "E_ESCAPE"

@[test] def native_base_objects_pack_and_unpack_in_both_settings : IO Unit := do
  native
      "fn main() -> Int { let X = Base(QQ); let Y = Base(CInfReal); let ordinary = pack { scheme: X, point: origin(X) }; let smooth = pack { scheme: Y, point: origin(Y) }; unpack ordinary as { scheme: A, point: a }; unpack smooth as { scheme: B, point: b }; let p: Point<A, Base(QQ)> = apply(id(A), a); let q: Point<B, Base(CInfReal)> = apply(id(B), b); if dim(A) == 0 && dim(B) == 0 { 42 } else { -1 } }"
      (exits 42)

@[test] def pair_literal_arguments_explain_independent_inference_without_changing_it : IO Unit := do
  let header := "fn first(p: Pair<Nat>) -> Nat { pair_first(p) } "
  let message ← reject s!"{header} fn main() -> Int \{ int(first(pair(0, 1))) }" "E_TYPE"
  expect! message.contains "expected Pair<Nat>, found Pair<Int>", message
  expect! message.contains "help: pair infers its operands independently", message
  expect! message.contains "let a: Nat = 0", message
  for value in #["pair(-1, 1)", "pair(x, x)"] do
    let message ← reject s!"{header} fn bad(x: Int) -> Nat \{ first({value}) }" "E_TYPE"
    expect! !message.contains "bind and annotate Nat operands first", message
  native s!"{header} fn main() -> Int \{ let a: Nat = 0; let b: Nat = 1; int(first(pair(a, b))) }"
      (exits 0)

@[test] def division_of_a_nat_by_an_integer_literal_names_the_divisor : IO Unit := do
  for expr in #["n / 2", "n - n / 2 * 2"] do
    let source := s!"fn half(n: Nat) -> Nat \{ {expr} }"
    let message ← reject source "E_TYPE"
    let column := (← (source.offset? "2").must) + 1
    expect! message.contains s!":1:{column}: note: help: `2` is an `Int` in a division" &&
        message.contains "let divisor: Nat = 2;", message
  for expr in #["n / -2", "int(n) / 2"] do
    let message ← reject s!"fn half(n: Nat) -> Nat \{ {expr} }" "E_TYPE"
    expect! !message.contains "let divisor", message
  native "fn half(n: Nat) -> Nat { let two: Nat = 2; n / two } fn main() -> Int { int(half(84)) }" (exits 42)

/-- A literal is an `Int` without an annotation. No conversion from `Int` to
`Nat` exists, so only the binding of a natural literal gets advice. -/
@[test] def a_binding_of_a_natural_literal_gets_advice_to_annotate_it : IO Unit := do
  let source := fun (binding : String) =>
    s!"fn next(n: Nat) -> Nat \{ n + 1 }\nfn main() -> Int \{\n    {binding}\n    int(next(k))\n}"
  let help := "help: annotate the binding: `let k: Nat = 10;`"
  for binding in #["let k = 10;", "let j = 3; let k = (0010);"] do
    let message ← reject (source binding) "E_TYPE"
    expect! message.contains "expected Nat, found Int", message
    expect! message.contains s!":3:{(← (binding.offset? "let k").must) + 5}: note: {help}", message
  -- A block, an operand and the body of a loop look the binding up as well.
  for body in #[
    "let k = 10; int(next({ k }))",
    "let n: Nat = 2; let k = 10; if n < k { 1 } else { 0 }",
    "let k = 10; let mut s: Nat = 0; for i in 0..3 { s = s + next(k); } int(s)"] do
    let source := s!"fn next(n: Nat) -> Nat \{ n + 1 } fn main() -> Int \{ {body} }"
    let message ← reject source "E_TYPE"
    expect! message.contains help, s!"{body}: {message}"
  for binding in #[
    "let k = -10;",
    "let k = 9 + 1;",
    "let k: Int = 10;",
    "let j = 10; let k = j;",
    "let mut k = 10;"] do
    let message ← reject (source binding) "E_TYPE"
    expect! message.contains "expected Nat, found Int" && !message.contains "help:",
      s!"{binding}: {message}"
  let parameter :=
      "fn next(n: Nat) -> Nat { n + 1 } fn main() -> Int { 0 } fn f(k: Int) -> Nat { next(k) }"
  expect! !(← reject parameter "E_TYPE").contains "help:"
  native (source "let k: Nat = 10;") (exits 11)

@[test] def conditional_literal_typing_is_symmetric_and_branch_order_is_preserved : IO Unit := do
  native
      "fn first(n: Nat, choice: Bool) -> Nat { let x = if choice { n } else { 1 }; x } fn second(n: Nat, choice: Bool) -> Nat { let x = if choice { 1 } else { n }; x } fn main() -> Int { if first(7, true) == 7 && first(7, false) == 1 && second(7, true) == 1 && second(7, false) == 7 { 42 } else { -1 } }"
      (exits 42)
  for branches in #["if true { -1 } else { n }", "if true { n } else { -1 }"] do
    discard <| reject s!"fn f(n: Nat) -> Nat \{ let result = {branches}; result }" "E_TYPE"
  success (← check "fn f(n: Nat) -> Nat { let result: Nat = if true { 1 } else { n }; result }")

@[test] def recursion_diagnostics_identify_the_cycle_not_its_caller : IO Unit := do
  let message ← reject "fn main() -> Int { a() }\nfn a() -> Int { b() }\nfn b() -> Int { a() }"
      "E_RECURSION"
  expect! message.contains "input file.vast:2:1:", message
  expect! (message.replace "`" "").contains "a → b → a", message
  expect! !message.contains "`main`", message
  let forged ← Place.of (← request
      "fn main() -> Int { a() }\nfn a() -> Int { b() }\nfn b() -> Int { 0 }")
  let result := (functions forged)[2]["body"]["result"]
  result.set (json% {"kind": "call", "callee": "a", "args": [], "span": $((← result["span"].get))})
  let response ← assertRejected (← forged.get) "E_RECURSION"
  let diagnostic := response["diagnostics"][0]
  expect! diagnostic["span"]["line"] == 2
  expect! diagnostic["span"]["column"] == 1
  -- The kernel names the functions of a flat unit by their path in its
  -- package, which the driver shows without the package.
  let message ← diagnostic["message"].text
  expect! message.contains "`legacy_flat::a` → `legacy_flat::b` → `legacy_flat::a`", message
  expect! !message.contains "main", message

@[test] def shared_and_repeated_dependencies_have_a_valid_native_order : IO Unit := do
  native
      "fn main() -> Int { left() + right() + left() } fn left() -> Int { leaf() } fn right() -> Int { leaf() } fn leaf() -> Int { 14 }"
      (exits 42)
  let forged ← Place.of (← request
      "fn main() -> Int { 0 }\nfn unused_a() -> Int { unused_b() }\nfn unused_b() -> Int { 1 }")
  let result := (functions forged)[2]["body"]["result"]
  result.set
      (json% {"kind": "call", "callee": "unused_a", "args": [], "span": $((← result["span"].get))})
  discard <| assertRejected (← forged.get) "E_RECURSION"

def checkCallGraphs (count : Nat) : IO Unit := do
  for (shared, reversed, lambda) in #[
    (false, false, false),
    (false, false, true),
    (false, true, true),
    (true, false, true)] do
    let mut source := ""
    for ordinal in [0:count] do
      let i := if reversed then count - 1 - ordinal else ordinal
      if i +
              1 == count then
        source := source ++ s!"fn f{i}(x: Int) -> Int \{ x }\n"
      else
        let callee := if shared then count - 1 else i + 1
        source := source ++ s!"fn f{i}(x: Int) -> Int \{ f{callee}(x) }\n"
    if lambda then
      source := source ++ "\nfn main() -> Int { let g = fn(x: Int) -> Int { x }; g(f0(42)) }\n"
    else
      source := source ++ "\nfn main() -> Int { f0(42) }\n"
    let output ← checkWireFile source "scale.vast"
    success output
    let response ← parseBytes output.stdout
    expect! response["version"] == currentProtocol
    expect! response["ok"] == true,
      s!"shared={shared}, reversed={reversed}, lambda={lambda}: {response.compress}"

@[test] def kernel_checks_call_graph_shapes : IO Unit := do
  checkCallGraphs 128

@[test ignore "mandatory isolated scale test in native CI"]
def kernel_checks_twenty_thousand_functions_within_the_watchdog : IO Unit := do
  checkCallGraphs 20000

@[test] def native_long_straight_line_blocks_match_checker_limits : IO Unit := do
  let source := beyondTheBlockSlots
  success (← check source)
  let scratch ← Scratch.empty "block slot limit"
  let input ← scratch.write FILE source
  let diagnostic ← refusedBuild ((← cli).arg "build" |>.arg input) (scratch.path / "program")
      "E_LIMIT"
  expect! diagnostic.contains "4096 SSA slots per block"

def unpackBudgetSource (extraLet : Bool) : String := Id.run do
  let mut source :=
      "fn main() -> Int {\nlet X = Affine(QQ, 2);\nlet package = pack { scheme: X, point: origin(X) };\n"
  -- 2 setup lets + 1,364 unpack expansions * 3 + 2 padding lets = 4,096.
  for i in [0:1364] do
    source := source ++ s!"unpack package as \{ scheme: X{i}, point: p{i} };\n"
  source := source ++ "let first = 1;\nlet second = 2;\n"
  if extraLet then
    source := source ++ "let excess = 0;\n"
  source := source ++ "if dim(X1363) == 2 { second } else { first }\n}"
  return source

@[test] def native_unpack_expansion_at_the_generated_let_budget : IO Unit := do
  let source := unpackBudgetSource false
  success (← check source)
  native source (exits 2)

@[test] def generated_let_budget_is_shared_by_check_and_build : IO Unit := do
  let source := unpackBudgetSource true
  let message ← reject source "E_LIMIT"
  expect! message.contains "4096", message
  let scratch ← Scratch.empty "compiler"
  let output := scratch.path / "previous output"
  write output "previous artifact"
  let result ← (← cli).arg "build"
      |>.arg (← scratch.write FILE source)
      |>.arg "-o"
      |>.arg output
      |>.output
  expect! result.code == some 1
  let message := result.err
  expect! message.contains ": E_LIMIT: ", message
  expect! message.contains "4096", message
  expect! (← read output) == "previous artifact"

@[test] def argument_fuel_errors_report_the_library_call_site : IO Unit := do
  let scratch ← Scratch.empty "compiler"
  let source ← scratch.write FILE "fn main() -> Int { 0 }"
  let library := scratch.path / "many arguments.vast"
  let mut body := "fn target() -> Int { 0 }\nfn helper() -> Int {\n"
  -- Statements and arguments share the fuel budget. Exhaust it immediately
  -- before checking an empty argument list; many nonempty arguments instead
  -- fail inside the last argument's expression, which already has its span.
  for i in [0:4092] do
    body := body ++ s!"    let x{i} = 0;\n"
  body := body ++ "    target()\n}"
  write library body
  let result ← (← cli).arg "check" |>.arg source |>.arg "--lib" |>.arg library |>.output
  expect! result.code == some 1
  let message := result.err
  expect! message.contains s!"{library}:4095:5: E_LIMIT:", message
  expect! message.contains "too many function arguments", message
  expect! !message.contains s!"{source}:1:1:"

@[test] def failed_compilation_preserves_existing_output : IO Unit := do
  let scratch ← Scratch.empty "compiler"
  let file ← scratch.write FILE "fn main() -> Int { true }"
  let output := scratch.path / "existing"
  IO.FS.writeBinFile output "previous artifact".toUTF8
  let result ← (← cli).arg "build" |>.arg file |>.arg "-o" |>.arg output |>.output
  expect! !result.success
  expect! (← IO.FS.readBinFile output) == "previous artifact".toUTF8

@[test] def backend_is_required_and_failure_has_no_frontend_fallback : IO Unit := do
  let scratch ← Scratch.empty "compiler"
  let result ← (← cli).arg "check"
      |>.arg (← scratch.write FILE "fn main() -> Int { 1 }")
      |>.env "VASTITAS_KERNEL" (scratch.path / "missing-kernel")
      |>.output
  expect! !result.success
  discard <| expectCode result "E_BACKEND"

@[test] def excessive_source_nesting_is_a_diagnostic_not_a_process_abort : IO Unit := do
  let source := s!"fn main() -> Int \{ {"(".times 512}1{")".times 512} }"
  let result ← check source
  expect! result.code == some 1
  discard <| expectCode result "E_LIMIT"

@[test] def native_toolchain_failure_preserves_existing_output : IO Unit := do
  let scratch ← Scratch.empty "compiler"
  let source ← scratch.write FILE "fn main() -> Int { 42 }"
  let output := scratch.path / "existing"
  IO.FS.writeBinFile output "previous artifact".toUTF8
  let linker := scratch.path / "cc"
  write linker "#!/bin/sh\necho 'test toolchain failure' >&2\nexit 12\n"
  chmod linker "755"
  let result ← (← cli).arg "build"
      |>.arg source
      |>.arg "-o"
      |>.arg output
      |>.env "PATH" (← searchPath scratch.path)
      |>.output
  expect! !result.success
  discard <| expectCode result "E_BUILD"
  expect! (← IO.FS.readBinFile output) == "previous artifact".toUTF8

end Vastitas.Test.Compiler
