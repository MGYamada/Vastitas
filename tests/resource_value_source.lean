import tests.common

namespace Vastitas.Test.ResourceValueSource

open Lean (Json toJson)
open System (FilePath)

def FUNCTIONS : String := r#"
resource fn choose(flag: Bool, n: Nat, delta: Int, token: Unit)
    returns (data: Owned<F64<RR>, 1> initialized [layout(0, 1, 1, 1, false)]) -> Bool {
    allocate data: F64<RR>[1];
    borrow output = write(data, layout(0, 1, 1, 1, false));
    if flag {
        fill(output, f64_bits(4607182418800017408));
    } else {
        fill(output, f64_bits(4611686018427387904));
    }
    release(output);
    let remainder: Nat = value { n - 123456789012345678901234567890 };
    let selected: Bool = value { if remainder == 0 { flag } else { false } };
    value { selected }
}
resource fn finish(input: Owned<F64<RR>, 1>, seed: Int) -> Int {
    drop(input);
    let next: Int = value { seed + 1 };
    value { next }
}
resource fn identity_unit(token: Unit) -> Unit { value { token } }
"#

def RECURSION : String := "resource fn leaf(n: Nat) -> Nat { value { n } }
resource fn ping(n: Nat) -> Nat {
    let m: Nat = call pong(n) -> ();
    value { m }
}
resource fn pong(n: Nat) -> Nat {
    let m: Nat = call leaf(n) -> ();
    value { m }
}
resource fn main() -> Int {
    let n: Nat = value { 1 };
    let m: Nat = call ping(n) -> ();
    value { 42 }
}"

/-- The wire of `examples/packages/storage/resource-values`.
`VastitasOracle.StageValidationRegression` runs it through the public LLVM
check and validates each stage of its entry against the storage calls. -/
def EXAMPLE : String := "examples/packages/storage/resource-values/Vastitas.toml"

def EXAMPLE_WIRE : String := "tests/fixtures/resource-values.wire.json"

def source (flag : Bool) : String := s!"{FUNCTIONS}
resource fn main() -> Int \{
    let flag: Bool = value \{ {flag} };
    let n: Nat = value \{ 123456789012345678901234567889 };
    let seed: Int = value \{ 40 };
    let token: Unit = value \{ () };
    let selected: Bool = call choose(flag, n, seed, token) -> (data);
    borrow input = read(data, layout(0, 1, 1, 1, false));
    if selected \{
        expect(input, 0, 0, f64_bits(4607182418800017408));
    } else \{
        expect(input, 0, 0, f64_bits(4611686018427387904));
    }
    release(input);
    let answer: Int = call finish(data, seed) -> ();
    let done: Unit = call identity_unit(token) -> ();
    value \{ answer + 1 }
}
"

def fixture (source : String) : IO Scratch := do
  let scratch ← Scratch.empty "resource value flow"
  discard <| scratch.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname = \"resource_values\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n"
  discard <| scratch.write "main.vast" source
  return scratch

def check (scratch : Scratch) : IO Output := do
  (← manifestCommand "check" (scratch.path / "Vastitas.toml")).output

def request (scratch : Scratch) : IO Json := do
  capturedWire (← manifestCommand "check" (scratch.path / "Vastitas.toml")) currentProtocol

def functions (raw : Json) : Json := raw["packages"][0]["modules"][0]["resource_functions"]

def rejected (source : String) (code : String) : IO Unit := do
  let output ← check (← fixture source)
  expect! !output.success, s!"accepted invalid source: {source}"
  discard <| expectCode output code

@[test] def parser_preserves_scalar_names_types_both_branches_and_old_literal_form : IO Unit := do
  let source :=
      (source
              false).replace "let answer: Int = call finish"
          "if true {} else {}\nlet answer: Int = call finish"
  let raw ← request (← fixture source)
  expect! raw["version"] == currentProtocol
  let functions := functions raw
  for (index, ty) in #["Bool", "Nat", "Int", "Unit"].enumerated do
    expect! functions[0]["parameters"][index]["kind"] == "value"
    expect! functions[0]["parameters"][index]["type"]["name"] == ty
  expect! functions[0]["body"][2]["kind"] == "branch_value"
  expect! functions[0]["body"][2]["condition"] == "flag"
  expect! (← functions[0]["body"][2]["yes"].items).size == 1
  expect! (← functions[0]["body"][2]["no"].items).size == 1
  let main := functions[3]
  expect! main["body"][0]["kind"] == "value"
  expect! main["body"][4]["kind"] == "call_value"
  expect! main["body"][4]["value"] == "selected"
  expect! main["body"][4]["callee"] == "choose"
  expect! main["body"][4]["arguments"] == json% ["flag", "n", "seed", "token"]
  expect! main["body"][4]["results"] == json% ["data"]
  expect! main["body"][8]["kind"] == "branch"
  expect! main["body"][8]["condition"] == true
  let span := main["body"][4]["span"]
  let line ← span["line"].nat
  let column ← span["column"].nat
  let start := (((source.pieces "\n").take (line - 1)).map (·.utf8ByteSize + 1)).sum + column - 1
  -- Byte offsets are global across the manifest and module inputs, whereas
  -- line/column remain local to this source file.
  let length := (← span["end"].nat) - (← span["start"].nat)
  expect! source.cut start (start + length) ==
      "let selected: Bool = call choose(flag, n, seed, token) -> (data);"

@[test] def discarded_legacy_pair_result_remains_valid_but_cannot_be_captured : IO Unit := do
  let source := "resource fn pair_result() -> Pair<Int> { value { pair(20, 22) } }
resource fn main() -> Int {
    call pair_result() -> ();
    value { 42 }
}"
  success (← check (← fixture source))
  rejected
      (source.replace "call pair_result() -> ();"
          "let result: Pair<Int> = call pair_result() -> ();") "E_RESOURCE_VALUE"

@[test] def scalar_fragments_preserve_cross_module_calls_and_capture_free_lambdas : IO Unit := do
  let main := "mod helpers;
use helpers::compute;
use helpers::natural;
resource fn main() -> Int {
    let initial: Nat = value { 123456789012345678901234567890 };
    let n: Nat = call natural(initial) -> ();
    let flag: Bool = value { false };
    let result: Int = call compute(n, flag) -> ();
    value { result }
}"
  let helpers := "fn increment(input: Int) -> Int { input + 1 }
pub resource fn natural(input: Nat) -> Nat {
    value { input - 123456789012345678901234567849 }
}
pub resource fn compute(n: Nat, flag: Bool) -> Int {
    let converted: Int = value { int(n) };
    if flag {
        let local: Int = value { increment(converted) };
    } else {
        let local: Int = value { converted };
    }
    value {
        let identity: Fn<Int, Int> = fn(x: Int) -> Int { x };
        identity(increment(converted))
    }
}"
  let scratch ← fixture main
  discard <| scratch.write "helpers.vast" helpers
  success (← check scratch)
  let raw ← request scratch
  let emitted ← kernel raw "check-entry"
  expect! emitted["ok"] == true, s!"{emitted.compress}"
  -- increment(int(123456789012345678901234567890 - 123456789012345678901234567849))
  expect! (← scratch.buildAndRun "Vastitas.toml") == exits 42
  for invalid in #[
    helpers.replace "pub resource fn" "resource fn",
    helpers.replace "increment(converted)" "missing(converted)",
    helpers.replace "fn(x: Int) -> Int { x }" "fn(x: Int) -> Int { converted }",
    helpers.replace "value { increment(converted) }" "value { true }"] do
    discard <| scratch.write "helpers.vast" invalid
    let output ← check scratch
    expect! !output.success, s!"accepted {invalid}"

/-- The number of parameters of the function `index` of the program, and the
arguments of its first call. -/
def fragment (program : Lowered) (index : Nat) : IO (Nat × (Array String)) := do
  let name := s!"vq_f{index}"
  let list := fun (line : String) => do
    let (_, rest) ← (line.splitOnce? s!"@{name}(").must
    let arguments := rest.cut 0 (← (rest.offset? ')').must)
    if arguments.isEmpty then return #[]
    (arguments.pieces ", ").mapM fun argument => return (← (argument.splitOnce? " ").must).2
  let parameters ← list (← (← program.functions)[index]?.must)
  return (parameters.size, (← list (← (program.calls name)[0]?.must)))

@[test] def scalar_calls_and_runtime_bool_branches_execute_with_owned_results : IO Unit := do
  for flag in #[false, true] do
    let scratch ← fixture (source flag)
    success (← check scratch)
    let raw ← request scratch
    let emittedSource ← lowered raw
    expect! emittedSource.count "vq_storage_allocate" == 1
    expect! emittedSource.count "vq_storage_fill" == 2
    expect! emittedSource.count "vq_storage_copy" == 0
    expect! (← scratch.buildAndRun "Vastitas.toml") == exits 42
  -- A demanded scalar result cannot report success after its actual callee
  -- has failed, even though that result's pure Core fragment is well typed.
  let failing :=
      (source
              false).replace "release(output);"
          "release(output);\nborrow inspect = read(data, layout(0, 1, 1, 1, false));\nexpect(inspect, 0, 0, f64_bits(0));\nrelease(inspect);"
  let run ← (← fixture failing).checkBuildAndRun "Vastitas.toml"
  expect! (run.status, run.stdout) == (1, "")
  expect! run.stderr.contains "E_NATIVE_EXPECT", run.stderr

@[test] def scalar_value_flow_rejects_captures_types_scope_leaks_and_untaken_errors : IO Unit := do
  let valid := source false
  for (from', to, code) in #[
    ("let seed: Int = value { 40 };", "let seed: Int = value { true };", "E_TYPE"),
    (
      "let selected: Bool = call choose",
      "let selected: Int = call choose",
      -- The later Bool branch is diagnosed first; the binding is also rejected.
      "E_RESOURCE_VALUE"
    ),
    ("choose(flag, n, seed, token)", "choose(seed, n, seed, token)", "E_RESOURCE_VALUE"),
    ("if selected {", "if seed {", "E_RESOURCE_VALUE"),
    ("value { answer + 1 }", "value { data }", "E_NAME"),
    ("let seed: Int = value { 40 };",
     "let seed: Int = value { let f: Fn<Int, Int> = fn(x: Int) -> Int { if flag { x } else { 0 } }; f(40) };",
     "E_CAPTURE"),
    ("if selected {", "if selected { let local: Int = value { 1 };", "E_NAME")] do
    let mut changed ← checkedReplace valid from' to
    if to.contains "let local" then
      changed := (← checkedReplace changed "value { answer + 1 }" "value { local }")
    rejected changed code
  -- The condition is false at run time; its true arm still needs independent
  -- scalar and resource acceptance, including an unused local pure fragment.
  rejected (valid.replace "if selected {" "if selected { let invalid: Int = value { true };")
      "E_TYPE"
  rejected (valid.replace "fill(output, f64_bits(4607182418800017408));" "") "E_RESOURCE_TYPE"
  rejected (valid.replace "let seed: Int" "let flag: Int") "E_DUPLICATE"

/-- Asserts that `source` is rejected and that its first diagnostic line is
`expected` (`CODE: message prefix`) at the first occurrence of `marker` in
`main.vast`, with no wire error and no manifest position. -/
def rejectedAt (source : String) (marker : String) (expected : String) : IO Unit := do
  let output ← check (← fixture source)
  let stderr ← expectCode output (← (expected.pieces ':')[0]?.must)
  let before := source.cut 0 (← (source.offset? marker).must)
  let line := before.count "\n" + 1
  let column := (← (before.pieces '\n').back?.must).characters.size + 1
  let first ← stderr.textLines[0]?.must
  expect! first.contains s!"main.vast:{line}:{column}: {expected}",
    s!"expected {expected} at {line}:{column}\n{stderr}"
  expect! !stderr.contains "E_PROTOCOL", stderr
  expect! !stderr.contains "Vastitas.toml:", stderr

/-- The wire carries ordinary and represented scalars, `Pair<Nat>` and
`Pair<Int>` in the scalar positions of a resource function. Another type
there is a diagnostic at the type (#702). It used to reach the kernel's
decoder and come back as `E_PROTOCOL` at the first character of the
manifest. -/
@[test] def scalar_positions_report_other_types_at_the_type : IO Unit := do
  let VALUE := "E_RESOURCE_VALUE: resource values require a scalar type"
  let RESULT := "E_TYPE: resource results require a scalar, Pair<Nat> or Pair<Int>"
  let PARAMETER := "E_TYPE: resource parameters require scalar values"
  for ty in #[
    "Fn<Int, Int>",
    "Fn<(Int, Bool), Fn<Int, Int>>",
    "Scheme",
    "CInfScheme",
    "Point<X, Base(QQ)>",
    "Morphism<X, Y>",
    "Pointed<Scheme, QQ>",
    "Object<Domain, Marker>",
    "Family<X>",
    "profile::Family<X, 2>"] do
    let binding :=
        s!"resource fn main() -> Int \{\n    let bound: {ty} = value \{ 1 };\n    value \{ 42 }\n}\n"
    rejectedAt binding ty VALUE
    let call :=
        s!"resource fn callee() -> Int \{ value \{ 1 } }\nresource fn main() -> Int \{\n    let bound: {ty} = call callee() -> ();\n    value \{ 42 }\n}\n"
    rejectedAt call ty VALUE
    let result :=
        s!"resource fn helper() -> {ty} \{\n    value \{ 1 }\n}\nfn main() -> Int \{ 42 }\n"
    rejectedAt result ty RESULT
  -- A type closer may touch the `=` of the binding.
  rejectedAt
      "resource fn main() -> Int {\n    let bound: Fn<Int, Int>= value { 1 };\n    value { 42 }\n}\n"
      "Fn<Int, Int>" VALUE
  -- A scalar name can begin an indexed path, in a parameter too.
  for ty in #["Nat::Family<X>", "Unit::Family<X>"] do
    let parameter :=
        s!"resource fn helper(x: {ty}) -> Int \{ value \{ 1 } }\nfn main() -> Int \{ 42 }\n"
    rejectedAt parameter ty PARAMETER
    let binding :=
        s!"resource fn main() -> Int \{\n    let bound: {ty} = value \{ 1 };\n    value \{ 42 }\n}\n"
    rejectedAt binding ty VALUE
  -- Every type that the decoder admits still checks through the kernel.
  for (ty, value) in #[
    ("Nat", "1"),
    ("Int", "1"),
    ("Bool", "true"),
    ("Unit", "()"),
    ("F32<RR>", "1.5"), ("F64<RR>", "-1.5"),
    ("F32<CC>", "complex(1.0, -0.0)"), ("F64<CC>", "complex(2.0, 1.5)"),
    ("Pair<Nat>", "let a: Nat = 1; let b: Nat = 2; pair(a, b)"),
    ("Pair<Int>", "pair(1, 2)")] do
    let result :=
        s!"resource fn helper() -> {ty} \{ value \{ {value} } }\nresource fn main() -> Int \{\n    call helper() -> ();\n    value \{ 42 }\n}\n"
    success (← check (← fixture result))
    let binding :=
        s!"resource fn main() -> Int \{\n    let bound: {ty} = value \{ {value} };\n    value \{ 42 }\n}\n"
    if ty.startsWith "Pair" then
      -- The kernel decides where a pair is valid: not in a binding.
      rejectedAt binding "let bound" VALUE
    else
      success (← check (← fixture binding))

@[test] def forged_value_wire_cannot_bypass_scalar_audits : IO Unit := do
  let raw ← request (← fixture (source false))
  let accepted ← kernel raw "check"
  expect! accepted["ok"] == true, s!"{accepted.compress}"
  let base := "/packages/0/modules/0/resource_functions"
  for (path, value, code) in #[
    ("/0/parameters/0/type", json% {"kind": "pair", "element": "Int"}, "E_RESOURCE_VALUE"),
    ("/0/parameters/0/type",
     json% {"kind": "function", "params": [], "return_type": {"kind": "named", "name": "Bool"}},
     "E_PROTOCOL"),
    ("/3/body/4/type", json% {"kind": "named", "name": "Int"}, "E_RESOURCE_VALUE"),
    -- The frontend sends no other type in a scalar position (#702); the
    -- decoder still refuses one in a binding, a call binding and a result.
    ("/3/body/0/type",
     json% {"kind": "function", "params": [], "return_type": {"kind": "named", "name": "Bool"}},
     "E_PROTOCOL"),
    ("/3/body/4/type", json% {"kind": "named", "name": "Scheme"}, "E_PROTOCOL"),
    ("/3/value_type",
     json% {"kind": "function", "params": [], "return_type": {"kind": "named", "name": "Int"}},
     "E_PROTOCOL"),
    ("/3/body/6/condition", json% "seed", "E_RESOURCE_VALUE"),
    ("/3/body/0/body/result",
     json% {"kind": "variable",
      "name": "data",
      "span": $((functions raw)[3]["body"][0]["body"]["result"]["span"])},
     "E_NAME"),
    ("/0/body/2/yes", json% [], "E_RESOURCE_TYPE")
  ] do
    let forged ← Place.of raw
    (← forged.pointer s!"{base}{path}").set value
    let response ← kernel (← forged.get) "check-entry"
    assertWireRejected response code
  for (path, key, value) in #[
    ("/3/body/0", "checked", json% true),
    ("/3/body/4", "target", json% 0),
    ("/3/body/6", "condition", json% false)] do
    let forged ← Place.of raw
    (← forged.pointer s!"{base}{path}")[key].set value
    let response ← kernel (← forged.get) "check-entry"
    expect! response["ok"] == false, s!"accepted {path}/{key}: {response.compress}"
    assertWireRejected response "E_PROTOCOL"
  let deep ← Place.of raw
  let expression ← Place.of (functions raw)[3]["body"][0]["body"]["result"]
  let span ← expression["span"].get
  let limits ← parseJson (← read "lean-kernel/compiler-limits.json")
  for _ in [0:(← limits["sourceNesting"].nat)] do
    expression.set
        (json% {"kind": "unary", "op": "!", "operand": $((← expression.get)), "span": $(span)})
  (← deep.pointer s!"{base}/3/body/0/body/result").set (← expression.get)
  let response ← kernel (← deep.get) "check-entry"
  assertWireRejected response "E_PROTOCOL"
  expect! (← response["diagnostics"][0]["message"].text).contains "IR nesting exceeds",
    s!"{response.compress}"
  expect! (response.get? "lean_source").isNone

-- #557: E_RESOURCE_RECURSION on the public CLI and v8 wire paths, not only in
-- the internal FunctionRegression fixture.
@[test] def public_resource_function_recursion_is_rejected_directly_mutually_and_unused : IO Unit := do
  success (← check (← fixture RECURSION))
  let mutual' ← checkedReplace RECURSION "call leaf(n)" "call ping(n)"
  let direct ← checkedReplace RECURSION "call pong(n)" "call ping(n)"
  -- An uncalled body is still audited.
  let unused :=
      s!"{RECURSION}\nresource fn unused(n: Nat) -> Nat \{\n    let m: Nat = call unused(n) -> ();\n    value \{ m }\n}"
  for source in #[mutual', direct, unused] do
    let output ← check (← fixture source)
    let error ← expectCode output "E_RESOURCE_RECURSION"
    expect! error.contains "resource functions cannot recurse", error
  let raw ← request (← fixture RECURSION)
  expect! raw["version"] == currentProtocol
  expect! (← kernel raw "check")["ok"] == true
  for (caller, callee) in #[("ping", "ping"), ("pong", "ping")] do
    let forged ← Place.of raw
    let call ← (← (← (← (← (← forged["packages"][0]["modules"][0]["resource_functions"].items).findM?
            (fun function => do
              return (← function["name"].get) == Json.str caller)).must)["body"].items).findM?
        (fun statement => do return (← statement["kind"].get) == Json.str "call_value")).must
    call["callee"].set (toJson callee)
    assertWireRejected (← kernel (← forged.get) "check-entry") "E_RESOURCE_RECURSION"

/-- A `value` block becomes a function of the scalar bindings that it names,
in binding order, and its call passes exactly those (#797). Every visible
scalar binding used to be a parameter of every fragment, so independent
constants grew the generated source quadratically. -/
@[test] def value_fragments_take_only_the_scalar_bindings_they_name : IO Unit := do
  let source := "resource fn main() -> Int {
    let a: Int = value { 1 };
    let b: Int = value { 2 };
    let unused: Int = value { 3 };
    let c: Int = value { if a == 1 { b } else { 0 } };
    let d: Int = value { let local: Int = b; local + a };
    value { c + d }
}
"
  let scratch ← fixture source
  let program ← lowered (← request scratch)
  let value := fun (index : Nat) => s!"%b0v{index}"
  -- The entry holds the three constants, so three blocks are functions.
  expect! (← program.functions).size == 4, program.ir
  expect! program.count "vastitas_int_decimal_v1" == 3 + 2
  -- The branch and the block name `a` and `b`, in binding order; the
  -- terminal block names `c` and `d`. `unused` is passed to nothing.
  expect! (← fragment program 0) == (2, #[value 0, value 1])
  expect! (← fragment program 1) == (2, #[value 0, value 1])
  expect! (← fragment program 2) == (2, #[value 3, value 4])
  expect! (← scratch.buildAndRun "Vastitas.toml") == exits 5
  -- Independent constants: none becomes a function with a parameter, and the
  -- module grows linearly. Quadratic growth would give 4 MB for 512 of them.
  let constants := fun (count : Nat) =>
    let body :=
        String.join ((Array.range count).map
            (fun i => s!"    let s{i}: Int = value \{ {i} };\n")).toList
    s!"resource fn main() -> Int \{\n{body}    value \{ 42 }\n}\n"
  let program ← lowered (← request (← fixture (constants 512)))
  expect! (← fragment program 0) == (0, #[])
  expect! (← program.functions).size == 1
  expect! program.ir.utf8ByteSize < 100000, s!"{program.ir.utf8ByteSize} bytes"
  success (← check (← fixture (constants 1600)))

@[test] def resource_values_calls_and_final_blocks_replay_in_their_owning_function : IO Unit := do
  let source := source true
  let wire ← request (← fixture source)
  let original ← kernel wire "check"
  expect! original["ok"] == true, s!"{original.compress}"
  for (written, changed) in #[
    ("seed + 1", "seed - 1"),
    ("let next: Int", "let next: Nat"),
    ("let next: Int", "let seed: Int"),
    ("value { next }", "value { seed }"),
    ("seed: Int = value { 40 }", "seed: Int = value { 41 }"),
    ("call choose(", "call finish("),
    ("call finish(data, seed)", "call finish(seed, data)"),
    ("token) -> (data)", "token) -> (seed)"),
    ("value { answer + 1 }", "value { answer + 2 }")] do
    let replacement := source.replaceFirst written changed
    expect! source != replacement
    expect! source.utf8ByteSize == replacement.utf8ByteSize
    let stale ← Place.of wire
    stale["root_source"]["text"].set (toJson replacement)
    for mode in #["check", "check-entry", "function-revision"] do
      let rejected ← kernel (← stale.get) mode
      assertWireRejected rejected "E_RESOURCE_SOURCE"
      let line ← rejected["diagnostics"][0]["span"]["line"].nat
      expect! (← replacement.textLines[line - 1]?.must).contains changed
  let source := source.replace "call finish(data, seed)" "call finish(data, seed,)"
  let genuine ← kernel (← request (← fixture source)) "check"
  expect! genuine["ok"] == true, s!"{genuine.compress}"

@[test] def changing_the_storage_entry_result_requires_new_checked_bytes : IO Unit := do
  let package ← examplePackage "physical storage result"
      "examples/packages/numerical/gemm-coefficients" #[]
  let source ← read "examples/packages/numerical/gemm-coefficients/main.vast"
  let changed := source.replace "value { 0 }" "value { 7 }"
  expect! source != changed
  let original ← package.captured "Vastitas.toml" currentProtocol
  let checked := fun (input : Json) mode => do
    kernelWithArgs input #[mode, "x86_64-unknown-linux-gnu", "e-p:64:64"]
  let before ← checked original "llvm-check"
  expect! before["ok"] == true, s!"{before.compress}"
  for physical in #[source.replace "main() -> Int" "main() -> Nat", changed] do
    expect! physical != source
    let stale ← Place.of original
    stale["root_source"]["text"].set (toJson physical)
    for mode in #["llvm-check", "llvm-build"] do
      let rejected ← checked (← stale.get) mode
      assertWireRejected rejected "E_RESOURCE_SOURCE"
      expect! (rejected.get? "llvm").isNone
  discard <| package.write "main.vast" changed
  let after ← checked (← package.captured "Vastitas.toml" currentProtocol) "llvm-check"
  expect! after["ok"] == true, s!"{after.compress}"
  let bytes ← before["llvm"]["ir"].text
  let result := fun (n : UInt8) => s!" = sub i32 {n}, 0 ; status {n}\n"
  expect! bytes.count (result 0) == 1
  expect! (← after["llvm"]["ir"].text) == bytes.replace (result 0) (result 7)

@[test] def resource_signatures_match_the_physical_parameters_and_return_ports : IO Unit := do
  let source :=
      (source
              true).replace "resource fn main()"
          "resource fn unused(input: Owned<F32<CC>, 0001> initialized [],) returns() -> Unit { drop(input); value { () } }\nresource fn main()"
  let wire ← request (← fixture source)
  let genuine ← kernel wire "check"
  expect! genuine["ok"] == true, s!"{genuine.compress}"
  for (written, changed) in #[
    ("main() -> Int", "main() -> Nat"),
    ("n: Nat, delta: Int", "n: Int, delta: Nat"),
    ("returns (data:", "returns (date:"),
    ("1> initialized [layout(0,", "1> initialized [layout(8,"),
    ("unused(input:", "unused(other:"),
    ("Owned<F32<CC>, 0001>", "Owned<F32<RR>, 0001>"),
    ("Owned<F32<CC>, 0001>", "Owned<F32<CC>, 0010>")] do
    let replacement := source.replaceFirst written changed
    expect! source != replacement
    expect! source.utf8ByteSize == replacement.utf8ByteSize
    let stale ← Place.of wire
    stale["root_source"]["text"].set (toJson replacement)
    for args in #[
      #["check"],
      #["check-entry"],
      #["function-revision"],
      #["llvm-check", "x86_64-unknown-linux-gnu", "e-p:64:64"],
      #["llvm-build", "x86_64-unknown-linux-gnu", "e-p:64:64"]] do
      let response ← kernelWithArgs (← stale.get) args
      assertWireRejected response "E_RESOURCE_SOURCE"
      let line ← response["diagnostics"][0]["span"]["line"].nat
      expect! (← replacement.textLines[line - 1]?.must).contains changed
      expect! (response.get? "llvm").isNone
  let misplaced ← Place.of wire
  let span :=
      misplaced["packages"][0]["modules"][0]["resource_functions"][0]["parameters"][0]["span"]
  span["end"].set (toJson ((← (← span["end"].get).nat) - 1))
  assertWireRejected (← kernel (← misplaced.get) "check") "E_RESOURCE_SOURCE"

@[test] def even_empty_resource_branches_replay_their_guard_and_position : IO Unit := do
  let text :=
      "resource fn main() -> Int {\n    let flag: Bool = value { true };\n    if flag { if true {} else {} } else {}\n    value { 0 }\n}\n"
  let wire ← request (← fixture text)
  expect! (← kernel wire "check")["ok"] == true
  for (written, changed) in #[("if flag", "if true"), ("if true", "if flag")] do
    let stale ← Place.of wire
    stale["root_source"]["text"].set (toJson (text.replaceFirst written changed))
    let response ← kernel (← stale.get) "check"
    assertWireRejected response "E_RESOURCE_SOURCE"
    expect! response["diagnostics"][0]["span"]["line"] == 3
  let omitted ← Place.of wire
  omitted["packages"][0]["modules"][0]["resource_functions"][0]["body"][1]["yes"].set (json% [])
  assertWireRejected (← kernel (← omitted.get) "check") "E_RESOURCE_SOURCE"

@[test] def resource_branch_lengths_include_trailing_source_statements_in_each_arm : IO Unit := do
  let text := "resource fn main() -> Int {
    let flag: Bool = value { true };
    if flag {
        if true { //AAA
        } else { //BBB
        }
        //CCC
    } else { //DDD
    }
    value { 0 }
}"
  let wire ← request (← fixture text)
  expect! (← kernel wire "check")["ok"] == true
  for (comment, guardLine) in #[("//AAA", 4), ("//BBB", 4), ("//CCC", 3), ("//DDD", 3)] do
    let stale ← Place.of wire
    stale["root_source"]["text"].set (toJson (text.replace comment "oops;"))
    for args in #[
      #["check"],
      #["check-entry"],
      #["function-revision"],
      #["llvm-check", "x86_64-unknown-linux-gnu", "e-p:64:64"],
      #["llvm-build", "x86_64-unknown-linux-gnu", "e-p:64:64"]] do
      let response ← kernelWithArgs (← stale.get) args
      assertWireRejected response "E_RESOURCE_SOURCE"
      expect! response["diagnostics"][0]["span"]["line"] == guardLine
      expect! (response.get? "llvm").isNone

@[test] def the_stage_validation_wire_fixture_is_current : IO Unit := do
  let request ← capturedWire (← manifestCommand "check" ((← root) / EXAMPLE)) currentProtocol
  -- The request names its files by package labels, so it holds no trace of
  -- the checkout's location (#1046).
  let text := s!"{request.indented}\n"
  expect! !text.contains (← root).toString
  let path := (← root) / EXAMPLE_WIRE
  if (← regenerateFixture "VASTITAS_UPDATE_EMIT_FIXTURES") then
    write path text
  expect! (← read path) == text,
    "regenerate with VASTITAS_UPDATE_EMIT_FIXTURES=1 lake test -- --file resource_value_source"

end Vastitas.Test.ResourceValueSource
