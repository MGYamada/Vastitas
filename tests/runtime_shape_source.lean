import tests.common

namespace Vastitas.Test.RuntimeShapeSource

open Lean (Json toJson)
open System (FilePath)

def PROFILES : IO String := read "examples/packages/numerical/numerical/src/profiles/mod.vast"

def LITERAL_SHAPES : String := "mod profiles;
resource fn main() -> Int {
    runtime_space u = linear(profiles::RealSmooth, 2);
    runtime_basis bu = basis(u);
    runtime_allocate data: F64<RR>[4] runtime_layout(2, 2, 2, false);
    runtime_borrow w = write(data);
    runtime_map m = view(w, bu, bu);
    runtime_fill(w, f64_bits(4607182418800017408));
    runtime_release(w);
    runtime_borrow r = read(data);
    runtime_expect(r, 1, 1, f64_bits(4607182418800017408));
    runtime_release(r);
    runtime_drop(data);
    value { 0 }
}"

def bits (value : Float) : Nat := value.toBits.toNat

def source (complex : Bool) (m : Nat) (k : Nat) (n : Nat) (pad : Nat) : String :=
  let profile := if complex then "ComplexSmooth" else "RealSmooth"
  let scalar := if complex then "F64<CC>" else "F64<RR>"
  let literal := fun (real : Float) (imaginary : Float) =>
    if complex then s!"complex_bits({bits real}, {bits imaginary})" else s!"f64_bits({bits real})"
  let expected :=
      if complex then literal (3.0 * k.toFloat) k.toFloat else literal (2.0 * k.toFloat) 0.0
  let checked :=
      if m >
                0 && n > 0 then s!"runtime_expect(checked, {m - 1}, {n - 1}, {expected});" else ""
  let header := s!"m: Nat, k: Nat, n: Nat, \
         u: RuntimeSpace<profiles::{profile}, m>, \
         v: RuntimeSpace<profiles::{profile}, k>, \
         w: RuntimeSpace<profiles::{profile}, n>, \
         bu: RuntimeBasis<u>, bv: RuntimeBasis<v>, bw: RuntimeBasis<w>, \
         left: RuntimeMap<bv, bu, read>, right: RuntimeMap<bw, bv, read>, \
         output: RuntimeMap<bw, bu, write> initializes"
  s!"mod profiles;
resource fn multiply({header}) -> Unit \{
    runtime_gemm(left, right, output, overwrite, NativeFast);
    value \{ () }
}
resource fn forward({header}) -> Unit \{
    call multiply(m, k, n, u, v, w, bu, bv, bw, left, right, output) -> ();
    value \{ () }
}
resource fn main() -> Int \{
    let m: Nat = value \{ {m} };
    let k: Nat = value \{ {k} };
    let n: Nat = value \{ {n} };
    let lda: Nat = value \{ m + {pad} };
    let ldb: Nat = value \{ k + {pad} };
    let ldc: Nat = value \{ m + {pad} };
    let cap_a: Nat = value \{ lda * k };
    let cap_b: Nat = value \{ ldb * n };
    let cap_c: Nat = value \{ ldc * n };
    runtime_space u = linear(profiles::{profile}, m);
    runtime_space v = linear(profiles::{profile}, k);
    runtime_space w = linear(profiles::{profile}, n);
    runtime_basis bu = basis(u);
    runtime_basis bv = basis(v);
    runtime_basis bw = basis(w);
    runtime_allocate data_a: {scalar}[cap_a] runtime_layout(m, k, lda, false);
    runtime_allocate data_b: {scalar}[cap_b] runtime_layout(k, n, ldb, false);
    runtime_allocate data_c: {scalar}[cap_c] runtime_layout(m, n, ldc, false);
    runtime_borrow init_a = write(data_a);
    runtime_fill(init_a, {literal 1.0 1.0});
    runtime_release(init_a);
    runtime_borrow init_b = write(data_b);
    runtime_fill(init_b, {literal 2.0 (-1.0)});
    runtime_release(init_b);
    runtime_borrow a = read(data_a);
    runtime_borrow b = read(data_b);
    runtime_borrow c = write(data_c);
    runtime_map left = view(a, bv, bu);
    runtime_map right = view(b, bw, bv);
    runtime_map output = view(c, bw, bu);
    call forward(m, k, n, u, v, w, bu, bv, bw, left, right, output) -> ();
    runtime_release(c);
    runtime_borrow checked = read(data_c);
    {checked}
    runtime_release(checked);
    runtime_release(b);
    runtime_release(a);
    runtime_move data_a -> moved_a;
    runtime_drop(moved_a);
    runtime_drop(data_b);
    runtime_drop(data_c);
    value \{ 42 }
}
"

def fixture (source : String) : IO Scratch := do
  let scratch ← Scratch.empty "runtime shapes"
  discard <| scratch.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname = \"runtime_shapes\"\nversion = \"0.1.0\"\nroot = \"src/main.vast\"\n"
  discard <| scratch.write "src/main.vast" source
  discard <| scratch.write "src/profiles/mod.vast" (← PROFILES)
  return scratch

def repeatedRuntimeExtents (complex : Bool) : String := Id.run do
  let mut source :=
      (((((((source
                                      complex 2 3 2 1).replace "resource fn main() -> Int"
                                  "resource fn run(m: Nat, k: Nat, n: Nat, pad: Nat) -> Unit").replace
                              "    let m: Nat = value { 2 };\n" "").replace
                          "    let k: Nat = value { 3 };\n" "").replace
                      "    let n: Nat = value { 2 };\n" "").replace "value { m + 1 }"
                  "value { m + pad }").replace "value { k + 1 }" "value { k + pad }").replace
          "value { 42 }" "value { () }"
  let call := "call forward(m, k, n, u, v, w, bu, bv, bw, left, right, output) -> ();"
  source := source.replace call s!"{call}\n    {call}"
  source := source ++ r#"
resource fn main() -> Int {
    let m1: Nat = value { 2 };
    let m2: Nat = value { m1 + 1 };
    let k: Nat = value { 3 };
    let n1: Nat = value { 2 };
    let n2: Nat = value { n1 + 2 };
    let p1: Nat = value { 1 };
    let p2: Nat = value { p1 + 1 };
    call run(m1, k, n1, p1) -> ();
    call run(m2, k, n2, p2) -> ();
    value { 42 }
}
"#
  return source

def transposedAccumulate (complex : Bool) : String :=
  let literal := fun (real : Float) (imaginary : Float) =>
    if complex then s!"complex_bits({bits real}, {bits imaginary})" else s!"f64_bits({bits real})"
  let expected := if complex then literal 21.0 6.0 else literal 15.0 0.0
  let original := if complex then literal 9.0 3.0 else literal 6.0 0.0
  (((((((source
                                  complex 2 3 2 1).replace "let lda: Nat = value { m + 1 };"
                              "let lda: Nat = value { k + 1 };").replace
                          "let cap_a: Nat = value { lda * k };"
                          "let cap_a: Nat = value { lda * m };").replace
                      "runtime_layout(m, k, lda, false)" "runtime_layout(k, m, lda, true)").replace
                  "RuntimeMap<bw, bu, write> initializes" "RuntimeMap<bw, bu, read_write>").replace
              "runtime_borrow c = write(data_c);"
              s!"runtime_borrow init_c = write(data_c);\nruntime_fill(init_c, {literal 1.0
                  0.0});\nruntime_release(init_c);\nruntime_borrow c = read_write(data_c);").replace
          "overwrite, NativeFast)"
          s!"accumulate, NativeFast, alpha={literal 2.0 0.0}, beta={literal 3.0 0.0})").replace
      original expected

def command (scratch : Scratch) (mode : String) : IO Command := do
  manifestCommand mode (scratch.path / "Vastitas.toml")

def request (scratch : Scratch) : IO Json := do
  capturedWire (← command scratch "check") currentProtocol

def functions (raw : Json) : Json := raw["packages"][0]["modules"][0]["resource_functions"]

def functionsMut (raw : Place) : Place := raw["packages"][0]["modules"][0]["resource_functions"]

def rejected (source : String) (code : String) : IO String := do
  let result ← (← command (← fixture source) "check").output
  expect! !result.success, s!"accepted invalid source: {source}"
  expectCode result code

@[test] def literal_runtime_guards_reject_contradictions_and_erase_true_checks : IO Unit := do
  let s ← fixture LITERAL_SHAPES
  success (← (← command s "check").output)
  let raw ← request s
  let emitted ← lowered raw
  -- No extent is read at run time and no guard is left.
  expect! !emitted.ir.contains "vastitas_extent_v1", emitted.ir
  expect! !emitted.ir.contains "vq_storage_refuse", emitted.ir
  expect! (← s.buildAndRun "Vastitas.toml") == exits 0
  for invalid in #[
    LITERAL_SHAPES.replace "RealSmooth, 2)" "RealSmooth, 3)",
    LITERAL_SHAPES.replace "RealSmooth, 2)" "RealSmooth, 2147483648)",
    LITERAL_SHAPES.replace "F64<RR>[4]" "F64<RR>[3]",
    LITERAL_SHAPES.replace "runtime_layout(2, 2, 2" "runtime_layout(2, 2, 1",
    LITERAL_SHAPES.replace "runtime_expect(r, 1, 1" "runtime_expect(r, 2, 1",
    s!"{(LITERAL_SHAPES.replace "resource fn main" "resource fn unused").replace "RealSmooth, 2)"
        "RealSmooth, 3)"}\nfn main() -> Int \{ 0 }",
    "mod profiles;
         resource fn consume(u: RuntimeSpace<profiles::RealSmooth, 3>) -> Unit { value { () } }
         resource fn main() -> Int {
             runtime_space u = linear(profiles::RealSmooth, 2);
             call consume(u) -> ();
             value { 0 }
         }"] do
    let result ← (← command (← fixture invalid) "check").output
    expect! !result.success, invalid
    let error := result.err
    assertFirstCode error "E_RUNTIME_GUARD"
    expect! error.contains "main.vast:", error
  -- The kernel independently rechecks literal map dimensions in raw wire IR.
  let changed ← Place.of raw
  let space := (functionsMut changed)[0]["body"][0]["operation"]
  expect! (← space["op"].get) == Json.str "space"
  space["dimension"].set (json% {"kind": "literal", "value": 3})
  let response ← kernel (← changed.get) "check-entry"
  assertWireRejected response "E_RUNTIME_GUARD"

/-- A condition in which every extent is a literal is decided when the program
is checked, and one that fails is reported at its statement (#704): the
statement that allocates, reads a cell, declares a space, presents a map or
calls. The enclosing function is named in a note only. -/
@[test] def a_false_literal_guard_is_reported_at_its_statement : IO Unit := do
  let PHYSICAL := "E_RUNTIME_GUARD: literal runtime extent, layout or cell guard is false"
  let NOMINAL := "E_RUNTIME_GUARD: literal runtime space, map or call dimension guard is false"
  let issue := "resource fn main() -> Int {
    let k: Int = value { 1 };
    runtime_allocate d: F64<RR>[2] runtime_layout(2, 2, 2, false);
    runtime_drop(d);
    value { 42 }
}"
  let unused :=
      s!"{(LITERAL_SHAPES.replace "resource fn main" "resource fn unused").replace "F64<RR>[4]"
          "F64<RR>[3]"}\nfn main() -> Int \{ 0 }"
  let call := "mod profiles;
resource fn consume(u: RuntimeSpace<profiles::RealSmooth, 3>) -> Unit { value { () } }
resource fn main() -> Int {
    runtime_space u = linear(profiles::RealSmooth, 2);
    call consume(u) -> ();
    value { 0 }
}"
  for (source, place, message) in #[
    (issue, "3:5", PHYSICAL),
    (LITERAL_SHAPES.replace "F64<RR>[4]" "F64<RR>[3]", "5:5", PHYSICAL),
    (LITERAL_SHAPES.replace "runtime_layout(2, 2, 2" "runtime_layout(2, 2, 1", "5:5", PHYSICAL),
    (LITERAL_SHAPES.replace "runtime_expect(r, 1, 1" "runtime_expect(r, 2, 1", "11:5", PHYSICAL),
    (unused, "5:5", PHYSICAL),
    (LITERAL_SHAPES.replace "RealSmooth, 2)" "RealSmooth, 2147483648)", "3:5", NOMINAL),
    (LITERAL_SHAPES.replace "RealSmooth, 2)" "RealSmooth, 3)", "7:5", NOMINAL),
    (call, "5:5", NOMINAL)] do
    let error ← rejected source "E_RUNTIME_GUARD"
    let first ← error.textLines[0]?.must
    expect! first.endsWith s!"src/main.vast:{place}: {message}", s!"{source}\n{error}"
    -- The old place, the `resource` keyword of the function, holds no
    -- diagnostic. A note may still name the function there.
    expect! (diagnosticCodes error).size == 1, error
    for line in error.textLines.drop 1 do
      expect! line.contains ": note: ", error

@[test] def parser_preserves_runtime_slots_whole_layouts_access_and_both_arms : IO Unit := do
  let source :=
      (source
              false 2 3 2 1).replace "value { 42 }"
          "let flag: Bool = value { true };\nif flag { runtime_space branch_a = linear(profiles::RealSmooth, m); } else { runtime_space branch_b = linear(profiles::RealSmooth, 7); }\nvalue { 42 }"
  let raw ← request (← fixture source)
  let parsed := functions raw
  expect! raw["version"] == currentProtocol
  expect! parsed[0]["parameters"][3]["kind"] == "runtime_space"
  expect! parsed[0]["parameters"][3]["dimension"] == json% {"kind": "slot", "name": "m"}
  expect! parsed[0]["parameters"][6]["kind"] == "runtime_basis"
  expect! parsed[0]["parameters"][9]["kind"] == "runtime_map"
  expect! parsed[0]["parameters"][11]["access"] == "write"
  expect! parsed[0]["parameters"][11]["initializes"] == true
  let body ← parsed[2]["body"].items
  let allocation ← (body.find? (fun (s : Json) => s["action"]["op"] == "allocate")).must
  expect! allocation["kind"] == "runtime"
  expect! allocation["action"]["elements"] == json% {"kind": "slot", "name": "cap_a"}
  expect! (← allocation["action"]["layout"].fields).size == 4
  expect! allocation["action"]["layout"]["leading"] == json% {"kind": "slot", "name": "lda"}
  let branch ← (body.find? (fun (s : Json) => s["kind"] == "branch_value")).must
  expect! branch["yes"][0]["operation"]["dimension"] == json% {"kind": "slot", "name": "m"}
  expect! branch["no"][0]["operation"]["dimension"] == json% {"kind": "literal", "value": 7}
  let extended :=
      (source.replace "output: RuntimeMap<bw, bu, write> initializes"
              "output: RuntimeMap<bw, bu, read_write>").replace "overwrite, NativeFast)"
          "accumulate, NativeFast, alpha=f64_bits(4607182418800017408), beta=coefficient(other))"
  let extended ← request (← fixture extended)
  expect! (functions extended)[0]["parameters"][11]["access"] == "read_write"
  expect! (functions extended)[0]["body"][0]["operation"]["beta"] ==
      json% {"kind": "loan", "loan": "other"}

@[test] def source_rejects_implicit_layouts_inline_extent_arithmetic_and_duplicate_coefficients : IO Unit := do
  let good := source false 2 3 2 1
  -- Each case names its exact code and diagnostic, so an unrelated parse
  -- error from a drifted replacement cannot satisfy it.
  for (from', to, code, message) in #[
    ("runtime_layout(m, k, lda, false)",
     "runtime_layout(0, m, k, lda, false)",
     "E_RESOURCE_TYPE",
     "requires a literal condition"),
    ("runtime_borrow a = read(data_a)",
     "runtime_borrow a = read(data_a, runtime_layout(m, k, lda, false))",
     "E_PARSE",
     "expected `)`, found `,`"),
    ("F64<RR>[cap_a]", "F64<RR>[lda * k]", "E_PARSE", "expected `]`, found `*`"),
    ("runtime_layout(m, k, lda, false)",
     "runtime_layout(m, k, lda, flag)",
     "E_RESOURCE_TYPE",
     "requires a literal condition"),
    ("overwrite, NativeFast)",
     "overwrite, NativeFast, alpha=f64_bits(0), alpha=f64_bits(0))",
     "E_DUPLICATE",
     ""),
    ("RealSmooth, m>",
     "RealSmooth, 18446744073709551616>",
     "E_RESOURCE_LIMIT",
     "exceeds 64 bits")] do
    let error ← rejected (← checkedReplace good from' to) code
    expect! error.contains message, error

@[test] def checker_preserves_runtime_call_identity_permissions_and_static_separation : IO Unit := do
  let good := source false 2 3 2 1
  success (← (← command (← fixture good) "check").output)
  for (bad, code) in #[
    (good.replace "view(b, bw, bv)" "view(b, bu, bv)", "E_RUNTIME_CALL"),
    (good.replace "runtime_release(c);"
         "runtime_release(c);\ncall forward(m, k, n, u, v, w, bu, bv, bw, left, right, output) -> ();",
     "E_RUNTIME_CALL"),
    (good.replace "runtime_fill(init_a, f64_bits(4607182418800017408));" "", "E_RUNTIME_SHAPE"),
    (good.replace "runtime_borrow a = read(data_a)" "borrow a = read(data_a)", "E_RUNTIME_TYPE"),
    (good.replace "runtime_drop(moved_a)" "runtime_drop(data_a)", "E_RUNTIME_SHAPE"),
    (good.replace "let m: Nat = value { 2 };" "let m: Bool = value { true };", "E_RUNTIME_EXTENT"),
    (good.replace "call forward(m, k, n, u, v, w, bu, bv, bw, left, right, output) -> ();"
         "if true { call forward(m, k, n, u, v, w, bu, bv, bw, left, right, output) -> (); } else {}",
     "E_RUNTIME_BRANCH")] do
    expect! bad != good, s!"ineffective mutation for {code}"
    discard <| rejected bad code
  let hidden := r#"
resource fn leaf(n: Nat) -> Unit {
    runtime_allocate data: F64<RR>[n] runtime_layout(n, 1, n, false);
    runtime_drop(data);
    value { () }
}

resource fn middle(n: Nat) -> Unit { call leaf(n) -> (); value { () } }
resource fn main() -> Int {
    let n: Nat = value { 2 };
    if true { call middle(n) -> (); } else {}
    value { 42 }
}
"#
  let output ← (← command (← fixture hidden) "check").output
  expect! !output.success
  discard <| expectCode output "E_RUNTIME_BRANCH"

@[test] def emitted_calls_use_runtime_extents_and_reuse_each_callers_destination : IO Unit := do
  for complex in #[false, true] do
    let scratch ← fixture (repeatedRuntimeExtents complex)
    success (← (← command scratch "check").output)
    let raw ← request scratch
    let emitted ← lowered raw
    -- Without the number of the block, which names its status and its extents.
    let products ← (emitted.calls "vq_storage_gemm").mapM (fun line => do
          let block := (← (line.splitOnce? "%status").must).2
          let block := block.cut 0 (← (block.offset? ' ').must)
          return (line.replace s!"%status{block} " "%status ").replace s!"%extent{block}_" "%extent_")
    -- Resource calls still expand at their static call sites. Every product
    -- uses the same generic runtime ABI with scalar-slot extents.
    expect! products.size == 4
    expect! products.all (·.contains "i64 %extent_")
    expect! (← products[0]?.must) == (← products[1]?.must)
    expect! (← products[2]?.must) == (← products[3]?.must)
    expect! emitted.count "vq_storage_allocate" == 6

@[test] def kernel_rejects_forged_runtime_metadata : IO Unit := do
  let raw ← request (← fixture (source false 2 3 2 1))
  expect! (← kernel raw "check")["ok"] == true
  let forged ← Place.of raw
  let body := (functionsMut forged)[2]["body"]
  let allocation ← (← (← body.items).findM?
      (fun s => do return (← s["action"]["op"].get) == Json.str "allocate")).must
  allocation["action"]["layout"]["offset"].set (json% 8)
  assertWireRejected (← kernel (← forged.get) "check") "E_PROTOCOL"
  let forged ← Place.of raw
  (functionsMut forged)[0]["parameters"][3]["dimension"].set
      (json% {"kind": "slot", "name": "missing"})
  assertWireRejected (← kernel (← forged.get) "check") "E_RESOURCE_NAME"
  let forged ← Place.of raw
  (functionsMut forged)[0]["body"][0]["operation"]["alpha"].set
      (json% {"kind": "loan", "loan": "left"})
  assertWireRejected (← kernel (← forged.get) "check") "E_RUNTIME_COEFFICIENT"

@[test ignore "requires pinned sequential LP64 OpenBLAS"]
def runtime_shapes_build_and_run_with_padded_empty_and_invalid_extents : IO Unit := do
  let options ← numericalBuildOptions
  let mut positive ← #[false, true].mapM (fun complex => binary32Fixture (source complex 2 3 2 2))
  for complex in #[false, true] do
    for (m, k, n, pad) in #[(2, 3, 2, 0), (2, 3, 2, 2), (0, 3, 2, 1), (2, 0, 2, 1), (2, 3, 0, 1)] do
      positive := positive.push (source complex m k n pad)
  positive := positive.push ((source false 2 3 2 1).replace ": Nat" ": Int")
  positive := positive.push (repeatedRuntimeExtents false)
  positive := positive.push (repeatedRuntimeExtents true)
  positive := positive.push (transposedAccumulate false)
  positive := positive.push (transposedAccumulate true)
  for (flag, m) in #[(true, 2), (false, 3)] do
    positive :=
        positive.push
            s!"resource fn choose_extent(flag: Bool) -> Nat \{ value \{ if flag \{ 2 } else \{ 3 } } }\n{(source
                    false m 3 2 1).replace s!"let m: Nat = value \{ {m} };"
                s!"let flag: Bool = value \{ {flag} };\nlet m: Nat = call choose_extent(flag) -> ();"}"
  let run := fun (source : String) => do
    let scratch ← fixture source
    success (← (← command scratch "check").output)
    let program := scratch.path / "program"
    let mut build ← command scratch "build"
    success (← build.args options |>.arg "-o" |>.arg program |>.output)
    ran
        (← (Command.new program).output)
  for source in positive do
    expect! (← run source) == exits 42, source
  -- Only the run knows that these shapes of the caller are invalid. The
  -- program stops before the operation that needs them.
  let valid := source false 2 3 2 0
  let padded := source false 2 3 2 1
  for (source, code) in #[
    ((← checkedReplace valid "value { m + 0 }" "value { 1 }"), "E_RUNTIME_GUARD"),
    ((← checkedReplace valid "value { lda * k }" "value { 0 }"), "E_RUNTIME_GUARD"),
    ((← checkedReplace valid "value { 2 };" "value { 18446744073709551616 };"), "E_RUNTIME_EXTENT"),
    ((← checkedReplace (padded.replace ": Nat" ": Int") "let m: Int = value { 2 };"
         "let m: Int = value { -1 };"),
     "E_RUNTIME_EXTENT"),
    ((← checkedReplace padded
         "call forward(m, k, n, u, v, w, bu, bv, bw, left, right, output) -> ();"
         "let wrong_m: Nat = value { m + 1 };\ncall forward(wrong_m, k, n, u, v, w, bu, bv, bw, left, right, output) -> ();"),
     "E_RUNTIME_GUARD")] do
    expect! (← run source) == stops code, source

/-- A program with one extent, which is the value of `extent`, and one checked
cell in the row `row`. -/
def column (extent : String) (row : Nat) (expected : String) : String :=
  s!"resource fn main() -> Int \{
    let n: Int = value \{ {extent} };
    runtime_allocate data: F64<RR>[n] runtime_layout(n, 1, n, false);
    runtime_borrow output = write(data);
    runtime_fill(output, f64(1));
    runtime_release(output);
    runtime_borrow input = read(data);
    runtime_expect(input, {row}, 0, f64({expected}));
    runtime_release(input);
    runtime_drop(data);
    value \{ 42 }
}
"

@[test] def an_extent_of_the_run_is_tested_before_the_operation_that_needs_it : IO Unit := do
  for (extent, row, code) in #[
    ("2 + 1", 2, none),
    -- The largest row count of one GEMM dimension is also the largest here.
    ("2147483647", 0, none),
    ("2147483648", 0, some "E_RUNTIME_GUARD"),
    ("4611686018427387904", 0, some "E_RUNTIME_GUARD"),
    ("9223372036854775807", 0, some "E_RUNTIME_GUARD"),
    -- The leading dimension of a layout is at least one.
    ("1 - 1", 0, some "E_RUNTIME_GUARD"),
    ("2 + 1", 3, some "E_RUNTIME_GUARD"),
    ("1 - 2", 0, some "E_RUNTIME_EXTENT"),
    ("9223372036854775807 + 1", 0, some "E_RUNTIME_EXTENT"),
    ("0 - 9223372036854775808", 0, some "E_RUNTIME_EXTENT"),
    ("0 - 18446744073709551615", 0, some "E_RUNTIME_EXTENT"),
    ("18446744073709551616 + 3", 0, some "E_RUNTIME_EXTENT")
  ] do
    let run ← (← fixture (column extent row "1")).checkBuildAndRun "Vastitas.toml"
    let expected := (code.map stops).getD (exits 42)
    expect! run == expected, s!"extent {extent}, row {row}"
  -- The checked cell holds another value: the operation itself fails.
  let run ← (← fixture (column "3" 2 "2")).checkBuildAndRun "Vastitas.toml"
  expect! (run.status, run.stdout) == (1, "")
  expect! run.stderr.contains "E_NATIVE_EXPECT", run.stderr

@[test] def proof_modes_refuse_only_the_runs_that_stop_at_a_test_of_an_extent : IO Unit := do
  for (extent, stops) in #[("3", false), ("1 - 2", true), ("2", true)] do
    let scratch ← fixture (column extent 2 "1")
    let output ← (← command scratch "check").args
            #["--llvm-proof-input", "--target-triple", "aarch64-apple-darwin"]
        |>.args #["--data-layout", "e-m:o-i64:64-n32:64-S128"]
        |>.output
    success output
    let record ← parseBytes output.stdout
    expect! record["llvm"]["stops"] == stops, s!"extent {extent}"
    if stops then
      let refused ← (← command scratch "check").args
              #["--mode=fast", "--target-triple", "aarch64-apple-darwin"]
          |>.args #["--data-layout", "e-m:o-i64:64-n32:64-S128"]
          |>.output
      let message ← expectCode refused "E_VERIFY"
      expect! message.contains "stops at a guard", message

@[test] def runtime_storage_keeps_the_normal_build_free_of_blas : IO Unit := do
  let scratch ← fixture r#"
resource fn allocate_and_read(n: Nat) -> Unit {
    runtime_allocate data: F64<RR>[n] runtime_layout(n, 1, n, false);
    runtime_borrow output = write(data);
    runtime_fill(output, f64_bits(4607182418800017408));
    runtime_release(output);
    runtime_borrow input = read(data);
    runtime_expect(input, 0, 0, f64_bits(4607182418800017408));
    runtime_release(input);
    runtime_drop(data);
    value { () }
}
resource fn main() -> Int {
    let n: Nat = value { 2 + 1 };
    call allocate_and_read(n) -> ();
    value { 42 }
}
"#
  let response ← lowered (← request scratch)
  expect! !response.links "gemm"
  expect! (← scratch.buildAndRun "Vastitas.toml") == exits 42

@[test] def runtime_product_coefficient_matches_the_literal_in_the_declaring_function : IO Unit := do
  let source :=
      (source
              false 2 3 2 1).replace "overwrite, NativeFast);"
          "overwrite, NativeFast, alpha=f64(1.0));"
  let wire ← Place.of (← request (← fixture source))
  expect! (← kernel (← wire.get) "check")["ok"] == true
  let changed := source.replace "alpha=f64(1.0)" "alpha=f64(1.5)"
  expect! source != changed
  wire["root_source"]["text"].set (toJson changed)
  let rejected ← kernel (← wire.get) "check"
  assertWireRejected rejected "E_RESOURCE_SOURCE"
  let line ← rejected["diagnostics"][0]["span"]["line"].nat
  expect! (← changed.textLines[line - 1]?.must).contains "alpha=f64(1.5)"

@[test] def runtime_ownership_checks_physical_slots_layout_and_cleanup : IO Unit := do
  let source := source false 2 3 2 1
  let wire ← request (← fixture source)
  expect! (← kernel wire "check")["ok"] == true
  for (old, new) in #[
    ("data_a: F64<RR>[cap_a]", "data_a: F32<CC>[cap_a]"),
    ("data_a: F64<RR>[cap_a]", "data_a: F64<RR>[cap_b]"),
    ("runtime_layout(m, k, lda, false)", "runtime_layout(k, m, lda, false)"),
    ("runtime_layout(m, k, lda, false)", "runtime_layout(m, k, ldb, false)"),
    ("runtime_layout(m, k, lda, false)", "runtime_layout(m, k, lda, true )"),
    ("init_a = write(data_a)", "init_a = write(data_b)"),
    ("init_a = write(data_a)", "init_a = read (data_a)"),
    ("runtime_release(init_a)", "runtime_release(init_b)"),
    ("runtime_move data_a -> moved_a", "runtime_move data_b -> moved_a"),
    ("runtime_move data_a -> moved_a", "runtime_move data_a -> moved_c"),
    ("runtime_drop(data_b)", "runtime_drop(data_c)")] do
    let changed := source.replaceFirst old new
    expect! changed != source
    expect! changed.utf8ByteSize == source.utf8ByteSize
    let stale ← Place.of wire
    stale["root_source"]["text"].set (toJson changed)
    let rejected ← kernel (← stale.get) "check"
    assertWireRejected rejected "E_RESOURCE_SOURCE"
    let line ← rejected["diagnostics"][0]["span"]["line"].nat
    expect! (← changed.textLines[line - 1]?.must).contains new

@[test] def runtime_function_ports_replay_paths_extents_access_and_initialization : IO Unit := do
  let source := source false 1 1 1 0
  let wire ← request (← fixture source)
  let genuine ← kernel wire "check"
  expect! genuine["ok"] == true, s!"{genuine.compress}"
  for (written, changed) in #[
    ("RealSmooth, m>", "RealSmooth, k>"),
    ("profiles::RealSmooth, m>", "profiles::FakeSmooth, m>"),
    ("RuntimeBasis<u>", "RuntimeBasis<v>"),
    ("RuntimeMap<bv, bu, read>", "RuntimeMap<bu, bv, read>"),
    ("write> initializes", "write>            ")] do
    let replacement := source.replaceFirst written changed
    expect! source != replacement
    expect! source.utf8ByteSize == replacement.utf8ByteSize
    let stale ← Place.of wire
    stale["root_source"]["text"].set (toJson replacement)
    let response ← kernel (← stale.get) "check"
    assertWireRejected response "E_RESOURCE_SOURCE"
    let line ← response["diagnostics"][0]["span"]["line"].nat
    expect! (← replacement.textLines[line - 1]?.must).contains changed

@[test] def runtime_spaces_and_views_replay_their_physical_extent_and_endpoints : IO Unit := do
  let source := source false 1 1 1 0
  let wire ← request (← fixture source)
  expect! (← kernel wire "check")["ok"] == true
  for (from', to) in #[
    ("linear(profiles::RealSmooth, m)", "linear(profiles::RealSmooth, k)"),
    ("runtime_basis bu = basis(u)", "runtime_basis bu = basis(v)"),
    ("runtime_map left = view(a, bv, bu)", "runtime_map left = view(a, bu, bv)")] do
    let changed := source.replaceFirst from' to
    expect! changed != source
    expect! source.utf8ByteSize == changed.utf8ByteSize
    let stale ← Place.of wire
    stale["root_source"]["text"].set (toJson changed)
    let response ← kernel (← stale.get) "check"
    assertWireRejected response "E_RESOURCE_SOURCE"
    let line ← response["diagnostics"][0]["span"]["line"].nat
    expect! (← changed.textLines[line - 1]?.must).contains to

end Vastitas.Test.RuntimeShapeSource
