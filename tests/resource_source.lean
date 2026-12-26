import tests.common

namespace Vastitas.Test.ResourceSource

open Lean (Json toJson)
open System (FilePath)

def packages (library : Option String) (main : String) : IO Scratch := do
  let s ← Scratch.empty "resource limits"
  if let some library := library then
    s.writePackage "library" library ""
  let dependencies := if library.isSome then "library={path='../library'}" else ""
  s.writePackage "app" main dependencies
  return s

def MAIN : IO String := read "examples/packages/storage/storage/app/src/main.vast"

def OPERATIONS : IO String :=
  read "examples/packages/storage/storage/buffers/src/operations/mod.vast"

def SELF_COPY : String := "resource fn main() -> Int {
    allocate data: F64<RR>[12];
    borrow w = write(data, layout(8, 2, 3, 4, false));
    fill(w, f64_bits(4607182418800017408));
    release(w);
    borrow l = read_write(data, layout(8, 2, 3, 4, true));
    copy(l, l);
    expect(l, 2, 1, f64_bits(4607182418800017408));
    release(l);
    drop(data);
    value { 0 }
}"

def COMPLEX_BOUNDARIES : String := "resource fn main() -> Int {
    allocate data: F64<CC>[8];
    borrow init = write(data, layout(0, 8, 1, 8, false));
    fill(init, complex_bits(4607182418800017408, 4611686018427387904));
    store(init, 1, 0, complex_bits(4613937818241073152, 4616189618054758400));
    release(init);
    borrow parent = read_write(data, layout(0, 8, 1, 8, false));
    borrow first = read(parent, layout(0, 1, 1, 1, false));
    expect(first, 0, 0, complex_bits(4607182418800017408, 4611686018427387904));
    release(first);
    borrow padded = read(parent, layout(16, 1, 2, 3, true));
    expect(padded, 0, 0, complex_bits(4613937818241073152, 4616189618054758400));
    expect(padded, 1, 0, complex_bits(4607182418800017408, 4611686018427387904));
    release(padded);
    borrow empty = read(parent, layout(8, 0, 1, 1, false));
    release(empty);
    release(parent);
    drop(data);
    allocate real: F64<RR>[2];
    borrow real_write = write(real, layout(8, 1, 1, 1, false));
    fill(real_write, f64_bits(4607182418800017408));
    release(real_write);
    borrow real_read = read(real, layout(8, 1, 1, 1, false));
    expect(real_read, 0, 0, f64_bits(4607182418800017408));
    release(real_read);
    drop(real);
    value { 42 }
}"

def FILL : String := "    fill(w, f64_bits(0));\n"

def fixture (main : String) (operations : String) : IO Scratch := do
  let s ← Scratch.empty "resource source"
  discard <| s.write "app/Vastitas.toml"
      (← read "examples/packages/storage/storage/app/Vastitas.toml")
  discard <| s.write "app/src/main.vast" main
  discard <| s.write "buffers/Vastitas.toml"
      (← read "examples/packages/storage/storage/buffers/Vastitas.toml")
  discard <| s.write "buffers/src/lib.vast"
      (← read "examples/packages/storage/storage/buffers/src/lib.vast")
  discard <| s.write "buffers/src/operations/mod.vast" operations
  return s

def check (s : Scratch) : IO Output := do
  (← manifestCommand "check" (s.path / "app/Vastitas.toml")).output

def request (s : Scratch) : IO Json := do
  capturedWire (← manifestCommand "check" (s.path / "app/Vastitas.toml")) currentProtocol

def module (raw : Json) (name : String) (path : Json) : IO String := do
  let package ← ((← raw["packages"].items).findIdx? (fun (p : Json) => p["name"] == name)).must
  let index ← ((← raw["packages"][package]["modules"].items).findIdx?
      (fun (m : Json) => m["path"] == path)).must
  return s!"/packages/{package}/modules/{index}"

def rejected (main : String) (operations : String) (code : String) : IO Unit := do
  let output ← check (← fixture main operations)
  expect! !output.success, s!"accepted {main}\n{operations}"
  discard <| expectCode output code

@[test] def edition_2026_storage_requires_an_explicit_supported_representation : IO Unit := do
  for (element, marker, code) in #[
    ("F64", "F64", "E_TYPE"),
    ("Complex<F64>", "Complex", "E_TYPE"),
    ("F32<QQ>", "QQ", "E_TYPE"),
    ("F32<X>", "X", "E_TYPE"),
    ("F64<QQ>", "QQ", "E_TYPE"),
    ("F64<X>", "X", "E_TYPE")] do
    let line := s!"  allocate buf: {element}[1];"
    let source := s!"resource fn main() -> Int \{\n{line}\n  drop(buf); value \{ 42 }\n}"
    let fixture ← fixture source (← OPERATIONS)
    let message ← expectCode (← check fixture) code
    expect! message.contains s!"main.vast:2:{(← (line.offset? marker).must) + 1}: {code}", message
    let output ← fixture.write "kept" "previous artifact"
    let build ← (← cli).args #["build", "--manifest-path"]
        |>.arg (fixture.path / "app/Vastitas.toml")
        |>.arg "-o"
        |>.arg output
        |>.output
    discard <| expectCode build code
    expect! (← read output) == "previous artifact"
  -- A caller cannot reinterpret complex storage as a real view.
  let source := "resource fn consume(buf: Read<F64<RR>, 1, 1>) -> Unit { value { () } }
      resource fn main() -> Int { allocate x: F64<CC>[1];
        borrow w = write(x, layout(0,1,1,1,false)); fill(w, complex(1.0,2.0)); release(w);
        borrow r = read(x, layout(0,1,1,1,false)); call consume(r) -> (); release(r); drop(x); value { 0 } }"
  rejected source (← OPERATIONS) "E_RESOURCE_TYPE"

@[test] def exact_payload_spellings_emit_identical_bits_and_execute_without_blas : IO Unit := do
  let source := r#"resource fn main() -> Int {
    allocate data: F64<RR>[6];
    borrow w = write(data, layout(0, 6, 1, 6, false));
    fill(w, f64(1.5));
    store(w, 1, 0, f64(-0.25));
    store(w, 2, 0, f64(0x1p-1074));
    store(w, 3, 0, f64(0x1.fffffffffffffp1023));
    store(w, 4, 0, f64_bits(9223372036854775808));
    store(w, 5, 0, f64_bits(9221120237041090626));
    release(w);
    borrow r = read(data, layout(0, 6, 1, 6, false));
    expect(r, 0, 0, f64_bits(4609434218613702656));
    expect(r, 1, 0, f64_bits(13821547256400052224));
    expect(r, 2, 0, f64_bits(1));
    expect(r, 3, 0, f64_bits(9218868437227405311));
    expect(r, 4, 0, f64_bits(9223372036854775808));
    expect(r, 5, 0, f64_bits(9221120237041090626));
    release(r); drop(data);
    allocate complex_data: F64<CC>[1];
    borrow init = write(complex_data, layout(0, 1, 1, 1, false));
    fill(init, complex(0X1P+0, -2.0)); release(init);
    borrow result = read(complex_data, layout(0, 1, 1, 1, false));
    expect(result, 0, 0, complex(1., -0x1p1)); release(result); drop(complex_data);
    let extent: Nat = value { 1 };
    runtime_allocate dynamic_data: F64<RR>[extent] runtime_layout(extent, extent, extent, false);
    runtime_borrow dynamic_init = write(dynamic_data);
    runtime_fill(dynamic_init, f64(0.5)); runtime_release(dynamic_init);
    runtime_borrow dynamic_read = read(dynamic_data);
    runtime_expect(dynamic_read, 0, 0, f64_bits(4602678819172646912));
    runtime_release(dynamic_read); runtime_drop(dynamic_data);
    value { 42 }
}"#
  let s ← fixture source (← OPERATIONS)
  success (← check s)
  let raw ← Place.of (← request s)
  expect! (← raw["version"].get) == toJson currentProtocol
  for (written, altered) in #[
    ("f64(-0.25)", "f64(-0.50)"),
    ("f64(0x1p-1074)", "f64(0x1p-1073)"),
    ("complex(1., -0x1p1)", "complex(1., +0x1p1)"),
    ("runtime_fill(dynamic_init, f64(0.5))", "runtime_fill(dynamic_init, f64(0.1))"),
    ("runtime_expect(dynamic_read, 0, 0,", "runtime_expect(dynamic_read, 0, 1,")] do
    let changed ← Place.of (← raw.get)
    changed["root_source"]["text"].set (toJson (← checkedReplace source written altered))
    for mode in #["check", "check-entry"] do
      assertWireRejected (← kernel (← changed.get) mode) "E_RESOURCE_SOURCE"
  let emitted ← lowered (← raw.get)
  expect! !emitted.links "gemm"
  let root ← module (← raw.get) "storage_example" (json% [])
  let body ← (← (← raw.get).pointer s!"{root}/resource_functions/0/body").items
  let allocations :=
      (body.filter (fun (statement : Json) => statement["action"]["op"] == "allocate")).map
          (·["action"]["scalar"])
  expect! allocations == #[json% "f64", json% "complex_f64", json% "f64"]
  for (fabricated, code) in #[
    ("f16", "E_PROTOCOL"),
    ("complex_f128", "E_PROTOCOL"),
    ("f32", "E_RESOURCE_TYPE"),
    ("complex_f32", "E_RESOURCE_TYPE")] do
    let changed ← Place.of (← raw.get)
    (← changed.pointer s!"{root}/resource_functions/0/body/0/action/scalar").set (toJson fabricated)
    for mode in #["check", "check-entry"] do
      assertWireRejected (← kernel (← changed.get) mode) code
  expect! (← s.buildAndRun "app/Vastitas.toml") == exits 42,
    "the program writes and reads back every payload"
  let explicit :=
      ((((((source.replace
                                  "f64(1.5)" "f64_bits(4609434218613702656)").replace "f64(0.5)"
                              "f64_bits(4602678819172646912)").replace "f64(-0.25)"
                          "f64_bits(13821547256400052224)").replace "f64(0x1p-1074)"
                      "f64_bits(1)").replace "f64(0x1.fffffffffffffp1023)"
                  "f64_bits(9218868437227405311)").replace "complex(0X1P+0, -2.0)"
              "complex_bits(4607182418800017408, 13835058055282163712)").replace
          "complex(1., -0x1p1)" "complex_bits(4607182418800017408, 13835058055282163712)"
  discard <| s.write "app/src/main.vast" explicit
  let bits ← Place.of (← request s)
  expect! (← raw["root_source"]["text"].take) == Json.str source
  expect! (← bits["root_source"]["text"].take) == Json.str explicit
  removeSpans raw
  removeSpans bits
  expect! (← raw.get) == (← bits.get), "both spellings must lower to the same payload"

@[test] def binary32_payloads_preserve_bits_and_use_the_selected_element_width : IO Unit := do
  let source := r#"resource fn main() -> Int {
        allocate x: F32<RR>[4];
        borrow w = write(x, layout(4, 2, 1, 2, false));
        fill(w, f32(0x1p-149)); store(w, 1, 0, f32_bits(2147483648)); release(w);
        borrow r = read(x, layout(4, 2, 1, 2, false));
        expect(r, 0, 0, f32_bits(1)); expect(r, 1, 0, f32_bits(2147483648)); release(r);
        drop(x);
        allocate z: F32<CC>[3];
        borrow a = write(z, layout(8, 2, 1, 2, false));
        fill(a, complex32(-1.5, 0.25)); store(a, 1, 0, complex32_bits(2139095106, 1)); release(a);
        borrow b = read(z, layout(8, 2, 1, 2, false));
        expect(b, 0, 0, complex32_bits(3217031168, 1048576000));
        expect(b, 1, 0, complex32_bits(2139095106, 1)); release(b); drop(z);
        value { 42 }
    }"#
  let s ← fixture source (← OPERATIONS)
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  let raw ← request s
  let root ← module raw "storage_example" (json% [])
  for (kind, field) in #[("f32", "bits"), ("complex_f32", "imaginary")] do
    let forged ← Place.of raw
    let statements ← (← forged.pointer s!"{root}/resource_functions/0/body").items
    let statement ← (← statements.findM? fun s => return (← s["action"]["value"]["kind"].get) == .str kind).must
    statement["action"]["value"][field].set (toJson (1 <<< 32))
    for mode in #["check", "check-entry"] do
      assertWireRejected (← kernel (← forged.get) mode) "E_PROTOCOL"
  for spelling in #["f32(16777217)", "f32(0x1p-150)", "f32(-0)", "f32_bits(4294967296)"] do
    discard <| s.write "app/src/main.vast" (source.replace "f32(0x1p-149)" spelling)
    discard <| expectCode (← check s) "E_RESOURCE_LITERAL"
  discard <| s.write "app/src/main.vast"
      (source.replace "allocate z: F32<CC>" "allocate z: F64<RR>")
  discard <| expectCode (← check s) "E_RESOURCE_TYPE"

@[test] def binary32_diagnostics_name_usable_payloads_of_the_requested_precision : IO Unit := do
  for (scalar, literal, expected, replacement) in #[
    ("RR", "f32(-0)", "f32_bits(2147483648)", "f32_bits(2147483648)"),
    ("CC", "complex32(-0, 1)", "complex32_bits", "complex32_bits(2147483648, 1065353216)"),
    ("CC", "complex32(1, -0.0)", "complex32_bits", "complex32_bits(1065353216, 2147483648)"),
    ("RR", "f32(0.1)", "f32(0x1.999998p-4) and f32(0x1.99999ap-4)", "f32(0x1.99999ap-4)"),
    ("CC",
     "complex32(1, -0.1)",
     "-0x1.99999ap-4 and -0x1.999998p-4",
     "complex32(1, -0x1.999998p-4)"),
    ("RR", "f32(0x1p-1075)", "binary32", "f32(0x1p-149)"),
    ("RR", "f32(1e1000)", "finite binary32", "f32(0x1.fffffep127)")] do
    let program := s!"resource fn main() -> Int \{
            allocate x: F32<{scalar}>[1];
            borrow w = write(x, layout(0, 1, 1, 1, false));
            fill(w, {literal}); release(w); drop(x); value \{ 0 } }"
    let s ← fixture program (← OPERATIONS)
    let output ← check s
    discard <| expectCode output "E_RESOURCE_LITERAL"
    let error := output.err
    expect! error.contains expected && !error.contains "binary64", error
    if literal.contains "-0" && !literal.contains "-0.1" then
      expect! error.contains "2147483648", error
    discard <| s.write "app/src/main.vast" (program.replace literal replacement)
    success (← check s)

@[test] def inexact_payloads_report_the_literal_and_preserve_existing_outputs : IO Unit := do
  for (payload, fragment, message) in #[
    ("f64(0.1)",
     "0.1",
     "adjacent values are f64(0x1.9999999999999p-4) and f64(0x1.999999999999ap-4)"),
    ("f64(-0.0)", "-0.0", "signed zero"),
    ("f64(0x1p-1075)", "0x1p-1075", "subnormal precision"),
    ("f64(0x1p1024)", "0x1p1024", "finite binary64"),
    ("f64(9007199254740993)", "9007199254740993", "not exactly representable"),
    ("complex(1.0, 0.1)", "0.1", "not exactly representable"),
    ("f64(NaN)", "NaN", "explicit bits"),
    ("f64(1.5f64)", "1.5f64", "without suffixes")] do
    let line := s!"    fill(w, {payload});"
    let source :=
        s!"resource fn main() -> Int \{\n    // 日本語\n    allocate data: F64<RR>[1];\n    borrow w = write(data, layout(0, 1, 1, 1, false));\n{line}\n    release(w); drop(data); value \{ 0 }\n}"
    let s ← fixture source (← OPERATIONS)
    discard <| s.write "program" "preserve this output"
    let location := s!"main.vast:5:{(← (line.offset? fragment).must) + 1}: E_RESOURCE_LITERAL:"
    for mode in #["check", "build"] do
      let mut c ← cli
      c := c.args #[mode, "--manifest-path"] |>.arg (s.path / "app/Vastitas.toml")
      if mode == "build" then
        c := c.arg "-o" |>.arg (s.path / "program")
      let output ← c.output
      expect! !output.success
      let error := output.err
      expect! error.contains location && error.contains message, s!"{payload}: {error}"
      expect! (← IO.FS.readBinFile (s.path / "program")) == "preserve this output".toUTF8
  -- Payload syntax adds no pure function `f64`, no sizes and no new IR tag.
  rejected "resource fn main() -> Int { value { f64(1.5) } }" (← OPERATIONS) "E_NAME"
  rejected "resource fn main() -> Int { allocate x: F64<RR>[1.0]; drop(x); value { 0 } }"
      (← OPERATIONS) "E_PARSE"
  let s ← fixture (SELF_COPY.replace "f64_bits(4607182418800017408)" "f64(1.0)") (← OPERATIONS)
  let raw ← Place.of (← request s)
  let root ← module (← raw.get) "storage_example" (json% [])
  (← raw.pointer s!"{root}/resource_functions/0/body/2/action/value")["bits"].set (json% "0x1p0")
  discard <| assertRejected (← raw.get) "E_PROTOCOL"

@[test] def complex_views_preserve_elements_through_source_wire_and_native_execution : IO Unit := do
  let s ← fixture COMPLEX_BOUNDARIES (← OPERATIONS)
  success (← check s)
  let raw ← request s
  expect! (← kernel raw "check-entry")["ok"] == true
  success
      (← (← cli).args #["build", "--manifest-path"]
          |>.arg (s.path / "app/Vastitas.toml")
          |>.arg "-o"
          |>.arg (s.path / "program")
          |>.output)
  let result ← (Command.new (s.path / "program")).output
  expect! (← ran result) == exits 42
  for layout in #["layout(0, 1, 1, 1, false)", "layout(16, 1, 2, 3, true)"] do
    let invalid :=
        COMPLEX_BOUNDARIES.replace layout
            (layout.replaceFirst (if layout.startsWith "layout(16," then "16" else "0") "8")
    rejected invalid (← OPERATIONS) "E_RESOURCE_REGION"
  rejected
      (COMPLEX_BOUNDARIES.replace "read(parent, layout(0, 1, 1, 1, false))"
          "read(data, layout(8, 1, 1, 1, false))") (← OPERATIONS) "E_RESOURCE_LAYOUT"
  -- The original allocation is already fully initialized. Neither source nor
  -- forged wire input may reinterpret an imaginary component as a new real one.
  let root ← module raw "storage_example" (json% [])
  let changed ← Place.of raw
  let body ← changed.pointer s!"{root}/resource_functions/0/body"
  let padded ← (← (← body.items).findM?
      (fun statement => do
        return (← statement["action"]["layout"]["offset"].get) == toJson 16)).must
  padded["action"]["layout"]["offset"].set (json% 8)
  for operation in #["check", "check-entry"] do
    let rejected ← kernel (← changed.get) operation
    assertWireRejected rejected "E_RESOURCE_REGION"

@[test] def initialized_self_copy_is_checked_and_erased_before_native_generation : IO Unit := do
  let s ← fixture SELF_COPY (← OPERATIONS)
  success (← check s)
  let raw ← request s
  let source ← lowered raw
  expect! source.count "vq_storage_copy" == 0
  let output := s.path / "self-copy"
  success
      (← (← cli).args #["build", "--manifest-path"]
          |>.arg (s.path / "app/Vastitas.toml")
          |>.arg "-o"
          |>.arg output
          |>.output)
  let result ← (Command.new output).output
  expect! (← ran result) == exits 0
  -- The kernel must reject a forged returned source even though a self-copy
  -- would disappear from native instructions after successful checking.
  let changed ← Place.of raw
  let root ← module (← changed.get) "storage_example" (json% [])
  let action ← changed.pointer s!"{root}/resource_functions/0/body/5/action"
  expect! (← action["op"].get) == Json.str "copy"
  action["source"].set (json% "w")
  action["target"].set (json% "w")
  assertWireRejected (← kernel (← changed.get) "check-entry") "E_RESOURCE_LOAN"

@[test] def self_copy_does_not_bypass_access_initialization_or_suspension : IO Unit := do
  for mode in #["read", "write"] do
    rejected (SELF_COPY.replace "read_write(data" s!"{mode}(data") (← OPERATIONS)
        "E_RESOURCE_ACCESS"
  rejected (SELF_COPY.replace "fill(w, f64_bits(4607182418800017408));" "") (← OPERATIONS)
      "E_RESOURCE_INIT"
  rejected
      (SELF_COPY.replace "copy(l, l);"
          "borrow child = read(l, layout(8, 1, 1, 1, false)); copy(l, l); release(child);")
      (← OPERATIONS) "E_RESOURCE_LOAN"
  rejected (SELF_COPY.replace "copy(l, l);" "copy(w, w);") (← OPERATIONS) "E_RESOURCE_LOAN"

@[test] def sequential_branch_writes_preserve_only_common_initialization : IO Unit := do
  let branches := ((Array.range 64).map (fun i =>
                s!"if flag \{ store(output, 0, {2 * i}, f64_bits(0)); } \
                 else \{ store(output, 0, {2 * i + 1}, f64_bits(0)); }")).joined "\n"
  let main := s!"resource fn main() -> Int \{
            let flag: Bool = value \{ true };
            allocate data: F64<RR>[129];
            borrow output = write(data, layout(0, 1, 129, 1, false));
            store(output, 0, 128, f64_bits(0));
            {branches}
            release(output);
            borrow shared = read(data, layout(1024, 1, 1, 1, false));
            expect(shared, 0, 0, f64_bits(0));
            release(shared);
            drop(data);
            value \{ 42 }
        }"
  for source in #[main, main.replace "value { true }" "value { false }"] do
    let s ← fixture source (← OPERATIONS)
    expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  for offset in #[0, 8] do
    rejected (main.replace "layout(1024," s!"layout({offset},") (← OPERATIONS) "E_RESOURCE_INIT"
  rejected (main.replace "store(output, 0, 127," "store(output, 0, 129,") (← OPERATIONS)
      "E_RESOURCE_BOUNDS"
  let raw ← Place.of (← request (← fixture main (← OPERATIONS)))
  let root ← module (← raw.get) "storage_example" (json% [])
  let body ← raw.pointer s!"{root}/resource_functions/0/body"
  -- The common store is required by the independently checked raw program.
  discard <| body.remove 3
  let response ← kernel (← raw.get) "check-entry"
  assertWireRejected response "E_RESOURCE_INIT"

@[test] def cell_writes_initialize_padded_call_outputs_without_prefill : IO Unit := do
  let stores := (Array.range 2).flatMap (fun row =>
            (Array.range 3).map (fun column =>
                  s!"store(output, {row}, {column}, f64_bits({(row * 3 + column + 1).toFloat.toBits.toNat}));"))
  let expected := ((Array.range 2).flatMap (fun row =>
                (Array.range 3).map (fun column =>
                      s!"expect(input, {column}, {row}, f64_bits({(row * 3 + column + 1).toFloat.toBits.toNat}));"))).joined "\n"
  let main := s!"resource fn initialize(output: Write<F64<RR>, 2, 3> initializes) -> Unit \{
            if false \{ {stores.joined "\n"} } else \{ {stores.reverse.joined "\n"} }
            value \{ () }
        }
        resource fn main() -> Int \{
            allocate data: F64<RR>[12];
            borrow output = write(data, layout(8, 2, 3, 4, false));
            call initialize(output) -> ();
            release(output);
            borrow input = read(data, layout(8, 2, 3, 4, true));
            {expected}
            release(input);
            drop(data);
            value \{ 42 }
        }"
  let s ← fixture main (← OPERATIONS)
  success (← check s)
  let raw ← request s
  let response ← lowered raw
  expect! response.count "vq_storage_fill" == 0
  success
      (← (← cli).args #["build", "--manifest-path"]
          |>.arg (s.path / "app/Vastitas.toml")
          |>.arg "-o"
          |>.arg (s.path / "program")
          |>.output)
  let result ← (Command.new (s.path / "program")).output
  expect! (← ran result) == exits 42
  let some last := stores[5]? | throw <| IO.userError "no last store"
  rejected (main.replace last "") (← OPERATIONS) "E_RESOURCE_INIT"
  -- The untaken arm also needs a complete initialization guarantee. Tampered
  -- raw IR cannot reuse acceptance of the valid original source.
  let root ← module raw "storage_example" (json% [])
  let changed ← Place.of raw
  discard <| (← changed.pointer s!"{root}/resource_functions/0/body/0/yes").pop
  let response ← kernel (← changed.get) "check-entry"
  assertWireRejected response "E_RESOURCE_INIT"

@[test] def internal_gemm_cannot_supply_public_mathematical_authority : IO Unit := do
  let raw ← request (← fixture (← MAIN) (← OPERATIONS))
  let root ← module raw "storage_example" (json% [])
  let changed ← Place.of raw
  let span ← (← changed.get).pointer s!"{root}/resource_functions/0/body/0/span"
  (← changed.pointer s!"{root}/resource_functions/0/body/0").set
      (json% {"span": $(span),
       "kind": "action",
       "action": {"op": "gemm",
        "left": "a",
        "right": "b",
        "output": "c",
        "conjugate_left": false,
        "conjugate_right": false,
        "mode": "overwrite",
        "policy": "native_fast"}})
  let response ← kernel (← changed.get) "check-entry"
  assertWireRejected response "E_PROTOCOL"
  -- A missing span used to fail before the action decoder was reached,
  -- leaving the resource-only GEMM bypass untested.
  expect! (← response["diagnostics"][0]["message"].text).contains
        "unknown resource source operation",
    s!"{response.compress}"
  expect! (response.get? "lean_source").isNone

@[test] def package_resource_entry_builds_owned_returns_and_pure_fn_dispatch_together : IO Unit := do
  let s ← fixture (← MAIN) (← OPERATIONS)
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 0
  -- A changed runtime assertion is also a valid entry. It stops there.
  discard <| s.write "buffers/src/operations/mod.vast"
      ((← OPERATIONS).replace "expect(input, 0, 0, f64_bits(4613937818241073152))"
          "expect(input, 0, 0, f64_bits(0))")
  let run ← s.checkBuildAndRun "app/Vastitas.toml"
  expect! (run.status, run.stdout) == (1, "")
  expect! run.stderr.contains "E_NATIVE_EXPECT", run.stderr

@[test] def resource_wire_preserves_unresolved_names_and_rejects_misplaced_resource_functions : IO Unit := do
  let raw ← request (← fixture (← MAIN) (← OPERATIONS))
  expect! raw["version"] == currentProtocol
  let root ← module raw "storage_example" (json% [])
  expect! (← raw.pointer s!"{root}/resource_functions/0/body/0/callee") == Json.str "make"
  let accepted ← lowered raw
  expect! accepted.links "storage"
  -- Resource functions belong to a module, not to the envelope.
  let flat ← Place.of (← Test.request "fn main() -> Int { 42 }" "flat.vast")
  flat["resource_functions"].set (json% [])
  assertWireRejected (← kernel (← flat.get) "check") "E_PROTOCOL"

@[test] def raw_resource_wire_cannot_supply_checked_owners_targets_or_alias_evidence : IO Unit := do
  let raw ← request (← fixture (← MAIN) (← OPERATIONS))
  let root ← module raw "storage_example" (json% [])
  let operations ← module raw "storage_buffers" (json% ["operations"])
  for (pointer, key, value) in #[
    ("", "checked", json% true),
    ("", "namespace_receipt", json% {"units": 0}),
    (root, "resource_headers", json% []),
    (s!"{root}/resource_functions/0", "owner", json% "trusted"),
    (s!"{root}/resource_functions/0/body/0", "callee", json% 0),
    (s!"{root}/resource_functions/0/body/1/action", "disjoint", json% true),
    (s!"{operations}/resource_functions/0/body/0/action", "initialized", json% true),
    (s!"{operations}/resource_functions/0/body/0/action", "allocation", json% 1),
    (s!"{root}/resource_functions/0/value_body/result", "checked", json% true)] do
    let changed ← Place.of raw
    (← changed.pointer pointer)[key].set value
    let response ← kernel (← changed.get) "check-entry"
    expect! response["ok"] == false, s!"{pointer}/{key}: {response.compress}"
    assertWireRejected response "E_PROTOCOL"
  for field in #["arguments", "results"] do
    let changed ← Place.of raw
    (← changed.pointer s!"{root}/resource_functions/0/body/0")[field].set
        (toJson (Array.replicate 65 "name"))
    let response ← kernel (← changed.get) "check-entry"
    assertWireRejected response "E_RESOURCE_LIMIT"
  let changed ← Place.of raw
  let first ← (← changed.get).pointer s!"{root}/resource_functions/0/body/0"
  (← changed.pointer s!"{root}/resource_functions/0")["body"].set
      (toJson (Array.replicate 4097 first))
  -- A single oversized body is rejected by the wire decoder first.
  let response ← kernel (← changed.get) "check"
  assertWireRejected response "E_PROTOCOL"
  -- Individually decodable bodies must still share one global source budget.
  (← changed.pointer s!"{root}/resource_functions/0")["body"].set
      (toJson (Array.replicate 4096 first))
  let response ← kernel (← changed.get) "check"
  assertWireRejected response "E_RESOURCE_LIMIT"

/-- A resource function with exactly `statements` statements: an allocation,
a loan, fills, the release and the drop. -/
def filled (name : String) (statements : Nat) : String :=
  s!"resource fn {name}() -> Int \{\n    allocate d: F64<RR>[1];\n    borrow w = write(d, layout(0, 1, 1, 1, false));\n{FILL.times
      (statements - 4)}    release(w);\n    drop(d);\n    value \{ 42 }\n}\n"

/-- A resource function with `before` statements and then an `if` with `arm`
statements in its first arm and one in its second. -/
def branching (before : Nat) (arm : Nat) : String :=
  s!"resource fn main() -> Int \{\n    let flag: Bool = value \{ true };\n    allocate d: F64<RR>[1];\n    borrow w = write(d, layout(0, 1, 1, 1, false));\n{FILL.times
      (before - 3)}    if flag \{\n{FILL.times
      arm}    } else \{\n{FILL}    }\n    release(w);\n    drop(d);\n    value \{ 42 }\n}\n"

/-- A resource function whose statements are `values` `value` statements. -/
def valued (name : String) (values : Nat) : String :=
  let statements :=
      String.join ((Array.range values).map
          (fun index => s!"    let k{index}: Int = value \{ {index} };\n")).toList
  s!"resource fn {name}() -> Int \{\n{statements}    value \{ 42 }\n}\n"

/-- The whole rendered rejection of `app`, which must be one diagnostic line. -/
def limit (s : Scratch) : IO String := do
  let error ← expectCode (← check s) "E_RESOURCE_LIMIT"
  expect! error.textLines.size == 1, error
  return error

/-- The kernel's decoder refuses a function body beyond its bound, and the
checker refuses a program with more than 4096 `value` blocks, each without
a place in the source. The frontend measures both and reports each at the
function, as a limit of resource programs (#704). -/
@[test] def statement_and_value_block_limits_are_reported_at_the_function : IO Unit := do
  let STATEMENTS := "E_RESOURCE_LIMIT: resource function exceeds the limit of 4096 statements\n"
  let VALUES := "E_RESOURCE_LIMIT: the resource functions of the program exceed the limit of 4096 `value` blocks\n"
  let preamble := "fn helper() -> Int { 1 }\n\n"
  -- One statement more than the decoder reads.
  let error ← limit (← packages none s!"{preamble}{filled "main" 4097}")
  expect! error.endsWith s!"app/main.vast:3:1: {STATEMENTS}", error
  -- The decoder reads 4096 statements. The checker then refuses the work
  -- of the function, at the function.
  let error ← limit (← packages none s!"{preamble}{filled "main" 4096}")
  expect! error.contains "app/main.vast:3:1: E_RESOURCE_LIMIT: " && error.contains "expanded steps",
    error
  -- The statements of an arm count with the statements up to its `if`:
  -- 2000 statements, the `if`, and 2096 statements of its arm.
  let error ← limit (← packages none (branching 2000 2096))
  expect! error.endsWith s!"app/main.vast:1:1: {STATEMENTS}", error
  let error ← limit (← packages none (branching 2000 2095))
  expect! error.contains "app/main.vast:1:1: E_RESOURCE_LIMIT: " && !error.endsWith STATEMENTS,
    error
  -- 4096 `value` statements and the `value` block of the function.
  let error ← limit (← packages none s!"{preamble}{valued "main" 4096}")
  expect! error.endsWith s!"app/main.vast:3:1: {VALUES}", error
  -- The limit holds for the program: 2049 blocks in a dependency and 2048
  -- in the root package. The function that passes the limit is reported.
  let library := s!"pub {valued "helper" 2048}"
  let error ← limit (← packages (some library) s!"{preamble}{valued "main" 2047}")
  expect! error.endsWith s!"app/main.vast:3:1: {VALUES}", error
  -- 4096 blocks are within the limit, in one function and in two.
  for s in #[
    (← packages none (valued "main" 4095)),
    (← packages (some library) (valued "main" 2046))] do
    let output ← check s
    expect! !output.success
    let error := output.err
    expect! !error.contains "`value` blocks" && !error.contains "Vastitas.toml:1:1", error

/-- The kernel keeps both bounds for a request that the frontend did not
write, and the frontend measures what the kernel measures. -/
@[test] def raw_resource_wire_keeps_the_statement_and_value_block_bounds : IO Unit := do
  let body := "/packages/0/modules/0/resource_functions/0/body"
  let decodes := fun (raw : Json) => do
    let response ← kernel raw "check"
    expect! response["ok"] == false, s!"{response.compress}"
    return response["diagnostics"][0]["code"] != "E_PROTOCOL"
  -- The decoder's bound on one body, with and without a branch.
  let raw ← Place.of (← request (← packages none (filled "main" 4096)))
  expect! (← decodes (← raw.get))
  let statements ← raw.pointer body
  statements.push (← statements[2].get)
  let response ← kernel (← raw.get) "check"
  assertWireRejected response "E_PROTOCOL"
  expect! response["diagnostics"][0]["message"] == "resource source exceeds decoding depth bound"
  let raw ← Place.of (← request (← packages none (branching 2000 2095)))
  expect! (← decodes (← raw.get))
  let branch ← raw.pointer s!"{body}/2000"
  expect! (← branch["kind"].get) == Json.str "branch_value"
  let arm := branch["yes"]
  expect! (← arm.items).size == 2095
  arm.push (← arm[0].get)
  expect! !(← decodes (← raw.get))
  -- 4096 `value` blocks pass the bound of the checker, and 4097 do not.
  let raw ← Place.of (← request (← packages none (valued "main" 4095)))
  let response ← kernel (← raw.get) "check"
  expect! response["ok"] == false, s!"{response.compress}"
  expect! response["diagnostics"][0]["code"] != "E_CAPTURE", s!"{response.compress}"
  let statements ← raw.pointer body
  let extra ← Place.of (← statements[0].get)
  extra["name"].set (json% "extra")
  statements.push (← extra.get)
  let response ← kernel (← raw.get) "check"
  assertWireRejected response "E_CAPTURE"
  expect! (← response["diagnostics"][0]["message"].text).contains "pure-fragment",
    s!"{response.compress}"

@[test] def resource_source_enforces_move_borrow_initialization_and_name_scopes : IO Unit := do
  rejected ((← MAIN).replace "drop(returned);" "drop(data); drop(returned);") (← OPERATIONS)
      "E_RESOURCE_MOVE"
  rejected (← MAIN) ((← OPERATIONS).replace "fill(output, f64_bits(4613937818241073152));" "")
      "E_RESOURCE_TYPE"
  rejected (← MAIN) ((← OPERATIONS).replace "pub resource fn inspect" "resource fn inspect")
      "E_VISIBILITY"
  rejected (← MAIN)
      s!"{(← OPERATIONS)}\nresource fn invalid() -> Unit \{ drop(missing); value \{ () } }"
      "E_RESOURCE_NAME"
  rejected (← MAIN)
      ((← OPERATIONS).replace "expect(input, 0, 0, f64_bits(4613937818241073152));"
          "fill(input, f64_bits(0));") "E_RESOURCE_ACCESS"
  rejected
      (← checkedReplace (← MAIN) "if increment(answer(40)) == 42 { 0 } else { 1 }"
          "let data: Int = 1; data") (← OPERATIONS) "E_SHADOW"
  rejected ((← MAIN).replace "fn(x: Int) -> Int { x + 1 }" "fn(data: Int) -> Int { data + 1 }")
      (← OPERATIONS) "E_CAPTURE"
  rejected (← checkedReplace (← MAIN) "if increment(answer(40)) == 42 { 0 } else { 1 }" "make()")
      (← OPERATIONS) "E_TYPE"
  rejected ((← MAIN).replace "call make() -> (data);" "call answer() -> (data);") (← OPERATIONS)
      "E_TYPE"
  rejected (← MAIN) ((← OPERATIONS).replace "F64<RR>[8]" "F64<RR>[18446744073709551616]")
      "E_RESOURCE_LIMIT"
  rejected (← MAIN) ((← OPERATIONS).replace "value { () }" "value { true }") "E_TYPE"

@[test] def resource_source_keeps_nonwinning_pure_bodies_and_library_entry_rules : IO Unit := do
  rejected
      ((← MAIN).replace "fn answer(x: Number) -> Int { 0 }" "fn answer(x: Number) -> Int { true }")
      (← OPERATIONS) "E_TYPE"
  let s ← fixture "use buffers::make; fn main() -> Int { 42 }" (← OPERATIONS)
  success (← check s)
  let raw ← request s
  let response ← lowered raw
  expect! !response.links "storage"
  expect! !response.ir.contains "storage"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  discard <| s.write "app/src/main.vast" "use buffers::make;"
  success (← check s)
  let response ← kernel (← request s) "check-entry"
  assertWireRejected response "E_MAIN"

@[test] def moves_and_borrowed_views_replay_in_both_resource_branches : IO Unit := do
  let source :=
      (SELF_COPY.replace "copy(l, l);"
              "if true { transpose(l); transpose(l); copy(l, l); } else { copy(l, l); }").replace
          "drop(data);" "move data -> next; drop(next);"
  let wire ← request (← fixture source (← OPERATIONS))
  let good ← kernel wire "check"
  expect! good["ok"] == true, s!"{good.compress}"
  for (old, new) in #[
    ("if true {", "if false{"),
    ("transpose(l);", "transpose(w);"),
    ("else { copy(l, l);", "else { copy(w, l);"),
    ("move data -> next", "move next -> data"),
    ("drop(next)", "drop(data)")] do
    let changed := source.replaceFirst old new
    expect! source != changed
    expect! source.utf8ByteSize == changed.utf8ByteSize
    let stale ← Place.of wire
    stale["root_source"]["text"].set (toJson changed)
    let rejected ← kernel (← stale.get) "check"
    assertWireRejected rejected "E_RESOURCE_SOURCE"

end Vastitas.Test.ResourceSource
