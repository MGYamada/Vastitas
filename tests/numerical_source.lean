import tests.common

namespace Vastitas.Test.NumericalSource

open Lean (Json toJson)
open System (FilePath)

def MAIN : IO String := read "examples/packages/numerical/numerical/src/main.vast"

def REAL : IO String := read "examples/packages/numerical/numerical/src/real/mod.vast"

def COMPLEX : IO String := read "examples/packages/numerical/numerical/src/complex/mod.vast"

def PROFILES : IO String := read "examples/packages/numerical/numerical/src/profiles/mod.vast"

def TRANSFORMS : IO String := read "examples/packages/numerical/linear-transforms/src/main.vast"

def NETWORK_REAL : IO String := read "examples/packages/numerical/finite_network/src/real/mod.vast"

def NETWORK_COMPLEX : IO String :=
  read "examples/packages/numerical/finite_network/src/complex/mod.vast"

def EVALUATION : IO String := read "examples/packages/numerical/vector-evaluation/src/main.vast"

def CELLS : IO String := read "examples/packages/numerical/vector-cells/src/main.vast"

def fixture (real : String) : IO Scratch := do
  examplePackage "public numerical" "examples/packages/numerical/numerical"
      #[("src/real/mod.vast", real)]

def module (raw : Place) (name : String) : IO Place := do
  (← (← raw["packages"][0]["modules"].items).findM?
      (fun m => do return (← m["path"].get) == json% [$(name)])).must

-- Exercise two activation levels and both destination modes using the same
-- real/complex numerical payloads as the direct-call fixture.
def withInterfaces (source : String) (profile : String) : String :=
  let header :=
      s!"u: Space<super::profiles::{profile}, 2>, v: Space<super::profiles::{profile}, 3>, \
         w: Space<super::profiles::{profile}, 2>, bu: Basis<u>, bv: Basis<v>, bw: Basis<w>, \
         left: ReadMap<bv, bw>, right: ReadMap<bu, bv>"
  let source :=
      (source.replace "gemm(left, right, destination, overwrite, NativeFast);"
              "call forward(u, v, w, bu, bv, bw, left, right, destination) -> ();").replace
          "gemm(left, right, accumulated, accumulate, NativeFast);"
          "call add_product(u, v, w, bu, bv, bw, left, right, accumulated) -> ();"
  s!"{source}\nresource fn forward({header}, destination: WriteMap<bu, bw> initializes) -> Unit \{
            call multiply_into(u, v, w, bu, bv, bw, left, right, destination) -> ();
            value \{ () }
        }
        resource fn multiply_into({header}, destination: WriteMap<bu, bw> initializes) -> Unit \{
            gemm(left, right, destination, overwrite, NativeFast);
            value \{ () }
        }
        resource fn add_product({header}, accumulated: ReadWriteMap<bu, bw>) -> Unit \{
            gemm(left, right, accumulated, accumulate, NativeFast);
            value \{ () }
        }"

-- The two precisions call exactly the same forwarding and multiply functions.
def both (module : String) (profile : String) : IO String := do
  let narrow := (← binary32Fixture module).replace "fn product()" "fn product32()"
  return withInterfaces s!"{module}\n{narrow}" profile

def fourProducts : IO Scratch := do
  -- The two precisions call exactly the same forwarding and multiply functions.
  let s ← fixture (← both (← REAL) "RealSmooth")
  discard <| s.write "src/complex/mod.vast" (← both (← COMPLEX) "ComplexSmooth")
  discard <| s.write "src/main.vast"
      ((← MAIN).replace "value { 0 }"
          "call real::product32() -> (); call complex::product32() -> (); value { 0 }")
  return s

def command (s : Scratch) (mode : String) : IO Command := do
  s.command mode "Vastitas.toml"

def captured (s : Scratch) : IO Json := do
  s.captured "Vastitas.toml" currentProtocol

def rejection (s : Scratch) (code : String) : IO Unit := do
  let output ← (← command s "check").output
  expect! !output.success, "unexpected acceptance"
  discard <| expectCode output code

def numericalBody (raw : Place) (name : String) : IO Place := do
  return (← module raw name)["resource_functions"][0]["body"]

def localOperation (body : Place) (name : String) : IO Place := do
  return (← (← (← body.items).findM?
          (fun statement => do
            return (← statement["operation"]["name"].get) == Json.str name)).must)["operation"]

def ownedResultSource (complex : Bool) : String :=
  let profile := if complex then "ComplexSmooth" else "RealSmooth"
  let scalar := if complex then "F64<CC>" else "F64<RR>"
  let width := if complex then 16 else 8
  let literal := fun (real : Float) (imaginary : Float) =>
    if complex then
      s!"complex_bits({real.toBits.toNat}, {imaginary.toBits.toNat})"
      else s!"f64_bits({real.toBits.toNat})"
  let initial := literal 2.0 3.0
  let changed := literal 4.0 5.0
  let one := literal 1.0 0.0
  let header :=
      s!"u: Space<super::profiles::{profile}, 1>, bu: Basis<u>, w: Space<super::profiles::{profile}, 1>, bw: Basis<w>"
  s!"pub resource fn product() -> Unit \{
            space u = linear(super::profiles::{profile}, 1); basis bu = basis(u);
            space w = linear(super::profiles::{profile}, 1); basis bw = basis(w);
            call create(u, bu, w, bw) -> (created);
            call relay(u, bu, w, bw, created) -> (updated);
            move updated -> moved;
            borrow result = read(moved, layout({width}, 1, 1, 3, false));
            expect(result, 0, 0, {changed}); map left = view(result, moved);
            allocate identity: {scalar}[1];
            borrow initialize = write(identity, layout(0, 1, 1, 1, false));
            fill(initialize, {one}); release(initialize);
            borrow input = read(identity, layout(0, 1, 1, 1, false));
            map right = view(input, bu, bu);
            allocate output: {scalar}[1]; borrow destination = write(output, layout(0, 1, 1, 1, false));
            map target = view(destination, bu, bw);
            gemm(left, right, target, overwrite, NativeFast);
            release(destination); release(input); release(result); drop(moved); drop(identity);
            borrow final = read(output, layout(0, 1, 1, 1, false));
            expect(final, 0, 0, {changed}); release(final); drop(output); value \{ () }
        }
        resource fn create({header}) returns (result: OwnedMap<bu, bw>) -> Unit \{
            allocate buffer: {scalar}[5];
            borrow write = write(buffer, layout({width}, 1, 1, 3, false));
            fill(write, {initial}); release(write);
            map result = owned(buffer, layout({width}, 1, 1, 3, false), bu, bw);
            value \{ () }
        }
        resource fn relay({header}, input: OwnedMap<bu, bw>) returns (result: OwnedMap<bu, bw>) -> Unit \{
            call update(u, bu, w, bw, input) -> (result); value \{ () }
        }
        resource fn update({header}, input: OwnedMap<bu, bw>) returns (input: OwnedMap<bu, bw>) -> Unit \{
            borrow change = read_write(input);
            map coordinates = view(change, input);
            fill(change, {changed}); release(change); value \{ () }
        }"

@[test] def owned_numerical_results_preserve_identity_storage_and_reject_forged_contracts : IO Unit := do
  let source := ownedResultSource false
  let s ← fixture source
  discard <| s.write "src/complex/mod.vast" (ownedResultSource true)
  success (← (← command s "check").output)
  let raw ← captured s
  let generated ← lowered raw
  expect! generated.count "vq_storage_allocate" == 6
  expect! generated.count "vq_storage_gemm" == 2
  expect! generated.count "vq_storage_copy" == 0
  for (before, after, code) in #[
    ("returns (result: OwnedMap<bu, bw>)",
     "returns (result: OwnedMap<bw, bu>)",
     "E_NUMERICAL_TYPE"),
    ("fill(write, f64_bits(4611686018427387904));", "", "E_RESOURCE_INIT"),
    ("fill(write, f64_bits(4611686018427387904)); release(write);",
     "fill(write, f64_bits(4611686018427387904));",
     "E_RESOURCE_LOAN"),
    ("call relay(u, bu, w, bw, created)", "call relay(w, bw, u, bu, created)", "E_NUMERICAL_TYPE"),
    ("move updated -> moved;", "drop(created); move updated -> moved;", "E_RESOURCE_MOVE"),
    ("layout(8, 1, 1, 3, false));\n            expect(result",
     "layout(0, 1, 1, 3, false));\n            expect(result",
     "E_RESOURCE_INIT"),
    ("map left = view(result, moved);",
     "transpose(result); map left = view(result, moved);",
     "E_NUMERICAL_TYPE"),
    ("value { () }\n        }\n        resource fn relay",
     "drop(buffer); value { () }\n        }\n        resource fn relay",
     "E_RESOURCE_MOVE"),
    ("returns (input: OwnedMap<bu, bw>)",
     "returns (input: OwnedMap<bu, bw>, input: OwnedMap<bu, bw>)",
     "E_RESOURCE_TYPE"),
    ("fill(change, f64_bits(4616189618054758400)); release(change);",
     "fill(change, f64_bits(4616189618054758400));",
     "E_RESOURCE_ESCAPE")] do
    expect! source.contains before, s!"ineffective mutation: {before}"
    rejection (← fixture (source.replace before after)) code
  for (replacement, code) in #[
    (json% {"kind": "owned_map", "source": "bu", "target": "bw", "checked": true}, "E_PROTOCOL"),
    (json% {"kind": "owned_map", "source": "bu", "target": "input"}, "E_NUMERICAL_TYPE"),
    (json% {"kind": "owned_map", "source": "bu", "target": "missing"}, "E_RESOURCE_NAME"),
    (json% {"kind": "owned_map", "source": "bu", "target": "bw", "allocation": 0}, "E_PROTOCOL")] do
    let altered ← Place.of raw
    (← module altered "real")["resource_functions"][3]["results"][0]["type"].set replacement
    assertWireRejected (← kernel (← altered.get) "check-entry") code
  let localBasis :=
      source.replace "map result = owned(buffer, layout(8, 1, 1, 3, false), bu, bw);"
          "basis local = basis(w); map result = owned(buffer, layout(8, 1, 1, 3, false), bu, local);"
  rejection (← fixture localBasis) "E_NUMERICAL_TYPE"
  rejection
      (← fixture
          (localBasis.replace "returns (result: OwnedMap<bu, bw>)"
              "returns (result: OwnedMap<bu, local>)")) "E_RESOURCE_NAME"
  let duplicateInput :=
      source.replace "call relay(u, bu, w, bw, created)"
              "call duplicated(u, bu, w, bw, created, created)" ++
          "\nresource fn duplicated(u: Space<super::profiles::RealSmooth, 1>, bu: Basis<u>,
         w: Space<super::profiles::RealSmooth, 1>, bw: Basis<w>,
         input: OwnedMap<bu, bw>, other: OwnedMap<bu, bw>) -> Unit {
            drop(input); drop(other); value { () }
         }"
  rejection (← fixture duplicateInput) "E_RESOURCE_MOVE"

@[test] def owned_numerical_results_build_without_openblas : IO Unit := do
  let withoutGemm := fun complex =>
    (ownedResultSource complex).replace "gemm(left, right, target, overwrite, NativeFast);"
        "copy(result, destination);"
  let s ← fixture (withoutGemm false)
  discard <| s.write "src/complex/mod.vast" (withoutGemm true)
  let response ← lowered (← captured s)
  expect! !response.links "gemm"
  success (← (← command s "build").args #["-o", "program"] |>.output)
  let output ← (Command.new (s.path / "program")).output
  -- The example's entry point returns 0 (#836).
  expect! (← ran output) == exits 0

@[test ignore "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
def owned_numerical_results_build_execute_real_complex_transfers : IO Unit := do
  let options ← numericalBuildOptions
  let s ← fixture (ownedResultSource false)
  discard <| s.write "src/complex/mod.vast" (ownedResultSource true)
  let mut build ← command s "build"
  build := build.args #["-o", "program"] |>.args options
  success (← build.output)
  let output ← (Command.new (s.path / "program")).output
  -- The example's entry point returns 0 (#836).
  expect! (← ran output) == exits 0

def coefficientSource (complex : Bool) : String :=
  let profile := if complex then "ComplexSmooth" else "RealSmooth"
  let scalar := if complex then "F64<CC>" else "F64<RR>"
  let literal := fun (real : Float) (imaginary : Float) =>
    if complex then
      s!"complex_bits({real.toBits.toNat}, {imaginary.toBits.toNat})"
      else s!"f64_bits({real.toBits.toNat})"
  let a := literal (if complex then 1.0 else 2.0) 1.0
  let b := literal (if complex then 2.0 else 0.25) 0.0
  let two := literal 2.0 0.0
  let half := literal 0.5 0.0
  let changed := literal (if complex then 0.0 else 2.0) 1.0
  let first := literal (if complex then 2.0 else 0.75) 10.0
  let second := literal (if complex then -1.0 else 1.375) 7.0
  s!"pub resource fn product() -> Unit \{
            space u = linear(super::profiles::{profile}, 1); basis bu = basis(u);
            allocate a: {scalar}[1]; allocate b: {scalar}[1];
            allocate c: {scalar}[1]; allocate factor: {scalar}[1];
            borrow wa = write(a, layout(0, 1, 1, 1, false)); fill(wa, {a}); release(wa);
            borrow wb = write(b, layout(0, 1, 1, 1, false)); fill(wb, {b}); release(wb);
            borrow ra = read(a, layout(0, 1, 1, 1, false));
            borrow rb = read(b, layout(0, 1, 1, 1, false));
            map left = view(ra, bu, bu); map right = view(rb, bu, bu);
            borrow wf = write(factor, layout(0, 1, 1, 1, false));
            map computed = view(wf, bu, bu);
            gemm(left, right, computed, overwrite, NativeFast); release(wf);
            borrow wc = write(c, layout(0, 1, 1, 1, false));
            map destination = view(wc, bu, bu);
            gemm(left, right, destination, overwrite, NativeFast, alpha={two}); release(wc);
            borrow rf = read(factor, layout(0, 1, 1, 1, false));
            borrow updated = read_write(c, layout(0, 1, 1, 1, false));
            map accumulator = view(updated, bu, bu);
            call update(u, bu, left, right, accumulator, rf) -> ();
            expect(updated, 0, 0, {first}); release(rf);
            borrow change = write(factor, layout(0, 1, 1, 1, false));
            fill(change, {changed}); release(change);
            borrow rf_again = read(factor, layout(0, 1, 1, 1, false));
            call update(u, bu, left, right, accumulator, rf_again) -> ();
            expect(updated, 0, 0, {second});
            release(rf_again); release(updated); release(rb); release(ra);
            drop(factor); drop(c); drop(b); drop(a); value \{ () }
        }
        resource fn update(u: Space<super::profiles::{profile}, 1>, bu: Basis<u>,
            left: ReadMap<bu, bu>, right: ReadMap<bu, bu>, output: ReadWriteMap<bu, bu>,
            factor: Read<{scalar}, 1, 1>) -> Unit \{
            gemm(left, right, output, accumulate, NativeFast, alpha=coefficient(factor), beta={half});
            value \{ () }
        }"

def exactCoefficientSource (complex : Bool) : String :=
  ((((coefficientSource complex).replace "f64_bits(4611686018427387904)" "f64(0x1p1)").replace
              "f64_bits(4602678819172646912)" "f64(0.5)").replace
          "complex_bits(4611686018427387904, 0)" "complex(0x1p1, 0)").replace
      "complex_bits(4602678819172646912, 0)" "complex(0.5, 0x0p0)"

@[test] def exact_gemm_coefficients_keep_the_existing_real_and_complex_wire : IO Unit := do
  let s ← fixture (exactCoefficientSource false)
  discard <| s.write "src/complex/mod.vast" (exactCoefficientSource true)
  success (← (← command s "check").output)
  let payload := fun () => do
    let wire ← Place.of (← captured s)
    expect! (← kernel (← wire.get) "check-entry")["ok"] == true
    let source := wire["root_source"]
    let mut paths := #[]
    let mut offset : Nat := 0
    for row in ← (← source["files"].get).items do
      -- A label names the file's path in the package (#1046).
      let path ← row["path"].text
      let relative ← (path.after? "numerical_example@0.1.0/").must
      let text ← read (s.path / relative)
      expect! row["offset"] == offset
      let expected ← if row["offset"] == (← source["offset"].get) then
          source["text"].get
        else
          pure
              row["text"]
      expect! expected.text? == some text
      offset := offset + (text.utf8ByteSize + 1)
      paths := paths.push path
    -- The two spellings have different physical texts and byte offsets.
    -- Keep every file name and the complete decoded numerical payload.
    source["files"].set (toJson paths)
    removeSpans wire
    return wire
  let exact ← payload ()
  discard <| s.write "src/real/mod.vast" (coefficientSource false)
  discard <| s.write "src/complex/mod.vast" (coefficientSource true)
  expect! (← exact.get) == (← (← payload ()).get)

def halfAccumulated (source : String) (complex : Bool) : IO String := do
  let literal := fun (real : Float) (imaginary : Float) =>
    if complex then
      s!"complex_bits({real.toBits.toNat}, {imaginary.toBits.toNat})"
      else s!"f64_bits({real.toBits.toNat})"
  let mut result :=
      source.replace "gemm(left, right, accumulated, accumulate, NativeFast);"
          s!"gemm(left, right, accumulated, accumulate, NativeFast, beta={literal 0.5 0.0});"
  let products :=
      if complex then
        #[#[(1.0, 2.0), (0.0, 3.0)], #[(2.0, 0.0), (2.0, 0.0)]]
        else #[#[(58.0, 0.0), (64.0, 0.0)], #[(139.0, 0.0), (154.0, 0.0)]]
  for (i, row) in products.enumerated do
    for (j, (real, imaginary)) in row.enumerated do
      let old := s!"expect(updated, {i}, {j}, {literal (2.0 * real) (2.0 * imaginary)});"
      expect! result.contains old
      result :=
          result.replace old
              s!"expect(updated, {i}, {j}, {literal (1.5 * real) (1.5 * imaginary)});"
  return result

@[test] def numerical_coefficients_check_actual_computed_scalar_loans_and_strict_wire : IO Unit := do
  let s ← fixture (coefficientSource false)
  discard <| s.write "src/complex/mod.vast" (coefficientSource true)
  success (← (← command s "check").output)
  let raw ← captured s
  let generated ← lowered raw
  -- Six products have a coefficient. The other two end with zeros only.
  let products := generated.calls "vq_storage_gemm"
  let none := ", i64 0".times 10 ++ ")"
  expect! products.size == 8
  expect! (products.filter (·.endsWith none)).size == 2, s!"{repr products}"
  expect! generated.count "vq_storage_allocate" == 8
  expect! generated.count "vq_storage_copy" == 0
  for (value, code) in #[
    (Json.null, "E_PROTOCOL"),
    (json% {"kind": "loan", "loan": "output"}, "E_RESOURCE_LOAN"),
    (json% {"kind": "literal", "value": {"kind": "complex_f64", "real": 0, "imaginary": 0}},
     "E_RESOURCE_COEFFICIENT"),
    (json% {"kind": "loan", "loan": "factor", "checked": true}, "E_PROTOCOL")] do
    let altered ← Place.of raw
    (← module altered "real")["resource_functions"][1]["body"][0]["operation"]["alpha"].set value
    assertWireRejected (← kernel (← altered.get) "check-entry") code
  let source := coefficientSource false
  for (before, after, code) in #[
    ("alpha=coefficient(factor)", "alpha=coefficient(output)", "E_RESOURCE_LOAN"),
    ("alpha=coefficient(factor)", "alpha=complex_bits(0, 0)", "E_RESOURCE_COEFFICIENT"),
    ("NativeFast, alpha=f64_bits", "NativeFast, beta=f64_bits", "E_RESOURCE_COEFFICIENT"),
    ("alpha=coefficient(factor)", "alpha=f64_bits(0), alpha=f64_bits(0)", "E_DUPLICATE"),
    ("call update(u, bu, left, right, accumulator, rf)",
     "gemm(left, right, accumulator, accumulate, NativeFast, alpha=coefficient(updated)); call update(u, bu, left, right, accumulator, rf)",
     "E_RESOURCE_COEFFICIENT")] do
    expect! source.contains before
    rejection (← fixture (source.replace before after)) code

@[test] def numerical_inputs_preserve_nominal_contracts_and_emit_without_extra_storage : IO Unit := do
  let s ← fixture (withInterfaces (← REAL) "RealSmooth")
  discard <| s.write "src/complex/mod.vast" (withInterfaces (← COMPLEX) "ComplexSmooth")
  success (← (← command s "check").output)
  let generated ← lowered (← captured s)
  expect! generated.count "vq_storage_gemm" == 4
  expect! generated.count "vq_storage_allocate" == 6
  expect! generated.count "vq_storage_copy" == 0
  -- Even a library/pure entry checks each original numerical contract/body.
  discard <| s.write "src/main.vast" "mod profiles; mod real; mod complex; fn main() -> Int { 42 }"
  let response ← lowered (← captured s)
  expect! !response.links "gemm"
  expect! !response.links "storage"

@[test] def numerical_input_source_rejects_wrong_dependencies_permissions_and_postconditions : IO Unit := do
  let source := withInterfaces (← REAL) "RealSmooth"
  for (before, after, code) in #[
    ("call forward(u, v, w", "call forward(w, v, w", "E_NUMERICAL_TYPE"),
    ("bu: Basis<u>", "bu: Basis<w>", "E_NUMERICAL_TYPE"),
    ("bu: Basis<u>", "bu: Basis<bu>", "E_RESOURCE_NAME"),
    ("u: Space<super::profiles::RealSmooth, 2>",
     "u: Space<super::profiles::RealSmooth, 3>",
     "E_NUMERICAL_TYPE"),
    ("v: Space<super::profiles::RealSmooth, 3>", "v: Basis<u>", "E_NUMERICAL_TYPE"),
    ("right: ReadMap<bu, bv>", "right: ReadMap<bv, bu>", "E_NUMERICAL_TYPE"),
    ("left: ReadMap<bv, bw>", "left: WriteMap<bv, bw>", "E_RESOURCE_ACCESS"),
    ("gemm(left, right, destination, overwrite, NativeFast);", "", "E_RESOURCE_INIT"),
    ("gemm(left, right, destination, overwrite, NativeFast);",
     "fill(destination, f64_bits(0));",
     "E_RESOURCE_LOAN"),
    ("call forward(u, v, w", "transpose(output); call forward(u, v, w", "E_NUMERICAL_TYPE")] do
    expect! source.contains before, s!"missing mutation {before}"
    let s ← fixture (source.replace before after)
    rejection s code

@[test] def numerical_input_wire_rechecks_headers_and_rejects_forged_metadata : IO Unit := do
  let s ← fixture (withInterfaces (← REAL) "RealSmooth")
  let raw ← captured s
  expect! (← kernel raw "check")["ok"] == true
  for unused in #[false, true] do
    let raw ← Place.of raw
    if unused then
      discard <| s.write "src/main.vast"
          "mod profiles; mod real; mod complex; fn main() -> Int { 42 }"
      raw.set (← captured s)
    for (index, key, value, code) in #[
      (0, "dimension", json% 3, "E_NUMERICAL_TYPE"),
      (3, "space", json% "w", "E_NUMERICAL_TYPE"),
      (3, "space", json% "bu", "E_RESOURCE_NAME"),
      (6, "source", json% "bu", "E_NUMERICAL_TYPE"),
      (6, "access", json% "write", "E_RESOURCE_ACCESS"),
      (6, "checked_id", json% 7, "E_PROTOCOL"),
      (8, "proof", json% true, "E_PROTOCOL")] do
      let altered ← Place.of (← raw.get)
      (← module altered "real")["resource_functions"][2]["parameters"][index][key].set value
      discard <| assertRejected (← altered.get) code
    let altered ← Place.of (← raw.get)
    (← module altered
            "real")["resource_functions"][2]["parameters"][0]["implementation"]["checked_id"].set
        (json% 12)
    discard <| assertRejected (← altered.get) "E_PROTOCOL"

@[test] def public_numerical_check_and_emit_do_not_require_openblas : IO Unit := do
  let s ← fixture (← REAL)
  success (← (← command s "check").output)
  let raw ← captured s
  let response ← lowered raw
  expect! response.links "storage"
  expect! response.links "gemm"
  let generated := response
  expect! generated.count "vq_storage_gemm" == 4
  let artifact ← s.write "program" "existing artifact"
  let output ← (← command s "build").args #["-o", "program"] |>.output
  expect! !output.success
  expect! output.err.contains "--openblas-prefix", s!"{repr output}"
  expect! (← IO.FS.readBinFile artifact) == "existing artifact".toUTF8
  -- Unused numerical bodies are still checked, but do not force a native
  -- numerical dependency into a pure executable.
  discard <| s.write "src/main.vast" "mod profiles; mod real; mod complex; fn main() -> Int { 42 }"
  let response ← lowered (← captured s)
  expect! !response.links "gemm"
  expect! (← s.checkBuildAndRun "Vastitas.toml") == exits 42
  discard <| s.write "src/real/mod.vast"
      ((← REAL).replace "map destination = view(output, bu, bw)"
          "map destination = view(output, bw, bw)")
  rejection s "E_NUMERICAL_TYPE"

@[test] def public_products_reject_nominal_resource_and_scope_errors : IO Unit := do
  for (before, after, code) in #[
    ("map destination = view(output, bu, bw)",
     "map destination = view(output, bw, bw)",
     "E_NUMERICAL_TYPE"),
    ("map right = view(input_b, bu, bv)",
     "basis another = basis(v); map right = view(input_b, bu, another)",
     "E_NUMERICAL_TYPE"),
    ("map right = view(input_b, bu, bv)",
     "space other = linear(super::profiles::RealSmooth, 3); basis another = basis(other); map right = view(input_b, bu, another)",
     "E_NUMERICAL_TYPE"),
    ("super::profiles::RealSmooth", "super::profiles::ComplexSmooth", "E_NUMERICAL_TYPE"),
    ("super::profiles::RealSmooth", "super::profiles::RealCoefficients", "E_NUMERICAL_TYPE"),
    ("map left = view(input_a, bv, bw)", "map left = view(input_a, bu, bw)", "E_NUMERICAL_TYPE"),
    ("gemm(left, right, destination, overwrite",
     "transpose(input_a); gemm(left, right, destination, overwrite",
     "E_NUMERICAL_TYPE"),
    ("gemm(left, right, destination, overwrite",
     "transpose(output); gemm(left, right, destination, overwrite",
     "E_NUMERICAL_TYPE"),
    ("gemm(left, right, destination, overwrite",
     "release(input_a); gemm(left, right, destination, overwrite",
     "E_NUMERICAL_TYPE"),
    ("gemm(left, right, destination, overwrite",
     "borrow child = read(input_a, layout(0, 2, 3, 2, false)); gemm(left, right, destination, overwrite",
     "E_NUMERICAL_TYPE"),
    ("gemm(left, right, destination, overwrite",
     "gemm(left, right, destination, accumulate",
     "E_RESOURCE_GEMM"),
    ("gemm(left, right, destination, overwrite",
     "gemm(input_a, right, destination, overwrite",
     "E_NUMERICAL_TYPE"),
    ("basis bu = basis(u);", "if true { basis bu = basis(u); } else {}", "E_RESOURCE_NAME"),
    ("basis bu = basis(u);", "basis u = basis(u);", "E_DUPLICATE"),
    ("value { () }", "value { let f = fn(x: Int) -> Int { u }; () }", "E_CAPTURE"),
    ("gemm(left, right, destination, overwrite, NativeFast);",
     "if false { gemm(right, left, destination, overwrite, NativeFast); } else {}",
     "E_NUMERICAL_TYPE")] do
    rejection (← fixture ((← REAL).replace before after)) code
  -- Exact object/basis composition does not prove physical separation, even
  -- when one read/write loan is explicitly interpreted in both map roles.
  let alias := "pub resource fn product() -> Unit {
        space u = linear(super::profiles::RealSmooth, 2);
        basis b = basis(u);
        allocate a: F64<RR>[4];
        borrow init = write(a, layout(0, 2, 2, 2, false));
        fill(init, f64_bits(0));
        release(init);
        borrow both = read_write(a, layout(0, 2, 2, 2, false));
        map m = view(both, b, b);
        gemm(m, m, m, overwrite, NativeFast);
        release(both);
        drop(a);
        value { () }
    }"
  rejection (← fixture alias) "E_RESOURCE_GEMM"
  let s ← fixture (← REAL)
  discard <| s.write "src/main.vast" s!"{(← MAIN)}\nfn unused() -> Int \{ true }"
  rejection s "E_TYPE"

@[test] def numerical_paths_are_resolved_with_actual_visibility_and_alias_identity : IO Unit := do
  let s ← fixture ((← REAL).replace "super::profiles::RealSmooth" "super::profiles::Chosen")
  discard <| s.write "src/profiles/mod.vast" s!"{(← PROFILES)}\npub use RealSmooth as Chosen;"
  success (← (← command s "check").output)
  discard <| s.write "src/profiles/mod.vast"
      ((← PROFILES).replace "pub indexed implementation RealSmooth"
          "indexed implementation RealSmooth")
  discard <| s.write "src/real/mod.vast" (← REAL)
  rejection s "E_VISIBILITY"
  discard <| s.write "src/profiles/mod.vast" (← PROFILES)
  let raw ← Place.of (← captured s)
  raw["packages"][0]["modules"].reverse
  expect! (← kernel (← raw.get) "check")["ok"] == true

@[test] def raw_numerical_bodies_recheck_nominal_identity_and_live_loans_even_when_unused : IO Unit := do
  -- Mutate an accepted frontend request, then call Lean directly. Source-only
  -- rejections cannot demonstrate that the independent checker enforces these
  -- contracts. Exercise both coefficients and the separate all-body probes.
  let s ← fixture (← REAL)
  for main in #[(← MAIN), "mod profiles; mod real; mod complex; fn main() -> Int { 42 }"] do
    discard <| s.write "src/main.vast" main
    let raw ← captured s
    let response ← lowered raw
    expect! response.links "gemm" == (main == (← MAIN))
    for name in #["real", "complex"] do
      -- u and w both have dimension two but different object identities.
      let changed ← Place.of raw
      (← localOperation (← numericalBody changed name) "destination")["source"].set (json% "bw")
      discard <| assertRejected (← changed.get) "E_NUMERICAL_TYPE"
      for distinctSpace in #[false, true] do
        let changed ← Place.of raw
        let body ← numericalBody changed name
        let statements ← (← body.get).items
        let basisIndex ← (statements.findIdx? fun (s : Json) => s["operation"]["name"] == "bv").must
        let basis ← Place.of (← body[basisIndex].get)
        basis["operation"]["name"].set (json% "other_basis")
        if distinctSpace then
          let space ← Place.of (← (statements.find? fun (s : Json) => s["operation"]["name"] == "v").must)
          space["operation"]["name"].set (json% "other_space")
          basis["operation"]["space"].set (json% "other_space")
          body.insert basisIndex (← space.get)
        body.insert (basisIndex + 1) (← basis.get)
        (← localOperation body "right")["target"].set (json% "other_basis")
        discard <| assertRejected (← changed.get) "E_NUMERICAL_TYPE"
      for action in #[
        -- Square output: dimensions still agree, but the exact layout
        -- snapshot does not. A shape-only stale-view check would pass.
        json% {"op": "transpose", "loan": "output"},
        json% {"op": "release", "loan": "input_a"},
        json% {"op": "borrow",
         "name": "child",
         "source": "input_a",
         "layout": {"offset": 0, "rows": 2, "columns": 3, "leading": 2, "transposed": false},
         "access": "read"}
      ] do
        let changed ← Place.of raw
        let body ← numericalBody changed name
        let gemm ← ((← (← body.get).items).findIdx? fun (s : Json) => s["operation"]["op"] == "gemm").must
        let span ← body[gemm]["span"].get
        body.insert gemm (json% {"kind": "action", "action": $(action), "span": $(span)})
        discard <| assertRejected (← changed.get) "E_NUMERICAL_TYPE"

@[test] def raw_numerical_profiles_resolve_against_the_actual_declarations : IO Unit := do
  let raw ← captured (← fixture (← REAL))
  expect! (← kernel raw "check")["ok"] == true
  for (name, profile, marker) in #[
    ("real", "RealSmooth", "RealCoefficients"),
    ("complex", "ComplexSmooth", "ComplexCoefficients")] do
    let changed ← Place.of raw
    let declaration ← (← (← (← module changed "profiles")["indexed_declarations"].items).findM?
        (fun declaration => do return (← declaration["name"].get) == Json.str profile)).must
    declaration["public"].set (json% false)
    discard <| assertRejected (← changed.get) "E_VISIBILITY"
    -- The declaration is valid and public, but it is not a linear profile.
    let changed ← Place.of raw
    (← localOperation (← numericalBody changed name) "u")["implementation"]["path"].set
        (json% ["super", "profiles", $(marker)])
    discard <| assertRejected (← changed.get) "E_NUMERICAL_TYPE"
    -- A malformed declaration cannot be hidden behind an otherwise valid
    -- numerical body or an old frontend acceptance of this same path.
    let changed ← Place.of raw
    let declaration ← (← (← (← module changed "profiles")["indexed_declarations"].items).findM?
        (fun declaration => do return (← declaration["name"].get) == Json.str profile)).must
    declaration["representation"]["linear_descriptor"]["base"]["path"].set (json% [$(marker)])
    discard <| assertRejected (← changed.get) "E_TYPE"

@[test] def raw_numerical_wire_rejects_forged_ids_and_flags : IO Unit := do
  let raw ← captured (← fixture (← REAL))
  for (op, key, value) in #[
    ("space", "implementation", json% 0),
    ("space", "owner", json% "trusted"),
    ("space", "dimension", json% -1),
    ("space", "checked", json% true),
    ("basis", "brand", json% 0),
    ("map", "allocation", json% 0),
    ("map", "source", json% 0),
    ("gemm", "certificate", json% {"checked": true}),
    ("gemm", "conjugate_left", json% true),
    ("gemm", "policy", json% "exact"),
    ("gemm", "mode", json% "unknown")] do
    let changed ← Place.of raw
    let operation :=
        (← (← (← (← numericalBody changed "real").items).findM?
            (fun s => do return (← s["operation"]["op"].get) == Json.str op)).must)["operation"]
    operation[key].set value
    let response ← kernel (← changed.get) "check-entry"
    expect! response["ok"] == false, s!"{op}/{key}: {response.compress}"
    assertWireRejected response "E_PROTOCOL"
  -- Nested paths have their own strict decoder. A checked ID or proof tag
  -- cannot be smuggled beside the otherwise valid unresolved path.
  for key in #["checked_id", "proof"] do
    let changed ← Place.of raw
    (← localOperation (← numericalBody changed "real") "u")["implementation"][key].set
        (json% "trusted")
    discard <| assertRejected (← changed.get) "E_PROTOCOL"
  let changed ← Place.of raw
  let operation :=
      (← (← (← (← numericalBody changed "real").items).findM?
          (fun s => do return (← s["operation"]["op"].get) == Json.str "gemm")).must)["operation"]
  operation["left"].set (json% "input_a")
  assertWireRejected (← kernel (← changed.get) "check") "E_NUMERICAL_TYPE"

@[test] def numerical_build_flags_are_explicit_and_failure_preserves_existing_output : IO Unit := do
  let s ← fixture (← REAL)
  discard <| s.write "program" "existing artifact"
  for args in #[
    #["--openblas-prefix"],
    #["--native-cc"],
    #["--openblas-prefix", "missing", "--openblas-prefix", "missing"],
    #["--native-cc", "cc", "--native-cc", "cc"],
    #["--openblas-prefix", "missing"]] do
    let output ← (← command s "build").args #["-o", "program"] |>.args args |>.output
    expect! !output.success, s!"{repr output}"
    expect! (← IO.FS.readBinFile (s.path / "program")) == "existing artifact".toUTF8
  expect! !(← (← command s "check").args #["--openblas-prefix", "missing"] |>.output).success
  let stub ← s.write "backend" "#!/bin/sh\ncat >/dev/null\ncat \"$RESPONSE\"\n"
  chmod stub "755"
  for (storage, numerical) in #[(json% false, json% true), (json% true, json% "yes")] do
    let response ← s.write "response.json"
        (json% {"version": $(currentProtocol),
         "ok": true,
         "kernel": $((← parseJson (← kernelIdentity))),
         "lean_source": "",
         "storage_runtime": $(storage),
         "numerical_runtime": $(numerical)}).compress
    let output ← (← command s "build").env "VASTITAS_KERNEL" stub
        |>.env "RESPONSE" response
        |>.args #["-o", "program"]
        |>.output
    expect! !output.success
    discard <| expectCode output "E_PROTOCOL"
    expect! (← IO.FS.readBinFile (s.path / "program")) == "existing artifact".toUTF8

@[test ignore "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
def scalar_accumulation_keeps_the_fixed_order_negative_zero_bits : IO Unit := do
  -- The dot starts at +0. Both scaling operations produce -0 (#890).
  let options ← numericalBuildOptions
  let negative := (-(0.0 : Float)).toBits.toNat
  for expected in #[negative, 0] do
    let source := s!"pub resource fn product() -> Unit \{
                space u = linear(super::profiles::RealSmooth, 1); basis bu = basis(u);
                space v = linear(super::profiles::RealSmooth, 2); basis bv = basis(v);
                allocate a: F64<RR>[2]; allocate b: F64<RR>[2]; allocate c: F64<RR>[1];
                borrow wa = write(a, layout(0, 1, 2, 1, false));
                fill(wa, f64_bits(0)); release(wa);
                borrow wb = write(b, layout(0, 2, 1, 2, false));
                store(wb, 0, 0, f64_bits(0)); store(wb, 1, 0, f64_bits({negative})); release(wb);
                borrow wc = write(c, layout(0, 1, 1, 1, false));
                fill(wc, f64_bits(0)); release(wc);
                borrow ra = read(a, layout(0, 1, 2, 1, false));
                borrow rb = read(b, layout(0, 2, 1, 2, false));
                borrow rc = read_write(c, layout(0, 1, 1, 1, false));
                map left = view(ra, bv, bu); map right = view(rb, bu, bv);
                map destination = view(rc, bu, bu);
                gemm(left, right, destination, accumulate, NativeFast,
                     alpha=f64_bits({(-(1.0 : Float)).toBits.toNat}), beta=f64_bits({(-(1.0 : Float)).toBits.toNat}));
                expect(rc, 0, 0, f64_bits({expected}));
                release(rc); release(rb); release(ra); drop(c); drop(b); drop(a);
                value \{ () }
            }"
    let s ← fixture source
    discard <| s.write "src/main.vast"
        "mod profiles; mod real; resource fn main() -> Int { call real::product() -> (); value { 0 } }"
    success (← (← command s "build").args #["-o", "program"] |>.args options |>.output)
    let output ← (Command.new (s.path / "program")).output
    if expected == negative then
      expect! (← ran output) == exits 0
    else
      let error := output.err
      expect! output.code == some 1, error
      expect! error.contains "E_NATIVE_EXPECT", error
      expect! error.contains s!"holds f64_bits({negative}) = -0; expected f64_bits(0) = 0; at ",
        error

@[test ignore "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
def numerical_coefficients_build_execute_computed_real_complex_scalars : IO Unit := do
  let options ← numericalBuildOptions
  for (real, complex) in #[
    (coefficientSource false, coefficientSource true),
    (exactCoefficientSource false, exactCoefficientSource true),
    ((← halfAccumulated (← REAL) false), (← halfAccumulated (← COMPLEX) true))] do
    let s ← fixture real
    discard <| s.write "src/complex/mod.vast" complex
    let mut build ← command s "build"
    build := build.args #["-o", "program"] |>.args options
    success (← build.output)
    let output ← (Command.new (s.path / "program")).output
    -- The example's entry point returns 0 (#836).
    expect! (← ran output) == exits 0

-- #863: Lake runs `LEAN_CC` from the generated project, so the driver
-- resolves a relative `--native-cc` against the directory where it runs. The
-- wrapper records its use and runs the compiler of the CI job (or `cc`).
@[test ignore "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
def relative_native_compiler_resolves_from_the_invocation_directory : IO Unit := do
  let s ← fixture (← REAL)
  IO.FS.createDir (s.path / "tools")
  let wrapper := s.path / "tools/localcc"
  write wrapper
      "#!/bin/sh\ntouch \"$(dirname \"$0\")/used\"\nexec \"${VASTITAS_TEST_NATIVE_CC:-cc}\" \"$@\"\n"
  chmod wrapper "755"
  let mut build ← command s "build"
  build := build.args
      #["-o", "program", "--openblas-prefix", (← openblasPrefix), "--native-cc", "./tools/localcc"]
  success (← build.output)
  expect! (← (s.path / "tools/used").pathExists), "the wrapper was not run"
  let output ← (Command.new (s.path / "program")).output
  -- The example's entry point returns 0 (#836).
  expect! (← ran output) == exits 0

def checkForwardedLlvm (s : Scratch) (reference : Output) : IO Unit := do
  let build := fun (output : String) (options : Array String) => do
    (← command
                s "build").args #["--llvm-preview", "-o", output] |>.args options |>.output
  let options ← numericalBuildOptions
  success (← build "program" options)
  let actual ← (Command.new (s.path / "program")).output
  expect! actual.status == reference.status
  expect! actual.stdout == reference.stdout
  expect! actual.stderr == reference.stderr
  let installed ← IO.FS.readBinFile (s.path / "program")
  discard <| expectCode (← build "program" #[]) "E_BUILD"
  discard <| expectCode (← build "program" #["--openblas-prefix", "missing"]) "E_BUILD"
  expect! (← IO.FS.readBinFile (s.path / "program")) == installed
  let header := ((← openblasPrefix) : FilePath) / "include/cblas.h"
  symlink header (s.path / "header-alias")
  discard <| expectCode (← build "header-alias" options) "E_OUTPUT"

@[test ignore "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
def four_representations_execute_through_forwarded_public_maps : IO Unit := do
  let s ← fourProducts
  let mut build ← command s "build"
  build := build.args #["-o", "program"] |>.args (← numericalBuildOptions)
  success (← build.output)
  let reference ← (Command.new (s.path / "program")).output
  expect! reference.code == some 0
  expect! reference.stdout.isEmpty && reference.stderr.isEmpty
  checkForwardedLlvm s reference

@[test] def public_maps_check_domain_and_precision_before_emitting_gemm : IO Unit := do
  let s ← fourProducts
  success (← (← command s "check").output)
  let preview ← (← command s "check").args
          #[
            "--llvm-preview",
            "--target-triple",
            "aarch64-apple-darwin",
            "--data-layout",
            "e-m:o-i64:64-n32:64-S128"]
      |>.output
  success preview
  let moduleText ← utf8 preview.stdout
  let calls := moduleText.textLines.filterMap (fun line => do
            let (_, operands) := (← line.splitOnce? "call i32 @vq_storage_gemm(ptr %arena, i64 ")
            (operands.splitOnce? ",").map (fun (tag, _) => tag))
  expect! calls == #["0", "0", "1", "1", "2", "2", "3", "3"]
  expect! !moduleText.contains "fadd " && !moduleText.contains "fmul "
  let wire ← captured s
  for (moduleName, wrongScalar, code) in #[
    ("real", "f64", "E_RESOURCE_GEMM"),
    ("complex", "f64", "E_NUMERICAL_TYPE")] do
    let forged ← Place.of wire
    let body :=
        (← (← (← (← module forged moduleName)["resource_functions"].items).findM?
            (fun f => do return (← f["name"].get) == Json.str "product32")).must)["body"]
    let allocation ← (← (← body.items).findM? fun statement => do
      let action := (← statement.get)["action"]
      return action["op"] == Json.str "allocate" && action["owner"] == Json.str "c").must
    allocation["action"]["scalar"].set (toJson wrongScalar)
    for mode in #["check", "check-entry"] do
      assertWireRejected (← kernel (← forged.get) mode) code

@[test] def rank_two_tensor_and_explicit_map_share_cells_without_sharing_map_authority : IO Unit := do
  let source ← checkedReplace (← REAL) "    map left = view(input_a, bv, bw);"
      "    tensor entries = view2(input_a, bw, bv);\n    map left = view(input_a, bv, bw);"
  let example' ← fixture source
  success (← (← command example' "check").output)
  let invalid ← checkedReplace source "gemm(left, right, destination, overwrite, NativeFast);"
      "gemm(entries, right, destination, overwrite, NativeFast);"
  discard <| example'.write "src/real/mod.vast" invalid
  let error ← expectCode (← (← command example' "check").output) "E_NUMERICAL_TYPE"
  expect! error.contains "GEMM operands must be explicit typed map views"

@[test ignore "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
def numerical_inputs_build_execute_nested_real_complex_products : IO Unit := do
  let options ← numericalBuildOptions
  let s ← fixture (withInterfaces (← REAL) "RealSmooth")
  discard <| s.write "src/complex/mod.vast" (withInterfaces (← COMPLEX) "ComplexSmooth")
  let mut build ← command s "build"
  build := build.args #["-o", "program"] |>.args options
  success (← build.output)
  let output ← (Command.new (s.path / "program")).output
  -- The example's entry point returns 0 (#836).
  expect! (← ran output) == exits 0

@[test ignore "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
def public_real_complex_products_build_execute_and_keep_output_protection : IO Unit := do
  let prefix' ← openblasPrefix
  let s ← fixture (← REAL)
  -- Spaces and quotes in the dependency path exercise generated Lake data
  -- escaping, not shell evaluation.
  let linked := s.path / "BLAS \"quoted\" prefix"
  IO.FS.createDir linked
  let prefix' ← IO.FS.realPath (prefix' : FilePath)
  symlink (prefix' / "include") (linked / "include")
  symlink (prefix' / "lib") (linked / "lib")
  let build := fun (output : String) => do
    let mut command ← command s "build"
    command := command.args #["-o", output, "--openblas-prefix"]
        |>.arg linked
        |>.args (← nativeCcOptions)
    command.output
  success (← build "program")
  let result ← (Command.new (s.path / "program")).output
  -- The example's entry point returns 0 (#836).
  expect! (← ran result) == exits 0
  discard <| s.write "src/real/mod.vast"
      ((← REAL).replace "expect(updated, 0, 0, f64_bits(4633359591634108416))"
          "expect(updated, 0, 0, f64_bits(0))")
  success (← build "failure")
  let result ← (Command.new (s.path / "failure")).output
  expect! !result.success
  discard <| expectCode result "E_NATIVE_EXPECT"
  expect! result.stdout.isEmpty
  let existing ← IO.FS.readBinFile (s.path / "program")
  discard <| s.write "src/real/mod.vast"
      ((← REAL).replace "view(output, bu, bw)" "view(output, bw, bw)")
  let result ← build "program"
  expect! !result.success
  expect! (← IO.FS.readBinFile (s.path / "program")) == existing

def transformFixture (source : String) : IO Scratch := do
  examplePackage "typed linear transforms" "examples/packages/numerical/linear-transforms"
      #[("src/main.vast", source)]

def transformBody (raw : Place) : IO Place := do
  return (← (← (← raw["packages"][0]["modules"].items).findM?
          (fun module => do
            return (← module["path"].get) == json% [])).must)["resource_functions"][0]["body"]

def realTransforms : IO String := do
  return (((((← TRANSFORMS).replace "ComplexSmooth" "RealSmooth").replace "F64<CC>"
                      "F64<RR>").replace "complex_bits(0, 4607182418800017408)"
                  "f64_bits(4611686018427387904)").replace "complex_bits(0, 13830554455654793216)"
              "f64_bits(4611686018427387904)").replace "complex_bits(4607182418800017408, 0)"
          "f64_bits(4607182418800017408)"

@[test] def typed_linear_transforms_check_preserve_views_and_reject_bad_authority : IO Unit := do
  for source in #[(← TRANSFORMS), (← realTransforms)] do
    let s ← transformFixture source
    success (← (← command s "check").output)
    let generated ← lowered (← captured s)
    expect! generated.count "vq_storage_allocate" == 3
    expect! generated.count "vq_storage_gemm" == 3
    expect! generated.count "vq_storage_copy" == 0
  for (old, new, code) in #[
    ("space vd = dual(v);", "space vd = conjugate(v, sigma);", "E_NUMERICAL_TYPE"),
    ("derived(bv, vd)", "basis(vd)", "E_NUMERICAL_TYPE"),
    ("derived(bv, vd)", "derived(bw, vd)", "E_NUMERICAL_TYPE"),
    ("dual(input, bwd, bvd)", "dual(input, bvd, bwd)", "E_NUMERICAL_TYPE"),
    ("conjugate(input, bvc, bwc, sigma)", "dual(input, bvc, bwc)", "E_NUMERICAL_TYPE"),
    ("adjoint(input, hv, hw)", "adjoint(input, hv, input)", "E_NUMERICAL_TYPE"),
    ("adjoint(input, hv, hw)", "adjoint(input, hw, hv)", "E_NUMERICAL_TYPE"),
    ("orthonormal(bv, sigma)", "scaled_identity(bv, sigma, 2)", "E_NUMERICAL_TYPE"),
    ("orthonormal(bv, sigma)", "scaled_identity(bv, sigma, 0)", "E_NUMERICAL_TYPE"),
    ("diagonal(bw, sigma, [1])", "diagonal(bw, sigma, [1, 1])", "E_NUMERICAL_TYPE"),
    ("diagonal(bw, sigma, [1])", "diagonal(bw, sigma, [0])", "E_NUMERICAL_TYPE"),
    ("hv: OrthonormalMetric<bv, sigma>", "hv: Metric<bv, sigma>", "E_NUMERICAL_TYPE"),
    ("involution sigma = canonical(v);",
     "space real_base = linear(profiles::RealSmooth, 1); involution sigma = canonical(real_base);",
     "E_NUMERICAL_TYPE"),
    ("map transformed = dual(input, bwd, bvd);",
     "map transformed = dual(input, bwd, bvd); release(input);",
     "E_RESOURCE_LOAN"),
    ("release(transformed);", "release(transformed); release(transformed);", "E_RESOURCE_LOAN"),
    ("release(transformed);", "", "E_RESOURCE_LOAN")] do
    let changed := (← TRANSFORMS).replace old new
    expect! changed != (← TRANSFORMS), s!"ineffective source mutation: {old}"
    rejection (← transformFixture changed) code

@[test] def typed_linear_transform_wire_rejects_forged_evidence : IO Unit := do
  let raw ← captured (← transformFixture (← TRANSFORMS))
  for (name, key, value, expected) in #[
    ("vd", "parent", json% "w", "E_NUMERICAL_TYPE"),
    ("bvd", "parent", json% "bw", "E_NUMERICAL_TYPE"),
    ("vc", "involution", json% "v", "E_NUMERICAL_TYPE"),
    ("hv", "gram", json% {"kind": "scaled_identity", "entry": "2"}, "E_NUMERICAL_TYPE"),
    ("hv", "gram", json% {"kind": "scaled_identity", "entry": "NaN"}, "E_PROTOCOL"),
    ("hv", "gram", json% {"kind": "identity", "orthonormal": true}, "E_PROTOCOL"),
    ("hv", "checked", json% true, "E_PROTOCOL"),
    ("sigma", "coefficient", json% "complex", "E_PROTOCOL")] do
    let changed ← Place.of raw
    (← localOperation (← transformBody changed) name)[key].set value
    let response ← kernel (← changed.get) "check-entry"
    expect! response["ok"] == false, s!"{name}/{key}: {response.compress}"
    assertWireRejected response expected
  for field in #["conjugate", "allocation", "origin", "checked"] do
    let changed ← Place.of raw
    let functions :=
        (← (← (← changed["packages"][0]["modules"].items).findM?
            (fun m => do return (← m["path"].get) == json% [])).must)["resource_functions"]
    let helper ← (← (← functions.items).findM?
        (fun f => do return (← f["name"].get) == Json.str "adjoint_into")).must
    helper["body"][0]["operation"]["operation"][field].set (json% true)
    let response ← kernel (← changed.get) "check-entry"
    assertWireRejected response "E_PROTOCOL"

@[test] def typed_transform_metadata_builds_without_openblas_and_checks_unused_helpers : IO Unit := do
  let start ← ((← TRANSFORMS).offset? "    allocate a:").must
  let end' ← ((← TRANSFORMS).offset? "\nresource fn dual_into").must
  let source := s!"{(← TRANSFORMS).cut 0 start}    value \{ 42 }\n}\n{(← TRANSFORMS).cut end'}"
  let s ← transformFixture source
  expect! (← s.checkBuildAndRun "Vastitas.toml") == exits 42
  -- Removing calls does not bypass independent checking of invalid bodies.
  discard <| s.write "src/main.vast"
      (source.replace "dual(input, bwd, bvd)" "dual(input, bvd, bwd)")
  let original ← IO.FS.readBinFile (s.path / "program")
  let failed ← (← command s "build").args #["-o", "program"] |>.output
  expect! !failed.success
  expect! (← IO.FS.readBinFile (s.path / "program")) == original

def rectangularTransformSource (complex : Bool) (kind : String) : IO String := do
  let profile := if complex then "ComplexSmooth" else "RealSmooth"
  let scalar := if complex then "F64<CC>" else "F64<RR>"
  let width := if complex then 16 else 8
  let literal := fun (re : Float) (im : Float) =>
    if complex then
      s!"complex_bits({re.toBits.toNat}, {im.toBits.toNat})"
      else s!"f64_bits({re.toBits.toNat})"
  let transpose := kind != "conjugate"
  let conjugate := kind != "dual"
  let (inputSpace, outputSpace, inputBasis, outputBasis, operation) ← match kind with
    | "dual" => pure ("wd", "vd", "bwd", "bvd", "dual(original, bwd, bvd)")
    | "conjugate" => pure ("vc", "wc", "bvc", "bwc", "conjugate(original, bvc, bwc, sigma)")
    | "adjoint" => pure ("w", "v", "bw", "bv", "adjoint(original, hv, hw)")
    | _ => throw <| IO.userError "unknown transform"
  let (rows, columns) := if transpose then (3, 2) else (2, 3)
  let input := s!"layout({width}, 2, 3, 4, false)"
  let identity := s!"layout({width}, {columns}, {columns}, {columns + 2}, false)"
  let output := s!"layout({width}, {rows}, {columns}, {rows + 2}, false)"
  let mut source := s!"mod profiles; resource fn main() -> Int \{
        space v = linear(profiles::{profile}, 3); space w = linear(profiles::{profile}, 2);
        basis bv = basis(v); basis bw = basis(w); involution sigma = canonical(v);
        space vd = dual(v); space wd = dual(w); basis bvd = derived(bv, vd); basis bwd = derived(bw, wd);
        space vc = conjugate(v, sigma); space wc = conjugate(w, sigma);
        basis bvc = derived(bv, vc); basis bwc = derived(bw, wc);
        metric hv = orthonormal(bv, sigma); metric hw = orthonormal(bw, sigma);
        allocate a: {scalar}[13]; allocate b: {scalar}[{1 + (columns + 2) * columns}]; allocate c: {scalar}[{1 + (rows + 2) * columns}];
        borrow wa = write(a, {input});"
  for i in [0:2] do
    for j in [0:3] do
      let re := (i *
                      3 + j + 1).toFloat
      source := source ++ s!"store(wa, {i}, {j}, {literal re (re + 6.0)});"
  source := source ++ s!"release(wa); borrow wb = write(b, {identity});"
  for i in [0:columns] do
    for j in [0:columns] do
      source := source ++ s!"store(wb, {i}, {j}, {literal (if i == j then 1.0 else 0.0) 0.0});"
  source := source ++ s!"release(wb); borrow ra = read(a, {input}); borrow rb = read(b, {identity});
        borrow wc_out = write(c, {output}); map original = view(ra, bv, bw); map transformed = {operation};
        map unit = view(rb, {inputBasis}, {inputBasis}); map destination = view(wc_out, {inputBasis}, {outputBasis});
        call multiply({inputSpace}, {outputSpace}, {inputBasis}, {outputBasis}, transformed, unit, destination) -> ();
        release(transformed); release(wc_out); borrow result = read(c, {output});"
  for i in [0:rows] do
    for j in [0:columns] do
      let (r, c) := if transpose then (j, i) else (i, j)
      let re := (r *
                      3 + c + 1).toFloat
      source :=
          source ++
              s!"expect(result, {i}, {j}, {literal re
                  ((re +
                          6.0) * (if conjugate then -1.0 else 1.0))});"
  source :=
      source ++
          s!"release(result); release(ra); release(rb); drop(a); drop(b); drop(c); value \{ 42 } }
        resource fn multiply(u: Space<profiles::{profile}, {columns}>, z: Space<profiles::{profile}, {rows}>,
            bu: Basis<u>, bz: Basis<z>, left: ReadMap<bu, bz>, right: ReadMap<bu, bu>,
            output: WriteMap<bu, bz> initializes) -> Unit \{
            gemm(left, right, output, overwrite, NativeFast); value \{ () } }"
  return source

def ownedTransformSource : IO String := do
  -- Materialize the transformed map in a callee-owned padded destination,
  -- then return its exact caller-selected dual bases and allocation.
  let mut source ← rectangularTransformSource true "dual"
  for (old, new) in #[
    ("allocate c: F64<CC>[11];", ""),
    ("borrow wc_out = write(c, layout(16, 3, 2, 5, false));", ""),
    ("map destination = view(wc_out, bwd, bvd);", ""),
    ("call multiply(wd, vd, bwd, bvd, transformed, unit, destination) -> ();",
     "call multiply(wd, vd, bwd, bvd, transformed, unit) -> (made);"),
    ("release(wc_out); borrow result = read(c, layout(16, 3, 2, 5, false));",
     "borrow result = read(made);"),
    ("drop(c);", "drop(made);"),
    ("right: ReadMap<bu, bu>,\n            output: WriteMap<bu, bz> initializes) -> Unit",
     "right: ReadMap<bu, bu>) returns(made: OwnedMap<bu, bz>) -> Unit"),
    ("gemm(left, right, output, overwrite, NativeFast);",
     "allocate c: F64<CC>[11]; borrow wc_out = write(c, layout(16, 3, 2, 5, false));
          map output = view(wc_out, bu, bz); gemm(left, right, output, overwrite, NativeFast);
          release(wc_out); map made = owned(c, layout(16, 3, 2, 5, false), bu, bz);")] do
    expect! source.contains old, s!"ineffective owned transform source edit: {old}"
    source := source.replace old new
  return source

@[test] def typed_rectangular_transforms_check_all_endpoint_directions : IO Unit := do
  for complex in #[false, true] do
    for kind in #["dual", "conjugate", "adjoint"] do
      let source ← rectangularTransformSource complex kind
      success (← (← command (← transformFixture source) "check").output)
  let owned ← ownedTransformSource
  success (← (← command (← transformFixture owned) "check").output)
  rejection (← transformFixture (owned.replace "made: OwnedMap<bu, bz>" "made: OwnedMap<bz, bu>"))
      "E_NUMERICAL_TYPE"

@[test ignore "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
def typed_linear_transforms_build_execute_real_complex_and_rectangular_calls : IO Unit := do
  let options ← numericalBuildOptions
  -- The example's entry point returns 0 (#836); the rectangular programs
  -- return 42.
  let mut sources := #[((← TRANSFORMS), 0), ((← realTransforms), 0)]
  sources := sources.push ((← ownedTransformSource), 42)
  for complex in #[false, true] do
    for kind in #["dual", "conjugate", "adjoint"] do
      sources := sources.push ((← rectangularTransformSource complex kind), 42)
  for (source, status) in sources do
    let s ← transformFixture source
    let mut build ← command s "build"
    build := build.args #["-o", "program"] |>.args options
    success (← build.output)
    let result ← (Command.new (s.path / "program")).output
    expect! (← ran result) == exits status

def networkStatement (raw : Place) (name : String) : IO Place := do
  (← (← (← numericalBody raw name).items).findM?
      (fun s => do return (← s["kind"].get) == Json.str "network")).must

def networkReuse (complex : Bool) : String :=
  let profile := if complex then "ComplexSmooth" else "RealSmooth"
  let scalar := if complex then "F64<CC>" else "F64<RR>"
  let input :=
      if complex then
        s!"complex_bits({(2.0 : Float).toBits.toNat}, {(3.0 : Float).toBits.toNat})"
        else s!"f64_bits({(2.0 : Float).toBits.toNat})"
  -- (2+3i)^2 = -5+12i, not the Hermitian result 13.
  let expected :=
      if complex then
        s!"complex_bits({(-(5.0 : Float)).toBits.toNat}, {(12.0 : Float).toBits.toNat})"
        else s!"f64_bits({(4.0 : Float).toBits.toNat})"
  s!"pub resource fn product() -> Unit \{
        space v = linear(super::profiles::{profile}, 1); basis bv = basis(v);
        allocate a: {scalar}[1]; allocate c: {scalar}[1];
        borrow init = write(a, layout(0, 1, 1, 1, false)); fill(init, {input}); release(init);
        borrow read = read(a, layout(0, 1, 1, 1, false)); map same = view(read, bv, bv);
        borrow write = write(c, layout(0, 1, 1, 1, false)); map destination = view(write, bv, bv);
        contract(destination, NativeFast) \{
            occurrence a = same; occurrence b = same;
            edge(a.input, b.output); input(b.input); output(a.output);
        }
        release(write); release(read);
        borrow result = read(c, layout(0, 1, 1, 1, false)); expect(result, 0, 0, {expected});
        release(result); drop(a); drop(c); value \{ () }
    }"

@[test] def finite_network_public_source_has_deterministic_gemm_and_no_port_allocations : IO Unit := do
  let s ← fixture (← NETWORK_REAL)
  discard <| s.write "src/complex/mod.vast" (← NETWORK_COMPLEX)
  success (← (← command s "check").output)
  let raw ← captured s
  let generated ← lowered raw
  expect! generated.count "vq_storage_allocate" == 6
  expect! generated.count "vq_storage_gemm" == 2
  expect! generated.count "vq_storage_copy" == 0
  let reordered ← Place.of raw
  (← networkStatement reordered "real")["graph"]["occurrences"].reverse
  expect! (← lowered (← reordered.get)).ir == generated.ir
  do
    let (real, complex) := (networkReuse false, networkReuse true)
    let reuse ← fixture real
    discard <| reuse.write "src/complex/mod.vast" complex
    success (← (← command reuse "check").output)
    let code ← lowered (← captured reuse)
    expect! code.count "vq_storage_allocate" == 4
    expect! code.count "vq_storage_copy" == 0

@[test] def finite_network_source_rejects_invalid_ports_and_unlicensed_identifications : IO Unit := do
  for (before, after) in #[
    ("occurrence b = right;", "occurrence a = right;"),
    ("input(b.input);", "input(a.input);"),
    ("output(a.output);", ""),
    ("output(a.output);", "output(unknown.output);"),
    ("edge(a.input, b.output);", "edge(a.output, b.output);"),
    ("edge(a.input, b.output);", "edge(a.input, b.input);"),
    ("input(b.input);\n        output(a.output);", "input(a.output); output(b.input);"),
    ("map right = view(input_b, bu, bv);",
     "space other = linear(super::profiles::RealSmooth, 3); basis bo = basis(other); map right = view(input_b, bu, bo);"),
    ("map right = view(input_b, bu, bv);",
     "basis bo = basis(v); map right = view(input_b, bu, bo);"),
    ("map right = view(input_b, bu, bv);",
     "space dv = dual(v); basis bdv = derived(bv, dv); map right = view(input_b, bu, bdv);"),
    ("map right = view(input_b, bu, bv);",
     "involution sigma = canonical(v); space cv = conjugate(v, sigma); basis bcv = derived(bv, cv); map right = view(input_b, bu, bcv);")] do
    expect! (← NETWORK_REAL).contains before
    rejection (← fixture ((← NETWORK_REAL).replace before after)) "E_NETWORK"
  -- Exact destination endpoints and live storage still use existing checkers.
  rejection
      (← fixture
          ((← NETWORK_REAL).replace "map destination = view(output, bu, bw);"
              "map destination = view(output, bw, bu);")) "E_NUMERICAL_TYPE"
  rejection
      (← fixture
          ((← NETWORK_REAL).replace "contract(destination"
              "release(input_a); contract(destination")) "E_NUMERICAL_TYPE"
  rejection (← fixture ((networkReuse false).replace "contract(destination" "contract(same"))
      "E_RESOURCE_ACCESS"
  let unused ← fixture ((← NETWORK_REAL).replace "input(b.input);" "input(a.input);")
  discard <| unused.write "src/main.vast"
      "mod real; mod complex; mod profiles; fn main() -> Int { 42 }"
  rejection unused "E_NETWORK"
  let branch :=
      (((← NETWORK_REAL).replace "    contract(destination, NativeFast) {"
                  "    if true { gemm(left, right, destination, overwrite, NativeFast); } else { contract(destination, NativeFast) {").replace
              "output(a.output);\n    }" "output(a.output);\n    } }").replace "input(b.input);"
          "input(a.input);"
  rejection (← fixture branch) "E_NETWORK"

@[test] def finite_network_wire_is_independently_checked_and_fails_closed : IO Unit := do
  let s ← fixture (← NETWORK_REAL)
  let raw ← captured s
  for field in #["conjugate", "metric", "dual_conversion", "certificate", "schedule"] do
    let changed ← Place.of raw
    (← networkStatement changed "real")[field].set (json% true)
    discard <| assertRejected (← changed.get) "E_PROTOCOL"
  for path in #["graph", "occurrence", "edge", "port"] do
    let changed ← Place.of raw
    let graph := (← networkStatement changed "real")["graph"]
    let target := match path with
      | "graph" => graph
      | "occurrence" => graph["occurrences"][0]
      | "edge" => graph["edges"][0]
      | _ => graph["edges"][0]["dual"]
    target["conjugate"].set (json% true)
    discard <| assertRejected (← changed.get) "E_PROTOCOL"
  for (field, value) in #[("inputs", json% []), ("occurrences", json% []), ("edges", json% [])] do
    let changed ← Place.of raw
    (← networkStatement changed "real")["graph"][field].set value
    discard <| assertRejected (← changed.get) "E_PROTOCOL"
  for role in #["dual", "conjugate", "adjoint"] do
    let changed ← Place.of raw
    (← networkStatement changed "real")["graph"]["edges"][0]["dual"]["role"].set (toJson role)
    discard <| assertRejected (← changed.get) "E_PROTOCOL"
  let changed ← Place.of raw
  (← networkStatement changed "real")["graph"]["inputs"][0]["occurrence"].set (json% "a")
  discard <| assertRejected (← changed.get) "E_NETWORK"
  let changed ← Place.of raw
  (← localOperation (← numericalBody changed "real") "right")["target"].set (json% "bw")
  discard <| assertRejected (← changed.get) "E_NUMERICAL_TYPE"

@[test ignore "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
def finite_network_build_execute_rectangular_complex_reuse_and_calls : IO Unit := do
  let options ← numericalBuildOptions
  let nested := fun (source : String) (profile : String) =>
    (withInterfaces source profile).replace "gemm(left, right, destination, overwrite, NativeFast);"
        "contract(destination, NativeFast) { occurrence a = left; occurrence b = right; edge(a.input, b.output); input(b.input); output(a.output); }"
  let branchedReal :=
      ((← NETWORK_REAL).replace "    contract(destination, NativeFast) {"
              "    if true { contract(destination, NativeFast) {").replace
          "output(a.output);\n    }"
          "output(a.output);\n    } } else { gemm(left, right, destination, overwrite, NativeFast); }"
  let branchedComplex :=
      ((← NETWORK_COMPLEX).replace "    contract(destination, NativeFast) {"
              "    if false { gemm(left, right, destination, overwrite, NativeFast); } else { contract(destination, NativeFast) {").replace
          "output(a.output);\n    }" "output(a.output);\n    } }"
  for (real, complex) in #[
    ((← NETWORK_REAL), (← NETWORK_COMPLEX)),
    (branchedReal, branchedComplex),
    (networkReuse false, networkReuse true),
    (nested (← REAL) "RealSmooth", nested (← COMPLEX) "ComplexSmooth")] do
    let s ← fixture real
    discard <| s.write "src/complex/mod.vast" complex
    success (← (← command s "check").output)
    let mut build ← command s "build"
    build := build.args #["-o", "program"] |>.args options
    success (← build.output)
    let output ← (Command.new (s.path / "program")).output
    -- The example's entry point returns 0 (#836).
    expect! (← ran output) == exits 0

@[test] def finite_network_unused_bodies_keep_ordinary_build_independent_of_blas : IO Unit := do
  let s ← fixture (← NETWORK_REAL)
  discard <| s.write "src/complex/mod.vast" (← NETWORK_COMPLEX)
  discard <| s.write "src/main.vast" "mod real; mod complex; mod profiles; fn main() -> Int { 42 }"
  success (← (← command s "check").output)
  let emission ← lowered (← captured s)
  expect! !emission.links "gemm"
  expect! (← s.checkBuildAndRun "Vastitas.toml") == exits 42

@[test] def finite_network_preserves_explicit_transformed_map_authority : IO Unit := do
  for kind in #["dual", "conjugate", "adjoint"] do
    let source :=
        (← rectangularTransformSource true kind).replace
            "gemm(left, right, output, overwrite, NativeFast);"
            "contract(output, NativeFast) { occurrence a = left; occurrence b = right; edge(a.input, b.output); input(b.input); output(a.output); }"
    success (← (← command (← transformFixture source) "check").output)

def evaluationFixture (source : String) : IO Scratch := do
  examplePackage "bilinear vector evaluation" "examples/packages/numerical/vector-evaluation"
      #[("src/main.vast", source)]

def evaluationSource (complex : Bool) (dimension : Nat) (transposed : Bool) : IO String := do
  let layout :=
      if transposed then
        s!"layout(16, 1, {dimension}, 2, true)"
        else s!"layout(16, {dimension}, 1, {dimension + 2}, false)"
  let mut source :=
      (((((← EVALUATION).replace "ComplexSmooth, 1)" s!"ComplexSmooth, {dimension})").replace
                      "ComplexSmooth, 1>" s!"ComplexSmooth, {dimension}>").replace
                  "input: F64<CC>[4]" s!"input: F64<CC>[{2 * dimension + 2}]").replace
              "write(input, layout(16, 1, 1, 3, false))" s!"write(input, {layout})").replace
          "read(input, layout(16, 1, 1, 3, false))" s!"read(input, {layout})"
  let literal := fun (n : Float) =>
    if complex then s!"complex_bits({n.toBits.toNat}, 0)" else s!"f64_bits({n.toBits.toNat})"
  -- The zero-inner convention writes positive zero, including for an empty dual evaluation.
  let dual := if complex && dimension != 0 then -dimension.toFloat else 4.0 * dimension.toFloat
  let hermitian := if complex then dimension.toFloat else 4.0 * dimension.toFloat
  source :=
      (source.replace "complex_bits(13830554455654793216, 0)" (literal dual)).replace
          "complex_bits(4607182418800017408, 0)" (literal hermitian)
  if !complex then
    source :=
        ((source.replace "ComplexSmooth" "RealSmooth").replace "F64<CC>" "F64<RR>").replace
            "complex_bits(0, 4607182418800017408)" "f64_bits(4611686018427387904)"
  return source

def evaluationExtraSources : IO (Array String) := do
  let mixed :=
      (((← EVALUATION).replace "complex_bits(0, 4607182418800017408)"
                  "complex_bits(4607182418800017408, 4611686018427387904)").replace
              "complex_bits(13830554455654793216, 0)"
              "complex_bits(13837309855095848960, 4616189618054758400)").replace
          "complex_bits(4607182418800017408, 0)" "complex_bits(4617315517961601024, 0)"
  let accumulated :=
      (← EVALUATION).replace "    call hermitian_value(v, bv"
          "    evaluate(phi, x, checked_out, accumulate, NativeFast, alpha=complex_bits(0, 4607182418800017408), beta=complex_bits(4611686018427387904, 0));\n    expect(checked_out, 0, 0, complex_bits(13835058055282163712, 13830554455654793216));\n    call hermitian_value(v, bv"
  let combined := fun condition => do
    return (← EVALUATION).replace "    call algebraic(v, bv, vd, bvd, phi, x, out) -> ();"
            s!"    map tensor = view(read_input, bv, bv);
    map destination = view(out, bv, bv);
    if {condition} \{
        contract(destination, NativeFast) \{
            occurrence a = tensor; occurrence b = tensor;
            edge(a.input, b.output); input(b.input); output(a.output);
        }
        call algebraic(v, bv, vd, bvd, phi, x, out) -> ();
    } else \{
        call algebraic(v, bv, vd, bvd, phi, x, out) -> ();
        contract(destination, NativeFast) \{
            occurrence a = tensor; occurrence b = tensor;
            edge(a.input, b.output); input(b.input); output(a.output);
        }
    }"
  return #[mixed, accumulated, (← combined true), (← combined false)]

@[test] def vector_evaluation_checks_nominal_roles_loans_and_all_shapes : IO Unit := do
  for complex in #[false, true] do
    for dimension in #[0, 1, 3] do
      for transposed in #[false, true] do
        let s ← evaluationFixture (← evaluationSource complex dimension transposed)
        success (← (← command s "check").output)
        let generated ← lowered (← captured s)
        expect! generated.count "vq_storage_allocate" == 2
        expect! generated.count "vq_storage_gemm" == 2
        expect! generated.count "vq_storage_copy" == 0
  for (old, new) in #[
    ("evaluate(phi, x, output, overwrite", "evaluate(x, x, output, overwrite"),
    ("space vd = dual(v)", "space vd = linear(profiles::ComplexSmooth, 1)"),
    ("basis bvd = derived(bv, vd)", "basis bvd = basis(vd)"),
    ("vector phi = view(read_input, bvd)", "vector phi = view(read_input, bv)"),
    ("vector phi = view(read_input, bvd)", "vector phi = view(read_input, bvc)"),
    ("conjugate(x, bvc, sigma)", "conjugate(x, bv, sigma)"),
    ("hermitian(x, y, output, h, overwrite", "evaluate(x, y, output, overwrite"),
    ("h: OrthonormalMetric<bv, sigma>", "h: Metric<bv, sigma>"),
    ("metric h = orthonormal(bv, sigma)", "metric h = scaled_identity(bv, sigma, 2)"),
    ("hermitian(x, y, output, h, overwrite", "hermitian(x, y, output, x, overwrite"),
    ("evaluate(phi, x, output, overwrite", "evaluate(phi, x, output, accumulate"),
    ("release(conjugated);", ""),
    ("release(conjugated);", "release(x); release(conjugated);"),
    ("fill(init, complex_bits(0, 4607182418800017408));", ""),
    ("phi, x, out) -> ()", "phi, x, read_input) -> ()")] do
    let changed := (← EVALUATION).replace old new
    expect! changed != (← EVALUATION), s!"ineffective mutation: {old}"
    let result ← (← command (← evaluationFixture changed) "check").output
    expect! !result.success, s!"accepted invalid evaluation: {old} -> {new}"
  for source in ← evaluationExtraSources do
    success (← (← command (← evaluationFixture source) "check").output)
  let aliasedCoefficient :=
      (← (← evaluationExtraSources)[1]?.must).replace "alpha=complex_bits(0, 4607182418800017408)"
          "alpha=coefficient(checked_out)"
  rejection (← evaluationFixture aliasedCoefficient) "E_RESOURCE_COEFFICIENT"

@[test] def vector_evaluation_wire_rejects_injected_authority : IO Unit := do
  let raw ← captured (← evaluationFixture (← EVALUATION))
  for (name, key, value, code) in #[
    ("phi", "basis", json% "bv", "E_NUMERICAL_TYPE"),
    ("x", "conjugate", json% true, "E_PROTOCOL"),
    ("x", "origin", json% {"kind": "dual"}, "E_PROTOCOL"),
    ("x", "allocation", json% 0, "E_PROTOCOL"),
    ("x", "checked", json% true, "E_PROTOCOL")] do
    let changed ← Place.of raw
    (← localOperation (← transformBody changed) name)[key].set value
    assertWireRejected (← kernel (← changed.get) "check-entry") code
  for field in #["conjugate_left", "loan", "checked", "metric"] do
    let changed ← Place.of raw
    let root ← (← (← changed["packages"][0]["modules"].items).findM?
        (fun m => do return (← m["path"].get) == json% [])).must
    let function ← (← (← root["resource_functions"].items).findM?
        (fun f => do return (← f["name"].get) == Json.str "algebraic")).must
    function["body"][0]["operation"]["operation"][field].set (json% true)
    let response ← kernel (← changed.get) "check-entry"
    assertWireRejected response "E_PROTOCOL"

@[test] def vector_evaluation_unused_helpers_need_no_blas_but_remain_checked : IO Unit := do
  let start ← ((← EVALUATION).offset? "    allocate input:").must
  let end' ← ((← EVALUATION).offset? "\nresource fn algebraic").must
  let source := s!"{(← EVALUATION).cut 0 start}    value \{ 42 }\n}\n{(← EVALUATION).cut end'}"
  let s ← evaluationFixture source
  expect! (← s.checkBuildAndRun "Vastitas.toml") == exits 42
  let binary ← IO.FS.readBinFile (s.path / "program")
  discard <| s.write "src/main.vast"
      (source.replace "evaluate(phi, x, output" "evaluate(x, x, output")
  expect! !(← (← command s "build").args #["-o", "program"] |>.output).success
  expect! (← IO.FS.readBinFile (s.path / "program")) == binary

@[test ignore "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
def vector_evaluation_builds_executes_real_complex_empty_and_transposed : IO Unit := do
  let options ← numericalBuildOptions
  let mut sources ← evaluationExtraSources
  for complex in #[false, true] do
    for dimension in #[0, 1, 3] do
      for transposed in #[false, true] do
        sources := sources.push (← evaluationSource complex dimension transposed)
  for source in sources do
    let s ← evaluationFixture source
    let mut build ← command s "build"
    build := build.args #["-o", "program"] |>.args options
    success (← build.output)
    let result ← (Command.new (s.path / "program")).output
    -- The example's entry point returns 0 (#836).
    expect! (← ran result) == exits 0

-- The evaluation profiles also declare the complex implementation.
def cellsFixture (source : String) : IO Scratch := do
  examplePackage "vector cells" "examples/packages/numerical/vector-cells"
      #[
        ("src/main.vast", source),
        ("src/profiles/mod.vast",
         (← read "examples/packages/numerical/vector-evaluation/src/profiles/mod.vast"))]

def cellsFunction (raw : Place) (name : String) : IO Place := do
  (← (← (← (← (← raw["packages"][0]["modules"].items).findM?
          (fun m => do
            return (← m["path"].get) == json% [])).must)["resource_functions"].items).findM?
      (fun f => do return (← f["name"].get) == Json.str name)).must

/-- `main` holds the `read_write` loan `cells` of two initialized cells, the
vector `x` on it, the conjugate basis `bvc` and a second allocation
`other`. `body` runs while they are live. -/
def cellsSource (body : String) (functions : String) : String := s!"mod profiles;
resource fn main() -> Int \{
    space v = linear(profiles::RealSmooth, 2);
    basis bv = basis(v);
    involution sigma = canonical(v);
    space vc = conjugate(v, sigma);
    basis bvc = derived(bv, vc);
    allocate data: F64<RR>[2];
    allocate other: F64<RR>[2];
    borrow seed = write(data, layout(0, 2, 1, 2, false));
    fill(seed, f64(1));
    release(seed);
    borrow cells = read_write(data, layout(0, 2, 1, 2, false));
    vector x = view(cells, bv);
    {body}
    release(cells);
    drop(data);
    drop(other);
    value \{ 42 }
}
{functions}"

/-- A function with one vector parameter of `access` over a real space of
dimension 2, called as `f(v, bv, x)`. -/
def cellsCallee (access : String) (body : String) : String :=
  s!"resource fn f(v: Space<profiles::RealSmooth, 2>, bv: Basis<v>, out: {access}) -> Unit \{
    {body}
    value \{ () }
}"

def cellsRun (source : String) : IO Output := do
  let s ← cellsFixture source
  success (← (← command s "build").args #["-o", "program"] |>.output)
  (Command.new (s.path / "program")).output

@[test] def vector_parameters_use_the_descriptor_for_expression_writes : IO Unit := do
  let body := "fill(out, 2.0);
    let a: F64<RR> = load(out, 1, 0);
    store(out, 0, 0, if true { a } else { 3.0 });"
  let source := cellsSource "call f(v, bv, x) -> (); expect(x, 0, 0, f64(2));"
    (cellsCallee "ReadWriteVector<bv>" body)
  expect! (← ran (← cellsRun source)) == exits 42
  let complex := (((((source.replace "RealSmooth" "ComplexSmooth").replace "F64<RR>" "F64<CC>").replace
      "f64(1)" "complex(1, 0)").replace "f64(2)" "complex(2, 3)").replace
      "2.0" "(complex(2.0, 3.0))").replace "else { 3.0 }" "else { a }"
  expect! (← ran (← cellsRun complex)) == exits 42
  -- Isolate a mismatch at the read from the expression that uses it.
  for (program, code) in #[
      (source.replace "F64<RR> = load" "F32<RR> = load", "E_TYPE"),
      ((source.replace "F64<RR> = load" "F32<RR> = load").replace "{ a }" "{ 2.0 }", "E_RESOURCE_TYPE"),
      (cellsSource "vector xc = conjugate(x,bvc,sigma); let a: F64<RR> = load(xc,0,0); release(xc);" "",
        "E_NUMERICAL_TYPE")] do
    let bad ← cellsFixture program
    discard <| expectCode (← (← command bad "check").output) code

@[test] def vector_cell_statements_write_and_read_stored_cells_and_run_without_openblas : IO Unit := do
  let complex :=
      ((((← CELLS).replace "RealSmooth" "ComplexSmooth").replace "F64<RR>" "F64<CC>").replace
              "f64(1)" "complex(0, 1)").replace "f64(0)" "complex(0, 0)"
  expect! complex.contains "store(out, 1, 0, complex(0, 1));"
  -- The callee sees the caller's offset, padding and transposition.
  let placed := fun (source : String) (first : String) (second : String) => do
    let changed :=
        ((source.replace "[3];" "[8];").replace "(first, layout(0, 3, 1, 3, false))"
                s!"(first, {first})").replace "(second, layout(0, 3, 1, 3, false))"
            s!"(second, {second})"
    expect! !changed.contains "layout(0, 3, 1, 3, false)"
    return changed
  let mut sources := #[(← CELLS), complex]
  for source in #[(← CELLS), complex] do
    let width := if source == (← CELLS) then 8 else 16
    sources := sources.push (← placed source "layout(0, 1, 3, 1, true)" "layout(0, 1, 3, 1, true)")
    sources :=
        sources.push
            (← placed source s!"layout({width}, 3, 1, 4, false)" s!"layout({width}, 1, 3, 2, true)")
  for source in sources do
    let s ← cellsFixture source
    success (← (← command s "check").output)
    let response ← lowered (← captured s)
    -- The statements lower to the cell instructions of the loans: no
    -- allocation, product or conjugation is added.
    let generated := response
    expect! generated.count "vq_storage_allocate" == 2
    expect! generated.count "vq_storage_fill" == 1
    expect! generated.count "vq_storage_store" == 1
    expect! generated.count "vq_storage_copy" == 1
    expect! generated.count "vq_storage_expect" == 6
    expect! !generated.links "gemm"
    let result ← cellsRun source
    -- The example's entry point returns 0 (#836).
    expect! (← ran result) == exits 0
  -- The wire names the vector in the fields of the existing actions.
  let raw ← Place.of (← captured (← cellsFixture (← CELLS)))
  let unit ← cellsFunction raw "unit_vector"
  expect! (← unit["parameters"][2]["kind"].get) == Json.str "vector"
  expect! (← unit["body"][0]["action"].get) ==
      json% {"op": "fill", "loan": "out", "value": {"kind": "f64", "bits": 0}}
  expect! (← (← cellsFunction raw "duplicate")["body"][0]["action"].get) ==
      json% {"op": "copy", "source": "x", "target": "y"}
  -- The caller observes at run time what the callees wrote.
  for (old, new) in #[
    ("store(out, 1, 0, f64(1));", "store(out, 2, 0, f64(1));"),
    ("fill(out, f64(0));", "fill(out, f64(2));"),
    ("copy(x, y);", "fill(y, f64(0));"),
    ("expect(x, 1, 0, f64(1));", "expect(x, 1, 0, f64(3));")] do
    let result ← cellsRun (← checkedReplace (← CELLS) old new)
    expect! result.stdout.isEmpty, s!"{old} -> {new}"
    discard <| expectCode result "E_NATIVE_EXPECT"
  -- Statements of a caller and of every parameter access.
  for (body, functions) in #[
    ("store(x, 0, 0, f64(3)); expect(x, 0, 0, f64(3)); expect(cells, 1, 0, f64(1));", ""),
    ("call f(v, bv, x) -> (); expect(x, 0, 0, f64(3)); expect(x, 1, 0, f64(1));",
     cellsCallee "ReadWriteVector<bv>"
         "expect(out, 0, 0, f64(1)); store(out, 0, 0, f64(3)); expect(out, 0, 0, f64(3));"),
    ("call f(v, bv, x) -> (); expect(x, 0, 0, f64(5)); expect(x, 1, 0, f64(5));",
     cellsCallee "WriteVector<bv>" "fill(out, f64(5));"),
    ("call f(v, bv, x) -> ();", cellsCallee "ReadVector<bv>" "expect(out, 1, 0, f64(1));"),
    ("borrow t = write(other, layout(0, 2, 1, 2, false)); vector y = view(t, bv);
             copy(x, y); copy(cells, y); copy(x, t); release(t);
             borrow r = read(other, layout(0, 2, 1, 2, false)); expect(r, 1, 0, f64(1)); release(r);", ""),
    -- A same-vector copy writes nothing; two transpositions restore the view.
    ("copy(x, x); transpose(cells); transpose(cells); fill(x, f64(1));", ""),
    -- Two conjugations read the stored cells; a view in the conjugate
    -- basis does too.
    ("space vcc = conjugate(vc, sigma); basis bvcc = derived(bvc, vcc);
             vector xc = conjugate(x, bvc, sigma); vector xcc = conjugate(xc, bvcc, sigma);
             expect(xcc, 0, 0, f64(1)); release(xcc); release(xc);
             vector stored = view(cells, bvc); expect(stored, 0, 0, f64(1));", ""),
    -- Both arms initialize; an arm may use a vector of its own.
    ("borrow t = write(other, layout(0, 2, 1, 2, false)); vector y = view(t, bv);
             if true { fill(y, f64(1)); } else { vector z = view(t, bv); store(z, 0, 0, f64(1)); store(z, 1, 0, f64(1)); }
             release(t); borrow r = read(other, layout(0, 2, 1, 2, false)); release(r);", "")
  ] do
    let source := cellsSource body functions
    let result ← cellsRun source
    expect! (← ran result) == exits 42, source

@[test] def vector_cell_statements_keep_the_rules_of_loans_vectors_and_promises : IO Unit := do
  let conjugate := "vector xc = conjugate(x, bvc, sigma);"
  let other := "borrow t = write(other, layout(0, 2, 1, 2, false));"
  let call := "call f(v, bv, x) -> ();"
  let initializing := "borrow t = write(other, layout(0, 2, 1, 2, false)); vector y = view(t, bv); \
                        call f(v, bv, y) -> (); release(t);"
  let both := "resource fn g(v: Space<profiles::RealSmooth, 2>, bv: Basis<v>, \
                out: WriteVector<bv>, input: ReadVector<bv>) -> Unit { copy(input, out); value { () } }"
  let conjugateReader := "resource fn g(v: Space<profiles::RealSmooth, 2>, bv: Basis<v>, \
                            sigma: Involution<v>, vc: ConjugateSpace<v, sigma>, bvc: DerivedBasis<bv, vc>, \
                            input: ReadVector<bvc>) -> Unit { expect(input, 0, 0, f64(1)); value { () } }"
  let cases := #[
        -- The access of the loan of the vector.
        (call, cellsCallee "ReadVector<bv>" "fill(out, f64(2));", "E_RESOURCE_ACCESS"),
        (call, cellsCallee "ReadVector<bv>" "store(out, 0, 0, f64(2));", "E_RESOURCE_ACCESS"),
        (call, cellsCallee "ReadVector<bv>" "copy(out, out);", "E_RESOURCE_ACCESS"),
        (call, cellsCallee "WriteVector<bv>" "fill(out, f64(2)); expect(out, 0, 0, f64(2));", "E_RESOURCE_ACCESS"),
        (s!"{other} vector y = view(t, bv); expect(y, 0, 0, f64(1)); release(t);", "", "E_RESOURCE_ACCESS"),
        -- A conjugate vector is a read child; its stored cells are not its coordinates.
        (s!"{conjugate} fill(xc, f64(2)); release(xc);", "", "E_RESOURCE_ACCESS"),
        (s!"{conjugate} store(xc, 0, 0, f64(2)); release(xc);", "", "E_RESOURCE_ACCESS"),
        (s!"{conjugate} {other} fill(t, f64(1)); release(t); borrow s = read(other, layout(0, 2, 1, 2, false)); copy(s, xc); release(s); release(xc);", "", "E_RESOURCE_ACCESS"),
        (s!"{conjugate} expect(xc, 0, 0, f64(1)); release(xc);", "", "E_NUMERICAL_TYPE"),
        (s!"{conjugate} {other} copy(xc, t); release(t); release(xc);", "", "E_NUMERICAL_TYPE"),
        (s!"{conjugate} call g(v, bv, sigma, vc, bvc, xc) -> (); release(xc);", conjugateReader, "E_NUMERICAL_TYPE"),
        -- A suspended, transposed or released loan gives no access through its vectors.
        (s!"{conjugate} fill(x, f64(2)); release(xc);", "", "E_NUMERICAL_TYPE"),
        (s!"{conjugate} expect(x, 0, 0, f64(1)); release(xc);", "", "E_NUMERICAL_TYPE"),
        (s!"vector y = view(cells, bv); {conjugate} store(y, 0, 0, f64(2)); release(xc);", "", "E_NUMERICAL_TYPE"),
        ("borrow child = read(cells, layout(0, 1, 1, 1, false)); fill(x, f64(2)); release(child);", "", "E_NUMERICAL_TYPE"),
        (call, "resource fn f(v: Space<profiles::RealSmooth, 2>, bv: Basis<v>, out: ReadWriteVector<bv>) -> Unit {
            involution sigma = canonical(v); space vc = conjugate(v, sigma); basis bvc = derived(bv, vc);
            vector c = conjugate(out, bvc, sigma); fill(out, f64(2)); release(c); value { () } }", "E_NUMERICAL_TYPE"),
        ("transpose(cells); fill(x, f64(2)); transpose(cells);", "", "E_NUMERICAL_TYPE"),
        (s!"{other} vector y = view(t, bv); release(t); fill(y, f64(1));", "", "E_NUMERICAL_TYPE"),
        -- The rules of the statement on its view.
        ("store(x, 2, 0, f64(2));", "", "E_RESOURCE_BOUNDS"),
        ("expect(x, 0, 1, f64(1));", "", "E_RESOURCE_BOUNDS"),
        ("fill(x, complex(1, 0));", "", "E_RESOURCE_TYPE"),
        ("borrow t = write(other, layout(0, 1, 1, 1, false)); copy(x, t); release(t);", "", "E_RESOURCE_TYPE"),
        -- The promise of `initializes`.
        (initializing, cellsCallee "WriteVector<bv> initializes" "", "E_RESOURCE_INIT"),
        (initializing, cellsCallee "WriteVector<bv> initializes" "store(out, 0, 0, f64(1));", "E_RESOURCE_INIT"),
        (initializing, cellsCallee "WriteVector<bv> initializes" "if true { fill(out, f64(1)); } else { store(out, 1, 0, f64(1)); }", "E_RESOURCE_INIT"),
        (s!"{initializing} borrow r = read(other, layout(0, 2, 1, 2, false)); release(r);", cellsCallee "WriteVector<bv>" "store(out, 0, 0, f64(1));", "E_RESOURCE_INIT"),
        -- Overlapping arguments.
        ("call g(v, bv, x, x) -> ();", both, "E_RESOURCE_ALIAS"),
        ("vector y = view(cells, bv); call g(v, bv, x, y) -> ();", both, "E_RESOURCE_ALIAS"),
        ("call g(v, bv, x, cells) -> ();", "resource fn g(v: Space<profiles::RealSmooth, 2>, bv: Basis<v>, out: WriteVector<bv>, raw: Read<F64<RR>, 2, 1>) -> Unit { fill(out, f64(1)); value { () } }", "E_RESOURCE_ALIAS"),
        -- A vector is not a loan for the other statements.
        ("transpose(x);", "", "E_RESOURCE_LOAN"),
        ("drop(x);", "", "E_RESOURCE_MOVE"),
        ("move x -> moved;", "", "E_RESOURCE_MOVE"),
        ("borrow child = read(x, layout(0, 1, 1, 1, false)); release(child);", "", "E_RESOURCE_TYPE"),
        ("gemm(x, x, x, overwrite, NativeFast);", "", "E_NUMERICAL_TYPE"),
        ("vector y = view(x, bv);", "", "E_NUMERICAL_TYPE"),
        ("call g(x) -> ();", "resource fn g(out: ReadWrite<F64<RR>, 2, 1>) -> Unit { fill(out, f64(1)); value { () } }", "E_RESOURCE_LOAN"),
        ("runtime_fill(x, f64(1));", "", "E_RUNTIME_TYPE"),
        (call, cellsCallee "WriteVector<bv>" "fill(out, f64(1)); release(out);", "E_RESOURCE_LOAN"),
        -- A map and a basis stay outside the cell statements.
        ("space u = linear(profiles::RealSmooth, 1); basis bu = basis(u); map a = view(cells, bu, bv); fill(a, f64(1));", "", "E_RESOURCE_LOAN"),
        ("fill(bv, f64(1));", "", "E_RESOURCE_LOAN")
      ]
  for (body, functions, code) in cases do
    let source := cellsSource body functions
    let output ← (← command (← cellsFixture source) "check").output
    expect! !output.success, s!"accepted: {source}"
    let stderr := output.err
    expect! (diagnosticCodes stderr)[0]?.map id == some code, s!"{source}\n{stderr}"
  -- A note names the vector of the rejected statement.
  let output ← (← command
      (← cellsFixture (cellsSource call (cellsCallee "ReadVector<bv>" "fill(out, f64(2));")))
      "check").output
  let stderr ← expectCode output "E_RESOURCE_ACCESS"
  expect! stderr.contains "vector is `out`, introduced here", stderr
  -- A view in the conjugate basis holds stored cells, so the callee that
  -- rejects a conjugate vector accepts it.
  success
      (← (← command
          (← cellsFixture
              (cellsSource
                  "vector stored = view(cells, bvc); call g(v, bv, sigma, vc, bvc, stored) -> ();"
                  conjugateReader)) "check").output)

@[test] def vector_cell_wire_rejects_vectors_that_the_checker_refuses : IO Unit := do
  let raw ← captured (← cellsFixture (← CELLS))
  expect! (← kernel raw "check-entry")["ok"] == true
  let body := fun (raw : Place) (function : String) (op : String) => do
    ((← (← (← cellsFunction raw function)["body"].get).items).findIdx?
        (fun (statement : Json) => statement["action"]["op"] == op)).must
  let cases : Array (String × String × String × (Place → IO Unit) × String) := #[
        -- A read vector as the destination, and a write-only vector as the source.
        ("duplicate", "copy", "target", fun action => action["target"].set (json% "x"), "E_RESOURCE_ACCESS"),
        ("duplicate", "copy", "source", fun action => action["source"].set (json% "y"), "E_RESOURCE_ACCESS"),
        ("unit_vector", "store", "loan", fun action => action.set (json% {"op": "expect", "loan": "out", "row": 1, "column": 0, "value": {"kind": "f64", "bits": 0}}), "E_RESOURCE_ACCESS"),
        -- A vector of a released loan, and a cell outside the vector.
        ("main", "expect", "loan", fun action => action["loan"].set (json% "e"), "E_NUMERICAL_TYPE"),
        ("unit_vector", "store", "row", fun action => action["row"].set (json% 3), "E_RESOURCE_BOUNDS"),
        ("unit_vector", "store", "column", fun action => action["column"].set (json% 1), "E_RESOURCE_BOUNDS"),
        ("unit_vector", "fill", "value", fun action => action["value"].set (json% {"kind": "complex_f64", "real": 0, "imaginary": 0}), "E_RESOURCE_TYPE"),
        -- The statements that refuse a vector, and bindings that are no vectors.
        ("unit_vector", "fill", "loan", fun action => action.set (json% {"op": "transpose", "loan": "out"}), "E_RESOURCE_LOAN"),
        ("unit_vector", "fill", "loan", fun action => action.set (json% {"op": "drop", "owner": "out"}), "E_RESOURCE_MOVE"),
        ("unit_vector", "fill", "loan", fun action => action.set (json% {"op": "move", "source": "out", "target": "moved"}), "E_RESOURCE_MOVE"),
        ("unit_vector", "fill", "loan", fun action => action.set (json% {"op": "borrow", "name": "child", "source": "out", "layout": {"offset": 0, "rows": 1, "columns": 1, "leading": 1, "transposed": false}, "access": "write"}), "E_RESOURCE_TYPE"),
        ("unit_vector", "fill", "loan", fun action => action["loan"].set (json% "bv"), "E_RESOURCE_LOAN"),
        ("unit_vector", "fill", "loan", fun action => action["loan"].set (json% "absent"), "E_RESOURCE_NAME"),
        -- No certificate, flag or resolved loan enters with the action.
        ("unit_vector", "fill", "vector", fun action => action["vector"].set (json% true), "E_PROTOCOL"),
        ("unit_vector", "fill", "access", fun action => action["access"].set (json% "write"), "E_PROTOCOL"),
        ("duplicate", "copy", "conjugate", fun action => action["conjugate"].set (json% false), "E_PROTOCOL"),
        ("main", "expect", "checked", fun action => action["checked"].set (json% true), "E_PROTOCOL")
      ]
  for (function, op, label, tamper, code) in cases do
    let changed ← Place.of raw
    let at' ← body changed function op
    tamper (← cellsFunction changed function)["body"][at']["action"]
    expect! (← changed.get) != raw, s!"ineffective mutation: {function} {op} {label}"
    let response ← kernel (← changed.get) "check-entry"
    expect! response["ok"] == false, s!"{function} {op} {label}: {response.compress}"
    assertWireRejected response code
  -- A header cannot widen the access of its body, and a removed write
  -- breaks the promise.
  let downgraded ← Place.of raw
  (← cellsFunction downgraded "unit_vector")["parameters"][2]["access"].set (json% "read")
  assertWireRejected (← kernel (← downgraded.get) "check-entry") "E_RESOURCE_ACCESS"
  let unwritten ← Place.of raw
  discard <| (← cellsFunction unwritten "unit_vector")["body"].remove 0
  assertWireRejected (← kernel (← unwritten.get) "check-entry") "E_RESOURCE_INIT"

@[test ignore "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
def generated_owned_packages_feed_real_complex_gemm_without_copying : IO Unit := do
  let options ← numericalBuildOptions
  let source := fun (complex : Bool) => do
    let (source, scalar, zero, one, result) ← if complex then
        pure
            ((← read "examples/packages/numerical/generative-owned-map/src/complex/mod.vast"),
             "F64<CC>",
             "complex_bits(0, 0)",
             "complex_bits(4607182418800017408, 0)",
             "complex_bits(4616189618054758400, 4617315517961601024)")
      else
        pure
            ((← read "examples/packages/numerical/generative-owned-map/src/real/mod.vast"),
             "F64<RR>",
             "f64_bits(0)",
             "f64_bits(4607182418800017408)",
             "f64_bits(4616189618054758400)")
    return (source.replace "pub resource fn run()" "pub resource fn product()").replace
            "drop(final);" s!"borrow left_data = read(final); map left = view(left_data, final);
                 allocate identity: {scalar}[4];
                 borrow initialize = write(identity, layout(0, 2, 2, 2, false));
                 fill(initialize, {zero}); store(initialize, 0, 0, {one}); store(initialize, 1, 1, {one}); release(initialize);
                 borrow right_data = read(identity, layout(0, 2, 2, 2, false)); map right = view(right_data, bu, bu);
                 allocate output: {scalar}[6]; borrow output_data = write(output, layout(0, 3, 2, 3, false));
                 map destination = view(output_data, bu, bw); gemm(left, right, destination, overwrite, NativeFast);
                 release(output_data); release(right_data); release(left_data); drop(final); drop(identity);
                 borrow answer = read(output, layout(0, 3, 2, 3, false));
                 expect(answer, 0, 0, {result}); expect(answer, 2, 1, {result}); release(answer); drop(output);"
  let s ← fixture (← source false)
  discard <| s.write "src/complex/mod.vast" (← source true)
  success (← (← command s "check").output)
  let generated ← lowered (← captured s)
  expect! generated.count "vq_storage_allocate" == 6
  expect! generated.count "vq_storage_copy" == 0
  let mut build ← command s "build"
  build := build.args #["-o", "program"] |>.args options
  success (← build.output)
  let output ← (Command.new (s.path / "program")).output
  -- The example's entry point returns 0 (#836).
  expect! (← ran output) == exits 0

@[test] def product_coefficients_and_operands_match_the_physical_source_before_llvm : IO Unit := do
  let source ← read "examples/packages/numerical/gemm-coefficients/main.vast"
  let package ← examplePackage "physical GEMM coefficients"
      "examples/packages/numerical/gemm-coefficients" #[]
  let wire ← captured package
  let triple := "x86_64-unknown-linux-gnu"
  let layout := "e-p:64:64"
  let check := fun (request : Json) mode => kernelWithArgs request #[mode, triple, layout]
  let accepted ← check wire "llvm-check"
  expect! accepted["ok"] == true, s!"{accepted.compress}"
  let bytes ← accepted["llvm"]["ir"].text
  for (old, new) in #[
    ("alpha=f64(0x1p-1)", "alpha=f64(0x1p-2)"),
    ("alpha=coefficient(scale)", "alpha=coefficient(stale)"),
    ("beta=f64(2)", "beta=f64(3)"),
    ("beta=f64(2)", "beta=f32(2)"),
    (", beta=f64(2)", ",alpha=f64(2)"),
    ("beta=f64(2)", "zzz =f64(2)"),
    ("gemm(left, right,", "gemm(right, left,"),
    (", beta=f64(2)", "             ")] do
    let changed := source.replaceFirst old new
    expect! changed != source
    expect! changed.utf8ByteSize == source.utf8ByteSize
    let stale ← Place.of wire
    stale["root_source"]["text"].set (toJson changed)
    for mode in #["llvm-check", "llvm-build"] do
      let rejected ← check (← stale.get) mode
      assertWireRejected rejected "E_RESOURCE_SOURCE"
      let line ← rejected["diagnostics"][0]["span"]["line"].nat
      expect! (← changed.textLines[line - 1]?.must).contains "gemm("
      expect! (rejected.get? "llvm").isNone
  let reordered :=
      source.replace "alpha=coefficient(scale), beta=f64(2)" "beta=f64(2), alpha=coefficient(scale)"
  let equivalent ← Place.of wire
  equivalent["root_source"]["text"].set (toJson reordered)
  expect! (← check (← equivalent.get) "llvm-check")["llvm"]["ir"].text? == some bytes
  discard <| package.write "main.vast" (source.replace "0x1p-1" "0x1p-2")
  let genuine ← check (← captured package) "llvm-check"
  expect! genuine["ok"] == true, s!"{genuine.compress}"
  let newBytes ← genuine["llvm"]["ir"].text
  expect! newBytes != bytes
  expect! newBytes.contains (toString (0.25 : Float).toBits.toNat)

@[test] def dual_and_hermitian_evaluation_replay_physical_operands_and_metric : IO Unit := do
  let wire ← captured (← evaluationFixture (← EVALUATION))
  expect! (← kernel wire "check")["ok"] == true
  for (old, new) in #[
    ("evaluate(phi, x,", "evaluate(x, phi,"),
    ("hermitian(x, y,", "hermitian(y, x,"),
    ("output, h, overwrite", "output, g, overwrite")] do
    let changed := (← EVALUATION).replaceFirst old new
    expect! changed != (← EVALUATION)
    let stale ← Place.of wire
    stale["root_source"]["text"].set (toJson changed)
    let rejected ← kernel (← stale.get) "check"
    assertWireRejected rejected "E_RESOURCE_SOURCE"
    let line ← rejected["diagnostics"][0]["span"]["line"].nat
    expect! (← changed.textLines[line - 1]?.must).contains new

@[test ignore "requires the pinned OpenBLAS prefix; the LLVM matrix also runs the checked LLVM route"]
def physical_gemm_alpha_changes_the_computed_cells : IO Unit := do
  let source ← read "examples/packages/numerical/gemm-coefficients/main.vast"
  let package ← examplePackage "native physical product coefficients"
      "examples/packages/numerical/gemm-coefficients" #[]
  let quarter := source.replace "0x1p-1" "0x1p-2"
  let updated :=
      (quarter.replace "expect(updated, 0, 0, f64(3))" "expect(updated, 0, 0, f64(1.5))").replace
          "f64(30)" "f64(27)"
  let check := fun (backend : Array String) => do
    for (text, expected) in #[(source, 0), (quarter, 1), (updated, 0)] do
      discard <| package.write "main.vast" text
      success
          (← (← command package "build").args backend
              |>.args #["-o", "program"]
              |>.args (← numericalBuildOptions)
              |>.output)
      if !backend.isEmpty && text == source then
        let record ← nativeBuildRecord (package.path / "program")
        expect! record["artifact"] == "program"
        let inputs := record["link_inputs"]["sha256"]
        for name in #["include/cblas.h", "include/openblas_config.h", "lib/libopenblas.a"] do
          let bytes ← IO.FS.readBinFile (((← openblasPrefix) : FilePath) / name)
          expect! inputs[name] == (← sha256 bytes)
        expect! (inputs.get? "libvastitas_llvm_gemm.a").isNone
        expect! (inputs.get? "gemm.c").isNone
        expect! (← record["runtime"]["parts"].items).contains (json% "gemm")
        for name in #["runtime.ll", "runtime.o", "openblas-abi.c"] do
          expect! (← inputs[name].text).utf8ByteSize == 64
        expect! (inputs.get? "libvastitas_llvm_storage.a").isNone
      let output ← (Command.new (package.path / "program")).output
      expect! output.code == some expected
      if expected == 1 then
        discard <| expectCode output "E_NATIVE_EXPECT"
        expect! output.err.contains "4609434218613702656"
  check #[]
  check #["--llvm-preview"]

@[test] def bundled_openblas_archive_mismatch_preserves_the_installed_executable : IO Unit := do
  let package ← examplePackage "bundled archive mismatch"
      "examples/packages/numerical/gemm-coefficients" #[]
  let prefix' := package.path / "provider"
  let names := #["include/cblas.h", "include/openblas_config.h", "lib/libopenblas.a"]
  let mut pins := Json.mkObj []
  for name in names do
    let file := prefix' / name
    IO.FS.createDirAll (← file.parent.must)
    IO.FS.writeBinFile file name.toUTF8
    pins := pins.setObjVal! name (.str (← sha256 name.toUTF8))
  IO.FS.writeBinFile (prefix' / "lib/libopenblas.a") "replacement".toUTF8
  symlink prefix' (package.path / "installed-alias")
  let output := package.path / "program"
  let saved := "#!/bin/sh\nexit 73\n".toUTF8
  IO.FS.writeBinFile output saved
  chmod output "755"
  let reject := fun (flags : Array String) => do
    let result ← (← command package "build").args flags
        |>.args #["-o", "program"]
        |>.env "VASTITAS_BUNDLED_OPENBLAS" prefix'
        |>.env "VASTITAS_BUNDLED_OPENBLAS_SHA256" pins.compress
        |>.output
    let message ← expectCode result "E_BUILD"
    expect! message.contains "bundled OpenBLAS component checksum mismatch" &&
          message.contains "libopenblas.a",
      message
    expect! (← IO.FS.readBinFile output) == saved
    expect! (← (Command.new output).output).code == some 73
  reject #[]
  reject #["--openblas-prefix", "installed-alias"]
  reject #["--llvm-preview"]

@[test ignore "requires the pinned OpenBLAS prefix"]
def mismatched_openblas_header_preserves_the_installed_executable : IO Unit := do
  let package ← examplePackage "incompatible OpenBLAS header"
      "examples/packages/numerical/gemm-coefficients" #[]
  let original ← IO.FS.realPath ((← openblasPrefix) : FilePath)
  let prefix' := package.path / "provider"
  IO.FS.createDirAll (prefix' / "include")
  copyFile (original / "include/cblas.h") (prefix' / "include/cblas.h")
  symlink (original / "lib") (prefix' / "lib")
  let header ← read (original / "include/openblas_config.h")
  let old := header.replace " OpenBLAS 0.3.34 " " OpenBLAS 0.3.33 "
  expect! old != header
  write (prefix' / "include/openblas_config.h") old
  let saved := "#!/bin/sh\nexit 73\n".toUTF8
  let program := package.path / "program"
  IO.FS.writeBinFile program saved
  chmod program "755"
  let reject := fun (backend : Array String) => do
    let output ← (← command package "build").args backend
        |>.args #["-o", "program", "--openblas-prefix"]
        |>.arg prefix'
        |>.args (← nativeCcOptions)
        |>.output
    let error ← expectCode output "E_BUILD"
    expect! error.contains "GEMM requires OpenBLAS 0.3.34 headers", error
    expect! (← IO.FS.readBinFile program) == saved
    expect! (← (Command.new program).output).code == some 73
  reject #[]
  reject #["--llvm-preview"]

@[test] def storage_owners_and_layouts_match_the_source_before_llvm : IO Unit := do
  let source ← read "examples/packages/numerical/gemm-coefficients/main.vast"
  let package ← examplePackage "physical storage ownership"
      "examples/packages/numerical/gemm-coefficients" #[]
  let wire ← captured package
  let llvm := fun (wire : Json) mode => do
    kernelWithArgs wire #[mode, "x86_64-unknown-linux-gnu", "e-p:64:64"]
  let accepted ← llvm wire "llvm-check"
  expect! accepted["ok"] == true, s!"{accepted.compress}"
  let oldBytes ← accepted["llvm"]["ir"].text
  for (old, new) in #[
    ("allocate a: F64<RR>", "allocate a: F32<CC>"),
    ("allocate a: F64<RR>[1]", "allocate a: F64<RR>[2]"),
    ("borrow init_a = write(a", "borrow init_a = write(b"),
    ("borrow input_a = read(a", "borrow input_b = read(a"),
    ("write(a, layout", "read (a, layout"),
    ("layout(0, 1, 1, 1, false)", "layout(8, 1, 1, 1, false)"),
    ("layout(0, 1, 1, 1, false)", "layout(0, 1, 1, 2, false)"),
    ("layout(0, 1, 1, 1, false)", "layout(0, 1, 1, 1, true )"),
    ("release(init_a);", "release(init_b);"),
    ("drop(a);", "drop(b);")] do
    let changed := source.replaceFirst old new
    expect! changed != source
    expect! changed.utf8ByteSize == source.utf8ByteSize
    let stale ← Place.of wire
    stale["root_source"]["text"].set (toJson changed)
    for mode in #["llvm-check", "llvm-build"] do
      let rejected ← llvm (← stale.get) mode
      assertWireRejected rejected "E_RESOURCE_SOURCE"
      expect! (rejected.get? "llvm").isNone
      let line ← rejected["diagnostics"][0]["span"]["line"].nat
      expect! (← changed.textLines[line - 1]?.must).contains new
  discard <| package.write "main.vast"
      (source.replace "allocate a: F64<RR>[1]" "allocate a: F64<RR>[2]")
  let genuine ← llvm (← captured package) "llvm-check"
  expect! genuine["ok"] == true, s!"{genuine.compress}"
  let originalCall := "@vq_storage_allocate(ptr %arena, i64 0, i64 0, i64 1)"
  let changedCall := "@vq_storage_allocate(ptr %arena, i64 0, i64 0, i64 2)"
  expect! oldBytes.count originalCall == 1
  expect! (← genuine["llvm"]["ir"].text) == oldBytes.replace originalCall changedCall

@[test] def physical_spaces_bases_and_map_views_precede_storage_llvm : IO Unit := do
  let source ← read "examples/packages/numerical/gemm-coefficients/main.vast"
  let package ← examplePackage "physical numerical views"
      "examples/packages/numerical/gemm-coefficients" #[]
  let wire ← captured package
  let check := fun (candidate : Json) mode => do
    kernelWithArgs candidate #[mode, "x86_64-unknown-linux-gnu", "e-p:64:64"]
  let original ← check wire "llvm-check"
  expect! original["ok"] == true, s!"{original.compress}"
  for (from', to) in #[
    ("RealSmooth, 1", "RealSmooth, 2"),
    ("basis(u)", "basis(w)"),
    ("view(input_a, bu, bu)", "view(input_b, bu, bu)"),
    ("view(output, bu, bu)", "view(output, bu, bv)")] do
    let changed := source.replaceFirst from' to
    expect! source != changed
    expect! changed.utf8ByteSize == source.utf8ByteSize
    let stale ← Place.of wire
    stale["root_source"]["text"].set (toJson changed)
    for mode in #["llvm-check", "llvm-build"] do
      let response ← check (← stale.get) mode
      assertWireRejected response "E_RESOURCE_SOURCE"
      expect! (response.get? "llvm").isNone
      let line ← response["diagnostics"][0]["span"]["line"].nat
      expect! (← changed.textLines[line - 1]?.must).contains to
  let equivalent := source.replace "linear(RealSmooth, 1)" "linear(RealSmooth, 0001)"
  discard <| package.write "main.vast" equivalent
  let regenerated ← check (← captured package) "llvm-check"
  expect! regenerated["ok"] == true, s!"{regenerated.compress}"
  expect! original["llvm"]["ir"] == regenerated["llvm"]["ir"]
  let redirected := source.replace "map left = view(input_a" "map left = view(input_b"
  discard <| package.write "main.vast" redirected
  let rebuilt ← check (← captured package) "llvm-check"
  expect! rebuilt["ok"] == true, s!"{rebuilt.compress}"
  let before ← original["llvm"]["ir"].text
  let oldOperand := "@vq_storage_gemm(ptr %arena, i64 0, i64 0,"
  expect! before.count oldOperand == 2
  expect! rebuilt["llvm"]["ir"] ==
      before.replace oldOperand "@vq_storage_gemm(ptr %arena, i64 0, i64 1,"

@[test] def physical_metric_entries_and_transformed_views_keep_their_module_and_role : IO Unit := do
  let package ← examplePackage "physical diagonal metrics"
      "examples/packages/numerical/diagonal-metrics" #[]
  let wire ← captured package
  expect! (← kernel wire "check")["ok"] == true
  let source ← read "examples/packages/numerical/diagonal-metrics/src/real/mod.vast"
  for (from', to) in #[
    ("[2, -4]", "[2,  4]"),
    ("[3, 5, -2]", "[5, 3, -2]"),
    ("derived(bv,vc)", "derived(bw,vc)"),
    ("conjugate(vx,bvc,sigma)", "conjugate(vy,bvc,sigma)"),
    ("adjoint_into(input,output,hv,hw", "adjoint_into(input,output,hw,hv"),
    ("scratch_owner,layout(8,2,1,3", "scratch_owner,layout(8,2,1,4")] do
    let changed := source.replaceFirst from' to
    expect! source != changed
    expect! changed.utf8ByteSize == source.utf8ByteSize
    let stale ← Place.of wire
    let file ← (← (← stale["root_source"]["files"].items).findM?
        (fun f => do return (← (← f["path"].get).text).endsWith "/src/real/mod.vast")).must
    expect! (← file["text"].get) == Json.str source
    file["text"].set (toJson changed)
    let response ← kernel (← stale.get) "check"
    assertWireRejected response "E_RESOURCE_SOURCE"
    let line ← response["diagnostics"][0]["span"]["line"].nat
    expect! (← changed.textLines[line - 1]?.must).contains to
  discard <| package.write "src/real/mod.vast" (source.replace "[2, -4]" "[2, -4,]")
  success (← (← command package "check").output)

@[test] def finite_network_declarations_replay_their_physical_occurrences_and_port_roles : IO Unit := do
  let package ← examplePackage "physical finite network"
      "examples/packages/numerical/finite_network" #[]
  let wire ← captured package
  let genuine ← kernel wire "check"
  expect! genuine["ok"] == true, s!"{genuine.compress}"
  assertStaleModuleRejected wire "/src/real/mod.vast"
      #[
        ("occurrence b = right", "occurrence b = wrong"),
        ("edge(a.input, b.output)", "edge(b.input, a.output)"),
        ("input(b.input)", "input(a.input)"),
        ("output(a.output)", "output(b.output)")]
  let reordered :=
      (← NETWORK_REAL).replace "edge(a.input, b.output);\n        input(b.input);"
          "input(b.input);\n        edge(a.input, b.output);"
  expect! reordered != (← NETWORK_REAL)
  discard <| package.write "src/real/mod.vast" reordered
  let equivalent ← kernel (← captured package) "check"
  expect! equivalent["ok"] == true, s!"{equivalent.compress}"

end Vastitas.Test.NumericalSource
