import tests.common

namespace Vastitas.Test.CachedPacking

open Lean (Json toJson)
open System (FilePath)

def REAL : IO String := read "examples/packages/numerical/cached-tensor-packing/src/real/mod.vast"

def COMPLEX : IO String :=
  read "examples/packages/numerical/cached-tensor-packing/src/complex/mod.vast"

def fixture (real : String) (complex : String) : IO Scratch := do
  examplePackage "cached packing" "examples/packages/numerical/cached-tensor-packing"
      #[("src/real/mod.vast", real), ("src/complex/mod.vast", complex)]

def command (s : Scratch) (mode : String) : IO Command := do
  s.command mode "Vastitas.toml"

def captured (s : Scratch) : IO Json := do
  s.captured "Vastitas.toml" currentProtocol

def rejection (source : String) (code : String) : IO Unit := do
  let output ← (← command (← fixture source (← COMPLEX)) "check").output
  expect! !output.success, "accepted stale cache"
  discard <| expectCode output code

def moved (source : String) : String :=
  ((((source.replace
                      "release(input_t);"
                      "release(input_t); move original -> moved_original;").replace
                  "drop(original);" "drop(moved_original);").replace "release(packing);"
              "release(packing); move scratch -> moved_scratch;").replace "read(scratch,"
          "read(moved_scratch,").replace "drop(scratch);" "drop(moved_scratch);"

def body (value : Place) : IO Place := do
  return (← (← (← value["packages"][0]["modules"].items).findM?
          (fun m => do
            return (← m["path"].get) == json% ["real"])).must)["resource_functions"][0]["body"]

def branched (source : String) (condition : Bool) : IO String := do
  let (header, body) ← (source.splitOnce? "pub resource fn product() -> Unit {").must
  let (body, _) ← (body.splitLast? "    value { () }").must
  return s!"{header}pub resource fn product() -> Unit \{ if {condition} \{ {body} } else \{ {body} } value \{ () } }"

def emptySource (complex : Bool) : String :=
  let profile := if complex then "ComplexSmooth" else "RealSmooth"
  let scalar := if complex then "F64<CC>" else "F64<RR>"
  s!"pub resource fn product() -> Unit \{
      space u = linear(super::profiles::{profile}, 0); basis bu = basis(u);
      space d = dual(u); basis bd = derived(bu, d);
      allocate original: {scalar}[0]; allocate scratch: {scalar}[0]; allocate result: {scalar}[0];
      borrow input = read(original, layout(0, 0, 0, 1, false));
      borrow packing = write(scratch, layout(0, 0, 0, 1, false));
      tensor t = view3(input, bu, bd, bu, axes(0,1,2), 1);
      tensor b = view2(input, bu, bd);
      tensor destination = view3(packing, bu, bd, bu, axes(0,2,1), 2);
      cache saved = pack3(t, destination); release(packing);
      borrow packed_read = read(scratch, layout(0, 0, 0, 1, false));
      tensor packed = view3(packed_read, bu, bd, bu, axes(0,2,1), 2);
      borrow output = write(result, layout(0, 0, 0, 1, false));
      tensor c = view3(output, bu, bu, bd, axes(0,1,2), 2);
      contract3_cached(saved, packed, b, c, NativeFast);
      contract3_cached(saved, packed, b, c, NativeFast);
      release(output); release(packed_read); release(input);
      drop(result); drop(scratch); drop(original); value \{ () } }"

def refreshed (source : String) (complex : Bool) : String :=
  let width := if complex then 16 else 8
  let value :=
      if complex then "complex_bits(0, 4607182418800017408)" else "f64_bits(4607182418800017408)"
  (source.replace "release(input_t);"
          s!"release(input_t); borrow changed = write(original, layout({width}, 2, 6, 3, false)); store(changed, 0, 0, {value}); release(changed); borrow fresh_input = read(original, layout({width}, 2, 6, 3, false)); tensor fresh_tensor = view3(fresh_input, bu, bvd, bw, axes(0, 1, 2), 1); cache refreshed = pack3(fresh_tensor, destination); release(fresh_input);").replace
      "contract3_cached(saved," "contract3_cached(refreshed,"

@[test] def cached_pack_has_actual_repeated_consumer_and_erases_without_extra_copy : IO Unit := do
  for (real, complex, branches) in #[
    ((← REAL), (← COMPLEX), 1),
    (moved (← REAL), moved (← COMPLEX), 1),
    ((← branched (← REAL) true), (← branched (← COMPLEX) false), 2)] do
    let s ← fixture real complex
    success (← (← command s "check").output)
    let native ← lowered (← captured s)
    expect! native.count "vq_storage_pack3" == 2 * branches
    expect! native.count "vq_storage_gemm" == 4 * branches
    expect! native.count "vq_storage_allocate" == 8 * branches
    expect! native.count "vq_storage_copy" == 0
    -- Capturing, requiring and forgetting a dependency are checks without a call.
    expect! !native.ir.contains "ependency"

@[test] def stale_dependencies_fail_but_ordinary_snapshots_remain_valid : IO Unit := do
  success (← (← command (← fixture (emptySource false) (emptySource true)) "check").output)
  success
      (← (← command (← fixture (refreshed (← REAL) false) (refreshed (← COMPLEX) true))
          "check").output)
  let branchConsumer :=
      (← REAL).replace
          "    contract3_cached(saved, packed, b, c, NativeFast);\n    contract3_cached(saved, packed, b, c, NativeFast);"
          "    if true { contract3_cached(saved, packed, b, c, NativeFast); } else { contract3_cached(saved, packed, b, c, NativeFast); }"
  success (← (← command (← fixture branchConsumer (← COMPLEX)) "check").output)
  let mutated :=
      (← REAL).replace "release(input_t);"
          "release(input_t); borrow changed = write(original, layout(8, 2, 6, 3, false)); fill(changed, f64_bits(0)); release(changed);"
  rejection mutated "E_TENSOR"
  let ordinary := mutated.replace "contract3_cached(saved," "contract3("
  success (← (← command (← fixture ordinary (← COMPLEX)) "check").output)
  for source in #[
    (← REAL).replace "release(packing);" "fill(packing, f64_bits(0)); release(packing);",
    (← REAL).replace "release(input_t);" "release(input_t); drop(original);",
    (← REAL).replace "release(input_t);" "release(input_t); if true { } else { }",
    (← REAL).replace "release(input_t);"
        "release(input_t); borrow gap = write(original, layout(0, 1, 1, 1, false)); fill(gap, f64_bits(0)); release(gap);",
    -- A write through a vector is a write through its loan (#708).
    (← REAL).replace "release(input_t);"
        "release(input_t); borrow gap = write(original, layout(0, 1, 1, 1, false)); space sg = linear(super::profiles::RealSmooth, 1); basis bg = basis(sg); vector vg = view(gap, bg); store(vg, 0, 0, f64_bits(0)); release(gap);",
    (← REAL).replace "release(input_t);"
            "release(input_t); borrow gap = write(original, layout(0, 1, 1, 1, false)); space sg = linear(super::profiles::RealSmooth, 1); basis bg = basis(sg); vector vg = view(gap, bg); call touch(sg, bg, vg) -> (); release(gap);" ++
        "\nresource fn touch(s: Space<super::profiles::RealSmooth, 1>, b: Basis<s>, out: WriteVector<b> initializes) -> Unit { fill(out, f64_bits(0)); value { () } }",
    ((← REAL).replace "release(input_t);"
                "release(input_t); call change(original) -> (changed_original);").replace
            "drop(original);" "drop(changed_original);" ++
        "\nresource fn change(buffer: Owned<F64<RR>, 20>) returns (buffer: Owned<F64<RR>, 20>) -> Unit { borrow r = write(buffer, layout(8, 2, 6, 3, false)); fill(r, f64_bits(0)); release(r); value { () } }"
  ] do
    rejection source "E_TENSOR"
  -- The vector alone changes nothing: only its write invalidates the cache.
  let unwritten :=
      (← REAL).replace "release(input_t);"
          "release(input_t); borrow gap = write(original, layout(0, 1, 1, 1, false)); space sg = linear(super::profiles::RealSmooth, 1); basis bg = basis(sg); vector vg = view(gap, bg); release(gap);"
  success (← (← command (← fixture unwritten (← COMPLEX)) "check").output)
  rejection ((← REAL).replace "contract3_cached(saved," "contract3_cached(destination,")
      "E_TENSOR_CACHE"
  rejection
      ((((← REAL).replace "basis bw = basis(w);"
                  "basis bw = basis(w); basis other = basis(w);").replace
              "view3(packed_read, bu, bvd, bw" "view3(packed_read, bu, bvd, other").replace
          "view3(output, bu, bw, bxd" "view3(output, bu, other, bxd") "E_TENSOR"
  let unused := mutated.replace "pub resource fn product()" "resource fn unused_bad()"
  rejection ((← REAL) ++ unused) "E_TENSOR"

@[test] def cache_wire_reconstructs_versions_and_disallows_raw_packing_claims : IO Unit := do
  let s ← fixture (← REAL) (← COMPLEX)
  let raw ← captured s
  for field in #["version", "allocation", "dependency", "checked", "axes"] do
    let invalid ← Place.of raw
    let statement ← (← (← (← body invalid).items).findM?
        (fun s => do return (← s["operation"]["op"].get) == Json.str "cached_pack")).must
    statement["operation"][field].set (json% 0)
    discard <| assertRejected (← invalid.get) "E_PROTOCOL"
  let invalid ← Place.of raw
  let statement ← (← (← (← body invalid).items).findM?
      (fun s => do return (← s["operation"]["op"].get) == Json.str "cached_pack")).must
  statement["kind"].set (json% "action")
  statement["operation"].set
      (json% {"op": "capture_dependency",
       "name": "saved",
       "source": "input_t",
       "target": "packing"})
  discard <| assertRejected (← invalid.get) "E_PROTOCOL"

@[test] def unused_cached_numerical_body_does_not_link_openblas : IO Unit := do
  let s ← fixture (← REAL) (← COMPLEX)
  discard <| s.write "src/main.vast" "mod profiles; mod real; mod complex; fn main() -> Int { 42 }"
  expect! (← s.checkBuildAndRun "Vastitas.toml") == exits 42

@[test ignore "requires pinned OpenBLAS; numerical CI runs this test"]
def cached_native_real_complex_reuse_and_source_destination_lifetimes : IO Unit := do
  let options ← numericalBuildOptions
  let overwriteSource := fun (s : String) =>
    ((s.replace
                "    contract3_cached(saved, packed, b, c, NativeFast);\n    contract3_cached(saved, packed, b, c, NativeFast);"
                "    contract3_cached(saved, packed, b, c, NativeFast);").replace "write(result,"
            "write(original,").replace "read(result," "read(original,"
  for (real, complex) in #[
    ((← REAL), (← COMPLEX)),
    (moved (← REAL), moved (← COMPLEX)),
    (refreshed (← REAL) false, refreshed (← COMPLEX) true),
    (overwriteSource (← REAL), overwriteSource (← COMPLEX)),
    (emptySource false, emptySource true),
    ((← branched (← REAL) true), (← branched (← COMPLEX) false))] do
    let s ← fixture real complex
    success (← (← command s "check").output)
    let mut build ← command s "build"
    build := build.args #["-o", "program"] |>.args options
    success (← build.output)
    let run ← (Command.new (s.path / "program")).output
    -- The example's entry point returns 0 (#836).
    expect! (← ran run) == exits 0

end Vastitas.Test.CachedPacking
