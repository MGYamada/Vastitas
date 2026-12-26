import tests.common

namespace Vastitas.Test.TensorSource

open Lean (Json toJson)
open System (FilePath)

def REAL : IO String := read "examples/packages/numerical/tensor-packing/src/real/mod.vast"

def COMPLEX : IO String := read "examples/packages/numerical/tensor-packing/src/complex/mod.vast"

def fixture (real : String) (complex : String) : IO Scratch := do
  examplePackage "tensor packing" "examples/packages/numerical/tensor-packing"
      #[("src/real/mod.vast", real), ("src/complex/mod.vast", complex)]

def command (s : Scratch) (mode : String) : IO Command := do
  s.command mode "Vastitas.toml"

def captured (s : Scratch) : IO Json := do
  s.captured "Vastitas.toml" currentProtocol

def operation (raw : Place) (name : String) : IO Place := do
  return (← (← (← (← (← (← raw["packages"][0]["modules"].items).findM?
              (fun module => do
                return (← module["path"].get) ==
                        json% ["real"])).must)["resource_functions"][0]["body"].items).findM?
          (fun statement => do
            return (← statement["operation"]["name"].get) == Json.str name)).must)["operation"]

def rejection (source : String) (code : String) : IO Unit := do
  let result ← (← command (← fixture source (← COMPLEX)) "check").output
  expect! !result.success, s!"accepted invalid tensor source: {source}"
  discard <| expectCode result code

def branched (source : String) (condition : Bool) : String :=
  (source.replace "    pack3(t, destination);"
          s!"    if {condition} \{ pack3(t, destination); } else \{ pack3(t, destination); }").replace
      "    contract3(packed, b, c, NativeFast);"
      s!"    if {condition} \{ contract3(packed, b, c, NativeFast); } else \{ contract3(packed, b, c, NativeFast); }"

def throughCalls (source : String) (complex : Bool) : String :=
  let profile := if complex then "ComplexSmooth" else "RealSmooth"
  let scalar := if complex then "F64<CC>" else "F64<RR>"
  let packHeader :=
      s!"u: Space<super::profiles::{profile}, 2>, bu: Basis<u>, v: Space<super::profiles::{profile}, 3>, bv: Basis<v>, vd: DualSpace<v>, bvd: DerivedBasis<bv, vd>, w: Space<super::profiles::{profile}, 2>, bw: Basis<w>, source: Read<{scalar}, 2, 6>, destination: Write<{scalar}, 4, 3> initializes"
  let productHeader :=
      s!"u: Space<super::profiles::{profile}, 2>, bu: Basis<u>, v: Space<super::profiles::{profile}, 3>, bv: Basis<v>, vd: DualSpace<v>, bvd: DerivedBasis<bv, vd>, w: Space<super::profiles::{profile}, 2>, bw: Basis<w>, x: Space<super::profiles::{profile}, 2>, bx: Basis<x>, xd: DualSpace<x>, bxd: DerivedBasis<bx, xd>, source: Read<{scalar}, 4, 3>, right: Read<{scalar}, 3, 2>, destination: Write<{scalar}, 4, 2> initializes"
  let source :=
      (source.replace "pack3(t, destination);"
              "call pack_forward(u, bu, v, bv, vd, bvd, w, bw, input_t, packing) -> ();").replace
          "contract3(packed, b, c, NativeFast);"
          "call contract_into(u, bu, v, bv, vd, bvd, w, bw, x, bx, xd, bxd, packed_read, input_b, output) -> ();"
  s!"{source}
      resource fn pack_forward({packHeader}) -> Unit \{
        call pack_into(u, bu, v, bv, vd, bvd, w, bw, source, destination) -> (); value \{ () }
      }
      resource fn pack_into({packHeader}) -> Unit \{
        tensor t = view3(source, bu, bvd, bw, axes(0,1,2), 1);
        tensor p = view3(destination, bu, bvd, bw, axes(0,2,1), 2); pack3(t, p); value \{ () }
      }
      resource fn contract_into({productHeader}) -> Unit \{
        tensor t = view3(source, bu, bvd, bw, axes(0,2,1), 2);
        tensor b = view2(right, bv, bxd); tensor c = view3(destination, bu, bw, bxd, axes(0,1,2), 2);
        contract3(t, b, c, NativeFast); value \{ () }
      }"

-- The actual contracted space/basis and B's backing bytes come from an opened
-- rank-two map package. Its dual is also used as T's contracted axis.
def throughOwnedPackage (source : String) (complex : Bool) (condition : Bool) : IO String := do
  let profile := if complex then "ComplexSmooth" else "RealSmooth"
  let scalar := if complex then "F64<CC>" else "F64<RR>"
  let width := if complex then 16 else 8
  let initializeStart ← (source.offset? "    borrow init_b = write(right,").must
  let initializeEnd :=
      (← (source.offset? "    release(init_b);\n").must) + "    release(init_b);\n".utf8ByteSize
  let initialize' := source.cut initializeStart initializeEnd
  let source :=
      ((((source.replace
                          initialize' "").replace s!"allocate right: {scalar}[10];" "").replace
                  s!"space v = linear(super::profiles::{profile}, 3); basis bv = basis(v);"
                  "").replace "basis bx = basis(x);" "basis bx = basis(x);
    call create_right(x, bx) -> (closed);
    unpack closed as (v, bv, right);").replace s!"read(right, layout({width}, 3, 2, 4, false))"
          "read(right)"
  let header := "pub resource fn product() -> Unit {"
  let (_, body) ← (source.splitOnce? header).must
  let (body, _) ← (body.splitLast? "    value { () }").must
  return s!"{header}
      if {condition} \{ {body} } else \{ {body} }
      value \{ () }
    }
    resource fn create_right(x: Space<super::profiles::{profile}, 2>, bx: Basis<x>)
      returns (boxed: OwnedMapTo<bx, 3>) -> Unit \{
      space hidden = linear(super::profiles::{profile}, 3); basis hidden_basis = basis(hidden);
      allocate buffer: {scalar}[10];
      {initialize'.replace "right" "buffer"}
      map matrix = owned(buffer, layout({width}, 3, 2, 4, false), bx, hidden_basis);
      map boxed = pack(matrix);
      value \{ () }
    }"

@[test] def generative_package_targets_supply_actual_contracted_axes_in_both_branches : IO Unit := do
  for condition in #[false, true] do
    let real ← throughOwnedPackage (← REAL) false condition
    let complex ← throughOwnedPackage (← COMPLEX) true condition
    let s ← fixture real complex
    success (← (← command s "check").output)
    let native ← lowered (← captured s)
    -- Both branches are checked/lowered; package transfer adds no storage.
    expect! native.count "vq_storage_pack3" == 4
    expect! native.count "vq_storage_gemm" == 4
    expect! native.count "vq_storage_allocate" == 16
    expect! native.count "vq_storage_copy" == 0
    for (bad, code) in #[
      (real.replace "unpack closed as (v, bv, right);"
           "borrow illicit = read(closed, layout(8, 3, 2, 4, false)); release(illicit); unpack closed as (v, bv, right);",
       "E_NUMERICAL_PACKAGE"),
      ((real.replace "unpack closed as (v, bv, right);"
               "unpack closed as (v, bv, right); call create_right(x, bx) -> (other); unpack other as (other_v, other_bv, other_right); drop(other_right);").replace
           "view2(input_b, bv, bxd)" "view2(input_b, other_bv, bxd)",
       "E_TENSOR")] do
      let output ← (← command (← fixture bad complex) "check").output
      expect! !output.success, "invalid package/tensor combination accepted"
      discard <| expectCode output code

def column (profile : String) (scalar : String) (literal : String) : String :=
  s!"pub resource fn product() -> Unit \{
            space v = linear(super::profiles::{profile}, 2); basis b = basis(v);
            allocate data: {scalar}[2];
            borrow w = write(data, layout(0,2,1,2,false)); fill(w,{literal}); release(w);
            borrow r = read(data, layout(0,2,1,2,false));
            tensor t = view1(r,b); vector x = view(r,b);
            expect(r,1,0,{literal}); release(r); drop(data); value \{ () }
        }"

inductive Scalar where
  | f32 | f64 | complexF32 | complexF64
  deriving BEq

def constantSource (representation : Scalar) (extents : Array Nat) : IO String := do
  let #[i, k, j, n] := extents | throw <| IO.userError s!"four extents expected: {extents}"
  let negativeSum := if k == 0 then "0" else s!"-{k}"
  let (profile, scalar, width, input, output) ← match representation with
    | .f32 => pure ("RealSmooth", "F32<RR>", 4, "f32(1)", s!"f32({k})")
    | .f64 => pure ("RealSmooth", "F64<RR>", 8, "f64(1)", s!"f64({k})")
    | .complexF32 =>
      pure
          ("ComplexSmooth", "F32<CC>", 8, "complex32(0,1)", s!"complex32({negativeSum},0)")
    | .complexF64 =>
      pure
          ("ComplexSmooth", "F64<CC>", 16, "complex(0,1)", s!"complex({negativeSum},0)")
  let mut source := s!"pub resource fn product() -> Unit \{
      space u = linear(super::profiles::{profile}, {i}); basis bu = basis(u);
      space v = linear(super::profiles::{profile}, {k}); basis bv = basis(v);
      space w = linear(super::profiles::{profile}, {j}); basis bw = basis(w);
      space x = linear(super::profiles::{profile}, {n}); basis bx = basis(x);
      space vd = dual(v); basis bvd = derived(bv, vd); space xd = dual(x); basis bxd = derived(bx, xd);"
  for (name, rows, columns) in #[
    ("original", i, k * j),
    ("right", k, n),
    ("scratch", i * j, k),
    ("result", i * j, n)] do
    source := source ++ s!"allocate {name}: {scalar}[{2 + (rows + 1) * columns}];"
  for (name, owner, rows, columns) in #[("t", "original", i, k * j), ("b", "right", k, n)] do
    source :=
        source ++
        s!"borrow init_{name} = write({owner}, layout({2 * width}, {rows}, {columns}, {rows +
            1}, false)); fill(init_{name}, {input}); release(init_{name}); borrow read_{name} = read({owner}, layout({2 *
            width}, {rows}, {columns}, {rows + 1}, false));"
  source :=
      source ++
      s!"tensor t = view3(read_t, bu, bvd, bw, axes(0,1,2), 1); tensor b = view2(read_b, bv, bxd);
      borrow packing = write(scratch, layout({2 * width}, {i * j}, {k}, {i * j + 1}, false));
      tensor p = view3(packing, bu, bvd, bw, axes(0,2,1), 2); pack3(t, p); release(packing);
      borrow packed_read = read(scratch, layout({2 * width}, {i * j}, {k}, {i * j + 1}, false));
      tensor packed = view3(packed_read, bu, bvd, bw, axes(0,2,1), 2);
      borrow output = write(result, layout({2 * width}, {i * j}, {n}, {i * j + 1}, false));
      tensor c = view3(output, bu, bw, bxd, axes(0,1,2), 2); contract3(packed, b, c, NativeFast); release(output);
      borrow checked = read(result, layout({2 * width}, {i * j}, {n}, {i * j + 1}, false));"
  for column in [0:n] do
    for row in [0:i * j] do
      source := source ++ s!"expect(checked, {row}, {column}, {output});"
  source :=
      source ++
      "release(checked); release(packed_read); release(read_b); release(read_t); drop(result); drop(scratch); drop(right); drop(original); value { () } }"
  return source

@[test] def tensor_source_checks_real_axes_explicit_packing_and_ordered_boundaries : IO Unit := do
  let s ← fixture (← REAL) (← COMPLEX)
  success (← (← command s "check").output)
  let native ← lowered (← captured s)
  expect! native.count "vq_storage_pack3" == 2
  expect! native.count "vq_storage_gemm" == 2
  expect! native.count "vq_storage_allocate" == 8
  expect! native.count "vq_storage_copy" == 0
  success
      (← (← command (← fixture (throughCalls (← REAL) false) (throughCalls (← COMPLEX) true))
          "check").output)
  for condition in #[false, true] do
    success
        (← (← command (← fixture (branched (← REAL) condition) (branched (← COMPLEX) condition))
            "check").output)
  rejection
      (((← REAL).replace "basis bv = basis(v);"
              "basis bv = basis(v); basis other = basis(v);").replace "view2(input_b, bv, bxd)"
          "view2(input_b, other, bxd)") "E_TENSOR"
  let alreadyGrouped := fun (scalar : Scalar) => do
    return (← constantSource scalar #[2, 3, 2, 2]).replace "pack3(t, p);"
            (if scalar == .complexF64 then
              "fill(packing, complex_bits(0, 4607182418800017408));"
              else "fill(packing, f64_bits(4607182418800017408));")
  let grouped ← fixture (← alreadyGrouped .f64) (← alreadyGrouped .complexF64)
  let emission ← lowered (← captured grouped)
  expect! emission.count "vq_storage_pack3" == 0
  for (old, new, code) in #[
    ("view3(output, bu, bw, bxd", "view3(output, bw, bu, bxd", "E_TENSOR"),
    ("view3(input_t, bu, bvd, bw", "view3(input_t, bu, bv, bw", "E_TENSOR"),
    ("space vd = dual(v);",
     "involution sigma = canonical(v); space vd = conjugate(v, sigma);",
     "E_TENSOR"),
    ("axes(0, 2, 1), 2", "axes(0, 0, 1), 2", "E_TENSOR"),
    ("pack3(t, destination);", "", "E_RESOURCE_INIT"),
    ("release(packing);", "", "E_RESOURCE_ALIAS"),
    ("pack3(t, destination);", "release(input_t); pack3(t, destination);", "E_TENSOR"),
    ("contract3(packed, b, c, NativeFast);", "contract3(t, b, c, NativeFast);", "E_TENSOR"),
    ("write(scratch, layout(8, 4, 3, 5, false))",
     "write(original, layout(8, 4, 3, 5, false))",
     "E_RESOURCE_ALIAS")] do
    expect! (← REAL).contains old, s!"ineffective mutation: {old}"
    rejection ((← REAL).replace old new) code

/-- `path:line:column` of the first occurrence of `marker` in the real module. -/
def realLocation (source : String) (marker : String) : IO String := do
  let before := source.cut 0 (← (source.offset? marker).must)
  let line := before.count "\n" + 1
  let column := (← (before.pieces '\n').back?.must).characters.size + 1
  return s!"src/real/mod.vast:{line}:{column}"

@[test] def grouping_axis_bound_is_reported_at_the_tensor : IO Unit := do
  -- The kernel's decoder admits the axis numbers 0, 1 and 2 in a grouping,
  -- for `view2` too. A larger number used to fail wire decoding with
  -- `E_PROTOCOL` at the manifest (#704).
  let VIEW3 := "tensor t = view3(input_t, bu, bvd, bw, axes(0, 1, 2), 1);"
  let VIEW2 := "tensor b = view2(input_b, bv, bxd);"
  for (from', to, axis) in #[
    (VIEW3, "tensor t = view3(input_t, bu, bvd, bw, axes(0, 1, 3), 1);", "3"),
    (VIEW3, "tensor t = view3(input_t, bu, bvd, bw, axes(3, 1, 2), 1);", "3"),
    (VIEW3,
     "tensor t = view3(input_t, bu, bvd, bw, axes(0, 1, 18446744073709551615), 1);",
     "18446744073709551615"),
    (VIEW2, "tensor b = view2(input_b, bv, bxd, axes(0, 3), 1);", "3")] do
    let source ← checkedReplace (← REAL) from' to
    let output ← (← command (← fixture source (← COMPLEX)) "check").output
    let stderr ← expectCode output "E_TENSOR"
    expect! (← stderr.textLines[0]?.must).contains
          s!"{(← realLocation source
              to)}: E_TENSOR: grouping names axis {axis}; a tensor has at most three axes, numbered from 0",
      stderr
    expect! !stderr.contains "E_PROTOCOL", stderr
  -- Axis 2 is the largest that the decoder admits. The kernel accepts it in
  -- a permutation of three axes and reports it at the statement of a tensor
  -- with two axes.
  let explicit := "tensor b = view2(input_b, bv, bxd, axes(0, 1), 1);"
  let source ← checkedReplace (← REAL) VIEW2 explicit
  success (← (← command (← fixture source (← COMPLEX)) "check").output)
  let outside := "tensor b = view2(input_b, bv, bxd, axes(0, 2), 1);"
  let source ← checkedReplace (← REAL) VIEW2 outside
  let output ← (← command (← fixture source (← COMPLEX)) "check").output
  let stderr ← expectCode output "E_TENSOR"
  expect! (← stderr.textLines[0]?.must).contains
        s!"{(← realLocation source
            outside)}: E_TENSOR: the grouping names axis 2, but a tensor of rank 2 has the axes 0, 1",
    stderr

@[test] def rank_one_tensor_uses_the_same_named_basis_and_live_column_as_a_vector : IO Unit := do
  let real := column "RealSmooth" "F32<RR>" "f32_bits(2147483648)"
  let complex := column "ComplexSmooth" "F32<CC>" "complex32_bits(1,2143289345)"
  let s ← fixture real complex
  expect! (← s.checkBuildAndRun "Vastitas.toml") == exits 0
  let raw ← captured s
  for (field, forged) in #[("order", json% [1]), ("split", json% 0), ("split", json% 2)] do
    let changed ← Place.of raw
    (← operation changed "t")["grouping"][field].set forged
    for mode in #["check", "check-entry"] do
      assertWireRejected (← kernel (← changed.get) mode) "E_TENSOR"
  for (from', to) in #[
    ("read(data, layout(0,2,1,2,false))", "read(data, layout(0,1,2,1,false))"),
    ("view1(r,b)", "view1(r,v)"),
    ("tensor t = view1(r,b);", "release(r); tensor t = view1(r,b);")] do
    discard <| s.write "src/real/mod.vast" (real.replace from' to)
    discard <| expectCode (← (← command s "check").output) "E_TENSOR"

@[test] def tensor_wire_rejects_forged_axes_groupings_and_authority : IO Unit := do
  let raw ← captured (← fixture (← REAL) (← COMPLEX))
  for (field, forged) in #[
    ("checked", json% true),
    ("allocation", json% 0),
    ("conjugate", json% true)] do
    let changed ← Place.of raw
    (← operation changed "t")[field].set forged
    discard <| assertRejected (← changed.get) "E_PROTOCOL"
  for (field, forged) in #[("order", json% [0, 0, 2]), ("split", json% 0), ("split", json% 3)] do
    let changed ← Place.of raw
    (← operation changed "t")["grouping"][field].set forged
    discard <| assertRejected (← changed.get) "E_TENSOR"
  let changed ← Place.of raw
  (← operation changed "c")["axes"].set (json% ["bw", "bu", "bxd"])
  discard <| assertRejected (← changed.get) "E_TENSOR"
  let changed ← Place.of raw
  (← operation changed "t")["grouping"]["order"].set (json% [0, 1, 2, 3])
  discard <| assertRejected (← changed.get) "E_PROTOCOL"
  -- The frontend sends no axis number above 2; the decoder still refuses one.
  for (tensor, order) in #[("t", json% [0, 1, 3]), ("b", json% [0, 3])] do
    let changed ← Place.of raw
    (← operation changed tensor)["grouping"]["order"].set order
    let response ← assertRejected (← changed.get) "E_PROTOCOL"
    expect! (← response["diagnostics"][0]["message"].text).contains
          "tensor grouping axis exceeds rank bound",
      s!"{response.compress}"

@[test] def unused_tensors_are_audited_and_do_not_require_numerical_runtime : IO Unit := do
  let s ← fixture (← REAL) (← COMPLEX)
  discard <| s.write "src/main.vast" "mod profiles; mod real; mod complex; fn main() -> Int { 42 }"
  let emission ← lowered (← captured s)
  expect! !emission.links "gemm"
  expect! (← s.checkBuildAndRun "Vastitas.toml") == exits 42
  discard <| s.write "src/real/mod.vast"
      ((← REAL).replace "view3(output, bu, bw, bxd" "view3(output, bw, bu, bxd")
  expect! !(← (← command s "check").output).success

def cachedProduct (representation : Scalar) : IO String := do
  let source ← constantSource representation #[2, 3, 2, 2]
  let source ← checkedReplace source "pack3(t, p);" "cache saved = pack3(t, p);"
  checkedReplace source "contract3(packed, b, c, NativeFast);"
      "contract3_cached(saved, packed, b, c, NativeFast); contract3_cached(saved, packed, b, c, NativeFast);"

@[test] def cached_tensor_operands_keep_their_coefficient_and_component_width : IO Unit := do
  for (real, complex) in #[(.f32, .complexF32), (.f64, .complexF64)] do
    let s ← fixture (← cachedProduct real) (← cachedProduct complex)
    success (← (← command s "check").output)
  let real32 ← cachedProduct .f32
  rejection (← checkedReplace real32 "scratch: F32<RR>" "scratch: F64<RR>") "E_RESOURCE_PACK"
  let right64 ← checkedReplace real32 "right: F32<RR>" "right: F64<RR>"
  let right64 ← checkedReplace right64 "fill(init_b, f32(1))" "fill(init_b, f64(1))"
  rejection right64 "E_RESOURCE_GEMM"
  let real64 ← cachedProduct .f64
  rejection (← checkedReplace real64 "scratch: F64<RR>" "scratch: F32<CC>") "E_TENSOR"

@[test ignore "requires explicit pinned OpenBLAS prefix; numerical CI runs this test"]
def tensor_native_executes_rank_three_permutation_bilinear_products_and_empty_axes : IO Unit := do
  let options ← numericalBuildOptions
  let mut cases :=
      #[
        ((← REAL), (← COMPLEX)),
        ((← cachedProduct .f32), (← cachedProduct .complexF32)),
        ((← binary32Fixture (throughCalls (← REAL) false)).replace "layout(8," "layout(4,",
         (← binary32Fixture (throughCalls (← COMPLEX) true)).replace "layout(16," "layout(8,"),
        (throughCalls (← REAL) false, throughCalls (← COMPLEX) true)]
  cases :=
      cases.push
          ((← constantSource .f64 #[2, 3, 2, 2]).replace "pack3(t, p);"
               "fill(packing, f64_bits(4607182418800017408));",
           (← constantSource .complexF64 #[2, 3, 2, 2]).replace "pack3(t, p);"
               "fill(packing, complex_bits(0, 4607182418800017408));")
  for condition in #[false, true] do
    cases := cases.push (branched (← REAL) condition, branched (← COMPLEX) condition)
    cases :=
        cases.push
            ((← throughOwnedPackage (← REAL) false condition),
             (← throughOwnedPackage (← COMPLEX) true condition))
  for dimensions in #[
    #[2, 3, 2, 2],
    #[0, 3, 2, 2],
    #[2, 0, 2, 2],
    #[2, 3, 0, 2],
    #[2, 3, 2, 0],
    #[1, 1, 1, 1]] do
    cases :=
        cases.push ((← constantSource .f64 dimensions), (← constantSource .complexF64 dimensions))
  for (real, complex) in cases do
    let s ← fixture real complex
    success (← (← command s "check").output)
    let mut build ← command s "build"
    build := build.args #["-o", "program"] |>.args options
    success (← build.output)
    let run ← (Command.new (s.path / "program")).output
    -- The example's entry point returns 0 (#836).
    expect! (← ran run) == exits 0

@[test] def tensor_axes_groupings_and_contraction_operands_replay_the_written_view : IO Unit := do
  let wire ← captured (← fixture (← REAL) (← COMPLEX))
  expect! (← kernel wire "check")["ok"] == true
  assertStaleModuleRejected wire "/src/real/mod.vast"
      #[
        ("input_t, bu, bvd, bw", "input_t, bw, bvd, bu"),
        ("axes(0, 2, 1), 2", "axes(0, 1, 2), 2"),
        ("axes(0, 2, 1), 2", "axes(0, 2, 1), 1"),
        ("pack3(t, destination)", "pack3(t, destinatioo)"),
        ("contract3(packed, b, c", "contract3(packed, c, b")]
  let source :=
      (← REAL).replace "view2(input_b, bv, bxd)" "view2(input_b, bv, bxd, axes(00, 1,), 01)"
  expect! source != (← REAL)
  let expanded ← kernel (← captured (← fixture source (← COMPLEX))) "check"
  expect! expanded["ok"] == true, s!"{expanded.compress}"

end Vastitas.Test.TensorSource
