import tests.common

namespace Vastitas.Test.DiagonalMetrics

open Lean (Json toJson)
open System (FilePath)

def REAL : IO String := read "examples/packages/numerical/diagonal-metrics/src/real/mod.vast"

def COMPLEX : IO String := read "examples/packages/numerical/diagonal-metrics/src/complex/mod.vast"

def LLVM_PREVIEW : Array String :=
  #["--llvm-preview", "--target-triple", "x86_64-unknown-linux-gnu", "--data-layout", "e-p:64:64"]

def fixture (real : String) (complex : String) : IO Scratch := do
  examplePackage "diagonal metrics" "examples/packages/numerical/diagonal-metrics"
      #[("src/real/mod.vast", real), ("src/complex/mod.vast", complex)]

def command (s : Scratch) (mode : String) : IO Command := do
  s.command mode "Vastitas.toml"

def captured (s : Scratch) : IO Json := do
  s.captured "Vastitas.toml" currentProtocol

def rejection (source : String) (code : String) : IO Unit := do
  let output ← (← command (← fixture source (← COMPLEX)) "check").output
  expect! !output.success, "accepted invalid diagonal operation"
  discard <| expectCode output code

def branched (source : String) : IO String := do
  let body ← ((← (source.after? "pub resource fn exercise() -> Unit {\n").must).before?
      "    value { () }\n}\n").must
  return s!"pub resource fn exercise() -> Unit \{ if false \{ {body} } else \{ {body} } value \{ () } }"

def empty (complex : Bool) (scale : String) : String :=
  let scalar := if complex then "F64<CC>" else "F64<RR>"
  let profile := if complex then "ComplexSmooth" else "RealSmooth"
  let literal := if complex then "complex_bits(0,0)" else "f64_bits(0)"
  s!"pub resource fn exercise() -> Unit \{
        space v = linear(super::profiles::{profile},0); basis bv = basis(v);
        involution sigma = canonical(v); metric h = scaled_identity(bv,sigma,{scale});
        space vc = conjugate(v,sigma); basis bvc = derived(bv,vc);
        allocate input: {scalar}[0]; allocate output: {scalar}[0];
        allocate scratch_owner: {scalar}[0]; allocate scalar_result: {scalar}[1];
        borrow r = read(input,layout(0,0,0,1,false));
        borrow w = write(output,layout(0,0,0,1,false));
        map a = view(r,bv,bv); map b = view(w,bv,bv);
        adjoint_into(a,b,h,h,NativeFast); release(r); release(w);
        borrow x = read(input,layout(0,0,1,1,false));
        vector vx = view(x,bv); vector cx = view(x,bvc);
        borrow out = write(scalar_result,layout(0,1,1,1,false));
        hermitian_diagonal(cx,vx,out,h,scratch(scratch_owner,layout(0,0,1,1,false)),overwrite,NativeFast);
        release(out); borrow result = read(scalar_result,layout(0,1,1,1,false));
        expect(result,0,0,{literal}); release(result); release(x);
        drop(input); drop(output); drop(scratch_owner); drop(scalar_result); value \{ () } }"

def f32Pairing (complex : Bool) : String :=
  let (profile, scalar, x, y, expected) :=
      if complex then
        ("ComplexSmooth", "F32<CC>", "complex32(1,2)", "complex32(3,4)", "complex32(33,-6)")
        else ("RealSmooth", "F32<RR>", "f32(1)", "f32(3)", "f32(9)")
  s!"pub resource fn exercise() -> Unit \{
        space v = linear(super::profiles::{profile},1); basis bv = basis(v);
        involution sigma = canonical(v); metric h = scaled_identity(bv,sigma,3);
        space vc = conjugate(v,sigma); basis bc = derived(bv,vc);
        allocate a: {scalar}[1]; allocate b: {scalar}[1];
        allocate tmp: {scalar}[1]; allocate result: {scalar}[1];
        borrow wa = write(a,layout(0,1,1,1,false)); fill(wa,{x}); release(wa);
        borrow wb = write(b,layout(0,1,1,1,false)); fill(wb,{y}); release(wb);
        borrow ra = read(a,layout(0,1,1,1,false)); vector x = view(ra,bv);
        vector xc = conjugate(x,bc,sigma);
        borrow rb = read(b,layout(0,1,1,1,false)); vector y = view(rb,bv);
        borrow out = write(result,layout(0,1,1,1,false));
        hermitian_diagonal(xc,y,out,h,scratch(tmp,layout(0,1,1,1,false)),overwrite,NativeFast);
        release(out); borrow check_result = read(result,layout(0,1,1,1,false));
        expect(check_result,0,0,{expected}); release(check_result); release(xc); release(rb); release(ra);
        drop(a); drop(b); drop(tmp); drop(result); value \{ () } }"

def adjointProgram (complex : Bool) (scale : String) (scalar : String) (input : String)
    (expected : String) : String :=
  let profile := if complex then "ComplexSmooth" else "RealSmooth"
  s!"pub resource fn exercise() -> Unit \{
      space v = linear(super::profiles::{profile},1); basis b = basis(v);
      involution sigma = canonical(v); metric h = scaled_identity(b,sigma,{scale});
      allocate a: {scalar}[1]; allocate out: {scalar}[1];
      borrow init = write(a,layout(0,1,1,1,false)); fill(init,{input}); release(init);
      borrow r = read(a,layout(0,1,1,1,false)); borrow w = write(out,layout(0,1,1,1,false));
      map input = view(r,b,b); map output = view(w,b,b); adjoint_into(input,output,h,h,NativeFast);
      release(r); release(w); borrow verify = read(out,layout(0,1,1,1,false)); expect(verify,0,0,{expected});
      release(verify); drop(a); drop(out); value \{ () } }"

def boundary (complex : Bool) (scale : String) : String :=
  let (scalar, input, expected) :=
      if complex then
        ("F64<CC>",
         "complex_bits(4607182418800017408,4607182418800017408)",
         "complex_bits(4607182418800017408,13830554455654793216)")
        else ("F64<RR>", "f64_bits(4607182418800017408)", "f64_bits(4607182418800017408)")
  adjointProgram complex scale scalar input expected

-- Rounding the product at binary32 gives 16,777,214 after division by five.
-- Widening the product, or cancelling the equal weights, gives 16,777,215.
def singleAdjoint (complex : Bool) (scale : String) : String :=
  let re := (16777215 : Float32).toBits.toNat
  let result := if scale == "5" then (16777214 : Float32) else (16777215 : Float32)
  let (scalar, input, expected) :=
      if complex then
        ("F32<CC>",
         s!"complex32_bits({re},{re})",
         s!"complex32_bits({result.toBits.toNat},{(-result).toBits.toNat})")
        else ("F32<RR>", s!"f32_bits({re})", s!"f32_bits({result.toBits.toNat})")
  adjointProgram complex scale scalar input expected

@[test] def diagonal_metrics_check_actual_real_complex_operations_and_branches : IO Unit := do
  for (real, complex, repeats) in #[
    ((← REAL), (← COMPLEX), 1),
    ((← branched (← REAL)), (← branched (← COMPLEX)), 2)] do
    let s ← fixture real complex
    success (← (← command s "check").output)
    let source ← lowered (← captured s)
    expect! source.count "vq_storage_diagonal_adjoint" == 2 * repeats
    expect! source.count "vq_storage_diagonal_pair" == 4 * repeats
    expect! source.count "vq_storage_diagonal_scale" == 0
    expect! source.count "vq_storage_copy" == 0 && source.count "vq_storage_pack3" == 0
  for scale in #["0", "9007199254740993"] do
    success (← (← command (← fixture (empty false scale) (empty true scale)) "check").output)
  let helper :=
      (← REAL).replace "adjoint_into(input,output,hv,hw,NativeFast);"
              "call materialize(v,w,bv,bw,sigma,hv,hw,input,output) -> ();" ++
          "\nresource fn materialize(v: Space<super::profiles::RealSmooth,2>,w: Space<super::profiles::RealSmooth,3>,bv: Basis<v>,bw: Basis<w>,sigma: Involution<v>,hv: Metric<bv,sigma>,hw: Metric<bw,sigma>,a: ReadMap<bv,bw>,out: WriteMap<bw,bv> initializes) -> Unit { adjoint_into(a,out,hv,hw,NativeFast); value { () } }"
  success (← (← command (← fixture helper (← COMPLEX)) "check").output)
  let pairHelper :=
      (((← REAL).replace
                      "hermitian_diagonal(xc,vy,result0,hv,scratch(scratch_owner,layout(8,2,1,3,false)),overwrite,NativeFast);"
                      "call pair_into(v,bv,sigma,hv,vc,bvc,xc,vy,result0,scratch_owner) -> (scratch0);").replace
                  "hermitian_diagonal(xc,vy,result1,hv,scratch(scratch_owner,layout(8,2,1,3,false)),overwrite,NativeFast);"
                  "call pair_into(v,bv,sigma,hv,vc,bvc,xc,vy,result1,scratch0) -> (scratch1);").replace
              "drop(scratch_owner)" "drop(scratch1)" ++
          "\nresource fn pair_into(v: Space<super::profiles::RealSmooth,2>,bv: Basis<v>,sigma: Involution<v>,h: Metric<bv,sigma>,vc: ConjugateSpace<v,sigma>,bvc: DerivedBasis<bv,vc>,x: ReadVector<bvc>,y: ReadVector<bv>,out: Write<F64<RR>,1,1> initializes,s: Owned<F64<RR>,3>) returns (s: Owned<F64<RR>,3>) -> Unit { hermitian_diagonal(x,y,out,h,scratch(s,layout(8,2,1,3,false)),overwrite,NativeFast); value { () } }"
  success (← (← command (← fixture pairHelper (← COMPLEX)) "check").output)

def withTree (source : String) (tree : String) : IO String := do
  let source :=
      source.replace "pub resource fn exercise() -> Unit {\n"
          "pub resource fn exercise() -> Unit {\n    call product() -> ();\n"
  return (← branched source) ++ tree

def withRuntimeTree (source : String) (tree : String) (flag : Bool) : IO String := do
  let branch := s!"let seed: Bool = value \{ {flag} }; \
         let selected: Bool = call scalar_decision(seed) -> (); if selected"
  return s!"{(← withTree source tree).replaceFirst "if false"
          branch}\nresource fn scalar_decision(flag: Bool) -> Bool \{ value \{ flag } }\n"

@[test] def diagonal_metrics_and_trees_keep_actual_receipts_in_both_branches : IO Unit := do
  for flag in #[false, true] do
    let real ← withRuntimeTree (← REAL)
        (← read "examples/packages/numerical/contraction-tree/src/real/mod.vast") flag
    let complex ← withRuntimeTree (← COMPLEX)
        (← read "examples/packages/numerical/contraction-tree/src/complex/mod.vast") flag
    let s ← fixture real complex
    success (← (← command s "check").output)
    let code ← lowered (← captured s)
    expect! code.count "vq_storage_diagonal_adjoint" == 4
    expect! code.count "vq_storage_diagonal_pair" == 8
    expect! code.count "vq_storage_gemm" == 8
    expect! code.count "vq_storage_regroup3" > 0
    expect! code.ir.count "%cond" == 2 * 2
    rejection (real.replace "input,output,hv,hw" "input,output,hw,hv") "E_NUMERICAL_METRIC"

@[test] def diagonal_metrics_reject_wrong_forms_access_and_unrealizable_entries : IO Unit := do
  for (from', to, code) in #[
    ("[2, -4]", "[2, 0]", "E_NUMERICAL_TYPE"),
    ("[2, -4]", "[2]", "E_NUMERICAL_TYPE"),
    ("[2, -4]", "[9007199254740993, -4]", "E_NUMERICAL_METRIC"),
    ("input,output,hv,hw", "input,output,hw,hv", "E_NUMERICAL_METRIC"),
    ("input,output,hv,hw", "input,output,input,hw", "E_NUMERICAL_METRIC"),
    ("scratch(scratch_owner,layout(8,2,1,3,false))",
     "scratch(scratch_owner,layout(8,1,1,3,false))",
     "E_RESOURCE_DIAGONAL"),
    ("    hermitian_diagonal(xc,vy,result0",
     "    borrow busy = write(scratch_owner,layout(8,2,1,3,false)); hermitian_diagonal(xc,vy,result0",
     "E_RESOURCE_LOAN"),
    ("hermitian_diagonal(xc,vy,result0,hv",
     "hermitian_diagonal(xc,vy,result0,hw",
     "E_NUMERICAL_METRIC"),
    ("write(scalar_result,layout(8,1,1,2,false))",
     "write(y,layout(8,1,1,2,false))",
     "E_RESOURCE_ALIAS")] do
    rejection ((← REAL).replace from' to) code
  let opaque' :=
      (← REAL).replace "allocate scratch_owner: F64<RR>[3];"
          "space hidden = linear(super::profiles::RealSmooth,1); basis hidden_basis = basis(hidden); allocate scratch_buffer: F64<RR>[3]; borrow initialize = write(scratch_buffer,layout(8,1,2,1,false)); fill(initialize,f64_bits(0)); release(initialize); map scratch_map = owned(scratch_buffer,layout(8,1,2,1,false),bv,hidden_basis); map scratch_owner = pack(scratch_map);"
  rejection opaque' "E_NUMERICAL_PACKAGE"
  let unused :=
      ((← REAL).replace "pub resource fn exercise()" "resource fn unused_bad()").replace "[2, -4]"
          "[9007199254740993, -4]"
  rejection ((← REAL) ++ unused) "E_NUMERICAL_METRIC"

/-- A function that declares a diagonal metric of `entries` entries over a
space of `dimension` dimensions. -/
def longDiagonal (dimension : Nat) (entries : Nat) : String :=
  s!"pub resource fn exercise() -> Unit \{\n    space v = linear(super::profiles::RealSmooth, {dimension}); basis bv = basis(v);\n    involution sigma = canonical(v);\n      metric h = diagonal(bv, sigma, [{(Array.replicate
          entries "1").joined ", "}]);\n    value \{ () }\n}\n"

@[test] def diagonal_entry_limit_is_reported_at_the_metric : IO Unit := do
  -- The frontend counts the entries that the kernel's decoder bounds. One
  -- entry over the bound used to fail wire decoding with `E_PROTOCOL` at
  -- the manifest (#704).
  let LIMIT := 4096
  let largest ← fixture (longDiagonal LIMIT LIMIT) (← COMPLEX)
  success (← (← command largest "check").output)
  -- The limit comes before the comparison with the dimension.
  for (dimension, entries) in #[(LIMIT + 1, LIMIT + 1), (2, LIMIT + 1), (2, 2 * LIMIT)] do
    let source := longDiagonal dimension entries
    let output ← (← command (← fixture source (← COMPLEX)) "check").output
    let stderr ← expectCode output "E_LIMIT"
    let before := source.cut 0 (← (source.offset? "metric h").must)
    let line := before.count "\n" + 1
    let column := (← (before.pieces '\n').back?.must).characters.size + 1
    expect! (← stderr.textLines[0]?.must).contains
          s!"src/real/mod.vast:{line}:{column}: E_LIMIT: diagonal metric exceeds the limit of {LIMIT} entries",
      stderr
    expect! !stderr.contains "E_PROTOCOL", stderr
  -- Within the limit, the kernel compares the entries with the dimension.
  rejection (longDiagonal 2 LIMIT) "E_NUMERICAL_TYPE"
  -- The kernel keeps its bound for a request that no frontend sends.
  let forged ← Place.of (← captured largest)
  let entries :=
      (← (← (← (← (← (← forged["packages"][0]["modules"].items).findM?
              (fun module => do
                return (← module["path"].get) ==
                        json% ["real"])).must)["resource_functions"][0]["body"].items).findM?
          (fun statement => do
            return (← statement["operation"]["op"].get) ==
                    Json.str "metric")).must)["operation"]["gram"]["entries"]
  expect! (← entries.items).size == LIMIT
  entries.push (json% "1")
  let response ← assertRejected (← forged.get) "E_PROTOCOL"
  expect! (← response["diagnostics"][0]["message"].text).contains
        "diagonal Gram data exceeds the 4096-entry bound",
    s!"{response.compress}"

@[test] def diagonal_wire_never_accepts_raw_gram_certificates : IO Unit := do
  let raw ← captured (← fixture (← REAL) (← COMPLEX))
  for operation in #["adjoint_into", "hermitian_diagonal"] do
    for field in #["diagonal", "bits", "checked", "allocation", "inverse", "conjugate"] do
      let invalid ← Place.of raw
      let module ← (← (← invalid["packages"][0]["modules"].items).findM?
          (fun m => do return (← m["path"].get) == json% ["real"])).must
      let statement ← (← (← module["resource_functions"][0]["body"].items).findM?
          (fun s => do return (← s["operation"]["op"].get) == Json.str operation)).must
      statement["operation"][field].set (json% true)
      discard <| assertRejected (← invalid.get) "E_PROTOCOL"

@[test] def diagonal_weights_obey_the_exact_integer_bound_of_the_storage_component : IO Unit := do
  for weight in #["16777216", "-16777216"] do
    let s ← fixture (singleAdjoint false weight) (singleAdjoint true weight)
    success (← (← command s "check").output)
  for weight in #["16777217", "-16777217"] do
    rejection (singleAdjoint false weight) "E_RESOURCE_DIAGONAL"
    let s ← fixture (← REAL) (singleAdjoint true weight)
    discard <| expectCode (← (← command s "check").output) "E_RESOURCE_DIAGONAL"

/-- The constant tables of diagonals in a module. -/
def tables (ir : String) : Nat := (ir.textLines.filter (·.startsWith "@vq_diag")).size

@[test] def diagonal_llvm_tables_follow_the_source_revision : IO Unit := do
  let real := singleAdjoint false "5"
  let complex := singleAdjoint true "5"
  let s ← fixture real complex
  let revision ← (← command s "check").arg "--print-function-revision" |>.output
  success revision
  let saved := s.path / "revision.json"
  IO.FS.writeBinFile saved revision.stdout
  let preview := fun (replay : Bool) => do
    let mut cmd ← command s "check"
    cmd := cmd.args LLVM_PREVIEW
    if replay then
      cmd := cmd.arg "--expect-function-revision" |>.arg saved
    cmd.output
  let original ← preview true
  success original
  let ir ← utf8 original.stdout
  expect! tables ir == 1
  for tag in #[2, 3] do
    let prefix' := s!"call i32 @vq_storage_diagonal_adjoint(ptr %arena, i64 {tag},"
    let line ← (ir.textLines.find? (·.contains prefix')).must
    expect! line.endsWith "ptr @vq_diag0, i64 8, i64 1, ptr @vq_diag0, i64 8, i64 1)"
  discard <| s.write "src/real/mod.vast" (singleAdjoint false "3")
  let stale ← preview true
  discard <| expectCode stale "E_FUNCTION_REVISION"
  expect! stale.stdout.isEmpty
  let edited ← preview false
  success edited
  let ir ← utf8 edited.stdout
  expect! tables ir == 2
  expect! edited.stdout != original.stdout

@[test ignore "requires pinned sequential LP64 OpenBLAS"]
def diagonal_llvm_schedules_cover_both_precisions_and_empty_weights : IO Unit := do
  for (real, complex, pairing, firstTag) in #[
    (singleAdjoint false "5", singleAdjoint true "5", false, 2),
    ((← REAL), (← COMPLEX), true, 0),
    ((← branched (← REAL)), (← branched (← COMPLEX)).replaceFirst "if false" "if true", true, 0),
    (f32Pairing false, f32Pairing true, true, 2),
    (empty false "0", empty true "9007199254740993", true, 0)] do
    let s ← fixture real complex
    let preview ← (← command s "check").args LLVM_PREVIEW |>.output
    success preview
    let ir ← utf8 preview.stdout
    let op := if pairing then "diagonal_pair" else "diagonal_adjoint"
    for tag in #[firstTag, firstTag + 1] do
      expect! ir.contains s!"call i32 @vq_storage_{op}(ptr %arena, i64 {tag},"
    do
      let mut build ← command s "build"
      build := build.args #["--llvm-preview", "-o", "llvm-program"]
      if pairing then
        build := build.args (← numericalBuildOptions)
      success (← build.output)
      let output ← (Command.new (s.path / "llvm-program")).output
      expect! (← ran output) == exits 0

@[test] def materialized_diagonal_adjoint_builds_without_openblas : IO Unit := do
  for (real, complex) in #[
    ((← adjointOnly (← REAL)), (← adjointOnly (← COMPLEX))),
    (singleAdjoint false "5", singleAdjoint true "5"),
    (boundary false "9007199254740992", boundary true "-9007199254740992")] do
    let s ← fixture real complex
    let emitted ← lowered (← captured s)
    expect! !emitted.links "gemm"
    let output := s.path / "program"
    success (← (← command s "build").arg "-o" |>.arg output |>.output)
    let result ← (Command.new output).output
    -- The example's entry point returns 0 (#836).
    expect! (← ran result) == exits 0

@[test ignore "requires pinned sequential LP64 OpenBLAS 0.3.34"]
def diagonal_pairing_builds_executes_real_complex_and_empty_forms : IO Unit := do
  let options ← numericalBuildOptions
  for (real, complex) in #[
    ((← REAL), (← COMPLEX)),
    (f32Pairing false, f32Pairing true),
    (empty false "0", empty true "9007199254740993")] do
    let s ← fixture real complex
    let output := s.path / "program"
    let mut build ← command s "build"
    build := build.arg "-o" |>.arg output |>.args options
    success (← build.output)
    let result ← (Command.new output).output
    -- The example's entry point returns 0 (#836).
    expect! (← ran result) == exits 0
  -- The dynamic branch combines pairing and runtime tree selection.
  for flag in #[false, true] do
    let real ← withRuntimeTree (← REAL)
        (← read "examples/packages/numerical/contraction-tree/src/real/mod.vast") flag
    let complex ← withRuntimeTree (← COMPLEX)
        (← read "examples/packages/numerical/contraction-tree/src/complex/mod.vast") flag
    let s ← fixture real complex
    success (← (← command s "check").output)
    let output := s.path / "program"
    let mut build ← command s "build"
    success (← build.arg "-o" |>.arg output |>.args options |>.output)
    let result ← (Command.new output).output
    expect! (← ran result) == exits 0

end Vastitas.Test.DiagonalMetrics
