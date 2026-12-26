import tests.common

namespace Vastitas.Test.TreeSource

open Lean (Json toJson)
open System (FilePath)

def tree (raw : Place) : IO Place := do
  (← (← (← (← (← raw["packages"][0]["modules"].items).findM?
          (fun module => do
            return (← module["path"].get) ==
                    json% ["real"])).must)["resource_functions"][0]["body"].items).findM?
      (fun statement => do return (← statement["kind"].get) == Json.str "tree")).must

def REAL : IO String := read "examples/packages/numerical/contraction-tree/src/real/mod.vast"

def COMPLEX : IO String := read "examples/packages/numerical/contraction-tree/src/complex/mod.vast"

def COLUMN_PRODUCT : IO String := read "llvm/fixtures/tensor-column/src/product/mod.vast"

def fixture (real : String) (complex : String) : IO Scratch := do
  examplePackage "contraction tree" "examples/packages/numerical/contraction-tree"
      #[("src/real/mod.vast", real), ("src/complex/mod.vast", complex)]

def command (s : Scratch) (mode : String) : IO Command := do
  s.command mode "Vastitas.toml"

@[test] def tensor_column_contraction_requires_the_selected_dual_and_surviving_basis : IO Unit := do
  let s ← fixture (← COLUMN_PRODUCT) "pub resource fn product() -> Unit { value { () } }"
  success (← (← command s "check").output)
  let preview := fun () => do
    (← command
                s "check").args
            #[
              "--llvm-preview",
              "--target-triple",
              "aarch64-apple-darwin",
              "--data-layout",
              "e-m:o-i64:64-n32:64-S128"]
        |>.output
  let emitted ← preview ()
  success emitted
  let text ← utf8 emitted.stdout
  let calls := text.textLines.filterMap fun line =>
    (line.splitOnce? "call i32 @vq_storage_gemm(ptr %arena, i64 ").map fun (_, args) =>
      (args.dropEndWhile (· == ')')).toString.pieces ", i64 "
  let args ← calls[0]?.must
  expect! args.size == 34
  expect! ((← args[0]?.must), (← args[7]?.must), (← args[14]?.must)) == ("3", "0", "0")
  expect! calls.size == 1
  let foreign ← checkedReplace (← COLUMN_PRODUCT)
      "    space vd = dual(v); basis bvd = derived(bv, vd);"
      "    space other = linear(super::profiles::ComplexSmooth, 3); basis bo = basis(other);\n\
             space vd = dual(other); basis bvd = derived(bo, vd);"
  for source in #[
    (← COLUMN_PRODUCT).replace "view2(ra,bu,bvd)" "view2(ra,bu,bv)",
    (← COLUMN_PRODUCT).replace "boundary(a[0])" "boundary(x[0])",
    foreign] do
    discard <| s.write "src/real/mod.vast" source
    discard <| expectCode (← (← command s "check").output) "E_TENSOR_TREE"
    let invalid ← preview ()
    discard <| expectCode invalid "E_TENSOR_TREE"
    expect! invalid.stdout.isEmpty

@[test ignore "requires pinned sequential LP64 OpenBLAS"]
def tensor_column_contraction_executes_without_implicit_conjugation : IO Unit := do
  let s ← fixture (← COLUMN_PRODUCT) "pub resource fn product() -> Unit { value { () } }"
  let options ← numericalBuildOptions
  let run := fun (name : String) (backend : Array String) => do
    success (← (← command s "build").args backend |>.args #["-o", name] |>.args options |>.output)
    let output ← (Command.new (s.path / name)).output
    expect! output.code == some 0
    expect! output.stdout.isEmpty && output.stderr.isEmpty
  run
      "program" #[]
  run
      "llvm-program" #["--llvm-preview"]

@[test ignore "requires pinned LLVM and OpenBLAS"]
def packed_tree_preserves_axis_order_through_llvm : IO Unit := do
  for (real, complex) in #[
    ((← REAL), (← COMPLEX)),
    ((← binary32Fixture (← REAL)).replace "layout(8," "layout(4,",
     (← binary32Fixture (← COMPLEX)).replace "layout(16," "layout(8,")] do
    let s ← fixture real complex
    let emitted ← (← command s "check").args
            #[
              "--llvm-preview",
              "--target-triple",
              "aarch64-apple-darwin",
              "--data-layout",
              "e-m:o-i64:64-n32:64-S128"]
        |>.output
    success emitted
    let text ← utf8 emitted.stdout
    let packing := text.textLines.filter (fun line =>
              line.contains "call i32 @vq_storage_pack3(" || line.contains "call i32 @vq_storage_regroup3(")
    expect! packing.size == 4
    for pair in packing.chunks 2 do
      expect! (← pair[0]?.must).contains "@vq_storage_pack3("
      expect! (← pair[0]?.must).endsWith ", i64 2, i64 3, i64 4)"
      expect! (← pair[1]?.must).contains "@vq_storage_regroup3("
      expect! (← pair[1]?.must).endsWith ", i64 2, i64 4, i64 5, i64 48, i64 42)"
    success
        (← (← command s "build").args #["--llvm-preview", "-o", "program"]
            |>.args (← numericalBuildOptions)
            |>.output)
    let run ← (Command.new (s.path / "program")).output
    expect! (← ran run) == exits 0

def captured (s : Scratch) : IO Json := do
  s.captured "Vastitas.toml" currentProtocol

def wireRejected (raw : Json) (code : String) : IO Unit := do
  assertWireRejected (← kernel raw "check-entry") code

def rejection (source : String) (code : String) : IO Unit := do
  let result ← (← command (← fixture source (← COMPLEX)) "check").output
  expect! !result.success, s!"accepted invalid tree: {source}"
  discard <| expectCode result code

def branched (source : String) (condition : Bool) : IO String := do
  let start ← (source.offset? "    contract_tree").must
  let end' ← (source.offset? "    release(output);").must
  let block := source.cut start end'
  return s!"{source.cut 0 start} if {condition} \{ {block} } else \{ {block} } {source.cut end'}"

-- Four occurrences and three edges, with an actual rank-two × rank-three
-- first contraction in the opposite orientation from the two-edge fixture.
-- The diagonal D scales T's free coordinate by 2 and 3 respectively; all
-- following coordinate assertions are independently rescaled accordingly.
def fourOccurrences (source : String) (complex : Bool) : IO String := do
  let scalar := if complex then "F64<CC>" else "F64<RR>"
  let profile := if complex then "ComplexSmooth" else "RealSmooth"
  let width := if complex then 16 else 8
  let bits := fun (n : Float) =>
    if complex then s!"complex_bits({n.toBits.toNat}, 0)" else s!"f64_bits({n.toBits.toNat})"
  let source :=
      source.replace "    allocate original:"
          s!"    space z = linear(super::profiles::{profile}, 2); basis bz = basis(z);\n    space ud = dual(u); basis bud = derived(bu, ud);\n    allocate diagonal: {scalar}[9]; allocate first_result: {scalar}[39];\n    borrow init_d = write(diagonal, layout({width}, 2, 2, 3, false));\n    fill(init_d, {bits
              0.0}); store(init_d, 0, 0, {bits 2.0}); store(init_d, 1, 1, {bits
              3.0}); release(init_d);\n    borrow input_d = read(diagonal, layout({width}, 2, 2, 3, false)); tensor left_d = view2(input_d, bz, bud);\n    allocate original:"
  let source :=
      ((((((((((((((source.replace
                                                                  "tensor c = view3(output, bu"
                                                                  "tensor c = view3(output, bz").replace
                                                              "occurrence t = t;"
                                                              "occurrence t = t; occurrence d = left_d;").replace
                                                          "edge ev ="
                                                          "edge eu = (d[1], t[0]); edge ev =").replace
                                                      "boundary(t[0]" "boundary(d[0]").replace
                                                  "plan {"
                                                  s!"plan \{\n    borrow dt_write = write(first_result, layout({width}, 2, 12, 3, false));\n    tensor dt_output = view3(dt_write, bz, bvd, bwd, axes(0,1,2), 1);\n    join dt = (eu, d, t, dt_output); release(dt_write);\n    borrow dt_read = read(first_result, layout({width}, 2, 12, 3, false));\n    tensor dt_input = view3(dt_read, bz, bvd, bwd, axes(0,1,2), 1); rebind(dt, dt_input);").replace
                                              "view3(packed_write, bu"
                                              "view3(packed_write, bz").replace
                                          "view3(packed_read, bu" "view3(packed_read, bz").replace
                                      "view3(middle_write, bu" "view3(middle_write, bz").replace
                                  "view3(middle_read, bu" "view3(middle_read, bz").replace
                              "view3(repacked_write, bu" "view3(repacked_write, bz").replace
                          "view3(repacked_read, bu" "view3(repacked_read, bz").replace
                      "regroup(t, first_pack);"
                      "regroup(dt, first_pack); release(dt_read);").replace "rebind(t, first_read);"
                  "rebind(dt, first_read);").replace "(ev, t, a, intermediate)"
              "(ev, dt, a, intermediate)").replace "release(checked);"
          "release(checked); release(input_d); drop(diagonal); drop(first_result);"
  return (← source.textLines.mapM (fun line => do
                if !line.trimmedStart.startsWith "expect(checked," then
                  return line
                let row ← (← (line.pieces ',')[1]?.must).trimmed.toNat?.must
                let factor := if row % 2 == 0 then 2.0 else 3.0
                let marker := if complex then "complex_bits(" else "f64_bits("
                let (prefix', tail) ← (line.splitOnce? marker).must
                let inside ← (tail.pieces ')')[0]?.must
                let scaled := (← (inside.pieces ',').mapM (fun word => do
                              let old : UInt64 := .ofNat (← word.trimmed.toNat?.must)
                              return toString (Float.ofBits old * factor).toBits.toNat)).joined ", "
                return s!"{prefix'}{marker}{scaled}));")).joined "\n"

def repeatedChain (complex : Bool) (n : Nat) : String := Id.run do
  let profile := if complex then "ComplexSmooth" else "RealSmooth"
  let scalar := if complex then "F64<CC>" else "F64<RR>"
  let width := if complex then 16 else 8
  let count := 2 + (n + 1) * n
  let literal :=
      if complex then "complex_bits(0, 4607182418800017408)" else "f64_bits(4607182418800017408)"
  let expected :=
      if complex then
        s!"complex_bits(0, {(-(n * n).toFloat).toBits.toNat})"
        else s!"f64_bits({(n * n).toFloat.toBits.toNat})"
  let mut source := s!"pub resource fn product() -> Unit \{
        space v = linear(super::profiles::{profile}, {n}); basis bv = basis(v);
        space vd = dual(v); basis bvd = derived(bv, vd);
        allocate input: {scalar}[{count}]; allocate scratch: {scalar}[{count}]; allocate result: {scalar}[{count}];
        borrow initial = write(input, layout({width}, {n}, {n}, {n + 1}, false)); fill(initial, {literal}); release(initial);
        borrow source = read(input, layout({width}, {n}, {n}, {n + 1}, false)); tensor t = view2(source, bv, bvd);
        borrow output = write(result, layout({width}, {n}, {n}, {n + 1}, false)); tensor c = view2(output, bv, bvd);
        contract_tree(c, NativeFast) \{
            occurrence a = t; occurrence b = t; occurrence c = t;
            edge ab = (a[1],b[0]); edge bc = (b[1],c[0]); boundary(a[0],c[1]);
            plan \{
                borrow middle_write = write(scratch, layout({width}, {n}, {n}, {n + 1}, false)); tensor middle = view2(middle_write, bv, bvd);
                join ab = (ab,a,b,middle); release(middle_write);
                borrow middle_read = read(scratch, layout({width}, {n}, {n}, {n + 1}, false)); tensor read_middle = view2(middle_read, bv, bvd); rebind(ab,read_middle);
                join done = (bc,ab,c,c); release(middle_read);
            }
        }
        release(output); borrow checked = read(result, layout({width}, {n}, {n}, {n + 1}, false));"
  for column in [0:n] do
    for row in [0:n] do
      source := source ++ s!"expect(checked,{row},{column},{expected});"
  source :=
      source ++
      "release(checked); release(source); drop(result); drop(scratch); drop(input); value { () } }"
  return source

-- Both intermediates are independently produced before their final join.
def balancedChain (complex : Bool) : String :=
  let scalar := if complex then "F64<CC>" else "F64<RR>"
  let width := if complex then 16 else 8
  let source :=
      ((((((repeatedChain
                                  complex 2).replace s!"allocate result: {scalar}[8];"
                              s!"allocate result: {scalar}[8]; allocate second: {scalar}[8];").replace
                          "occurrence c = t;" "occurrence c = t; occurrence d = t;").replace
                      "boundary(a[0],c[1]);" "edge cd = (c[1],d[0]); boundary(a[0],d[1]);").replace
                  "rebind(ab,read_middle);" s!"rebind(ab,read_middle);
            borrow second_write = write(second,layout({width},2,2,3,false)); tensor second_view = view2(second_write,bv,bvd);
            join cd = (cd,c,d,second_view); release(second_write);
            borrow second_read = read(second,layout({width},2,2,3,false)); tensor second_input = view2(second_read,bv,bvd); rebind(cd,second_input);").replace
              "join done = (bc,ab,c,c);" "join done = (bc,ab,cd,c); release(second_read);").replace
          "drop(result);" "drop(second); drop(result);"
  if complex then
    source.replace s!"complex_bits(0, {(-(4.0 : Float)).toBits.toNat})"
        s!"complex_bits({(8.0 : Float).toBits.toNat}, 0)"
    else source.replace s!"f64_bits({(4.0 : Float).toBits.toNat})"
        s!"f64_bits({(8.0 : Float).toBits.toNat})"

@[test] def immutable_repeated_occurrences_and_empty_rank_two_trees_are_supported : IO Unit := do
  for n in #[0, 2, 3] do
    let s ← fixture (repeatedChain false n) (repeatedChain true n)
    success (← (← command s "check").output)
    let code ← lowered (← captured s)
    expect! code.count "vq_storage_allocate" == 6
    expect! code.count "vq_storage_gemm" == 4
    expect! code.count "vq_storage_pack3" == 0 && code.count "vq_storage_regroup3" == 0
  let s ← fixture (balancedChain false) (balancedChain true)
  success (← (← command s "check").output)
  let code ← lowered (← captured s)
  expect! code.count "vq_storage_gemm" == 6
  expect! code.count "vq_storage_allocate" == 8

@[test] def unused_tree_bodies_are_audited_without_linking_the_numerical_runtime : IO Unit := do
  let s ← fixture (← REAL) (← COMPLEX)
  discard <| s.write "src/main.vast" "mod profiles; mod real; mod complex; fn main() -> Int { 42 }"
  let emitted ← lowered (← captured s)
  expect! !emitted.links "gemm"
  expect! (← s.checkBuildAndRun "Vastitas.toml") == exits 42
  discard <| s.write "src/real/mod.vast" ((← REAL).replace "(ew, ta, b, c)" "(ev, ta, b, c)")
  expect! !(← (← command s "check").output).success

def orientedPair (complex : Bool) (tensorAxis : Nat) (matrixAxis : Nat) (tensorLeft : Bool)
    (dims : Array Nat) : IO String := do
  let profile := if complex then "ComplexSmooth" else "RealSmooth"
  let scalar := if complex then "F64<CC>" else "F64<RR>"
  let width := if complex then 16 else 8
  let literal := fun (re, im) =>
    if complex then
      s!"complex_bits({re.toBits.toNat}, {im.toBits.toNat})"
      else s!"f64_bits({re.toBits.toNat})"
  let tensorFill := (1.0, if complex then 1.0 else 0.0)
  let tensorPatch := (3.0, if complex then 2.0 else 0.0)
  let matrixFill := (2.0, if complex then -1.0 else 0.0)
  let matrixPatch := (-1.0, if complex then 3.0 else 0.0)
  let bases := #["bu", "bv", "bw"]
  let free := (Array.range 3).filter (fun axis => axis != tensorAxis)
  let tOrder ← if tensorLeft then
      pure
          #[(← free[0]?.must), (← free[1]?.must), tensorAxis]
    else
      pure
          #[tensorAxis, (← free[0]?.must), (← free[1]?.must)]
  let tSplit := if tensorLeft then 2 else 1
  let mOrder := if tensorLeft then #[matrixAxis, 1 - matrixAxis] else #[1 - matrixAxis, matrixAxis]
  let mAxes := if matrixAxis == 0 then #["bd", "bf"] else #["bf", "bd"]
  let mDims ← if matrixAxis == 0 then
      pure
          #[(← dims[tensorAxis]?.must), 5]
    else
      pure
          #[5, (← dims[tensorAxis]?.must)]
  let outputAxes ← if tensorLeft then
      pure
          #[(← bases[(← free[0]?.must)]?.must), (← bases[(← free[1]?.must)]?.must), "bf"]
    else
      pure
          #["bf", (← bases[(← free[0]?.must)]?.must), (← bases[(← free[1]?.must)]?.must)]
  let outputDims ← if tensorLeft then
      pure
          #[(← dims[(← free[0]?.must)]?.must), (← dims[(← free[1]?.must)]?.must), 5]
    else
      pure
          #[5, (← dims[(← free[0]?.must)]?.must), (← dims[(← free[1]?.must)]?.must)]
  let outputSplit := if tensorLeft then 2 else 1
  let tShape :=
      ((← (tOrder.take tSplit).mapM (fun a => dims[a]?.must)).foldl (· * ·) 1,
       (← (tOrder.drop tSplit).mapM (fun a => dims[a]?.must)).foldl (· * ·) 1)
  let mShape := ((← mDims[(← mOrder[0]?.must)]?.must), (← mDims[(← mOrder[1]?.must)]?.must))
  let outputShape :=
      ((outputDims.take outputSplit).foldl (· * ·) 1, (outputDims.drop outputSplit).foldl (· * ·) 1)
  let mut source := s!"pub resource fn product() -> Unit \{
        space u = linear(super::profiles::{profile}, {(← dims[0]?.must)}); basis bu = basis(u);
        space v = linear(super::profiles::{profile}, {(← dims[1]?.must)}); basis bv = basis(v);
        space w = linear(super::profiles::{profile}, {(← dims[2]?.must)}); basis bw = basis(w);
        space f = linear(super::profiles::{profile}, 5); basis bf = basis(f);
        space d = dual({(← #["u", "v", "w"][tensorAxis]?.must)}); basis bd = derived({(← bases[tensorAxis]?.must)},d);"
  let layout := fun (r, c) => s!"layout({width},{r},{c},{r + 1},false)"
  for (owner, shape) in #[
    ("original", ((← dims[0]?.must), (← dims[1]?.must) * (← dims[2]?.must))),
    ("matrix", ((← mDims[0]?.must), (← mDims[1]?.must))),
    ("ts", tShape),
    ("ms", mShape),
    ("result", outputShape)] do
    source := source ++ s!"allocate {owner}: {scalar}[{2 + (shape.1 + 1) * shape.2}];"
  source :=
      source ++
      s!"borrow init_t = write(original,{layout
          ((← dims[0]?.must), (← dims[1]?.must) * (← dims[2]?.must))}); fill(init_t,{literal
          tensorFill});"
  if dims.all (fun n => n > 1) then
    source := source ++ s!"store(init_t,1,{1 + (← dims[1]?.must)},{literal tensorPatch});"
  source :=
      source ++
      s!"release(init_t); borrow init_m = write(matrix,{layout
          ((← mDims[0]?.must), (← mDims[1]?.must))}); fill(init_m,{literal matrixFill});"
  if (← dims[tensorAxis]?.must) > 0 then
    source :=
        source ++
        s!"store(init_m,{if matrixAxis == 0 then 0 else 4},{if matrixAxis == 0 then
          4
          else 0},{literal matrixPatch});"
  let free' := s!"t[{← free[0]?.must}],t[{← free[1]?.must}]"
  let boundary := if tensorLeft then s!"{free'},m[{1 - matrixAxis}]" else s!"m[{1 - matrixAxis}],{free'}"
  source := source ++ s!"release(init_m);
        borrow input_t = read(original,{layout ((← dims[0]?.must), (← dims[1]?.must) * (← dims[2]?.must))}); tensor t = view3(input_t,bu,bv,bw,axes(0,1,2),1);
        borrow input_m = read(matrix,{layout ((← mDims[0]?.must), (← mDims[1]?.must))}); tensor m = view2(input_m,{(← mAxes[0]?.must)},{(← mAxes[1]?.must)});
        borrow output = write(result,{layout outputShape}); tensor c = view3(output,{(← outputAxes[0]?.must)},{(← outputAxes[1]?.must)},{(← outputAxes[2]?.must)},axes(0,1,2),{outputSplit});
        contract_tree(c,NativeFast) \{ occurrence t=t; occurrence m=m;
            edge edge = (m[{matrixAxis}],t[{tensorAxis}]); boundary({boundary}); plan \{
            borrow tw = write(ts,{layout tShape}); tensor tp = view3(tw,bu,bv,bw,axes({(← tOrder[0]?.must)},{(← tOrder[1]?.must)},{(← tOrder[2]?.must)}),{tSplit});
            regroup(t,tp); release(tw); borrow tr = read(ts,{layout tShape}); tensor ti = view3(tr,bu,bv,bw,axes({(← tOrder[0]?.must)},{(← tOrder[1]?.must)},{(← tOrder[2]?.must)}),{tSplit}); rebind(t,ti);
            borrow mw = write(ms,{layout mShape}); tensor mp = view2(mw,{(← mAxes[0]?.must)},{(← mAxes[1]?.must)},axes({(← mOrder[0]?.must)},{(← mOrder[1]?.must)}),1);
            regroup(m,mp); release(mw); borrow mr = read(ms,{layout mShape}); tensor mi = view2(mr,{(← mAxes[0]?.must)},{(← mAxes[1]?.must)},axes({(← mOrder[0]?.must)},{(← mOrder[1]?.must)}),1); rebind(m,mi);
            join done = (edge,{if tensorLeft then "t" else "m"},{if tensorLeft then "m" else "t"},c); release(mr); release(tr); } }
        release(output); borrow checked = read(result,{layout outputShape});"
  for column in [0:outputShape.2] do
    for row in [0:outputShape.1] do
      let mut coords := Array.replicate 3 0
      let mut rr := row
      let mut cc := column
      for axis in [0:outputSplit] do
        coords := coords.set! axis (rr % (← outputDims[axis]?.must))
        rr := rr / (← outputDims[axis]?.must)
      for axis in [outputSplit:3] do
        coords := coords.set! axis (cc % (← outputDims[axis]?.must))
        cc := cc / (← outputDims[axis]?.must)
      let (free0, free1, f) ← if tensorLeft then
          pure
              ((← coords[0]?.must), (← coords[1]?.must), (← coords[2]?.must))
        else
          pure
              ((← coords[1]?.must), (← coords[2]?.must), (← coords[0]?.must))
      let mut expected := (0.0, 0.0)
      for k in [0:(← dims[tensorAxis]?.must)] do
        let mut logical := Array.replicate 3 0
        logical := logical.set! tensorAxis k
        logical := logical.set! (← free[0]?.must) free0
        logical := logical.set! (← free[1]?.must) free1
        let t :=
            if logical == #[1, 1, 1] && dims.all (fun n => n > 1) then tensorPatch else tensorFill
        let m := if k == 0 && f == 4 then matrixPatch else matrixFill
        let (l, r) := if tensorLeft then (t, m) else (m, t)
        expected := { expected with fst := expected.1 + (l.1 * r.1 - l.2 * r.2) }
        expected := { expected with snd := expected.2 + (l.1 * r.2 + l.2 * r.1) }
      source := source ++ s!"expect(checked,{row},{column},{literal expected});"
  source :=
      source ++
      "release(checked); release(input_m); release(input_t); drop(result); drop(ms); drop(ts); drop(matrix); drop(original); value { () } }"
  return source

@[test] def explicit_regroup_supports_every_rank_two_three_selected_axis_orientation : IO Unit := do
  for tensorAxis in [0:3] do
    for matrixAxis in [0:2] do
      for tensorLeft in #[false, true] do
        let s ← fixture (← orientedPair false tensorAxis matrixAxis tensorLeft #[2, 3, 4])
            (← orientedPair true tensorAxis matrixAxis tensorLeft #[2, 3, 4])
        success (← (← command s "check").output)

def withCache (source : String) (complex : Bool) (condition : Bool) (overwrite : Bool)
    : IO String := do
  let width := if complex then 16 else 8
  let scalar := if complex then "F64<CC>" else "F64<RR>"
  let source :=
      source.replace "    contract_tree(c, NativeFast) {"
          s!"allocate cache_buffer: {scalar}[48]; allocate cache_result: {scalar}[48];
        borrow cache_write = write(cache_buffer,layout({width},8,3,9,false));
        tensor cache_destination = view3(cache_write,bu,bvd,bwd,axes(0,2,1),2);
        cache saved = pack3(t,cache_destination); release(cache_write);
    contract_tree(c, NativeFast) \{"
  let source :=
      if overwrite then
        (source.replace s!"write(scratch, layout({width}, 10, 4, 11, false))"
                s!"write(cache_buffer, layout({width}, 10, 4, 11, false))").replace
            s!"read(scratch, layout({width}, 10, 4, 11, false))"
            s!"read(cache_buffer, layout({width}, 10, 4, 11, false))"
        else source
  let mut consume := s!"borrow cache_read = read(cache_buffer,layout({width},8,3,9,false));
        tensor cache_input = view3(cache_read,bu,bvd,bwd,axes(0,2,1),2);
        borrow cache_output = write(cache_result,layout({width},8,5,9,false));
        tensor cache_c = view3(cache_output,bu,bwd,bad,axes(0,1,2),2);
        contract3_cached(saved,cache_input,right_a,cache_c,NativeFast); release(cache_output); release(cache_read);
        borrow check_cache = read(cache_result,layout({width},8,5,9,false));"
  for a in [0:5] do
    for w in [0:4] do
      for u in [0:2] do
        let mut expected := (0.0, 0.0)
        for v in [0:3] do
          let t :=
              if u ==
                            1 && v == 1 && w == 0 then
                (3.0, if complex then 2.0 else 0.0)
                else (1.0, if complex then 1.0 else 0.0)
          let m :=
              if v ==
                        0 && a == 4 then
                (2.0, if complex then -1.0 else 0.0)
                else (1.0, if complex then 1.0 else 0.0)
          expected := { expected with fst := expected.1 + (t.1 * m.1 - t.2 * m.2) }
          expected := { expected with snd := expected.2 + (t.1 * m.2 + t.2 * m.1) }
        let literal :=
            if complex then
              s!"complex_bits({expected.1.toBits.toNat},{expected.2.toBits.toNat})"
              else s!"f64_bits({expected.1.toBits.toNat})"
        consume := consume ++ s!"expect(check_cache,{u + 2 * w},{a},{literal});"
  consume := consume ++ "release(check_cache); drop(cache_result); drop(cache_buffer);"
  let source := source.replace "    release(output);" s!"{consume}\n    release(output);"
  let header := "pub resource fn product() -> Unit {"
  let body ← (source.after? header).must
  let (body, _) ← (body.splitLast? "    value { () }").must
  return s!"{header} if {condition} \{ {body} } else \{ {body} } value \{ () } }"

@[test] def trees_preserve_unrelated_cache_and_invalidate_generic_regroup_destinations : IO Unit := do
  for condition in #[false, true] do
    let real ← withCache (← REAL) false condition false
    let complex ← withCache (← COMPLEX) true condition false
    let s ← fixture real complex
    success (← (← command s "check").output)
    let code ← lowered (← captured s)
    expect! code.count "vq_storage_pack3" == 8
    expect! code.count "vq_storage_regroup3" == 4
    expect! code.count "vq_storage_gemm" == 12
    expect! code.count "vq_storage_allocate" == 32
    expect! !code.ir.contains "ependency"
    rejection (← withCache (← REAL) false condition true) "E_TENSOR"

def longChain (count : Nat) : String := Id.run do
  let mut source := "pub resource fn product() -> Unit {
        space v = linear(super::profiles::RealSmooth,1); basis bv = basis(v);
        space vd = dual(v); basis bvd = derived(bv,vd);
        allocate input: F64<RR>[1]; allocate s0: F64<RR>[1]; allocate s1: F64<RR>[1]; allocate result: F64<RR>[1];
        borrow init = write(input,layout(0,1,1,1,false)); fill(init,f64_bits(4607182418800017408)); release(init);
        borrow input_read = read(input,layout(0,1,1,1,false)); tensor t = view2(input_read,bv,bvd);
        borrow output = write(result,layout(0,1,1,1,false)); tensor c = view2(output,bv,bvd);
        contract_tree(c,NativeFast) {"
  for index in [0:count] do
    source := source ++ s!"occurrence n{index}=t;"
  for index in [0:count - 1] do
    source := source ++ s!"edge e{index}=(n{index}[1],n{index + 1}[0]);"
  source := source ++ s!"boundary(n0[0],n{count - 1}[1]); plan \{"
  for index in [0:count - 1] do
    let last := index == count - 2
    let target := if last then "c" else s!"o{index}"
    let left := if index == 0 then "n0" else s!"p{index - 1}"
    if !last then
      source :=
          source ++
          s!"borrow w{index}=write(s{index %
              2},layout(0,1,1,1,false)); tensor o{index}=view2(w{index},bv,bvd);"
    source := source ++ s!"join p{index}=(e{index},{left},n{index + 1},{target});"
    if index > 0 then
      source := source ++ s!"release(r{index - 1});"
    if !last then
      source :=
          source ++
          s!"release(w{index}); borrow r{index}=read(s{index %
              2},layout(0,1,1,1,false)); tensor v{index}=view2(r{index},bv,bvd); rebind(p{index},v{index});"
  source :=
      source ++
      "} } release(output); borrow checked=read(result,layout(0,1,1,1,false)); expect(checked,0,0,f64_bits(4607182418800017408)); release(checked); release(input_read); drop(result); drop(s1); drop(s0); drop(input); value { () } }"
  return source

@[test] def finite_tree_bound_accepts_all_sixty_four_nodes_and_rejects_sixty_five : IO Unit := do
  let s ← fixture (longChain 64) (← COMPLEX)
  success (← (← command s "check").output)
  rejection (longChain 65) "E_TENSOR_TREE"

@[test] def explicit_trees_preserve_order_reuse_scratch_and_audit_both_branches : IO Unit := do
  for (real, complex, count) in #[
    ((← REAL), (← COMPLEX), 4),
    ((← fourOccurrences (← REAL) false), (← fourOccurrences (← COMPLEX) true), 6),
    ((← branched (← REAL) false), (← branched (← COMPLEX) false), 8),
    ((← branched (← REAL) true), (← branched (← COMPLEX) true), 8)] do
    let s ← fixture real complex
    success (← (← command s "check").output)
    let code ← lowered (← captured s)
    expect! code.count "vq_storage_gemm" == count
    let branchFactor := if count == 8 then 2 else 1
    expect! code.count "vq_storage_pack3" == 2 * branchFactor
    expect! code.count "vq_storage_regroup3" == 2 * branchFactor
    expect! code.count "vq_storage_allocate" == (if count == 6 then 16 else 12)
    expect! code.count "vq_storage_copy" == 0
  let reordered ← checkedReplace
      (← checkedReplace (← REAL) "occurrence t = t; occurrence a = right_a; occurrence b = right_b;"
          "occurrence b = right_b; occurrence t = t; occurrence a = right_a;")
      "edge ev = (t[1], a[0]); edge ew = (t[2], b[0]);"
      "edge ew = (t[2], b[0]); edge ev = (t[1], a[0]);"
  let original ← lowered (← captured (← fixture (← REAL) (← COMPLEX)))
  let reordered ← lowered (← captured (← fixture reordered (← COMPLEX)))
  expect! original.ir == reordered.ir

@[test] def trees_reject_wrong_ports_nominal_axes_and_forged_producers : IO Unit := do
  -- This graph passes local port coverage and n-1 counts. One legal join
  -- contracts the cycle's two nodes; its remaining edge then has both ends
  -- in that component and cannot connect the unrelated boundary occurrence.
  let disconnected :=
      (((repeatedChain
                      false 2).replace
                  "edge ab = (a[1],b[0]); edge bc = (b[1],c[0]); boundary(a[0],c[1]);"
                  "edge ab = (b[1],c[0]); edge bc = (c[1],b[0]); boundary(a[0],a[1]);").replace
              "join ab = (ab,a,b,middle);" "join ab = (ab,b,c,middle);").replace
          "join done = (bc,ab,c,c);" "join done = (bc,ab,a,c);"
  let rejected ← (← command (← fixture disconnected (← COMPLEX)) "check").output
  expect! !rejected.success
  expect! rejected.err.contains
        "edge `bc` joins `c[1]` and `b[0]`, and does not connect the components `ab` and `a`",
    s!"{repr rejected}"
  for (from', to, code) in #[
    ("t[1], a[0]", "t[1], a[1]", "E_TENSOR_TREE"),
    ("t[2], b[0]", "t[1], b[0]", "E_TENSOR_TREE"),
    ("t[1], a[0]", "unknown[1], a[0]", "E_TENSOR_TREE"),
    ("boundary(t[0], a[1], b[1])", "boundary(a[1], t[0], b[1])", "E_TENSOR_TREE"),
    ("(ew, ta, b, c)", "(ev, ta, b, c)", "E_TENSOR_TREE"),
    -- Destination axis order is the contraction's own rule.
    ("(ev, t, a, intermediate)", "(ev, a, t, intermediate)", "E_TENSOR"),
    ("(ev, t, a, intermediate)", "(ev, t, t, intermediate)", "E_TENSOR_TREE"),
    ("join ta =", "join t =", "E_TENSOR_TREE"),
    ("rebind(t, first_read);", "", "E_TENSOR_TREE"),
    ("release(packed_write);", "", "E_RESOURCE_ALIAS"),
    ("release(repacked_read);", "", "E_TENSOR_TREE")
  ] do
    rejection (← checkedReplace (← REAL) from' to) code
  rejection
      (((← REAL).replace "basis bv = basis(v);"
              "basis bv = basis(v); space alien = linear(super::profiles::RealSmooth, 3); basis alien_basis = basis(alien);").replace
          "view2(input_a, bv, bad)" "view2(input_a, alien_basis, bad)") "E_TENSOR_TREE"
  rejection
      ((← REAL).replace "space vd = dual(v)"
          "involution sigma = canonical(v); space vd = conjugate(v, sigma)") "E_TENSOR_TREE"
  -- Rebinding cannot relabel an unrelated initialized allocation of equal shape.
  rejection
      ((((← REAL).replace "allocate scratch: F64<RR>[47];"
                  "allocate scratch: F64<RR>[47]; allocate fake: F64<RR>[47]; borrow fake_write = write(fake, layout(8, 8, 3, 9, false)); fill(fake_write, f64_bits(0)); release(fake_write);").replace
              "read(scratch, layout(8, 8, 3, 9, false))"
              "read(fake, layout(8, 8, 3, 9, false))").replace "drop(result);"
          "drop(fake); drop(result);") "E_TENSOR_TREE"
  let opaque' :=
      ((← REAL).replace "    contract_tree(c, NativeFast) {"
              "    call hide(v,bv) -> (opaque);\n    contract_tree(c, NativeFast) {").replace
          "        plan {"
          "        plan { borrow illicit = read(opaque, layout(0,2,3,2,false)); release(illicit);"
  rejection
      s!"{opaque'}\nresource fn hide(v: Space<super::profiles::RealSmooth,3>, bv: Basis<v>) returns (boxed: OwnedMapTo<bv,2>) -> Unit \{
        space hidden = linear(super::profiles::RealSmooth,2); basis hidden_basis = basis(hidden);
        allocate buffer: F64<RR>[6]; borrow init = write(buffer,layout(0,2,3,2,false)); fill(init,f64_bits(0)); release(init);
        map matrix = owned(buffer,layout(0,2,3,2,false),bv,hidden_basis); map boxed = pack(matrix); value \{ () }
    }"
      "E_TENSOR_TREE"
  -- Invalid dead arms and uncalled bodies are still audited.
  rejection ((← branched (← REAL) false).replaceFirst "(ew, ta, b, c)" "(ev, ta, b, c)")
      "E_TENSOR_TREE"
  rejection
      s!"{(← REAL)}\n{((← REAL).replace "pub resource fn product()" "resource fn unused()").replace
          "(ew, ta, b, c)" "(ev, ta, b, c)"}" "E_TENSOR_TREE"

@[test] def raw_tree_protocol_rechecks_bounded_graph_and_plan_authority : IO Unit := do
  let original ← captured (← fixture (← REAL) (← COMPLEX))
  for extra in #["checked", "proof", "allocation", "flags"] do
    let raw ← Place.of original
    (← tree
            raw)[extra].set (json% true)
    wireRejected (← raw.get) "E_PROTOCOL"
  let realBody ← (← ((← original["packages"][0]["modules"].items).find?
      (fun (module : Json) =>
        module["path"] == json% ["real"])).must)["resource_functions"][0]["body"].items
  let filled ← (realBody.find? fun (statement : Json) => statement["action"]["op"] == "fill").must
  let fill := filled["action"].setObjVal! "loan" (json% "output")
  for action in #[
    fill,
    json% {"op": "drop", "owner": "original"},
    json% {"op": "copy", "source": "input_t", "target": "output"}] do
    let raw ← Place.of original
    (← tree
            raw)["plan"].insert 0 (json% {"kind": "action", "action": $(action)})
    -- The places describe the original plan, and their numbers must agree.
    wireRejected (← raw.get) "E_PROTOCOL"
    discard <| (← tree raw).erase "places"
    let response ← kernel (← raw.get) "check-entry"
    assertWireRejected response "E_TENSOR_TREE"
  for field in #["occurrences", "edges", "boundary"] do
    let raw ← Place.of original
    (← tree
            raw)["graph"][field].set (json% [])
    wireRejected (← raw.get) "E_PROTOCOL"
  let raw ← Place.of original
  let step ← (← tree raw)["plan"][0].get
  (← tree
          raw)["plan"].set (toJson (Array.replicate 1025 step))
  wireRejected (← raw.get) "E_PROTOCOL"
  -- Each plan is below the per-tree bound, but its steps also consume the
  -- global source budget before lowering names or reconstructing the graph.
  let raw ← Place.of original
  let step ← (← tree raw)["plan"][0].get
  let largeTree ← Place.of (← (← tree raw).get)
  largeTree["plan"].set (toJson (Array.replicate 1024 step))
  discard <| largeTree.erase "places"
  let body :=
      (← (← (← raw["packages"][0]["modules"].items).findM?
          (fun module => do
            return (← module["path"].get) == json% ["real"])).must)["resource_functions"][0]["body"]
  body.extend (Array.replicate 4 (← largeTree.get))
  let response ← kernel (← raw.get) "check-entry"
  assertWireRejected response "E_RESOURCE_LIMIT"
  let raw ← Place.of original
  (← tree
          raw)["graph"]["edges"][0]["dual"]["axis"].set (json% 3)
  wireRejected (← raw.get) "E_PROTOCOL"
  let raw ← Place.of original
  (← tree
          raw)["plan"][2]["component"].set (json% "forged")
  wireRejected (← raw.get) "E_TENSOR_TREE"

@[test] def port_and_plan_axis_bounds_are_reported_at_the_port_and_the_view : IO Unit := do
  -- The kernel's decoder admits the axis numbers 0, 1 and 2 in a port and
  -- in the grouping of a plan view. A larger number used to fail wire
  -- decoding with `E_PROTOCOL` at the manifest (#704).
  -- `raw_tree_protocol_rechecks_bounded_graph_and_plan_authority` forges
  -- such a port on the wire.
  let located := fun (source : String) (marker : String) (expected : String) => do
    let output ← (← command (← fixture source (← COMPLEX)) "check").output
    let stderr ← expectCode output (← (expected.pieces ':')[0]?.must)
    let before := source.cut 0 (← (source.offset? marker).must)
    let line := before.count "\n" + 1
    let column := (← (before.pieces '\n').back?.must).characters.size + 1
    expect! (← stderr.textLines[0]?.must).contains
          s!"src/real/mod.vast:{line}:{column}: {expected}",
      stderr
    expect! !stderr.contains "E_PROTOCOL", stderr
  for (from', to, port, axis) in #[
    -- The first port of an edge, its second port and a boundary port.
    ("(t[2], b[0])", "(t[3], b[0])", "t[3]", "3"),
    ("(t[2], b[0])", "(t[2], b[3])", "b[3]", "3"),
    ("boundary(t[0], a[1], b[1])", "boundary(t[0], a[1], b[4])", "b[4]", "4"),
    ("boundary(t[0], a[1], b[1])",
     "boundary(t[0], a[1], b[18446744073709551615])",
     "b[18446744073709551615]",
     "18446744073709551615")
  ] do
    located (← checkedReplace (← REAL) from' to) port
        s!"E_TENSOR_TREE: port names axis {axis}; a tensor has at most three axes, numbered from 0"
  -- A view of the plan has the bound of every tensor view.
  let view := "tensor first_pack = view3(packed_write, bu, bvd, bwd, axes(0,3,1), 2);"
  located
      (← checkedReplace (← REAL)
          "tensor first_pack = view3(packed_write, bu, bvd, bwd, axes(0,2,1), 2);" view) view
      "E_TENSOR: grouping names axis 3; a tensor has at most three axes, numbered from 0"
  -- Axis 2 is the largest that the decoder admits: `t[2]` checks through the
  -- kernel, which reports axis 2 of a tensor with two axes at the edge.
  success (← (← command (← fixture (← REAL) (← COMPLEX)) "check").output)
  located (← checkedReplace (← REAL) "(t[2], b[0])" "(t[2], b[2])") "edge ew"
      "E_TENSOR_TREE: port `b[2]` names no axis: `b` has 2 axes, numbered from 0"

@[test] def tree_rejections_name_the_failing_part_at_its_place : IO Unit := do
  -- Each change breaks one rule. The diagnostic points at the declaration or
  -- plan step, and names the port, component, axis, basis or loan (#1161).
  let secondPack := "tensor second_pack = view3(repacked_write, bu, bwd, bad, axes(0,2,1), 2);"
  for (from', to, marker, expected, note) in #[
    ("edge ew = (t[2], b[0]);",
     "edge ew = (b[0], t[2]);",
     "edge ew",
     "E_TENSOR_TREE: edge `ew` has its ports in the wrong order: the port of the dual basis comes first, as `(t[2], b[0])`",
     some ("basis bwd", "basis of `t[2]` is `bwd`, introduced here")),
    ("edge ew = (t[2], b[0]);\n        boundary(t[0], a[1], b[1]);",
     "edge ew = (t[2], b[1]);\n        boundary(t[0], a[1], b[0]);",
     "edge ew",
     "E_TENSOR_TREE: edge `ew` joins `t[2]` and `b[1]`, but the first basis is not the dual of the second",
     some ("basis bbd", "basis of `b[1]` is `bbd`, introduced here")),
    ("edge ew = (t[2], b[0]);\n        boundary(t[0], a[1], b[1]);",
     "edge ew = (t[2], t[0]);\n        boundary(a[1], b[0], b[1]);",
     "edge ew",
     "E_TENSOR_TREE: edge `ew` joins two axes of the occurrence `t`; an edge joins two occurrences",
     none),
    ("boundary(t[0], a[1], b[1])",
     "boundary(t[0], a[1], b[0])",
     "b[0]);\n        plan",
     "E_TENSOR_TREE: port `b[0]` is used in edge `ew` and in the boundary; a tree uses each port once",
     none),
    ("boundary(t[0], a[1], b[1])",
     "boundary(t[0], a[1])",
     "occurrence b =",
     "E_TENSOR_TREE: port `b[1]` is in no edge and not in the boundary; a tree uses each port once",
     none),
    ("occurrence b = right_b;",
     "occurrence a = right_b;",
     "occurrence a = right_b",
     "E_TENSOR_TREE: occurrence `a` is declared twice",
     none),
    ("occurrence a = right_a;",
     "occurrence a = t;",
     "occurrence a = t",
     "E_TENSOR_TREE: occurrences `t` and `a` both have three axes; a tree admits one such occurrence",
     none),
    ("boundary(t[0], a[1], b[1])",
     "boundary(a[1], t[0], b[1])",
     "a[1], t[0], b[1])",
     "E_TENSOR_TREE: the final component `done` has the ports `t[0]`, `a[1]`, `b[1]`, but the boundary is `a[1]`, `t[0]`, `b[1]`",
     none),
    -- A `join` without the `regroup` of its left operand.
    ("            regroup(t, first_pack); release(packed_write);",
     "            release(packed_write);",
     "borrow packed_read",
     "E_RESOURCE_INIT: ",
     some ("allocate scratch", "borrowed allocation is `scratch`, introduced here")),
    ("axes(0,2,1), 2);\n            rebind(ta, second_read);",
     "axes(0,1,2), 1);\n            rebind(ta, second_read);",
     "tensor second_read",
     "E_TENSOR: tensor view does not fit its loan: its grouping gives 2 rows and 20 columns, but its loan has 10 rows and 4 columns",
     some ("borrow repacked_read", "tensor loan is `repacked_read`, introduced here")),
    (secondPack,
     "tensor second_pack = view3(repacked_write, bu, bad, bwd, axes(0,1,2), 2);",
     "regroup(ta",
     "E_TENSOR: regrouping keeps the axes of the tensor and their order, but the destination differs: axis 1 has another basis",
     some ("tensor second_pack", "destination tensor is `second_pack`, introduced here")),
    ("rebind(t, first_read);",
     "",
     "join ta",
     "E_TENSOR_TREE: component `t` is not usable: its loan was released; `rebind` it to a live view of the same cells",
     none),
    ("rebind(t, first_read);",
     "rebind(t, right_a);",
     "rebind(t",
     "E_TENSOR_TREE: the view cannot replace the view of component `t`: it needs 3 axes, but has 2",
     some ("tensor right_a", "tensor view is `right_a`, introduced here")),
    ("rebind(t, first_read);",
     "rebind(t, t);",
     "rebind(t",
     "E_TENSOR_TREE: the view cannot replace the view of component `t`: the component has the grouping `axes(0, 2, 1), 2`, but the view has `axes(0, 1, 2), 1`",
     none),
    ("regroup(t, first_pack); release(packed_write);",
     "regroup(t, first_pack);",
     "borrow packed_read",
     "E_RESOURCE_ALIAS: ",
     some ("borrow packed_write", "conflicting loan is `packed_write`, introduced here")),
    ("join ta = (ev, t, a, intermediate);",
     "join ta = (ev, a, t, intermediate);",
     "join ta",
     "E_TENSOR: the destination of a contraction has the free axes of the left operand, then those of the right operand: axis 0 has another basis",
     some ("basis bad", "required basis of axis 0 is `bad`, introduced here")),
    ("join done = (ew, ta, b, c);",
     "join done = (ew, t, b, c);",
     "join done",
     "E_TENSOR_TREE: an earlier join already consumed component `t`",
     none),
    ("join done = (ew, ta, b, c);",
     "",
     "edge ew",
     "E_TENSOR_TREE: no step of the plan joins edge `ew`",
     none),
    ("release(repacked_read);",
     "",
     "borrow repacked_read",
     "E_TENSOR_TREE: the plan does not release this loan",
     some ("borrow repacked_read", "unreleased loan is `repacked_read`, introduced here")),
    ("release(repacked_read);",
     "release(repacked_read); release(repacked_read) ;",
     "release(repacked_read) ;",
     "E_RESOURCE_LOAN: loan is absent or already returned",
     some ("release(repacked_read);", "`repacked_read` was released here")),
    ("occurrence a = right_a;",
     "occurrence a = absent;",
     "occurrence a = absent",
     "E_RESOURCE_NAME: ",
     none),
    ("rebind(ta, second_read);",
     "rebind(ta, absent);",
     "rebind(ta, absent)",
     "E_RESOURCE_NAME: ",
     none)
  ] do
    let source ← checkedReplace (← REAL) from' to
    let output ← (← command (← fixture source (← COMPLEX)) "check").output
    let stderr ← expectCode output (← (expected.pieces ':')[0]?.must)
    let place := fun (marker : String) => do
      let before := source.cut 0 (← (source.offset? marker).must)
      let line := before.count "\n" + 1
      let column := (← (before.pieces '\n').back?.must).characters.size + 1
      return s!"src/real/mod.vast:{line}:{column}: "
    let primary := (← place marker) ++ expected
    expect! (← stderr.textLines[0]?.must).contains primary, s!"missing {primary}\n{stderr}"
    if let some (declaration, text) := note then
      let note := s!"{(← place declaration)}note: {text}"
      expect! stderr.contains note, s!"missing {note}\n{stderr}"
  -- A matrix product whose operand has the grouping of a stored tensor.
  let ungrouped :=
      ((← REAL).replace "regroup(t, first_pack);" "").replace "rebind(t, first_read);" ""
  let start ← (ungrouped.offset? "            borrow packed_write").must
  let end' ← (ungrouped.offset? "            borrow middle_write").must
  let ungrouped := (ungrouped.cut 0 start ++ ungrouped.cut end').replace " release(packed_read);" ""
  let output ← (← command (← fixture ungrouped (← COMPLEX)) "check").output
  let stderr ← expectCode output "E_TENSOR"
  expect! stderr.contains
        "the left operand of the contraction needs the grouping `axes(0, 2, 1), 2` to contract its axis 1, but has `axes(0, 1, 2), 1`; regrouping is always explicit",
    stderr

@[test] def tree_places_are_optional_and_never_decide_acceptance : IO Unit := do
  let original ← captured (← fixture (← REAL) (← COMPLEX))
  let accepted := fun (raw : Json) => do
    let response ← kernel raw "check-entry"
    expect! response["ok"] == true, s!"{response.compress}"
  accepted original
  let absent ← Place.of original
  discard <| (← tree absent).erase "places"
  accepted (← absent.get)
  -- Without places, a rejection points at the whole statement.
  (← tree
          absent)["graph"]["edges"][0]["dual"]["axis"].set (json% 0)
  let response ← kernel (← absent.get) "check-entry"
  assertWireRejected response "E_TENSOR_TREE"
  expect! response["diagnostics"][0]["span"] == (← (← tree absent)["span"].get)
  for field in #["occurrences", "edges", "boundary", "plan"] do
    let raw ← Place.of original
    discard <| (← tree raw)["places"][field].pop
    wireRejected (← raw.get) "E_PROTOCOL"
    let raw ← Place.of original
    (← tree
            raw)["places"][field][0]["line"].set (json% 0)
    wireRejected (← raw.get) "E_PROTOCOL"
  let raw ← Place.of original
  (← tree
          raw)["places"]["steps"].set (json% [])
  wireRejected (← raw.get) "E_PROTOCOL"

/-- Version 0.1.3 recorded no places of a tree, and a later version can record
others. The revision of an unchanged program stays acceptable (#1187). -/
@[test] def a_saved_revision_does_not_depend_on_the_places_of_a_tree : IO Unit := do
  let s ← fixture (← REAL) (← COMPLEX)
  let output ← (← command s "check").arg "--print-function-revision" |>.output
  success output
  let printed ← parseBytes output.stdout
  -- The proof of a build reads the same revision.
  let proof ← (← command s "check").args
          #[
            "--llvm-proof-input",
            "--target-triple",
            "aarch64-apple-darwin",
            "--data-layout",
            "e-m:o-i64:64-n32:64-S128"]
      |>.output
  success proof
  let proof ← parseBytes proof.stdout
  expect! proof["revision"] == printed
  let accepts := fun (revision : Json) => do
    discard <| s.write "revision.json" revision.compress
    (← command
                s "check").arg "--expect-function-revision"
        |>.arg (s.path / "revision.json")
        |>.output
  success (← accepts printed)
  let revision ← Place.of printed
  let places ← (← tree revision["input"]).erase "places"
  expect! (← places.must).isObject
  success (← accepts (← revision.get))
  (← tree
          revision["input"])["places"].set (json% "another record")
  success (← accepts (← revision.get))
  -- The graph is not a place.
  (← tree
          revision["input"])["graph"]["boundary"][0]["axis"].set (json% 1)
  discard <| expectCode (← accepts (← revision.get)) "E_FUNCTION_REVISION"

/-- A tree of the wrong size names the counts (#1188). -/
@[test] def a_tree_of_the_wrong_size_names_the_number_of_its_parts : IO Unit := do
  let rejected := fun (source : String) (code : String) (expected : String) => do
    let output ← (← command (← fixture source (← COMPLEX)) "check").output
    let message ← expectCode output code
    expect! (← message.textLines[0]?.must).endsWith expected, message
  let edges := "edge ev = (t[1], a[0]); edge ew = (t[2], b[0]);"
  let boundary := "boundary(t[0], a[1], b[1]);"
  for (from', to, expected) in #[
    (edges, "", "a tree with 3 occurrences needs 2 edges; found 0"),
    (boundary, "boundary();", "the boundary of a tree has one to three ports; found 0"),
    (boundary,
     "boundary(t[0], a[1], b[1], b[1]);",
     "the boundary of a tree has one to three ports; found 4")] do
    let source ← checkedReplace (← REAL) from' to
    rejected source "E_TENSOR_TREE" expected
  for (to, expected) in #[
    ("axes(0,1,1), 1",
     "the grouping names axis 1 twice; a tensor of rank 3 needs each of the axes 0, 1, 2 once"),
    ("axes(0,1,2), 3", "the split of a tensor of rank 3 must be 1 to 2; found 3"),
    ("axes(0,1,2), 0", "the split of a tensor of rank 3 must be 1 to 2; found 0")] do
    let source := (← REAL).replaceFirst "axes(0,1,2), 1" to
    rejected source "E_TENSOR" expected

@[test ignore "requires explicit pinned OpenBLAS prefix; numerical CI runs this test"]
def tree_native_executes_multiedge_branching_and_written_operand_order : IO Unit := do
  let options ← numericalBuildOptions
  let mut cases :=
      #[
        ((← REAL), (← COMPLEX)),
        ((← fourOccurrences (← REAL) false), (← fourOccurrences (← COMPLEX) true)),
        ((← branched (← REAL) false), (← branched (← COMPLEX) false)),
        ((← branched (← REAL) true), (← branched (← COMPLEX) true)),
        (repeatedChain false 0, repeatedChain true 0),
        (repeatedChain false 2, repeatedChain true 2),
        (repeatedChain false 3, repeatedChain true 3)]
  cases := cases.push (balancedChain false, balancedChain true)
  for tensorAxis in [0:3] do
    for matrixAxis in [0:2] do
      for tensorLeft in #[false, true] do
        cases :=
            cases.push
                ((← orientedPair false tensorAxis matrixAxis tensorLeft #[2, 3, 4]),
                 (← orientedPair true tensorAxis matrixAxis tensorLeft #[2, 3, 4]))
  for dims in #[#[0, 3, 4], #[2, 0, 4], #[2, 3, 0]] do
    cases := cases.push ((← orientedPair false 1 0 true dims), (← orientedPair true 1 0 true dims))
  for condition in #[false, true] do
    cases :=
        cases.push
            ((← withCache (← REAL) false condition false),
             (← withCache (← COMPLEX) true condition false))
  for (real, complex) in cases do
    let s ← fixture real complex
    success (← (← command s "check").output)
    let mut build ← command s "build"
    build := build.args #["-o", "program"] |>.args options
    success (← build.output)
    let result ← (Command.new (s.path / "program")).output
    -- The example's entry point returns 0 (#836).
    expect! (← ran result) == exits 0

@[test] def the_physical_tree_binds_its_graph_ports_and_every_ordered_plan_step : IO Unit := do
  let package ← fixture (← REAL) (← COMPLEX)
  let wire ← package.captured "Vastitas.toml" currentProtocol
  let genuine ← kernel wire "check"
  expect! genuine["ok"] == true, s!"{genuine.compress}"
  assertStaleModuleRejected wire "/src/real/mod.vast"
      #[
        ("occurrence a = right_a", "occurrence a = right_b"),
        ("edge ev = (t[1], a[0])", "edge ev = (t[2], a[0])"),
        ("boundary(t[0], a[1], b[1])", "boundary(t[0], b[1], a[1])"),
        ("write(scratch, layout(8, 8, 3, 9", "write(scratch, layout(8, 8, 3, 8"),
        ("view3(packed_write, bu, bvd, bwd", "view3(packed_write, bu, bwd, bvd"),
        ("regroup(t, first_pack)", "regroup(a, first_pack)"),
        ("release(packed_write)", "release(packed_wrong)"),
        ("rebind(t, first_read)", "rebind(b, first_read)"),
        ("join done = (ew, ta, b, c)", "join done = (ev, ta, b, c)")]
  let split :=
      (← REAL).replace "boundary(t[0], a[1], b[1]);"
          "boundary(t[0],); boundary(); boundary(a[1], b[1]);"
  expect! split != (← REAL)
  discard <| package.write "src/real/mod.vast" split
  let equivalent ← kernel (← package.captured "Vastitas.toml" currentProtocol) "check"
  expect! equivalent["ok"] == true, s!"{equivalent.compress}"

end Vastitas.Test.TreeSource
