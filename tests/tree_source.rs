mod common;
use common::{Scratch, kernel, success};
use serde_json::{Value, json};
use std::process::Command;

const REAL: &str =
    include_str!("../examples/packages/numerical/contraction-tree/src/real/mod.vast");
const COMPLEX: &str =
    include_str!("../examples/packages/numerical/contraction-tree/src/complex/mod.vast");

const COLUMN_PRODUCT: &str = include_str!("../llvm/fixtures/tensor-column/src/product/mod.vast");

#[test]
fn tensor_column_contraction_requires_the_selected_dual_and_surviving_basis() {
    let s = fixture(
        COLUMN_PRODUCT,
        "pub resource fn product() -> Unit { value { () } }",
    );
    success(&command(&s, "check").output().unwrap());
    let preview = || {
        command(&s, "check")
            .args([
                "--llvm-preview",
                "--target-triple",
                "aarch64-apple-darwin",
                "--data-layout",
                "e-m:o-i64:64-n32:64-S128",
            ])
            .output()
            .unwrap()
    };
    let emitted = preview();
    success(&emitted);
    let text = std::str::from_utf8(&emitted.stdout).unwrap();
    let mut calls = text.lines().filter_map(|line| {
        line.split_once("call i32 @vq_storage_gemm(ptr %arena, i64 ")
            .map(|(_, args)| {
                args.trim_end_matches(')')
                    .split(", i64 ")
                    .collect::<Vec<_>>()
            })
    });
    let args = calls.next().expect("matrix-column product");
    assert_eq!(args.len(), 34);
    assert_eq!((args[0], args[7], args[14]), ("3", "0", "0"));
    assert!(calls.next().is_none());
    let foreign = common::checked_replace(
        COLUMN_PRODUCT,
        "    space vd = dual(v); basis bvd = derived(bv, vd);",
        "    space other = linear(super::profiles::ComplexSmooth, 3); basis bo = basis(other);\n\
             space vd = dual(other); basis bvd = derived(bo, vd);",
    );
    for source in [
        COLUMN_PRODUCT.replace("view2(ra,bu,bvd)", "view2(ra,bu,bv)"),
        COLUMN_PRODUCT.replace("boundary(a[0])", "boundary(x[0])"),
        foreign,
    ] {
        s.write("src/real/mod.vast", &source);
        common::expect_code(&command(&s, "check").output().unwrap(), "E_TENSOR_TREE");
        let invalid = preview();
        common::expect_code(&invalid, "E_TENSOR_TREE");
        assert!(invalid.stdout.is_empty());
    }
}

#[test]
#[ignore = "requires pinned sequential LP64 OpenBLAS"]
fn tensor_column_contraction_executes_without_implicit_conjugation() {
    let s = fixture(
        COLUMN_PRODUCT,
        "pub resource fn product() -> Unit { value { () } }",
    );
    let options = common::numerical_build_options(None);
    let run = |name: &str, backend: &[&str]| {
        success(
            &command(&s, "build")
                .args(backend)
                .args(["-o", name])
                .args(&options)
                .output()
                .unwrap(),
        );
        let output = Command::new(s.0.join(name)).output().unwrap();
        assert_eq!(output.status.code(), Some(0));
        assert!(output.stdout.is_empty() && output.stderr.is_empty());
    };
    run("program", &[]);
    #[cfg(feature = "llvm-native")]
    run("llvm-program", &["--llvm-preview"]);
}

#[test]
#[cfg(feature = "llvm-native")]
#[ignore = "requires pinned LLVM and OpenBLAS"]
fn packed_tree_preserves_axis_order_through_llvm() {
    for (real, complex) in [
        (REAL.to_owned(), COMPLEX.to_owned()),
        (
            common::binary32_fixture(REAL).replace("layout(8,", "layout(4,"),
            common::binary32_fixture(COMPLEX).replace("layout(16,", "layout(8,"),
        ),
    ] {
        let s = fixture(&real, &complex);
        let emitted = command(&s, "check")
            .args([
                "--llvm-preview",
                "--target-triple",
                "aarch64-apple-darwin",
                "--data-layout",
                "e-m:o-i64:64-n32:64-S128",
            ])
            .output()
            .unwrap();
        success(&emitted);
        let text = std::str::from_utf8(&emitted.stdout).unwrap();
        let packing: Vec<_> = text
            .lines()
            .filter(|line| {
                line.contains("call i32 @vq_storage_pack3(")
                    || line.contains("call i32 @vq_storage_regroup3(")
            })
            .collect();
        assert_eq!(packing.len(), 4);
        for pair in packing.as_chunks::<2>().0 {
            assert!(pair[0].contains("@vq_storage_pack3("));
            assert!(pair[0].ends_with(", i64 2, i64 3, i64 4)"));
            assert!(pair[1].contains("@vq_storage_regroup3("));
            assert!(pair[1].ends_with(", i64 2, i64 4, i64 5, i64 48, i64 42)"));
        }
        success(
            &command(&s, "build")
                .args(["--llvm-preview", "-o", "program"])
                .args(common::numerical_build_options(None))
                .output()
                .unwrap(),
        );
        let run = Command::new(s.0.join("program")).output().unwrap();
        assert_eq!(common::ran(&run), common::exits(0));
    }
}

fn fixture(real: &str, complex: &str) -> Scratch {
    common::example_package(
        "contraction tree",
        "examples/packages/numerical/contraction-tree",
        &[
            ("src/real/mod.vast", real),
            ("src/complex/mod.vast", complex),
        ],
    )
}
fn command(s: &Scratch, mode: &str) -> Command {
    s.command(mode, "Vastitas.toml")
}
fn captured(s: &Scratch) -> Value {
    s.captured("Vastitas.toml", common::CURRENT_PROTOCOL)
}

#[track_caller]
fn wire_rejected(raw: Value, code: &str) {
    common::assert_wire_rejected(&kernel(raw, "check-entry"), code);
}
fn tree(raw: &mut Value) -> &mut Value {
    raw["packages"][0]["modules"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|module| module["path"] == json!(["real"]))
        .unwrap()["resource_functions"][0]["body"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|statement| statement["kind"] == "tree")
        .unwrap()
}
#[track_caller]
fn rejection(source: &str, code: &str) {
    let result = command(&fixture(source, COMPLEX), "check")
        .output()
        .unwrap();
    assert!(!result.status.success(), "accepted invalid tree: {source}");
    common::expect_code(&result, code);
}
fn branched(source: &str, condition: bool) -> String {
    let start = source.find("    contract_tree").unwrap();
    let end = source.find("    release(output);").unwrap();
    let block = &source[start..end];
    format!(
        "{} if {condition} {{ {block} }} else {{ {block} }} {}",
        &source[..start],
        &source[end..]
    )
}

// Four occurrences and three edges, with an actual rank-two × rank-three
// first contraction in the opposite orientation from the two-edge fixture.
// The diagonal D scales T's free coordinate by 2 and 3 respectively; all
// following coordinate assertions are independently rescaled accordingly.
fn four_occurrences(source: &str, complex: bool) -> String {
    let scalar = if complex { "F64<CC>" } else { "F64<RR>" };
    let profile = if complex {
        "ComplexSmooth"
    } else {
        "RealSmooth"
    };
    let width = if complex { 16 } else { 8 };
    let bits = |n: f64| {
        if complex {
            format!("complex_bits({}, 0)", n.to_bits())
        } else {
            format!("f64_bits({})", n.to_bits())
        }
    };
    let source = source.replace("    allocate original:", &format!(
        "    space z = linear(super::profiles::{profile}, 2); basis bz = basis(z);\n    space ud = dual(u); basis bud = derived(bu, ud);\n    allocate diagonal: {scalar}[9]; allocate first_result: {scalar}[39];\n    borrow init_d = write(diagonal, layout({width}, 2, 2, 3, false));\n    fill(init_d, {}); store(init_d, 0, 0, {}); store(init_d, 1, 1, {}); release(init_d);\n    borrow input_d = read(diagonal, layout({width}, 2, 2, 3, false)); tensor left_d = view2(input_d, bz, bud);\n    allocate original:", bits(0.0), bits(2.0), bits(3.0)));
    let source = source.replace("tensor c = view3(output, bu", "tensor c = view3(output, bz")
        .replace("occurrence t = t;", "occurrence t = t; occurrence d = left_d;")
        .replace("edge ev =", "edge eu = (d[1], t[0]); edge ev =")
        .replace("boundary(t[0]", "boundary(d[0]")
        .replace("plan {", &format!("plan {{\n    borrow dt_write = write(first_result, layout({width}, 2, 12, 3, false));\n    tensor dt_output = view3(dt_write, bz, bvd, bwd, axes(0,1,2), 1);\n    join dt = (eu, d, t, dt_output); release(dt_write);\n    borrow dt_read = read(first_result, layout({width}, 2, 12, 3, false));\n    tensor dt_input = view3(dt_read, bz, bvd, bwd, axes(0,1,2), 1); rebind(dt, dt_input);"))
        .replace("view3(packed_write, bu", "view3(packed_write, bz")
        .replace("view3(packed_read, bu", "view3(packed_read, bz")
        .replace("view3(middle_write, bu", "view3(middle_write, bz")
        .replace("view3(middle_read, bu", "view3(middle_read, bz")
        .replace("view3(repacked_write, bu", "view3(repacked_write, bz")
        .replace("view3(repacked_read, bu", "view3(repacked_read, bz")
        .replace("regroup(t, first_pack);", "regroup(dt, first_pack); release(dt_read);")
        .replace("rebind(t, first_read);", "rebind(dt, first_read);")
        .replace("(ev, t, a, intermediate)", "(ev, dt, a, intermediate)")
        .replace("release(checked);", "release(checked); release(input_d); drop(diagonal); drop(first_result);");
    source
        .lines()
        .map(|line| {
            if !line.trim_start().starts_with("expect(checked,") {
                return line.to_owned();
            }
            let row: usize = line.split(',').nth(1).unwrap().trim().parse().unwrap();
            let factor = if row.is_multiple_of(2) { 2.0 } else { 3.0 };
            let marker = if complex {
                "complex_bits("
            } else {
                "f64_bits("
            };
            let (prefix, tail) = line.split_once(marker).unwrap();
            let inside = tail.split(')').next().unwrap();
            let scaled = inside
                .split(',')
                .map(|word| {
                    let old: u64 = word.trim().parse().unwrap();
                    (f64::from_bits(old) * factor).to_bits().to_string()
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!("{prefix}{marker}{scaled}));")
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn repeated_chain(complex: bool, n: usize) -> String {
    let profile = if complex {
        "ComplexSmooth"
    } else {
        "RealSmooth"
    };
    let scalar = if complex { "F64<CC>" } else { "F64<RR>" };
    let width = if complex { 16 } else { 8 };
    let count = 2 + (n + 1) * n;
    let literal = if complex {
        "complex_bits(0, 4607182418800017408)"
    } else {
        "f64_bits(4607182418800017408)"
    };
    let expected = if complex {
        format!("complex_bits(0, {})", (-((n * n) as f64)).to_bits())
    } else {
        format!("f64_bits({})", ((n * n) as f64).to_bits())
    };
    let mut source = format!("pub resource fn product() -> Unit {{
        space v = linear(super::profiles::{profile}, {n}); basis bv = basis(v);
        space vd = dual(v); basis bvd = derived(bv, vd);
        allocate input: {scalar}[{count}]; allocate scratch: {scalar}[{count}]; allocate result: {scalar}[{count}];
        borrow initial = write(input, layout({width}, {n}, {n}, {}, false)); fill(initial, {literal}); release(initial);
        borrow source = read(input, layout({width}, {n}, {n}, {}, false)); tensor t = view2(source, bv, bvd);
        borrow output = write(result, layout({width}, {n}, {n}, {}, false)); tensor c = view2(output, bv, bvd);
        contract_tree(c, NativeFast) {{
            occurrence a = t; occurrence b = t; occurrence c = t;
            edge ab = (a[1],b[0]); edge bc = (b[1],c[0]); boundary(a[0],c[1]);
            plan {{
                borrow middle_write = write(scratch, layout({width}, {n}, {n}, {}, false)); tensor middle = view2(middle_write, bv, bvd);
                join ab = (ab,a,b,middle); release(middle_write);
                borrow middle_read = read(scratch, layout({width}, {n}, {n}, {}, false)); tensor read_middle = view2(middle_read, bv, bvd); rebind(ab,read_middle);
                join done = (bc,ab,c,c); release(middle_read);
            }}
        }}
        release(output); borrow checked = read(result, layout({width}, {n}, {n}, {}, false));",n+1,n+1,n+1,n+1,n+1,n+1);
    for column in 0..n {
        for row in 0..n {
            source.push_str(&format!("expect(checked,{row},{column},{expected});"));
        }
    }
    source.push_str("release(checked); release(source); drop(result); drop(scratch); drop(input); value { () } }");
    source
}

#[test]
fn immutable_repeated_occurrences_and_empty_rank_two_trees_are_supported() {
    for n in [0, 2, 3] {
        let s = fixture(&repeated_chain(false, n), &repeated_chain(true, n));
        success(&command(&s, "check").output().unwrap());
        let emission = common::renderer_model(captured(&s));
        assert_eq!(emission["ok"], true, "{emission}");
        let code = emission["lean_source"].as_str().unwrap();
        assert_eq!(code.matches("allocate arena").count(), 6);
        assert_eq!(code.matches("VastitasGemmNative.gemm arena").count(), 4);
        assert!(!code.contains("pack3 arena") && !code.contains("regroup3 arena"));
    }
    let s = fixture(&balanced_chain(false), &balanced_chain(true));
    success(&command(&s, "check").output().unwrap());
    let emitted = common::renderer_model(captured(&s));
    assert_eq!(emitted["ok"], true, "{emitted}");
    let code = emitted["lean_source"].as_str().unwrap();
    assert_eq!(code.matches("VastitasGemmNative.gemm arena").count(), 6);
    assert_eq!(code.matches("allocate arena").count(), 8);
}

#[test]
fn unused_tree_bodies_are_audited_without_linking_the_numerical_runtime() {
    let s = fixture(REAL, COMPLEX);
    s.write(
        "src/main.vast",
        "mod profiles; mod real; mod complex; fn main() -> Int { 42 }",
    );
    let emitted = common::renderer_model(captured(&s));
    assert_eq!(emitted["ok"], true, "{emitted}");
    assert_eq!(emitted["numerical_runtime"], false);
    assert_eq!(s.check_build_and_run("Vastitas.toml"), common::exits(42));
    s.write(
        "src/real/mod.vast",
        &REAL.replace("(ew, ta, b, c)", "(ev, ta, b, c)"),
    );
    assert!(!command(&s, "check").output().unwrap().status.success());
}

// Both intermediates are independently produced before their final join.
fn balanced_chain(complex: bool) -> String {
    let scalar = if complex { "F64<CC>" } else { "F64<RR>" };
    let width = if complex { 16 } else { 8 };
    let source=repeated_chain(complex,2)
        .replace(&format!("allocate result: {scalar}[8];"),&format!("allocate result: {scalar}[8]; allocate second: {scalar}[8];"))
        .replace("occurrence c = t;","occurrence c = t; occurrence d = t;")
        .replace("boundary(a[0],c[1]);","edge cd = (c[1],d[0]); boundary(a[0],d[1]);")
        .replace("rebind(ab,read_middle);",&format!("rebind(ab,read_middle);
            borrow second_write = write(second,layout({width},2,2,3,false)); tensor second_view = view2(second_write,bv,bvd);
            join cd = (cd,c,d,second_view); release(second_write);
            borrow second_read = read(second,layout({width},2,2,3,false)); tensor second_input = view2(second_read,bv,bvd); rebind(cd,second_input);"))
        .replace("join done = (bc,ab,c,c);","join done = (bc,ab,cd,c); release(second_read);")
        .replace("drop(result);","drop(second); drop(result);");
    if complex {
        source.replace(
            &format!("complex_bits(0, {})", (-4.0_f64).to_bits()),
            &format!("complex_bits({}, 0)", 8.0_f64.to_bits()),
        )
    } else {
        source.replace(
            &format!("f64_bits({})", 4.0_f64.to_bits()),
            &format!("f64_bits({})", 8.0_f64.to_bits()),
        )
    }
}

fn oriented_pair(
    complex: bool,
    tensor_axis: usize,
    matrix_axis: usize,
    tensor_left: bool,
    dims: [usize; 3],
) -> String {
    let profile = if complex {
        "ComplexSmooth"
    } else {
        "RealSmooth"
    };
    let scalar = if complex { "F64<CC>" } else { "F64<RR>" };
    let width = if complex { 16 } else { 8 };
    let literal = |(re, im): (f64, f64)| {
        if complex {
            format!("complex_bits({}, {})", re.to_bits(), im.to_bits())
        } else {
            format!("f64_bits({})", re.to_bits())
        }
    };
    let tensor_fill = (1.0, if complex { 1.0 } else { 0.0 });
    let tensor_patch = (3.0, if complex { 2.0 } else { 0.0 });
    let matrix_fill = (2.0, if complex { -1.0 } else { 0.0 });
    let matrix_patch = (-1.0, if complex { 3.0 } else { 0.0 });
    let bases = ["bu", "bv", "bw"];
    let free: Vec<_> = (0..3).filter(|axis| *axis != tensor_axis).collect();
    let t_order = if tensor_left {
        vec![free[0], free[1], tensor_axis]
    } else {
        vec![tensor_axis, free[0], free[1]]
    };
    let t_split = if tensor_left { 2 } else { 1 };
    let m_order = if tensor_left {
        vec![matrix_axis, 1 - matrix_axis]
    } else {
        vec![1 - matrix_axis, matrix_axis]
    };
    let m_axes = if matrix_axis == 0 {
        vec!["bd", "bf"]
    } else {
        vec!["bf", "bd"]
    };
    let m_dims = if matrix_axis == 0 {
        vec![dims[tensor_axis], 5]
    } else {
        vec![5, dims[tensor_axis]]
    };
    let output_axes = if tensor_left {
        vec![bases[free[0]], bases[free[1]], "bf"]
    } else {
        vec!["bf", bases[free[0]], bases[free[1]]]
    };
    let output_dims = if tensor_left {
        vec![dims[free[0]], dims[free[1]], 5]
    } else {
        vec![5, dims[free[0]], dims[free[1]]]
    };
    let output_split = if tensor_left { 2 } else { 1 };
    let t_shape = (
        t_order[..t_split]
            .iter()
            .map(|a| dims[*a])
            .product::<usize>(),
        t_order[t_split..]
            .iter()
            .map(|a| dims[*a])
            .product::<usize>(),
    );
    let m_shape = (m_dims[m_order[0]], m_dims[m_order[1]]);
    let output_shape = (
        output_dims[..output_split].iter().product::<usize>(),
        output_dims[output_split..].iter().product::<usize>(),
    );
    let mut source = format!(
        "pub resource fn product() -> Unit {{
        space u = linear(super::profiles::{profile}, {}); basis bu = basis(u);
        space v = linear(super::profiles::{profile}, {}); basis bv = basis(v);
        space w = linear(super::profiles::{profile}, {}); basis bw = basis(w);
        space f = linear(super::profiles::{profile}, 5); basis bf = basis(f);
        space d = dual({}); basis bd = derived({},d);",
        dims[0],
        dims[1],
        dims[2],
        ["u", "v", "w"][tensor_axis],
        bases[tensor_axis]
    );
    let layout = |(r, c): (usize, usize)| format!("layout({width},{r},{c},{},false)", r + 1);
    for (owner, shape) in [
        ("original", (dims[0], dims[1] * dims[2])),
        ("matrix", (m_dims[0], m_dims[1])),
        ("ts", t_shape),
        ("ms", m_shape),
        ("result", output_shape),
    ] {
        source.push_str(&format!(
            "allocate {owner}: {scalar}[{}];",
            2 + (shape.0 + 1) * shape.1
        ));
    }
    source.push_str(&format!(
        "borrow init_t = write(original,{}); fill(init_t,{});",
        layout((dims[0], dims[1] * dims[2])),
        literal(tensor_fill)
    ));
    if dims.iter().all(|n| *n > 1) {
        source.push_str(&format!(
            "store(init_t,1,{},{});",
            1 + dims[1],
            literal(tensor_patch)
        ));
    }
    source.push_str(&format!(
        "release(init_t); borrow init_m = write(matrix,{}); fill(init_m,{});",
        layout((m_dims[0], m_dims[1])),
        literal(matrix_fill)
    ));
    if dims[tensor_axis] > 0 {
        source.push_str(&format!(
            "store(init_m,{},{},{});",
            if matrix_axis == 0 { 0 } else { 4 },
            if matrix_axis == 0 { 4 } else { 0 },
            literal(matrix_patch)
        ));
    }
    source.push_str(&format!("release(init_m);
        borrow input_t = read(original,{}); tensor t = view3(input_t,bu,bv,bw,axes(0,1,2),1);
        borrow input_m = read(matrix,{}); tensor m = view2(input_m,{},{});
        borrow output = write(result,{}); tensor c = view3(output,{},{},{},axes(0,1,2),{output_split});
        contract_tree(c,NativeFast) {{ occurrence t=t; occurrence m=m;
            edge edge = (m[{matrix_axis}],t[{tensor_axis}]); boundary({}); plan {{
            borrow tw = write(ts,{}); tensor tp = view3(tw,bu,bv,bw,axes({},{},{}),{t_split});
            regroup(t,tp); release(tw); borrow tr = read(ts,{}); tensor ti = view3(tr,bu,bv,bw,axes({},{},{}),{t_split}); rebind(t,ti);
            borrow mw = write(ms,{}); tensor mp = view2(mw,{},{},axes({},{}),1);
            regroup(m,mp); release(mw); borrow mr = read(ms,{}); tensor mi = view2(mr,{},{},axes({},{}),1); rebind(m,mi);
            join done = (edge,{},{},c); release(mr); release(tr); }} }}
        release(output); borrow checked = read(result,{});",
        layout((dims[0],dims[1]*dims[2])),layout((m_dims[0],m_dims[1])),m_axes[0],m_axes[1],layout(output_shape),output_axes[0],output_axes[1],output_axes[2],
        if tensor_left {format!("t[{}],t[{}],m[{}]",free[0],free[1],1-matrix_axis)} else {format!("m[{}],t[{}],t[{}]",1-matrix_axis,free[0],free[1])},
        layout(t_shape),t_order[0],t_order[1],t_order[2],layout(t_shape),t_order[0],t_order[1],t_order[2],
        layout(m_shape),m_axes[0],m_axes[1],m_order[0],m_order[1],layout(m_shape),m_axes[0],m_axes[1],m_order[0],m_order[1],
        if tensor_left {"t"}else{"m"},if tensor_left {"m"}else{"t"},layout(output_shape)));
    for column in 0..output_shape.1 {
        for row in 0..output_shape.0 {
            let mut coords = [0; 3];
            let mut rr = row;
            let mut cc = column;
            for axis in 0..output_split {
                coords[axis] = rr % output_dims[axis];
                rr /= output_dims[axis];
            }
            for axis in output_split..3 {
                coords[axis] = cc % output_dims[axis];
                cc /= output_dims[axis];
            }
            let (free0, free1, f) = if tensor_left {
                (coords[0], coords[1], coords[2])
            } else {
                (coords[1], coords[2], coords[0])
            };
            let mut expected = (0.0, 0.0);
            for k in 0..dims[tensor_axis] {
                let mut logical = [0; 3];
                logical[tensor_axis] = k;
                logical[free[0]] = free0;
                logical[free[1]] = free1;
                let t = if logical == [1, 1, 1] && dims.iter().all(|n| *n > 1) {
                    tensor_patch
                } else {
                    tensor_fill
                };
                let m = if k == 0 && f == 4 {
                    matrix_patch
                } else {
                    matrix_fill
                };
                let (l, r) = if tensor_left { (t, m) } else { (m, t) };
                expected.0 += l.0 * r.0 - l.1 * r.1;
                expected.1 += l.0 * r.1 + l.1 * r.0;
            }
            source.push_str(&format!(
                "expect(checked,{row},{column},{});",
                literal(expected)
            ));
        }
    }
    source.push_str("release(checked); release(input_m); release(input_t); drop(result); drop(ms); drop(ts); drop(matrix); drop(original); value { () } }");
    source
}

#[test]
fn explicit_regroup_supports_every_rank_two_three_selected_axis_orientation() {
    for tensor_axis in 0..3 {
        for matrix_axis in 0..2 {
            for tensor_left in [false, true] {
                let s = fixture(
                    &oriented_pair(false, tensor_axis, matrix_axis, tensor_left, [2, 3, 4]),
                    &oriented_pair(true, tensor_axis, matrix_axis, tensor_left, [2, 3, 4]),
                );
                success(&command(&s, "check").output().unwrap());
            }
        }
    }
}

fn with_cache(source: &str, complex: bool, condition: bool, overwrite: bool) -> String {
    let width = if complex { 16 } else { 8 };
    let scalar = if complex { "F64<CC>" } else { "F64<RR>" };
    let source = source.replace(
        "    contract_tree(c, NativeFast) {",
        &format!(
            "allocate cache_buffer: {scalar}[48]; allocate cache_result: {scalar}[48];
        borrow cache_write = write(cache_buffer,layout({width},8,3,9,false));
        tensor cache_destination = view3(cache_write,bu,bvd,bwd,axes(0,2,1),2);
        cache saved = pack3(t,cache_destination); release(cache_write);
    contract_tree(c, NativeFast) {{"
        ),
    );
    let source = if overwrite {
        source
            .replace(
                &format!("write(scratch, layout({width}, 10, 4, 11, false))"),
                &format!("write(cache_buffer, layout({width}, 10, 4, 11, false))"),
            )
            .replace(
                &format!("read(scratch, layout({width}, 10, 4, 11, false))"),
                &format!("read(cache_buffer, layout({width}, 10, 4, 11, false))"),
            )
    } else {
        source
    };
    let mut consume=format!("borrow cache_read = read(cache_buffer,layout({width},8,3,9,false));
        tensor cache_input = view3(cache_read,bu,bvd,bwd,axes(0,2,1),2);
        borrow cache_output = write(cache_result,layout({width},8,5,9,false));
        tensor cache_c = view3(cache_output,bu,bwd,bad,axes(0,1,2),2);
        contract3_cached(saved,cache_input,right_a,cache_c,NativeFast); release(cache_output); release(cache_read);
        borrow check_cache = read(cache_result,layout({width},8,5,9,false));");
    for a in 0..5 {
        for w in 0..4 {
            for u in 0..2 {
                let mut expected: (f64, f64) = (0.0, 0.0);
                for v in 0..3 {
                    let t = if u == 1 && v == 1 && w == 0 {
                        (3.0, if complex { 2.0 } else { 0.0 })
                    } else {
                        (1.0, if complex { 1.0 } else { 0.0 })
                    };
                    let m = if v == 0 && a == 4 {
                        (2.0, if complex { -1.0 } else { 0.0 })
                    } else {
                        (1.0, if complex { 1.0 } else { 0.0 })
                    };
                    expected.0 += t.0 * m.0 - t.1 * m.1;
                    expected.1 += t.0 * m.1 + t.1 * m.0;
                }
                let literal = if complex {
                    format!(
                        "complex_bits({},{})",
                        expected.0.to_bits(),
                        expected.1.to_bits()
                    )
                } else {
                    format!("f64_bits({})", expected.0.to_bits())
                };
                consume.push_str(&format!("expect(check_cache,{},{a},{literal});", u + 2 * w));
            }
        }
    }
    consume.push_str("release(check_cache); drop(cache_result); drop(cache_buffer);");
    let source = source.replace(
        "    release(output);",
        &format!("{consume}\n    release(output);"),
    );
    let header = "pub resource fn product() -> Unit {";
    let body = source.strip_prefix(header).unwrap();
    let (body, _) = body.rsplit_once("    value { () }").unwrap();
    format!("{header} if {condition} {{ {body} }} else {{ {body} }} value {{ () }} }}")
}

#[test]
fn trees_preserve_unrelated_cache_and_invalidate_generic_regroup_destinations() {
    for condition in [false, true] {
        let real = with_cache(REAL, false, condition, false);
        let complex = with_cache(COMPLEX, true, condition, false);
        let s = fixture(&real, &complex);
        success(&command(&s, "check").output().unwrap());
        let emission = common::renderer_model(captured(&s));
        assert_eq!(emission["ok"], true, "{emission}");
        let code = emission["lean_source"].as_str().unwrap();
        assert_eq!(code.matches("pack3 arena").count(), 8);
        assert_eq!(code.matches("regroup3 arena").count(), 4);
        assert_eq!(code.matches("VastitasGemmNative.gemm arena").count(), 12);
        assert_eq!(code.matches("allocate arena").count(), 32);
        assert!(!code.contains("requireDependency") && !code.contains("captureDependency"));
        rejection(&with_cache(REAL, false, condition, true), "E_TENSOR");
    }
}

fn long_chain(count: usize) -> String {
    let mut source=String::from("pub resource fn product() -> Unit {
        space v = linear(super::profiles::RealSmooth,1); basis bv = basis(v);
        space vd = dual(v); basis bvd = derived(bv,vd);
        allocate input: F64<RR>[1]; allocate s0: F64<RR>[1]; allocate s1: F64<RR>[1]; allocate result: F64<RR>[1];
        borrow init = write(input,layout(0,1,1,1,false)); fill(init,f64_bits(4607182418800017408)); release(init);
        borrow input_read = read(input,layout(0,1,1,1,false)); tensor t = view2(input_read,bv,bvd);
        borrow output = write(result,layout(0,1,1,1,false)); tensor c = view2(output,bv,bvd);
        contract_tree(c,NativeFast) {");
    for index in 0..count {
        source.push_str(&format!("occurrence n{index}=t;"));
    }
    for index in 0..count - 1 {
        source.push_str(&format!("edge e{index}=(n{index}[1],n{}[0]);", index + 1));
    }
    source.push_str(&format!("boundary(n0[0],n{}[1]); plan {{", count - 1));
    for index in 0..count - 1 {
        let last = index == count - 2;
        let target = if last {
            "c".to_owned()
        } else {
            format!("o{index}")
        };
        let left = if index == 0 {
            "n0".to_owned()
        } else {
            format!("p{}", index - 1)
        };
        if !last {
            source.push_str(&format!("borrow w{index}=write(s{},layout(0,1,1,1,false)); tensor o{index}=view2(w{index},bv,bvd);",index%2));
        }
        source.push_str(&format!(
            "join p{index}=(e{index},{left},n{},{target});",
            index + 1
        ));
        if index > 0 {
            source.push_str(&format!("release(r{});", index - 1));
        }
        if !last {
            source.push_str(&format!("release(w{index}); borrow r{index}=read(s{},layout(0,1,1,1,false)); tensor v{index}=view2(r{index},bv,bvd); rebind(p{index},v{index});",index%2));
        }
    }
    source.push_str("} } release(output); borrow checked=read(result,layout(0,1,1,1,false)); expect(checked,0,0,f64_bits(4607182418800017408)); release(checked); release(input_read); drop(result); drop(s1); drop(s0); drop(input); value { () } }");
    source
}

#[test]
fn finite_tree_bound_accepts_all_sixty_four_nodes_and_rejects_sixty_five() {
    let s = fixture(&long_chain(64), COMPLEX);
    success(&command(&s, "check").output().unwrap());
    rejection(&long_chain(65), "E_TENSOR_TREE");
}

#[test]
fn explicit_trees_preserve_order_reuse_scratch_and_audit_both_branches() {
    for (real, complex, count) in [
        (REAL.to_owned(), COMPLEX.to_owned(), 4),
        (
            four_occurrences(REAL, false),
            four_occurrences(COMPLEX, true),
            6,
        ),
        (branched(REAL, false), branched(COMPLEX, false), 8),
        (branched(REAL, true), branched(COMPLEX, true), 8),
    ] {
        let s = fixture(&real, &complex);
        success(&command(&s, "check").output().unwrap());
        let emitted = common::renderer_model(captured(&s));
        assert_eq!(emitted["ok"], true, "{emitted}");
        let code = emitted["lean_source"].as_str().unwrap();
        assert_eq!(code.matches("VastitasGemmNative.gemm arena").count(), count);
        let branch_factor = if count == 8 { 2 } else { 1 };
        assert_eq!(code.matches("pack3 arena").count(), 2 * branch_factor);
        assert_eq!(code.matches("regroup3 arena").count(), 2 * branch_factor);
        assert_eq!(
            code.matches("allocate arena").count(),
            if count == 6 { 16 } else { 12 }
        );
        assert!(!code.contains("copy arena"));
    }
    let reordered = common::checked_replace(
        &common::checked_replace(
            REAL,
            "occurrence t = t; occurrence a = right_a; occurrence b = right_b;",
            "occurrence b = right_b; occurrence t = t; occurrence a = right_a;",
        ),
        "edge ev = (t[1], a[0]); edge ew = (t[2], b[0]);",
        "edge ew = (t[2], b[0]); edge ev = (t[1], a[0]);",
    );
    let original = common::renderer_model(captured(&fixture(REAL, COMPLEX)));
    let reordered = common::renderer_model(captured(&fixture(&reordered, COMPLEX)));
    // Two rejections would also have equal (absent) sources.
    assert_eq!(original["ok"], true, "{original}");
    assert_eq!(reordered["ok"], true, "{reordered}");
    assert_eq!(original["lean_source"], reordered["lean_source"]);
}

#[test]
fn trees_reject_wrong_ports_nominal_axes_and_forged_producers() {
    // This graph passes local port coverage and n-1 counts. One legal join
    // contracts the cycle's two nodes; its remaining edge then has both ends
    // in that component and cannot connect the unrelated boundary occurrence.
    let disconnected = repeated_chain(false, 2)
        .replace(
            "edge ab = (a[1],b[0]); edge bc = (b[1],c[0]); boundary(a[0],c[1]);",
            "edge ab = (b[1],c[0]); edge bc = (c[1],b[0]); boundary(a[0],a[1]);",
        )
        .replace("join ab = (ab,a,b,middle);", "join ab = (ab,b,c,middle);")
        .replace("join done = (bc,ab,c,c);", "join done = (bc,ab,a,c);");
    let rejected = command(&fixture(&disconnected, COMPLEX), "check")
        .output()
        .unwrap();
    assert!(!rejected.status.success());
    assert!(
        String::from_utf8_lossy(&rejected.stderr).contains(
            "edge `bc` joins `c[1]` and `b[0]`, and does not connect the components `ab` and `a`"
        ),
        "{rejected:?}"
    );
    for (from, to, code) in [
        ("t[1], a[0]", "t[1], a[1]", "E_TENSOR_TREE"),
        ("t[2], b[0]", "t[1], b[0]", "E_TENSOR_TREE"),
        ("t[1], a[0]", "unknown[1], a[0]", "E_TENSOR_TREE"),
        (
            "boundary(t[0], a[1], b[1])",
            "boundary(a[1], t[0], b[1])",
            "E_TENSOR_TREE",
        ),
        ("(ew, ta, b, c)", "(ev, ta, b, c)", "E_TENSOR_TREE"),
        // Destination axis order is the contraction's own rule.
        (
            "(ev, t, a, intermediate)",
            "(ev, a, t, intermediate)",
            "E_TENSOR",
        ),
        (
            "(ev, t, a, intermediate)",
            "(ev, t, t, intermediate)",
            "E_TENSOR_TREE",
        ),
        ("join ta =", "join t =", "E_TENSOR_TREE"),
        ("rebind(t, first_read);", "", "E_TENSOR_TREE"),
        ("release(packed_write);", "", "E_RESOURCE_ALIAS"),
        ("release(repacked_read);", "", "E_TENSOR_TREE"),
    ] {
        rejection(&common::checked_replace(REAL, from, to), code);
    }
    rejection(&REAL.replace("basis bv = basis(v);", "basis bv = basis(v); space alien = linear(super::profiles::RealSmooth, 3); basis alien_basis = basis(alien);")
        .replace("view2(input_a, bv, bad)", "view2(input_a, alien_basis, bad)"), "E_TENSOR_TREE");
    rejection(
        &REAL.replace(
            "space vd = dual(v)",
            "involution sigma = canonical(v); space vd = conjugate(v, sigma)",
        ),
        "E_TENSOR_TREE",
    );
    // Rebinding cannot relabel an unrelated initialized allocation of equal shape.
    rejection(&REAL.replace("allocate scratch: F64<RR>[47];", "allocate scratch: F64<RR>[47]; allocate fake: F64<RR>[47]; borrow fake_write = write(fake, layout(8, 8, 3, 9, false)); fill(fake_write, f64_bits(0)); release(fake_write);")
        .replace("read(scratch, layout(8, 8, 3, 9, false))", "read(fake, layout(8, 8, 3, 9, false))")
        .replace("drop(result);", "drop(fake); drop(result);"), "E_TENSOR_TREE");
    let opaque = REAL.replace("    contract_tree(c, NativeFast) {", "    call hide(v,bv) -> (opaque);\n    contract_tree(c, NativeFast) {")
        .replace("        plan {", "        plan { borrow illicit = read(opaque, layout(0,2,3,2,false)); release(illicit);");
    rejection(&format!("{opaque}\nresource fn hide(v: Space<super::profiles::RealSmooth,3>, bv: Basis<v>) returns (boxed: OwnedMapTo<bv,2>) -> Unit {{
        space hidden = linear(super::profiles::RealSmooth,2); basis hidden_basis = basis(hidden);
        allocate buffer: F64<RR>[6]; borrow init = write(buffer,layout(0,2,3,2,false)); fill(init,f64_bits(0)); release(init);
        map matrix = owned(buffer,layout(0,2,3,2,false),bv,hidden_basis); map boxed = pack(matrix); value {{ () }}
    }}"), "E_TENSOR_TREE");
    // Invalid dead arms and uncalled bodies are still audited.
    rejection(
        &branched(REAL, false).replacen("(ew, ta, b, c)", "(ev, ta, b, c)", 1),
        "E_TENSOR_TREE",
    );
    rejection(
        &format!(
            "{REAL}\n{}",
            REAL.replace("pub resource fn product()", "resource fn unused()")
                .replace("(ew, ta, b, c)", "(ev, ta, b, c)")
        ),
        "E_TENSOR_TREE",
    );
}

#[test]
fn port_and_plan_axis_bounds_are_reported_at_the_port_and_the_view() {
    // The kernel's decoder admits the axis numbers 0, 1 and 2 in a port and
    // in the grouping of a plan view. A larger number used to fail wire
    // decoding with `E_PROTOCOL` at the manifest (#704).
    // `raw_tree_protocol_rechecks_bounded_graph_and_plan_authority` forges
    // such a port on the wire.
    let located = |source: &str, marker: &str, expected: &str| {
        let output = command(&fixture(source, COMPLEX), "check")
            .output()
            .unwrap();
        let stderr = common::expect_code(&output, expected.split(':').next().unwrap());
        let before = &source[..source.find(marker).expect("marker")];
        let line = before.matches('\n').count() + 1;
        let column = before.rsplit('\n').next().unwrap().chars().count() + 1;
        assert!(
            stderr
                .lines()
                .next()
                .unwrap()
                .contains(&format!("src/real/mod.vast:{line}:{column}: {expected}")),
            "{stderr}"
        );
        assert!(!stderr.contains("E_PROTOCOL"), "{stderr}");
    };
    for (from, to, port, axis) in [
        // The first port of an edge, its second port and a boundary port.
        ("(t[2], b[0])", "(t[3], b[0])", "t[3]", "3"),
        ("(t[2], b[0])", "(t[2], b[3])", "b[3]", "3"),
        (
            "boundary(t[0], a[1], b[1])",
            "boundary(t[0], a[1], b[4])",
            "b[4]",
            "4",
        ),
        (
            "boundary(t[0], a[1], b[1])",
            "boundary(t[0], a[1], b[18446744073709551615])",
            "b[18446744073709551615]",
            "18446744073709551615",
        ),
    ] {
        located(
            &common::checked_replace(REAL, from, to),
            port,
            &format!(
                "E_TENSOR_TREE: port names axis {axis}; a tensor has at most three axes, numbered from 0"
            ),
        );
    }
    // A view of the plan has the bound of every tensor view.
    let view = "tensor first_pack = view3(packed_write, bu, bvd, bwd, axes(0,3,1), 2);";
    located(
        &common::checked_replace(
            REAL,
            "tensor first_pack = view3(packed_write, bu, bvd, bwd, axes(0,2,1), 2);",
            view,
        ),
        view,
        "E_TENSOR: grouping names axis 3; a tensor has at most three axes, numbered from 0",
    );
    // Axis 2 is the largest that the decoder admits: `t[2]` checks through the
    // kernel, which reports axis 2 of a tensor with two axes at the edge.
    success(&command(&fixture(REAL, COMPLEX), "check").output().unwrap());
    located(
        &common::checked_replace(REAL, "(t[2], b[0])", "(t[2], b[2])"),
        "edge ew",
        "E_TENSOR_TREE: port `b[2]` names no axis: `b` has 2 axes, numbered from 0",
    );
}

#[test]
fn tree_rejections_name_the_failing_part_at_its_place() {
    // Each change breaks one rule. The diagnostic points at the declaration or
    // plan step, and names the port, component, axis, basis or loan (#1161).
    let second_pack = "tensor second_pack = view3(repacked_write, bu, bwd, bad, axes(0,2,1), 2);";
    for (from, to, marker, expected, note) in [
        (
            "edge ew = (t[2], b[0]);",
            "edge ew = (b[0], t[2]);",
            "edge ew",
            "E_TENSOR_TREE: edge `ew` has its ports in the wrong order: the port of the dual basis comes first, as `(t[2], b[0])`",
            Some(("basis bwd", "basis of `t[2]` is `bwd`, introduced here")),
        ),
        (
            "edge ew = (t[2], b[0]);\n        boundary(t[0], a[1], b[1]);",
            "edge ew = (t[2], b[1]);\n        boundary(t[0], a[1], b[0]);",
            "edge ew",
            "E_TENSOR_TREE: edge `ew` joins `t[2]` and `b[1]`, but the first basis is not the dual of the second",
            Some(("basis bbd", "basis of `b[1]` is `bbd`, introduced here")),
        ),
        (
            "edge ew = (t[2], b[0]);\n        boundary(t[0], a[1], b[1]);",
            "edge ew = (t[2], t[0]);\n        boundary(a[1], b[0], b[1]);",
            "edge ew",
            "E_TENSOR_TREE: edge `ew` joins two axes of the occurrence `t`; an edge joins two occurrences",
            None,
        ),
        (
            "boundary(t[0], a[1], b[1])",
            "boundary(t[0], a[1], b[0])",
            "b[0]);\n        plan",
            "E_TENSOR_TREE: port `b[0]` is used in edge `ew` and in the boundary; a tree uses each port once",
            None,
        ),
        (
            "boundary(t[0], a[1], b[1])",
            "boundary(t[0], a[1])",
            "occurrence b =",
            "E_TENSOR_TREE: port `b[1]` is in no edge and not in the boundary; a tree uses each port once",
            None,
        ),
        (
            "occurrence b = right_b;",
            "occurrence a = right_b;",
            "occurrence a = right_b",
            "E_TENSOR_TREE: occurrence `a` is declared twice",
            None,
        ),
        (
            "occurrence a = right_a;",
            "occurrence a = t;",
            "occurrence a = t",
            "E_TENSOR_TREE: occurrences `t` and `a` both have three axes; a tree admits one such occurrence",
            None,
        ),
        (
            "boundary(t[0], a[1], b[1])",
            "boundary(a[1], t[0], b[1])",
            "a[1], t[0], b[1])",
            "E_TENSOR_TREE: the final component `done` has the ports `t[0]`, `a[1]`, `b[1]`, but the boundary is `a[1]`, `t[0]`, `b[1]`",
            None,
        ),
        // A `join` without the `regroup` of its left operand.
        (
            "            regroup(t, first_pack); release(packed_write);",
            "            release(packed_write);",
            "borrow packed_read",
            "E_RESOURCE_INIT: ",
            Some((
                "allocate scratch",
                "borrowed allocation is `scratch`, introduced here",
            )),
        ),
        (
            "axes(0,2,1), 2);\n            rebind(ta, second_read);",
            "axes(0,1,2), 1);\n            rebind(ta, second_read);",
            "tensor second_read",
            "E_TENSOR: tensor view does not fit its loan: its grouping gives 2 rows and 20 columns, but its loan has 10 rows and 4 columns",
            Some((
                "borrow repacked_read",
                "tensor loan is `repacked_read`, introduced here",
            )),
        ),
        (
            second_pack,
            "tensor second_pack = view3(repacked_write, bu, bad, bwd, axes(0,1,2), 2);",
            "regroup(ta",
            "E_TENSOR: regrouping keeps the axes of the tensor and their order, but the destination differs: axis 1 has another basis",
            Some((
                "tensor second_pack",
                "destination tensor is `second_pack`, introduced here",
            )),
        ),
        (
            "rebind(t, first_read);",
            "",
            "join ta",
            "E_TENSOR_TREE: component `t` is not usable: its loan was released; `rebind` it to a live view of the same cells",
            None,
        ),
        (
            "rebind(t, first_read);",
            "rebind(t, right_a);",
            "rebind(t",
            "E_TENSOR_TREE: the view cannot replace the view of component `t`: it needs 3 axes, but has 2",
            Some((
                "tensor right_a",
                "tensor view is `right_a`, introduced here",
            )),
        ),
        (
            "rebind(t, first_read);",
            "rebind(t, t);",
            "rebind(t",
            "E_TENSOR_TREE: the view cannot replace the view of component `t`: the component has the grouping `axes(0, 2, 1), 2`, but the view has `axes(0, 1, 2), 1`",
            None,
        ),
        (
            "regroup(t, first_pack); release(packed_write);",
            "regroup(t, first_pack);",
            "borrow packed_read",
            "E_RESOURCE_ALIAS: ",
            Some((
                "borrow packed_write",
                "conflicting loan is `packed_write`, introduced here",
            )),
        ),
        (
            "join ta = (ev, t, a, intermediate);",
            "join ta = (ev, a, t, intermediate);",
            "join ta",
            "E_TENSOR: the destination of a contraction has the free axes of the left operand, then those of the right operand: axis 0 has another basis",
            Some((
                "basis bad",
                "required basis of axis 0 is `bad`, introduced here",
            )),
        ),
        (
            "join done = (ew, ta, b, c);",
            "join done = (ew, t, b, c);",
            "join done",
            "E_TENSOR_TREE: an earlier join already consumed component `t`",
            None,
        ),
        (
            "join done = (ew, ta, b, c);",
            "",
            "edge ew",
            "E_TENSOR_TREE: no step of the plan joins edge `ew`",
            None,
        ),
        (
            "release(repacked_read);",
            "",
            "borrow repacked_read",
            "E_TENSOR_TREE: the plan does not release this loan",
            Some((
                "borrow repacked_read",
                "unreleased loan is `repacked_read`, introduced here",
            )),
        ),
        (
            "release(repacked_read);",
            "release(repacked_read); release(repacked_read) ;",
            "release(repacked_read) ;",
            "E_RESOURCE_LOAN: loan is absent or already returned",
            Some((
                "release(repacked_read);",
                "`repacked_read` was released here",
            )),
        ),
        (
            "occurrence a = right_a;",
            "occurrence a = absent;",
            "occurrence a = absent",
            "E_RESOURCE_NAME: ",
            None,
        ),
        (
            "rebind(ta, second_read);",
            "rebind(ta, absent);",
            "rebind(ta, absent)",
            "E_RESOURCE_NAME: ",
            None,
        ),
    ] {
        let source = common::checked_replace(REAL, from, to);
        let output = command(&fixture(&source, COMPLEX), "check")
            .output()
            .unwrap();
        let stderr = common::expect_code(&output, expected.split(':').next().unwrap());
        let place = |marker: &str| {
            let before = &source[..source.find(marker).expect(marker)];
            let line = before.matches('\n').count() + 1;
            let column = before.rsplit('\n').next().unwrap().chars().count() + 1;
            format!("src/real/mod.vast:{line}:{column}: ")
        };
        let primary = place(marker) + expected;
        assert!(
            stderr.lines().next().unwrap().contains(&primary),
            "missing {primary}\n{stderr}"
        );
        if let Some((declaration, text)) = note {
            let note = format!("{}note: {text}", place(declaration));
            assert!(stderr.contains(&note), "missing {note}\n{stderr}");
        }
    }
    // A matrix product whose operand has the grouping of a stored tensor.
    let ungrouped = REAL
        .replace("regroup(t, first_pack);", "")
        .replace("rebind(t, first_read);", "");
    let start = ungrouped.find("            borrow packed_write").unwrap();
    let end = ungrouped.find("            borrow middle_write").unwrap();
    let ungrouped =
        (ungrouped[..start].to_owned() + &ungrouped[end..]).replace(" release(packed_read);", "");
    let output = command(&fixture(&ungrouped, COMPLEX), "check")
        .output()
        .unwrap();
    let stderr = common::expect_code(&output, "E_TENSOR");
    assert!(
        stderr.contains(
            "the left operand of the contraction needs the grouping `axes(0, 2, 1), 2` to contract its axis 1, but has `axes(0, 1, 2), 1`; regrouping is always explicit"
        ),
        "{stderr}"
    );
}

#[test]
fn tree_places_are_optional_and_never_decide_acceptance() {
    let original = captured(&fixture(REAL, COMPLEX));
    let accepted = |raw: Value| {
        let response = kernel(raw, "check-entry");
        assert_eq!(response["ok"], true, "{response}");
    };
    accepted(original.clone());
    let mut absent = original.clone();
    tree(&mut absent).as_object_mut().unwrap().remove("places");
    accepted(absent.clone());
    // Without places, a rejection points at the whole statement.
    tree(&mut absent)["graph"]["edges"][0]["dual"]["axis"] = json!(0);
    let response = kernel(absent.clone(), "check-entry");
    common::assert_wire_rejected(&response, "E_TENSOR_TREE");
    assert_eq!(
        response["diagnostics"][0]["span"],
        tree(&mut absent)["span"]
    );
    for field in ["occurrences", "edges", "boundary", "plan"] {
        let mut raw = original.clone();
        tree(&mut raw)["places"][field]
            .as_array_mut()
            .unwrap()
            .pop();
        wire_rejected(raw, "E_PROTOCOL");
        let mut raw = original.clone();
        tree(&mut raw)["places"][field][0]["line"] = json!(0);
        wire_rejected(raw, "E_PROTOCOL");
    }
    let mut raw = original;
    tree(&mut raw)["places"]["steps"] = json!([]);
    wire_rejected(raw, "E_PROTOCOL");
}

/// Version 0.1.3 recorded no places of a tree, and a later version can record
/// others. The revision of an unchanged program stays acceptable (#1187).
#[test]
fn a_saved_revision_does_not_depend_on_the_places_of_a_tree() {
    let s = fixture(REAL, COMPLEX);
    let output = command(&s, "check")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&output);
    let printed: Value = serde_json::from_slice(&output.stdout).unwrap();
    // The proof of a build reads the same revision.
    let proof = command(&s, "check")
        .args([
            "--llvm-proof-input",
            "--target-triple",
            "aarch64-apple-darwin",
            "--data-layout",
            "e-m:o-i64:64-n32:64-S128",
        ])
        .output()
        .unwrap();
    success(&proof);
    let proof: Value = serde_json::from_slice(&proof.stdout).unwrap();
    assert_eq!(proof["revision"], printed);
    let accepts = |revision: &Value| {
        s.write("revision.json", &revision.to_string());
        command(&s, "check")
            .arg("--expect-function-revision")
            .arg(s.0.join("revision.json"))
            .output()
            .unwrap()
    };
    success(&accepts(&printed));
    let mut revision = printed.clone();
    let places = tree(&mut revision["input"])
        .as_object_mut()
        .unwrap()
        .remove("places");
    assert!(places.unwrap().is_object());
    success(&accepts(&revision));
    tree(&mut revision["input"])["places"] = json!("another record");
    success(&accepts(&revision));
    // The graph is not a place.
    tree(&mut revision["input"])["graph"]["boundary"][0]["axis"] = json!(1);
    common::expect_code(&accepts(&revision), "E_FUNCTION_REVISION");
}

/// A tree of the wrong size names the counts (#1188).
#[test]
fn a_tree_of_the_wrong_size_names_the_number_of_its_parts() {
    let rejected = |source: &str, code: &str, expected: &str| {
        let output = command(&fixture(source, COMPLEX), "check")
            .output()
            .unwrap();
        let message = common::expect_code(&output, code);
        assert!(
            message.lines().next().unwrap().ends_with(expected),
            "{message}"
        );
    };
    let edges = "edge ev = (t[1], a[0]); edge ew = (t[2], b[0]);";
    let boundary = "boundary(t[0], a[1], b[1]);";
    for (from, to, expected) in [
        (
            edges,
            "",
            "a tree with 3 occurrences needs 2 edges; found 0",
        ),
        (
            boundary,
            "boundary();",
            "the boundary of a tree has one to three ports; found 0",
        ),
        (
            boundary,
            "boundary(t[0], a[1], b[1], b[1]);",
            "the boundary of a tree has one to three ports; found 4",
        ),
    ] {
        let source = common::checked_replace(REAL, from, to);
        rejected(&source, "E_TENSOR_TREE", expected);
    }
    for (to, expected) in [
        (
            "axes(0,1,1), 1",
            "the grouping names axis 1 twice; a tensor of rank 3 needs each of the axes 0, 1, 2 once",
        ),
        (
            "axes(0,1,2), 3",
            "the split of a tensor of rank 3 must be 1 to 2; found 3",
        ),
        (
            "axes(0,1,2), 0",
            "the split of a tensor of rank 3 must be 1 to 2; found 0",
        ),
    ] {
        let source = REAL.replacen("axes(0,1,2), 1", to, 1);
        rejected(&source, "E_TENSOR", expected);
    }
}

#[test]
fn raw_tree_protocol_rechecks_bounded_graph_and_plan_authority() {
    let original = captured(&fixture(REAL, COMPLEX));
    for extra in ["checked", "proof", "allocation", "flags"] {
        let mut raw = original.clone();
        tree(&mut raw)[extra] = json!(true);
        wire_rejected(raw, "E_PROTOCOL");
    }
    let real_body = original["packages"][0]["modules"]
        .as_array()
        .unwrap()
        .iter()
        .find(|module| module["path"] == json!(["real"]))
        .unwrap()["resource_functions"][0]["body"]
        .as_array()
        .unwrap();
    let mut fill = real_body
        .iter()
        .find(|statement| statement["action"]["op"] == "fill")
        .unwrap()["action"]
        .clone();
    fill["loan"] = json!("output");
    for action in [
        fill,
        json!({"op":"drop","owner":"original"}),
        json!({"op":"copy","source":"input_t","target":"output"}),
    ] {
        let mut raw = original.clone();
        tree(&mut raw)["plan"]
            .as_array_mut()
            .unwrap()
            .insert(0, json!({"kind":"action","action":action}));
        // The places describe the original plan, and their numbers must agree.
        wire_rejected(raw.clone(), "E_PROTOCOL");
        tree(&mut raw).as_object_mut().unwrap().remove("places");
        let response = kernel(raw, "check-entry");
        common::assert_wire_rejected(&response, "E_TENSOR_TREE");
    }
    for field in ["occurrences", "edges", "boundary"] {
        let mut raw = original.clone();
        tree(&mut raw)["graph"][field] = json!([]);
        wire_rejected(raw, "E_PROTOCOL");
    }
    let mut raw = original.clone();
    let step = tree(&mut raw)["plan"][0].clone();
    tree(&mut raw)["plan"] = json!(vec![step; 1025]);
    wire_rejected(raw, "E_PROTOCOL");
    // Each plan is below the per-tree bound, but its steps also consume the
    // global source budget before lowering names or reconstructing the graph.
    let mut raw = original.clone();
    let step = tree(&mut raw)["plan"][0].clone();
    let mut large_tree = tree(&mut raw).clone();
    large_tree["plan"] = json!(vec![step; 1024]);
    large_tree.as_object_mut().unwrap().remove("places");
    let body = raw["packages"][0]["modules"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|module| module["path"] == json!(["real"]))
        .unwrap()["resource_functions"][0]["body"]
        .as_array_mut()
        .unwrap();
    body.extend(vec![large_tree; 4]);
    let response = kernel(raw, "check-entry");
    common::assert_wire_rejected(&response, "E_RESOURCE_LIMIT");
    let mut raw = original.clone();
    tree(&mut raw)["graph"]["edges"][0]["dual"]["axis"] = json!(3);
    wire_rejected(raw, "E_PROTOCOL");
    let mut raw = original.clone();
    tree(&mut raw)["plan"][2]["component"] = json!("forged");
    wire_rejected(raw, "E_TENSOR_TREE");
}

#[test]
#[ignore = "requires explicit pinned OpenBLAS prefix; numerical CI runs this test"]
fn tree_native_executes_multiedge_branching_and_written_operand_order() {
    let options = common::numerical_build_options(None);
    let mut cases = vec![
        (REAL.to_owned(), COMPLEX.to_owned()),
        (
            four_occurrences(REAL, false),
            four_occurrences(COMPLEX, true),
        ),
        (branched(REAL, false), branched(COMPLEX, false)),
        (branched(REAL, true), branched(COMPLEX, true)),
        (repeated_chain(false, 0), repeated_chain(true, 0)),
        (repeated_chain(false, 2), repeated_chain(true, 2)),
        (repeated_chain(false, 3), repeated_chain(true, 3)),
    ];
    cases.push((balanced_chain(false), balanced_chain(true)));
    for tensor_axis in 0..3 {
        for matrix_axis in 0..2 {
            for tensor_left in [false, true] {
                cases.push((
                    oriented_pair(false, tensor_axis, matrix_axis, tensor_left, [2, 3, 4]),
                    oriented_pair(true, tensor_axis, matrix_axis, tensor_left, [2, 3, 4]),
                ));
            }
        }
    }
    for dims in [[0, 3, 4], [2, 0, 4], [2, 3, 0]] {
        cases.push((
            oriented_pair(false, 1, 0, true, dims),
            oriented_pair(true, 1, 0, true, dims),
        ));
    }
    for condition in [false, true] {
        cases.push((
            with_cache(REAL, false, condition, false),
            with_cache(COMPLEX, true, condition, false),
        ));
    }
    for (real, complex) in cases {
        let s = fixture(&real, &complex);
        success(&command(&s, "check").output().unwrap());
        let mut build = command(&s, "build");
        build.args(["-o", "program"]).args(&options);
        success(&build.output().unwrap());
        let result = Command::new(s.0.join("program")).output().unwrap();
        // The example's entry point returns 0 (#836).
        assert_eq!(common::ran(&result), common::exits(0));
    }
}

#[test]
fn the_physical_tree_binds_its_graph_ports_and_every_ordered_plan_step() {
    let package = fixture(REAL, COMPLEX);
    let wire = package.captured("Vastitas.toml", common::CURRENT_PROTOCOL);
    let genuine = kernel(&wire, "check");
    assert_eq!(genuine["ok"], true, "{genuine}");
    common::assert_stale_module_rejected(
        &wire,
        "/src/real/mod.vast",
        &[
            ("occurrence a = right_a", "occurrence a = right_b"),
            ("edge ev = (t[1], a[0])", "edge ev = (t[2], a[0])"),
            ("boundary(t[0], a[1], b[1])", "boundary(t[0], b[1], a[1])"),
            (
                "write(scratch, layout(8, 8, 3, 9",
                "write(scratch, layout(8, 8, 3, 8",
            ),
            (
                "view3(packed_write, bu, bvd, bwd",
                "view3(packed_write, bu, bwd, bvd",
            ),
            ("regroup(t, first_pack)", "regroup(a, first_pack)"),
            ("release(packed_write)", "release(packed_wrong)"),
            ("rebind(t, first_read)", "rebind(b, first_read)"),
            ("join done = (ew, ta, b, c)", "join done = (ev, ta, b, c)"),
        ],
    );
    let split = REAL.replace(
        "boundary(t[0], a[1], b[1]);",
        "boundary(t[0],); boundary(); boundary(a[1], b[1]);",
    );
    assert_ne!(split, REAL);
    package.write("src/real/mod.vast", &split);
    let equivalent = kernel(
        package.captured("Vastitas.toml", common::CURRENT_PROTOCOL),
        "check",
    );
    assert_eq!(equivalent["ok"], true, "{equivalent}");
}
