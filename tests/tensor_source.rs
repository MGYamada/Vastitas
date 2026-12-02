mod common;
use common::{Scratch, assert_rejected, kernel, success};
use serde_json::{Value, json};
use std::process::Command;
use vastitas::storage::Scalar;

const REAL: &str = include_str!("../examples/packages/numerical/tensor-packing/src/real/mod.vast");
const COMPLEX: &str =
    include_str!("../examples/packages/numerical/tensor-packing/src/complex/mod.vast");

fn fixture(real: &str, complex: &str) -> Scratch {
    common::example_package(
        "tensor packing",
        "examples/packages/numerical/tensor-packing",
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
fn operation<'a>(raw: &'a mut Value, name: &str) -> &'a mut Value {
    &mut raw["packages"][0]["modules"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|module| module["path"] == json!(["real"]))
        .unwrap()["resource_functions"][0]["body"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|statement| statement["operation"]["name"] == name)
        .unwrap()["operation"]
}
#[track_caller]
fn rejection(source: &str, code: &str) {
    let result = command(&fixture(source, COMPLEX), "check")
        .output()
        .unwrap();
    assert!(
        !result.status.success(),
        "accepted invalid tensor source: {source}"
    );
    common::expect_code(&result, code);
}
fn branched(source: &str, condition: bool) -> String {
    source.replace("    pack3(t, destination);", &format!("    if {condition} {{ pack3(t, destination); }} else {{ pack3(t, destination); }}"))
        .replace("    contract3(packed, b, c, NativeFast);", &format!("    if {condition} {{ contract3(packed, b, c, NativeFast); }} else {{ contract3(packed, b, c, NativeFast); }}"))
}

fn through_calls(source: &str, complex: bool) -> String {
    let profile = if complex {
        "ComplexSmooth"
    } else {
        "RealSmooth"
    };
    let scalar = if complex { "F64<CC>" } else { "F64<RR>" };
    let pack_header = format!(
        "u: Space<super::profiles::{profile}, 2>, bu: Basis<u>, v: Space<super::profiles::{profile}, 3>, bv: Basis<v>, vd: DualSpace<v>, bvd: DerivedBasis<bv, vd>, w: Space<super::profiles::{profile}, 2>, bw: Basis<w>, source: Read<{scalar}, 2, 6>, destination: Write<{scalar}, 4, 3> initializes"
    );
    let product_header = format!(
        "u: Space<super::profiles::{profile}, 2>, bu: Basis<u>, v: Space<super::profiles::{profile}, 3>, bv: Basis<v>, vd: DualSpace<v>, bvd: DerivedBasis<bv, vd>, w: Space<super::profiles::{profile}, 2>, bw: Basis<w>, x: Space<super::profiles::{profile}, 2>, bx: Basis<x>, xd: DualSpace<x>, bxd: DerivedBasis<bx, xd>, source: Read<{scalar}, 4, 3>, right: Read<{scalar}, 3, 2>, destination: Write<{scalar}, 4, 2> initializes"
    );
    let source = source.replace("pack3(t, destination);", "call pack_forward(u, bu, v, bv, vd, bvd, w, bw, input_t, packing) -> ();")
        .replace("contract3(packed, b, c, NativeFast);", "call contract_into(u, bu, v, bv, vd, bvd, w, bw, x, bx, xd, bxd, packed_read, input_b, output) -> ();");
    format!("{source}
      resource fn pack_forward({pack_header}) -> Unit {{
        call pack_into(u, bu, v, bv, vd, bvd, w, bw, source, destination) -> (); value {{ () }}
      }}
      resource fn pack_into({pack_header}) -> Unit {{
        tensor t = view3(source, bu, bvd, bw, axes(0,1,2), 1);
        tensor p = view3(destination, bu, bvd, bw, axes(0,2,1), 2); pack3(t, p); value {{ () }}
      }}
      resource fn contract_into({product_header}) -> Unit {{
        tensor t = view3(source, bu, bvd, bw, axes(0,2,1), 2);
        tensor b = view2(right, bv, bxd); tensor c = view3(destination, bu, bw, bxd, axes(0,1,2), 2);
        contract3(t, b, c, NativeFast); value {{ () }}
      }}")
}

// The actual contracted space/basis and B's backing bytes come from an opened
// rank-two map package. Its dual is also used as T's contracted axis.
fn through_owned_package(source: &str, complex: bool, condition: bool) -> String {
    let profile = if complex {
        "ComplexSmooth"
    } else {
        "RealSmooth"
    };
    let scalar = if complex { "F64<CC>" } else { "F64<RR>" };
    let width = if complex { 16 } else { 8 };
    let initialize_start = source.find("    borrow init_b = write(right,").unwrap();
    let initialize_end =
        source.find("    release(init_b);\n").unwrap() + "    release(init_b);\n".len();
    let initialize = &source[initialize_start..initialize_end];
    let source = source
        .replace(initialize, "")
        .replace(&format!("allocate right: {scalar}[10];"), "")
        .replace(
            &format!("space v = linear(super::profiles::{profile}, 3); basis bv = basis(v);"),
            "",
        )
        .replace(
            "basis bx = basis(x);",
            "basis bx = basis(x);
    call create_right(x, bx) -> (closed);
    unpack closed as (v, bv, right);",
        )
        .replace(
            &format!("read(right, layout({width}, 3, 2, 4, false))"),
            "read(right)",
        );
    let header = "pub resource fn product() -> Unit {";
    let (_, body) = source.split_once(header).unwrap();
    let (body, _) = body.rsplit_once("    value { () }").unwrap();
    format!(
        "{header}
      if {condition} {{ {body} }} else {{ {body} }}
      value {{ () }}
    }}
    resource fn create_right(x: Space<super::profiles::{profile}, 2>, bx: Basis<x>)
      returns (boxed: OwnedMapTo<bx, 3>) -> Unit {{
      space hidden = linear(super::profiles::{profile}, 3); basis hidden_basis = basis(hidden);
      allocate buffer: {scalar}[10];
      {}
      map matrix = owned(buffer, layout({width}, 3, 2, 4, false), bx, hidden_basis);
      map boxed = pack(matrix);
      value {{ () }}
    }}",
        initialize.replace("right", "buffer")
    )
}

#[test]
fn generative_package_targets_supply_actual_contracted_axes_in_both_branches() {
    for condition in [false, true] {
        let real = through_owned_package(REAL, false, condition);
        let complex = through_owned_package(COMPLEX, true, condition);
        let s = fixture(&real, &complex);
        success(&command(&s, "check").output().unwrap());
        let emission = kernel(captured(&s), "emit");
        assert_eq!(emission["ok"], true, "{emission}");
        let native = emission["lean_source"].as_str().unwrap();
        // Both branches are checked/lowered; package transfer adds no storage.
        assert_eq!(native.matches("pack3 arena").count(), 4);
        assert_eq!(native.matches("VastitasGemmNative.gemm arena").count(), 4);
        assert_eq!(native.matches("allocate arena").count(), 16);
        assert!(!native.contains("copy arena"));
        for (bad, code) in [
            (real.replace("unpack closed as (v, bv, right);",
                "borrow illicit = read(closed, layout(8, 3, 2, 4, false)); release(illicit); unpack closed as (v, bv, right);"),
                "E_NUMERICAL_PACKAGE"),
            (real.replace("unpack closed as (v, bv, right);",
                "unpack closed as (v, bv, right); call create_right(x, bx) -> (other); unpack other as (other_v, other_bv, other_right); drop(other_right);")
                .replace("view2(input_b, bv, bxd)", "view2(input_b, other_bv, bxd)"),
                "E_TENSOR"),
        ] {
            let output = command(&fixture(&bad, &complex), "check").output().unwrap();
            assert!(!output.status.success(), "invalid package/tensor combination accepted");
            common::expect_code(&output, code);
        }
    }
}

#[test]
fn tensor_source_checks_real_axes_explicit_packing_and_ordered_boundaries() {
    let s = fixture(REAL, COMPLEX);
    success(&command(&s, "check").output().unwrap());
    let emission = kernel(captured(&s), "emit");
    assert_eq!(emission["ok"], true, "{emission}");
    let native = emission["lean_source"].as_str().unwrap();
    assert_eq!(native.matches("pack3 arena").count(), 2);
    assert_eq!(native.matches("VastitasGemmNative.gemm arena").count(), 2);
    assert_eq!(native.matches("allocate arena").count(), 8);
    assert!(!native.contains("copy arena"));
    success(
        &command(
            &fixture(&through_calls(REAL, false), &through_calls(COMPLEX, true)),
            "check",
        )
        .output()
        .unwrap(),
    );
    for condition in [false, true] {
        success(
            &command(
                &fixture(&branched(REAL, condition), &branched(COMPLEX, condition)),
                "check",
            )
            .output()
            .unwrap(),
        );
    }
    rejection(
        &REAL
            .replace(
                "basis bv = basis(v);",
                "basis bv = basis(v); basis other = basis(v);",
            )
            .replace("view2(input_b, bv, bxd)", "view2(input_b, other, bxd)"),
        "E_TENSOR",
    );
    let already_grouped = |scalar| {
        constant_source(scalar, [2, 3, 2, 2]).replace(
            "pack3(t, p);",
            if scalar == Scalar::ComplexF64 {
                "fill(packing, complex_bits(0, 4607182418800017408));"
            } else {
                "fill(packing, f64_bits(4607182418800017408));"
            },
        )
    };
    let grouped = fixture(
        &already_grouped(Scalar::F64),
        &already_grouped(Scalar::ComplexF64),
    );
    let emission = kernel(captured(&grouped), "emit");
    assert_eq!(emission["ok"], true, "{emission}");
    assert!(
        !emission["lean_source"]
            .as_str()
            .unwrap()
            .contains("pack3 arena")
    );
    for (old, new, code) in [
        (
            "view3(output, bu, bw, bxd",
            "view3(output, bw, bu, bxd",
            "E_TENSOR",
        ),
        (
            "view3(input_t, bu, bvd, bw",
            "view3(input_t, bu, bv, bw",
            "E_TENSOR",
        ),
        (
            "space vd = dual(v);",
            "involution sigma = canonical(v); space vd = conjugate(v, sigma);",
            "E_TENSOR",
        ),
        ("axes(0, 2, 1), 2", "axes(0, 0, 1), 2", "E_TENSOR"),
        ("pack3(t, destination);", "", "E_RESOURCE_INIT"),
        ("release(packing);", "", "E_RESOURCE_ALIAS"),
        (
            "pack3(t, destination);",
            "release(input_t); pack3(t, destination);",
            "E_TENSOR",
        ),
        (
            "contract3(packed, b, c, NativeFast);",
            "contract3(t, b, c, NativeFast);",
            "E_TENSOR",
        ),
        (
            "write(scratch, layout(8, 4, 3, 5, false))",
            "write(original, layout(8, 4, 3, 5, false))",
            "E_RESOURCE_ALIAS",
        ),
    ] {
        assert!(REAL.contains(old), "ineffective mutation: {old}");
        rejection(&REAL.replace(old, new), code);
    }
}

/// `path:line:column` of the first occurrence of `marker` in the real module.
fn real_location(source: &str, marker: &str) -> String {
    let before = &source[..source.find(marker).expect("marker")];
    let line = before.matches('\n').count() + 1;
    let column = before.rsplit('\n').next().unwrap().chars().count() + 1;
    format!("src/real/mod.vast:{line}:{column}")
}

#[test]
fn grouping_axis_bound_is_reported_at_the_tensor() {
    // The kernel's decoder admits the axis numbers 0, 1 and 2 in a grouping,
    // for `view2` too. A larger number used to fail wire decoding with
    // `E_PROTOCOL` at the manifest (#704).
    const VIEW3: &str = "tensor t = view3(input_t, bu, bvd, bw, axes(0, 1, 2), 1);";
    const VIEW2: &str = "tensor b = view2(input_b, bv, bxd);";
    for (from, to, axis) in [
        (
            VIEW3,
            "tensor t = view3(input_t, bu, bvd, bw, axes(0, 1, 3), 1);",
            "3",
        ),
        (
            VIEW3,
            "tensor t = view3(input_t, bu, bvd, bw, axes(3, 1, 2), 1);",
            "3",
        ),
        (
            VIEW3,
            "tensor t = view3(input_t, bu, bvd, bw, axes(0, 1, 18446744073709551615), 1);",
            "18446744073709551615",
        ),
        (
            VIEW2,
            "tensor b = view2(input_b, bv, bxd, axes(0, 3), 1);",
            "3",
        ),
    ] {
        let source = common::checked_replace(REAL, from, to);
        let output = command(&fixture(&source, COMPLEX), "check")
            .output()
            .unwrap();
        let stderr = common::expect_code(&output, "E_TENSOR");
        assert!(
            stderr.lines().next().unwrap().contains(&format!(
                "{}: E_TENSOR: grouping names axis {axis}; a tensor has at most three axes, numbered from 0",
                real_location(&source, to)
            )),
            "{stderr}"
        );
        assert!(!stderr.contains("E_PROTOCOL"), "{stderr}");
    }
    // Axis 2 is the largest that the decoder admits. The kernel accepts it in
    // a permutation of three axes and reports it at the statement of a tensor
    // with two axes.
    let explicit = "tensor b = view2(input_b, bv, bxd, axes(0, 1), 1);";
    let source = common::checked_replace(REAL, VIEW2, explicit);
    success(
        &command(&fixture(&source, COMPLEX), "check")
            .output()
            .unwrap(),
    );
    let outside = "tensor b = view2(input_b, bv, bxd, axes(0, 2), 1);";
    let source = common::checked_replace(REAL, VIEW2, outside);
    let output = command(&fixture(&source, COMPLEX), "check")
        .output()
        .unwrap();
    let stderr = common::expect_code(&output, "E_TENSOR");
    assert!(
        stderr.lines().next().unwrap().contains(&format!(
            "{}: E_TENSOR: invalid tensor axes, profile or grouping permutation",
            real_location(&source, outside)
        )),
        "{stderr}"
    );
}

#[test]
fn rank_one_tensor_uses_the_same_named_basis_and_live_column_as_a_vector() {
    fn column(profile: &str, scalar: &str, literal: &str) -> String {
        format!(
            "pub resource fn product() -> Unit {{
            space v = linear(super::profiles::{profile}, 2); basis b = basis(v);
            allocate data: {scalar}[2];
            borrow w = write(data, layout(0,2,1,2,false)); fill(w,{literal}); release(w);
            borrow r = read(data, layout(0,2,1,2,false));
            tensor t = view1(r,b); vector x = view(r,b);
            expect(r,1,0,{literal}); release(r); drop(data); value {{ () }}
        }}"
        )
    }
    let real = column("RealSmooth", "F32<RR>", "f32_bits(2147483648)");
    let complex = column("ComplexSmooth", "F32<CC>", "complex32_bits(1,2143289345)");
    let s = fixture(&real, &complex);
    assert_eq!(s.check_build_and_run("Vastitas.toml"), common::exits(0));
    let raw = captured(&s);
    for (field, forged) in [
        ("order", json!([1])),
        ("split", json!(0)),
        ("split", json!(2)),
    ] {
        let mut changed = raw.clone();
        operation(&mut changed, "t")["grouping"][field] = forged;
        for mode in ["check", "emit"] {
            common::assert_wire_rejected(&kernel(&changed, mode), "E_TENSOR");
        }
    }
    for (from, to) in [
        (
            "read(data, layout(0,2,1,2,false))",
            "read(data, layout(0,1,2,1,false))",
        ),
        ("view1(r,b)", "view1(r,v)"),
        (
            "tensor t = view1(r,b);",
            "release(r); tensor t = view1(r,b);",
        ),
    ] {
        s.write("src/real/mod.vast", &real.replace(from, to));
        common::expect_code(&command(&s, "check").output().unwrap(), "E_TENSOR");
    }
}

#[test]
fn tensor_wire_rejects_forged_axes_groupings_and_authority() {
    let raw = captured(&fixture(REAL, COMPLEX));
    for (field, forged) in [
        ("checked", json!(true)),
        ("allocation", json!(0)),
        ("conjugate", json!(true)),
    ] {
        let mut changed = raw.clone();
        operation(&mut changed, "t")[field] = forged;
        assert_rejected(changed, "E_PROTOCOL");
    }
    for (field, forged) in [
        ("order", json!([0, 0, 2])),
        ("split", json!(0)),
        ("split", json!(3)),
    ] {
        let mut changed = raw.clone();
        operation(&mut changed, "t")["grouping"][field] = forged;
        assert_rejected(changed, "E_TENSOR");
    }
    let mut changed = raw.clone();
    operation(&mut changed, "c")["axes"] = json!(["bw", "bu", "bxd"]);
    assert_rejected(changed, "E_TENSOR");
    let mut changed = raw.clone();
    operation(&mut changed, "t")["grouping"]["order"] = json!([0, 1, 2, 3]);
    assert_rejected(changed, "E_PROTOCOL");
    // The frontend sends no axis number above 2; the decoder still refuses one.
    for (tensor, order) in [("t", json!([0, 1, 3])), ("b", json!([0, 3]))] {
        let mut changed = raw.clone();
        operation(&mut changed, tensor)["grouping"]["order"] = order;
        let response = assert_rejected(changed, "E_PROTOCOL");
        assert!(
            response["diagnostics"][0]["message"]
                .as_str()
                .unwrap()
                .contains("tensor grouping axis exceeds rank bound"),
            "{response}"
        );
    }
}

#[test]
fn unused_tensors_are_audited_and_do_not_require_numerical_runtime() {
    let s = fixture(REAL, COMPLEX);
    s.write(
        "src/main.vast",
        "mod profiles; mod real; mod complex; fn main() -> Int { 42 }",
    );
    let emission = kernel(captured(&s), "emit");
    assert_eq!(emission["ok"], true, "{emission}");
    assert_eq!(emission["numerical_runtime"], false);
    success(
        &command(&s, "build")
            .args(["-o", "ordinary"])
            .output()
            .unwrap(),
    );
    let run = Command::new(s.0.join("ordinary")).output().unwrap();
    assert_eq!(common::ran(&run), common::exits(42));
    s.write(
        "src/real/mod.vast",
        &REAL.replace("view3(output, bu, bw, bxd", "view3(output, bw, bu, bxd"),
    );
    assert!(!command(&s, "check").output().unwrap().status.success());
}

fn constant_source(representation: Scalar, [i, k, j, n]: [usize; 4]) -> String {
    let negative_sum = if k == 0 { "0".into() } else { format!("-{k}") };
    let (profile, scalar, width, input, output) = match representation {
        Scalar::F32 => ("RealSmooth", "F32<RR>", 4, "f32(1)", format!("f32({k})")),
        Scalar::F64 => ("RealSmooth", "F64<RR>", 8, "f64(1)", format!("f64({k})")),
        Scalar::ComplexF32 => (
            "ComplexSmooth",
            "F32<CC>",
            8,
            "complex32(0,1)",
            format!("complex32({negative_sum},0)"),
        ),
        Scalar::ComplexF64 => (
            "ComplexSmooth",
            "F64<CC>",
            16,
            "complex(0,1)",
            format!("complex({negative_sum},0)"),
        ),
    };
    let mut source = format!("pub resource fn product() -> Unit {{
      space u = linear(super::profiles::{profile}, {i}); basis bu = basis(u);
      space v = linear(super::profiles::{profile}, {k}); basis bv = basis(v);
      space w = linear(super::profiles::{profile}, {j}); basis bw = basis(w);
      space x = linear(super::profiles::{profile}, {n}); basis bx = basis(x);
      space vd = dual(v); basis bvd = derived(bv, vd); space xd = dual(x); basis bxd = derived(bx, xd);");
    for (name, rows, columns) in [
        ("original", i, k * j),
        ("right", k, n),
        ("scratch", i * j, k),
        ("result", i * j, n),
    ] {
        source.push_str(&format!(
            "allocate {name}: {scalar}[{}];",
            2 + (rows + 1) * columns
        ));
    }
    for (name, owner, rows, columns) in [("t", "original", i, k * j), ("b", "right", k, n)] {
        source.push_str(&format!("borrow init_{name} = write({owner}, layout({}, {rows}, {columns}, {}, false)); fill(init_{name}, {input}); release(init_{name}); borrow read_{name} = read({owner}, layout({}, {rows}, {columns}, {}, false));", 2*width, rows+1, 2*width, rows+1));
    }
    source.push_str(&format!("tensor t = view3(read_t, bu, bvd, bw, axes(0,1,2), 1); tensor b = view2(read_b, bv, bxd);
      borrow packing = write(scratch, layout({}, {}, {k}, {}, false));
      tensor p = view3(packing, bu, bvd, bw, axes(0,2,1), 2); pack3(t, p); release(packing);
      borrow packed_read = read(scratch, layout({}, {}, {k}, {}, false));
      tensor packed = view3(packed_read, bu, bvd, bw, axes(0,2,1), 2);
      borrow output = write(result, layout({}, {}, {n}, {}, false));
      tensor c = view3(output, bu, bw, bxd, axes(0,1,2), 2); contract3(packed, b, c, NativeFast); release(output);
      borrow checked = read(result, layout({}, {}, {n}, {}, false));", 2*width,i*j,i*j+1,2*width,i*j,i*j+1,2*width,i*j,i*j+1,2*width,i*j,i*j+1));
    for column in 0..n {
        for row in 0..i * j {
            source.push_str(&format!("expect(checked, {row}, {column}, {output});"));
        }
    }
    source.push_str("release(checked); release(packed_read); release(read_b); release(read_t); drop(result); drop(scratch); drop(right); drop(original); value { () } }");
    source
}

fn cached_product(representation: Scalar) -> String {
    let source = constant_source(representation, [2, 3, 2, 2]);
    let source = common::checked_replace(&source, "pack3(t, p);", "cache saved = pack3(t, p);");
    common::checked_replace(
        &source,
        "contract3(packed, b, c, NativeFast);",
        "contract3_cached(saved, packed, b, c, NativeFast); contract3_cached(saved, packed, b, c, NativeFast);",
    )
}

#[test]
fn cached_tensor_operands_keep_their_coefficient_and_component_width() {
    for (real, complex) in [
        (Scalar::F32, Scalar::ComplexF32),
        (Scalar::F64, Scalar::ComplexF64),
    ] {
        let s = fixture(&cached_product(real), &cached_product(complex));
        success(&command(&s, "check").output().unwrap());
    }
    let real32 = cached_product(Scalar::F32);
    rejection(
        &common::checked_replace(&real32, "scratch: F32<RR>", "scratch: F64<RR>"),
        "E_RESOURCE_PACK",
    );
    let right64 = common::checked_replace(&real32, "right: F32<RR>", "right: F64<RR>");
    let right64 = common::checked_replace(&right64, "fill(init_b, f32(1))", "fill(init_b, f64(1))");
    rejection(&right64, "E_RESOURCE_GEMM");
    let real64 = cached_product(Scalar::F64);
    rejection(
        &common::checked_replace(&real64, "scratch: F64<RR>", "scratch: F32<CC>"),
        "E_TENSOR",
    );
}

#[test]
#[ignore = "requires explicit pinned OpenBLAS prefix; numerical CI runs this test"]
fn tensor_native_executes_rank_three_permutation_bilinear_products_and_empty_axes() {
    let options = common::numerical_build_options(None);
    let mut cases = vec![
        (REAL.to_owned(), COMPLEX.to_owned()),
        (
            cached_product(Scalar::F32),
            cached_product(Scalar::ComplexF32),
        ),
        (
            common::binary32_fixture(&through_calls(REAL, false)).replace("layout(8,", "layout(4,"),
            common::binary32_fixture(&through_calls(COMPLEX, true))
                .replace("layout(16,", "layout(8,"),
        ),
        (through_calls(REAL, false), through_calls(COMPLEX, true)),
    ];
    cases.push((
        constant_source(Scalar::F64, [2, 3, 2, 2]).replace(
            "pack3(t, p);",
            "fill(packing, f64_bits(4607182418800017408));",
        ),
        constant_source(Scalar::ComplexF64, [2, 3, 2, 2]).replace(
            "pack3(t, p);",
            "fill(packing, complex_bits(0, 4607182418800017408));",
        ),
    ));
    for condition in [false, true] {
        cases.push((branched(REAL, condition), branched(COMPLEX, condition)));
        cases.push((
            through_owned_package(REAL, false, condition),
            through_owned_package(COMPLEX, true, condition),
        ));
    }
    for dimensions in [
        [2, 3, 2, 2],
        [0, 3, 2, 2],
        [2, 0, 2, 2],
        [2, 3, 0, 2],
        [2, 3, 2, 0],
        [1, 1, 1, 1],
    ] {
        cases.push((
            constant_source(Scalar::F64, dimensions),
            constant_source(Scalar::ComplexF64, dimensions),
        ));
    }
    for (real, complex) in cases {
        let s = fixture(&real, &complex);
        success(&command(&s, "check").output().unwrap());
        let mut build = command(&s, "build");
        build.args(["-o", "program"]).args(&options);
        success(&build.output().unwrap());
        let run = Command::new(s.0.join("program")).output().unwrap();
        // The example's entry point returns 0 (#836).
        assert_eq!(common::ran(&run), common::exits(0));
    }
}

#[test]
fn tensor_axes_groupings_and_contraction_operands_replay_the_written_view() {
    let wire = captured(&fixture(REAL, COMPLEX));
    assert_eq!(kernel(&wire, "check")["ok"], true);
    common::assert_stale_module_rejected(
        &wire,
        "/src/real/mod.vast",
        &[
            ("input_t, bu, bvd, bw", "input_t, bw, bvd, bu"),
            ("axes(0, 2, 1), 2", "axes(0, 1, 2), 2"),
            ("axes(0, 2, 1), 2", "axes(0, 2, 1), 1"),
            ("pack3(t, destination)", "pack3(t, destinatioo)"),
            ("contract3(packed, b, c", "contract3(packed, c, b"),
        ],
    );
    let source = REAL.replace(
        "view2(input_b, bv, bxd)",
        "view2(input_b, bv, bxd, axes(00, 1,), 01)",
    );
    assert_ne!(source, REAL);
    let expanded = kernel(captured(&fixture(&source, COMPLEX)), "check");
    assert_eq!(expanded["ok"], true, "{expanded}");
}
