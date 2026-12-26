mod common;
use common::{Scratch, adjoint_only, assert_rejected, success};
use serde_json::{Value, json};
use std::process::Command;

const REAL: &str =
    include_str!("../examples/packages/numerical/diagonal-metrics/src/real/mod.vast");
const COMPLEX: &str =
    include_str!("../examples/packages/numerical/diagonal-metrics/src/complex/mod.vast");

fn fixture(real: &str, complex: &str) -> Scratch {
    common::example_package(
        "diagonal metrics",
        "examples/packages/numerical/diagonal-metrics",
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
fn rejection(source: &str, code: &str) {
    let output = command(&fixture(source, COMPLEX), "check")
        .output()
        .unwrap();
    assert!(
        !output.status.success(),
        "accepted invalid diagonal operation"
    );
    common::expect_code(&output, code);
}
fn branched(source: &str) -> String {
    let body = source
        .strip_prefix("pub resource fn exercise() -> Unit {\n")
        .unwrap()
        .strip_suffix("    value { () }\n}\n")
        .unwrap();
    format!(
        "pub resource fn exercise() -> Unit {{ if false {{ {body} }} else {{ {body} }} value {{ () }} }}"
    )
}
fn empty(complex: bool, scale: &str) -> String {
    let scalar = if complex { "F64<CC>" } else { "F64<RR>" };
    let profile = if complex {
        "ComplexSmooth"
    } else {
        "RealSmooth"
    };
    let literal = if complex {
        "complex_bits(0,0)"
    } else {
        "f64_bits(0)"
    };
    format!("pub resource fn exercise() -> Unit {{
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
        drop(input); drop(output); drop(scratch_owner); drop(scalar_result); value {{ () }} }}")
}

fn f32_pairing(complex: bool) -> String {
    let (profile, scalar, x, y, expected) = if complex {
        (
            "ComplexSmooth",
            "F32<CC>",
            "complex32(1,2)",
            "complex32(3,4)",
            "complex32(33,-6)",
        )
    } else {
        ("RealSmooth", "F32<RR>", "f32(1)", "f32(3)", "f32(9)")
    };
    format!("pub resource fn exercise() -> Unit {{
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
        drop(a); drop(b); drop(tmp); drop(result); value {{ () }} }}")
}

fn boundary(complex: bool, scale: &str) -> String {
    let (scalar, input, expected) = if complex {
        (
            "F64<CC>",
            "complex_bits(4607182418800017408,4607182418800017408)",
            "complex_bits(4607182418800017408,13830554455654793216)",
        )
    } else {
        (
            "F64<RR>",
            "f64_bits(4607182418800017408)",
            "f64_bits(4607182418800017408)",
        )
    };
    adjoint_program(complex, scale, scalar, input, expected)
}

fn adjoint_program(
    complex: bool,
    scale: &str,
    scalar: &str,
    input: &str,
    expected: &str,
) -> String {
    let profile = if complex {
        "ComplexSmooth"
    } else {
        "RealSmooth"
    };
    format!("pub resource fn exercise() -> Unit {{
      space v = linear(super::profiles::{profile},1); basis b = basis(v);
      involution sigma = canonical(v); metric h = scaled_identity(b,sigma,{scale});
      allocate a: {scalar}[1]; allocate out: {scalar}[1];
      borrow init = write(a,layout(0,1,1,1,false)); fill(init,{input}); release(init);
      borrow r = read(a,layout(0,1,1,1,false)); borrow w = write(out,layout(0,1,1,1,false));
      map input = view(r,b,b); map output = view(w,b,b); adjoint_into(input,output,h,h,NativeFast);
      release(r); release(w); borrow verify = read(out,layout(0,1,1,1,false)); expect(verify,0,0,{expected});
      release(verify); drop(a); drop(out); value {{ () }} }}")
}

// Rounding the product at binary32 gives 16,777,214 after division by five.
// Widening the product, or cancelling the equal weights, gives 16,777,215.
fn single_adjoint(complex: bool, scale: &str) -> String {
    let re = 16_777_215_f32.to_bits();
    let result = if scale == "5" {
        16_777_214_f32
    } else {
        16_777_215_f32
    };
    let (scalar, input, expected) = if complex {
        (
            "F32<CC>",
            format!("complex32_bits({re},{re})"),
            format!(
                "complex32_bits({},{})",
                result.to_bits(),
                (-result).to_bits()
            ),
        )
    } else {
        (
            "F32<RR>",
            format!("f32_bits({re})"),
            format!("f32_bits({})", result.to_bits()),
        )
    };
    adjoint_program(complex, scale, scalar, &input, &expected)
}

#[test]
fn diagonal_metrics_check_actual_real_complex_operations_and_branches() {
    for (real, complex, repeats) in [
        (REAL.to_owned(), COMPLEX.to_owned(), 1),
        (branched(REAL), branched(COMPLEX), 2),
    ] {
        let s = fixture(&real, &complex);
        success(&command(&s, "check").output().unwrap());
        let emitted = common::renderer_model(captured(&s));
        assert_eq!(emitted["ok"], true, "{emitted}");
        let source = emitted["lean_source"].as_str().unwrap();
        assert_eq!(
            source
                .matches("VastitasStorageNative.diagonalAdjoint arena")
                .count(),
            2 * repeats
        );
        assert_eq!(
            source
                .matches("VastitasGemmNative.diagonalPair arena")
                .count(),
            4 * repeats
        );
        assert!(!source.contains("VastitasStorageNative.diagonalScale arena"));
        assert!(!source.contains("copy arena") && !source.contains("pack3 arena"));
    }
    for scale in ["0", "9007199254740993"] {
        success(
            &command(&fixture(&empty(false, scale), &empty(true, scale)), "check")
                .output()
                .unwrap(),
        );
    }
    let helper = REAL.replace(
        "adjoint_into(input,output,hv,hw,NativeFast);",
        "call materialize(v,w,bv,bw,sigma,hv,hw,input,output) -> ();",
    ) + "\nresource fn materialize(v: Space<super::profiles::RealSmooth,2>,w: Space<super::profiles::RealSmooth,3>,bv: Basis<v>,bw: Basis<w>,sigma: Involution<v>,hv: Metric<bv,sigma>,hw: Metric<bw,sigma>,a: ReadMap<bv,bw>,out: WriteMap<bw,bv> initializes) -> Unit { adjoint_into(a,out,hv,hw,NativeFast); value { () } }";
    success(
        &command(&fixture(&helper, COMPLEX), "check")
            .output()
            .unwrap(),
    );
    let pair_helper = REAL.replace(
        "hermitian_diagonal(xc,vy,result0,hv,scratch(scratch_owner,layout(8,2,1,3,false)),overwrite,NativeFast);",
        "call pair_into(v,bv,sigma,hv,vc,bvc,xc,vy,result0,scratch_owner) -> (scratch0);",
    ).replace(
        "hermitian_diagonal(xc,vy,result1,hv,scratch(scratch_owner,layout(8,2,1,3,false)),overwrite,NativeFast);",
        "call pair_into(v,bv,sigma,hv,vc,bvc,xc,vy,result1,scratch0) -> (scratch1);",
    ).replace("drop(scratch_owner)","drop(scratch1)")
    + "\nresource fn pair_into(v: Space<super::profiles::RealSmooth,2>,bv: Basis<v>,sigma: Involution<v>,h: Metric<bv,sigma>,vc: ConjugateSpace<v,sigma>,bvc: DerivedBasis<bv,vc>,x: ReadVector<bvc>,y: ReadVector<bv>,out: Write<F64<RR>,1,1> initializes,s: Owned<F64<RR>,3>) returns (s: Owned<F64<RR>,3>) -> Unit { hermitian_diagonal(x,y,out,h,scratch(s,layout(8,2,1,3,false)),overwrite,NativeFast); value { () } }";
    success(
        &command(&fixture(&pair_helper, COMPLEX), "check")
            .output()
            .unwrap(),
    );
}

fn with_tree(source: &str, tree: &str) -> String {
    let source = source.replace(
        "pub resource fn exercise() -> Unit {\n",
        "pub resource fn exercise() -> Unit {\n    call product() -> ();\n",
    );
    branched(&source) + tree
}

fn with_runtime_tree(source: &str, tree: &str, flag: bool) -> String {
    let branch = format!(
        "let seed: Bool = value {{ {flag} }}; \
         let selected: Bool = call scalar_decision(seed) -> (); if selected"
    );
    format!(
        "{}\nresource fn scalar_decision(flag: Bool) -> Bool {{ value {{ flag }} }}\n",
        with_tree(source, tree).replacen("if false", &branch, 1)
    )
}

#[test]
fn diagonal_metrics_and_trees_keep_actual_receipts_in_both_branches() {
    for flag in [false, true] {
        let real = with_runtime_tree(
            REAL,
            include_str!("../examples/packages/numerical/contraction-tree/src/real/mod.vast"),
            flag,
        );
        let complex = with_runtime_tree(
            COMPLEX,
            include_str!("../examples/packages/numerical/contraction-tree/src/complex/mod.vast"),
            flag,
        );
        let s = fixture(&real, &complex);
        success(&command(&s, "check").output().unwrap());
        let emitted = common::renderer_model(captured(&s));
        assert_eq!(emitted["ok"], true, "{emitted}");
        let code = emitted["lean_source"].as_str().unwrap();
        assert_eq!(
            code.matches("VastitasStorageNative.diagonalAdjoint arena")
                .count(),
            4
        );
        assert_eq!(
            code.matches("VastitasGemmNative.diagonalPair arena")
                .count(),
            8
        );
        assert_eq!(code.matches("VastitasGemmNative.gemm arena").count(), 8);
        assert!(code.contains("regroup3 arena"));
        assert_eq!(code.matches("if resourceValue_").count(), 2);
        rejection(
            &real.replace("input,output,hv,hw", "input,output,hw,hv"),
            "E_NUMERICAL_METRIC",
        );
    }
}

#[test]
fn diagonal_metrics_reject_wrong_forms_access_and_unrealizable_entries() {
    for (from, to, code) in [
        ("[2, -4]", "[2, 0]", "E_NUMERICAL_TYPE"),
        ("[2, -4]", "[2]", "E_NUMERICAL_TYPE"),
        ("[2, -4]", "[9007199254740993, -4]", "E_NUMERICAL_METRIC"),
        (
            "input,output,hv,hw",
            "input,output,hw,hv",
            "E_NUMERICAL_METRIC",
        ),
        (
            "input,output,hv,hw",
            "input,output,input,hw",
            "E_NUMERICAL_METRIC",
        ),
        (
            "scratch(scratch_owner,layout(8,2,1,3,false))",
            "scratch(scratch_owner,layout(8,1,1,3,false))",
            "E_RESOURCE_DIAGONAL",
        ),
        (
            "    hermitian_diagonal(xc,vy,result0",
            "    borrow busy = write(scratch_owner,layout(8,2,1,3,false)); hermitian_diagonal(xc,vy,result0",
            "E_RESOURCE_LOAN",
        ),
        (
            "hermitian_diagonal(xc,vy,result0,hv",
            "hermitian_diagonal(xc,vy,result0,hw",
            "E_NUMERICAL_METRIC",
        ),
        (
            "write(scalar_result,layout(8,1,1,2,false))",
            "write(y,layout(8,1,1,2,false))",
            "E_RESOURCE_ALIAS",
        ),
    ] {
        rejection(&REAL.replace(from, to), code);
    }
    let opaque = REAL.replace("allocate scratch_owner: F64<RR>[3];", "space hidden = linear(super::profiles::RealSmooth,1); basis hidden_basis = basis(hidden); allocate scratch_buffer: F64<RR>[3]; borrow initialize = write(scratch_buffer,layout(8,1,2,1,false)); fill(initialize,f64_bits(0)); release(initialize); map scratch_map = owned(scratch_buffer,layout(8,1,2,1,false),bv,hidden_basis); map scratch_owner = pack(scratch_map);");
    rejection(&opaque, "E_NUMERICAL_PACKAGE");
    let unused = REAL
        .replace("pub resource fn exercise()", "resource fn unused_bad()")
        .replace("[2, -4]", "[9007199254740993, -4]");
    rejection(&(REAL.to_owned() + &unused), "E_NUMERICAL_METRIC");
}

/// A function that declares a diagonal metric of `entries` entries over a
/// space of `dimension` dimensions.
fn long_diagonal(dimension: usize, entries: usize) -> String {
    format!(
        "pub resource fn exercise() -> Unit {{\n    space v = linear(super::profiles::RealSmooth, {dimension}); basis bv = basis(v);\n    involution sigma = canonical(v);\n      metric h = diagonal(bv, sigma, [{}]);\n    value {{ () }}\n}}\n",
        vec!["1"; entries].join(", ")
    )
}

#[test]
fn diagonal_entry_limit_is_reported_at_the_metric() {
    // The frontend counts the entries that the kernel's decoder bounds. One
    // entry over the bound used to fail wire decoding with `E_PROTOCOL` at
    // the manifest (#704).
    const LIMIT: usize = 4096;
    let largest = fixture(&long_diagonal(LIMIT, LIMIT), COMPLEX);
    success(&command(&largest, "check").output().unwrap());
    // The limit comes before the comparison with the dimension.
    for (dimension, entries) in [(LIMIT + 1, LIMIT + 1), (2, LIMIT + 1), (2, 2 * LIMIT)] {
        let source = long_diagonal(dimension, entries);
        let output = command(&fixture(&source, COMPLEX), "check")
            .output()
            .unwrap();
        let stderr = common::expect_code(&output, "E_LIMIT");
        let before = &source[..source.find("metric h").unwrap()];
        let line = before.matches('\n').count() + 1;
        let column = before.rsplit('\n').next().unwrap().chars().count() + 1;
        assert!(
            stderr.lines().next().unwrap().contains(&format!(
                "src/real/mod.vast:{line}:{column}: E_LIMIT: diagonal metric exceeds the limit of {LIMIT} entries"
            )),
            "{stderr}"
        );
        assert!(!stderr.contains("E_PROTOCOL"), "{stderr}");
    }
    // Within the limit, the kernel compares the entries with the dimension.
    rejection(&long_diagonal(2, LIMIT), "E_NUMERICAL_TYPE");
    // The kernel keeps its bound for a request that no frontend sends.
    let mut forged = captured(&largest);
    let entries = forged["packages"][0]["modules"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|module| module["path"] == json!(["real"]))
        .unwrap()["resource_functions"][0]["body"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|statement| statement["operation"]["op"] == "metric")
        .unwrap()["operation"]["gram"]["entries"]
        .as_array_mut()
        .unwrap();
    assert_eq!(entries.len(), LIMIT);
    entries.push(json!("1"));
    let response = assert_rejected(forged, "E_PROTOCOL");
    assert!(
        response["diagnostics"][0]["message"]
            .as_str()
            .unwrap()
            .contains("diagonal Gram data exceeds the 4096-entry bound"),
        "{response}"
    );
}

#[test]
fn diagonal_wire_never_accepts_raw_gram_certificates() {
    let raw = captured(&fixture(REAL, COMPLEX));
    for operation in ["adjoint_into", "hermitian_diagonal"] {
        for field in [
            "diagonal",
            "bits",
            "checked",
            "allocation",
            "inverse",
            "conjugate",
        ] {
            let mut invalid = raw.clone();
            let module = invalid["packages"][0]["modules"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|m| m["path"] == json!(["real"]))
                .unwrap();
            let statement = module["resource_functions"][0]["body"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|s| s["operation"]["op"] == operation)
                .unwrap();
            statement["operation"][field] = json!(true);
            assert_rejected(invalid, "E_PROTOCOL");
        }
    }
}

#[test]
fn diagonal_weights_obey_the_exact_integer_bound_of_the_storage_component() {
    for weight in ["16777216", "-16777216"] {
        let s = fixture(
            &single_adjoint(false, weight),
            &single_adjoint(true, weight),
        );
        success(&command(&s, "check").output().unwrap());
    }
    for weight in ["16777217", "-16777217"] {
        rejection(&single_adjoint(false, weight), "E_RESOURCE_DIAGONAL");
        let s = fixture(REAL, &single_adjoint(true, weight));
        common::expect_code(
            &command(&s, "check").output().unwrap(),
            "E_RESOURCE_DIAGONAL",
        );
    }
}

const LLVM_PREVIEW: &[&str] = &[
    "--llvm-preview",
    "--target-triple",
    "x86_64-unknown-linux-gnu",
    "--data-layout",
    "e-p:64:64",
];

/// The constant tables of diagonals in a module.
fn tables(ir: &str) -> usize {
    ir.lines()
        .filter(|line| line.starts_with("@vq_diag"))
        .count()
}

#[test]
fn diagonal_llvm_tables_follow_the_source_revision() {
    let real = single_adjoint(false, "5");
    let complex = single_adjoint(true, "5");
    let s = fixture(&real, &complex);
    let revision = command(&s, "check")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&revision);
    let saved = s.0.join("revision.json");
    std::fs::write(&saved, revision.stdout).unwrap();
    let preview = |replay: bool| {
        let mut cmd = command(&s, "check");
        cmd.args(LLVM_PREVIEW);
        if replay {
            cmd.arg("--expect-function-revision").arg(&saved);
        }
        cmd.output().unwrap()
    };
    let original = preview(true);
    success(&original);
    let ir = std::str::from_utf8(&original.stdout).unwrap();
    assert_eq!(tables(ir), 1);
    for tag in [2, 3] {
        let prefix = format!("call i32 @vq_storage_diagonal_adjoint(ptr %arena, i64 {tag},");
        let line = ir.lines().find(|line| line.contains(&prefix)).unwrap();
        assert!(line.ends_with("ptr @vq_diag0, i64 8, i64 1, ptr @vq_diag0, i64 8, i64 1)"));
    }
    s.write("src/real/mod.vast", &single_adjoint(false, "3"));
    let stale = preview(true);
    common::expect_code(&stale, "E_FUNCTION_REVISION");
    assert!(stale.stdout.is_empty());
    let edited = preview(false);
    success(&edited);
    let ir = std::str::from_utf8(&edited.stdout).unwrap();
    assert_eq!(tables(ir), 2);
    assert_ne!(edited.stdout, original.stdout);
}

#[test]
#[cfg_attr(
    feature = "llvm-native",
    ignore = "requires pinned sequential LP64 OpenBLAS"
)]
fn diagonal_llvm_schedules_cover_both_precisions_and_empty_weights() {
    for (real, complex, pairing, first_tag) in [
        (
            single_adjoint(false, "5"),
            single_adjoint(true, "5"),
            false,
            2,
        ),
        (REAL.to_owned(), COMPLEX.to_owned(), true, 0),
        (
            branched(REAL),
            branched(COMPLEX).replacen("if false", "if true", 1),
            true,
            0,
        ),
        (f32_pairing(false), f32_pairing(true), true, 2),
        (empty(false, "0"), empty(true, "9007199254740993"), true, 0),
    ] {
        let s = fixture(&real, &complex);
        let preview = command(&s, "check").args(LLVM_PREVIEW).output().unwrap();
        success(&preview);
        let ir = std::str::from_utf8(&preview.stdout).unwrap();
        let op = if pairing {
            "diagonal_pair"
        } else {
            "diagonal_adjoint"
        };
        for tag in [first_tag, first_tag + 1] {
            assert!(ir.contains(&format!("call i32 @vq_storage_{op}(ptr %arena, i64 {tag},")));
        }
        #[cfg(feature = "llvm-native")]
        {
            let mut build = command(&s, "build");
            build.args(["--llvm-preview", "-o", "llvm-program"]);
            if pairing {
                build.args(common::numerical_build_options());
            }
            success(&build.output().unwrap());
            let output = Command::new(s.0.join("llvm-program")).output().unwrap();
            assert_eq!(common::ran(&output), common::exits(0));
        }
    }
}

#[test]
fn materialized_diagonal_adjoint_builds_without_openblas() {
    for (real, complex) in [
        (adjoint_only(REAL), adjoint_only(COMPLEX)),
        (single_adjoint(false, "5"), single_adjoint(true, "5")),
        (
            boundary(false, "9007199254740992"),
            boundary(true, "-9007199254740992"),
        ),
    ] {
        let s = fixture(&real, &complex);
        let emitted = common::renderer_model(captured(&s));
        assert_eq!(emitted["numerical_runtime"], false, "{emitted}");
        let output = s.0.join("program");
        success(
            &command(&s, "build")
                .arg("-o")
                .arg(&output)
                .output()
                .unwrap(),
        );
        let result = Command::new(output).output().unwrap();
        // The example's entry point returns 0 (#836).
        assert_eq!(common::ran(&result), common::exits(0));
    }
}

#[test]
#[ignore = "requires pinned sequential LP64 OpenBLAS 0.3.34"]
fn diagonal_pairing_builds_executes_real_complex_and_empty_forms() {
    let options = common::numerical_build_options();
    for (real, complex) in [
        (REAL.to_owned(), COMPLEX.to_owned()),
        (f32_pairing(false), f32_pairing(true)),
        (empty(false, "0"), empty(true, "9007199254740993")),
    ] {
        let s = fixture(&real, &complex);
        let output = s.0.join("program");
        let mut build = command(&s, "build");
        build.arg("-o").arg(&output).args(&options);
        success(&build.output().unwrap());
        let result = Command::new(output).output().unwrap();
        // The example's entry point returns 0 (#836).
        assert_eq!(common::ran(&result), common::exits(0));
    }
    // The dynamic branch combines pairing and runtime tree selection.
    for flag in [false, true] {
        let real = with_runtime_tree(
            REAL,
            include_str!("../examples/packages/numerical/contraction-tree/src/real/mod.vast"),
            flag,
        );
        let complex = with_runtime_tree(
            COMPLEX,
            include_str!("../examples/packages/numerical/contraction-tree/src/complex/mod.vast"),
            flag,
        );
        let s = fixture(&real, &complex);
        success(&command(&s, "check").output().unwrap());
        let output = s.0.join("program");
        let mut build = command(&s, "build");
        success(
            &build
                .arg("-o")
                .arg(&output)
                .args(&options)
                .output()
                .unwrap(),
        );
        let result = Command::new(output).output().unwrap();
        assert_eq!(common::ran(&result), common::exits(0));
    }
}
