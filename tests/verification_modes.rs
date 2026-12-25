//! Public `check --mode=fast|official` and `build --llvm-preview --mode`
//! (#282): the flag grammar and the fail-closed boundary of the certified
//! fragment. The check replays of accepted programs run in the compiler proof
//! qualification jobs; the native build replays run in the LLVM workflow.
mod common;
use common::{Scratch, expect_code};
use sha2::Digest;

const TARGET: [&str; 4] = [
    "--target-triple",
    "aarch64-apple-darwin",
    "--data-layout",
    "e-m:o-i64:64-n32:64-S128",
];
/// The scan budget shared by the texts with a decoder trigger, and the bytes
/// of one scan segment (`scannedBytes` and `scanSegmentBytes` in
/// `cli/Verification`).
const SCANNED_BYTES: usize = 24576;
const SCAN_SEGMENT_BYTES: usize = 8192;

#[test]
fn mode_flags_require_check_a_target_and_one_known_verifier() {
    let s = Scratch::empty("verification mode usage");
    s.write("main.vast", "fn main() -> Int { 2 + 3 }");
    let run = |args: &[&str]| s.cli().args(args).output().unwrap();
    for args in [
        vec!["check", "main.vast", "--mode=fast"],
        vec![
            "check",
            "main.vast",
            "--mode=unknown",
            TARGET[0],
            TARGET[1],
            TARGET[2],
            TARGET[3],
        ],
        vec!["check", "main.vast", "--mode"],
        vec![
            "check",
            "main.vast",
            "--mode=fast",
            "--mode=official",
            TARGET[0],
            TARGET[1],
            TARGET[2],
            TARGET[3],
        ],
        vec![
            "check",
            "main.vast",
            "--mode=fast",
            "--llvm-preview",
            TARGET[0],
            TARGET[1],
            TARGET[2],
            TARGET[3],
        ],
        vec![
            "check",
            "main.vast",
            "--mode=fast",
            "--llvm-proof-input",
            TARGET[0],
            TARGET[1],
            TARGET[2],
            TARGET[3],
        ],
        vec![
            "check",
            "main.vast",
            "--mode=official",
            "--print-function-revision",
            TARGET[0],
            TARGET[1],
            TARGET[2],
            TARGET[3],
        ],
        vec![
            "build",
            "main.vast",
            "--mode=official",
            "--llvm-preview",
            "--expect-function-revision",
            "functions.json",
            "-o",
            "main",
        ],
        vec![
            "build",
            "main.vast",
            "--mode=fast",
            "--llvm-preview",
            TARGET[0],
            TARGET[1],
            "-o",
            "main",
        ],
    ] {
        expect_code(&run(&args), "E_USAGE");
        assert!(!s.0.join("main").exists());
    }
}

#[cfg(not(feature = "llvm-native"))]
#[test]
fn build_modes_need_the_native_llvm_backend() {
    let s = Scratch::empty("verification mode build");
    s.write("lib.vast", "fn helper(x: Int) -> Int { x + 1 }");
    s.write("main.vast", "fn main() -> Int { helper(2) }");
    for mode in ["--mode=fast", "--mode=official"] {
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_vastitas"))
            .current_dir(&s.0)
            .args([
                "build",
                "main.vast",
                "--lib",
                "lib.vast",
                "--llvm-preview",
                mode,
            ])
            .args(["-o", "main"])
            .output()
            .unwrap();
        let stderr = expect_code(&output, "E_BUILD");
        assert!(stderr.contains("lake build"), "{stderr}");
        assert!(output.stdout.is_empty() && !s.0.join("main").exists());
    }
}

#[cfg(feature = "llvm-native")]
#[test]
fn build_modes_install_nothing_outside_the_certified_fragment() {
    let s = Scratch::empty("verification mode native fragment");
    // Every executable kind of the preview is certified; the declarations of
    // this finite module are longer than the kernel decodes.
    s.write_package("app", &finite_table(28), "");
    s.write("lib.vast", "fn helper(x: Int) -> Int { x + 1 }");
    // The kernel scans texts with a trigger up to the scan budget; this one
    // has a byte more, in a trailing comment.
    s.write(
        "library.vast",
        &padded(
            "fn main() -> Int { helper(2) }\n// indexed\n//",
            SCANNED_BYTES + 1,
        ),
    );
    let budget = format!("scans at most {SCANNED_BYTES} bytes of texts");
    // A primitive runs in the linked Lean runtime, which no certificate covers.
    let primitives = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/examples/packages/geometry/smooth-objects/Vastitas.toml"
    );
    for mode in ["--mode=fast", "--mode=official"] {
        for (input, expected) in [
            (
                &["--manifest-path", "app/Vastitas.toml"][..],
                "from at most 393216 bytes of Lean text",
            ),
            (&["library.vast", "--lib", "lib.vast"], budget.as_str()),
            (
                &["--manifest-path", primitives][..],
                "no certificate covers the runtime calls of indexed primitives",
            ),
        ] {
            let output = s
                .cli()
                .arg("build")
                .args(input)
                .args(["--llvm-preview", mode, "-o", "program"])
                .output()
                .unwrap();
            let stderr = expect_code(&output, "E_VERIFY");
            assert!(stderr.contains(expected), "{stderr}");
            assert!(output.stdout.is_empty() && !s.0.join("program").exists());
        }
    }
}

/// Needs the pinned Lean toolchain, the built proof oracle and LLVM 23.1.
#[cfg(feature = "llvm-native")]
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn build_modes_prove_the_linked_llvm_bytes_before_installing() {
    let s = Scratch::empty("verification mode native build");
    let source = include_str!("../llvm/fixtures/BoxedProgram.vast");
    s.write_package("app", source, "");
    for (mode, verifier) in [
        ("--mode=fast", "nanoda 0.4.19"),
        ("--mode=official", "Lean 4.35.0 leanchecker"),
    ] {
        let output = s
            .cli()
            .args(["build", "--manifest-path", "app/Vastitas.toml"])
            .args(["--llvm-preview", mode, "-o", "program"])
            .output()
            .unwrap();
        common::success(&output);
        // The receipt precedes the line that names the installed executable.
        let stdout = std::str::from_utf8(&output.stdout).unwrap();
        let (receipt, built) = stdout.trim_end().rsplit_once('\n').unwrap();
        assert!(
            built.starts_with("built ") && built.ends_with("program"),
            "{stdout}"
        );
        let receipt: serde_json::Value = serde_json::from_str(receipt).unwrap();
        assert_eq!(receipt["status"], "passed");
        assert_eq!(receipt["verifier"], verifier);
        assert_eq!(
            receipt["official_kernel_checked"],
            mode == "--mode=official"
        );
        assert_eq!(receipt["public_source_program_checked"], true);
        assert_eq!(
            receipt["integer_result"],
            "-226854911280625642308916404954512140972"
        );
        let path = s.0.join("program");
        assert_eq!(
            std::process::Command::new(&path).status().unwrap().code(),
            Some(84)
        );
        std::fs::remove_file(path).unwrap();
    }
}

/// Needs the pinned Lean toolchain, the built proof oracle and LLVM 23.1. The
/// S3 opposite program links with the host compiler after the replay.
#[cfg(feature = "llvm-native")]
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn build_modes_prove_finite_programs_before_installing() {
    let s = Scratch::empty("verification mode finite build");
    s.copy_stdlib(&common::STDLIB_PACKAGES, &[]);
    s.write_package(
        "s3",
        include_str!("../llvm/fixtures/opposite-s3/main.vast"),
        "std = { path = \"../stdlib\" }",
    );
    for mode in ["--mode=fast", "--mode=official"] {
        let output = s
            .cli()
            .args(["build", "--manifest-path", "s3/Vastitas.toml"])
            .args(["--llvm-preview", mode, "-o", "program"])
            .output()
            .unwrap();
        common::success(&output);
        let stdout = std::str::from_utf8(&output.stdout).unwrap();
        let (receipt, built) = stdout.trim_end().rsplit_once('\n').unwrap();
        assert!(
            built.starts_with("built ") && built.ends_with("program"),
            "{stdout}"
        );
        let receipt: serde_json::Value = serde_json::from_str(receipt).unwrap();
        assert_eq!(receipt["status"], "passed");
        assert_eq!(
            receipt["endpoint"],
            "execution model and complete LLVM bytes"
        );
        assert_eq!(receipt["integer_result"], "42");
        let path = s.0.join("program");
        assert_eq!(
            std::process::Command::new(&path).status().unwrap().code(),
            Some(42)
        );
        std::fs::remove_file(path).unwrap();
    }
}

/// Every LLVM publication of the preview is certified; a program the preview
/// does not lower fails in both modes before any proof.
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn both_modes_replay_the_module_with_output_calls() {
    replay_flow("fn main() -> Int { let x = show!(20 + 22); println!(x); x }");
}

#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn both_modes_replay_erased_values_without_output() {
    replay_flow(
        "fn inc(x: Int) -> Int { x + 1 }
fn invoke(f: Fn<Int, Int>, u: Unit) -> Int { f(41) }
fn main() -> Int { let callback = inc; invoke(callback, ()) }",
    );
}

/// The certificate computes with the bits of represented scalars, division
/// and rounding included. One call per block needs no repeated-call rule.
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn both_modes_replay_represented_scalars() {
    let s = Scratch::empty("verification scalars");
    s.copy_sources(&common::root().join("monad"), "monad", &[]);
    s.copy_stdlib(&["src/category"], &[]);
    s.write_package(
        "app",
        "use monad::float;
fn third(x: F64<RR>) -> F64<RR> { float NativeFast { x / 3.0 } }
fn main() -> Int {
    let single: F32<RR> = 16777216.0;
    float NativeFast { if third(1.0) == 0x1.5555555555555p-2 && single + 1.0 == single { 42 } else { 0 } }
}",
        r#"monad = { path = "../monad" }"#,
    );
    replay(&s, &["--manifest-path", "app/Vastitas.toml"]);
}

/// Needs the pinned Lean toolchain and the built proof oracle; the compiler
/// proof jobs of CI run it. The certificate covers a finite table beside
/// unbounded integers in one module.
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn both_modes_replay_finite_values_beside_integers() {
    let s = Scratch::empty("verification mixed values");
    s.write_package(
        "app",
        "indexed finite D { a; b; c; }
indexed table next(D) -> D { (a) => b; (b) => c; (c) => a; }
fn pick(x: D<>, n: Int) -> Int { if finite::lookup::<next>(x) == D::b { n + 1 } else { n * 2 } }
fn main() -> Int {
    pick(D::a, 340282366920938463463374607431768211456) - 340282366920938463463374607431768211415
}",
        "",
    );
    replay(&s, &["--manifest-path", "app/Vastitas.toml"]);
}

fn replay_flow(source: &str) {
    let s = Scratch::empty("verification output");
    s.write("main.vast", source);
    replay(&s, &["main.vast"]);
}

/// Both modes certify a program whose `main` returns 42.
fn replay(s: &Scratch, input: &[&str]) {
    let receipt = |mode: &str| {
        let output = s
            .cli()
            .arg("check")
            .args(input)
            .arg(format!("--mode={mode}"))
            .args(TARGET)
            .output()
            .unwrap();
        common::success(&output);
        let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(receipt["status"], "passed");
        assert_eq!(receipt["integer_result"], "42");
        assert_eq!(receipt["official_kernel_checked"], mode == "official");
        assert_eq!(receipt["public_source_program_checked"], true);
        receipt
    };
    let fast = receipt("fast");
    let official = receipt("official");
    for field in ["llvm_sha256", "revision_sha256", "certificate"] {
        assert!(!fast[field].is_null(), "{field}");
        assert_eq!(fast[field], official[field], "{field}");
    }
}

#[test]
fn both_modes_fail_closed_outside_the_llvm_preview() {
    let s = Scratch::empty("verification mode fragment");
    s.write_package(
        "app",
        "resource fn main() -> Int { value { if true { 3 } else { 4 } } }",
        "",
    );
    for mode in ["--mode=fast", "--mode=official"] {
        let output = s
            .cli()
            .args(["check", "--manifest-path", "app/Vastitas.toml", mode])
            .args(TARGET)
            .output()
            .unwrap();
        let stderr = expect_code(&output, "E_UNSUPPORTED");
        assert!(
            stderr.contains("outside the supported LLVM subset"),
            "{stderr}"
        );
        assert!(output.stdout.is_empty());
    }
}

/// A program whose finite addition table on `values` values decides `main`.
fn finite_table(values: usize) -> String {
    let names: Vec<String> = (0..values).map(|i| format!("d{i}")).collect();
    let mut source = format!(
        "indexed finite D {{ {}; }}\nindexed table plus(D, D) -> D {{\n",
        names.join("; ")
    );
    for (i, a) in names.iter().enumerate() {
        for (j, b) in names.iter().enumerate() {
            source.push_str(&format!("    ({a}, {b}) => d{};\n", (i + j) % values));
        }
    }
    source.push_str(
        "}\nfn main() -> Int { if finite::lookup::<plus>(D::d5, D::d9) == D::d0 { 0 } else { 1 } }\n",
    );
    source
}

/// The kernel decodes the declarations of a module as one row of at most
/// 393,216 bytes. An addition table on 28 values has a longer row.
#[test]
fn declarations_beyond_the_kernel_bound_fail_before_any_proof() {
    let s = Scratch::empty("verification mode declaration bound");
    s.write_package("app", &finite_table(28), "");
    for mode in ["--mode=fast", "--mode=official"] {
        let output = s
            .cli()
            .args(["check", "--manifest-path", "app/Vastitas.toml", mode])
            .args(TARGET)
            .output()
            .unwrap();
        let stderr = expect_code(&output, "E_VERIFY");
        assert!(
            stderr.contains("from at most 393216 bytes of Lean text"),
            "{stderr}"
        );
        assert!(output.stdout.is_empty());
    }
}

/// Reserve enough time to replay the same finite export on a runner that
/// takes 20% longer (#1073). The worker kill limits remain unchanged.
fn finite_replay_margin(label: &str, receipt: &serde_json::Value) {
    let (name, limit) = match receipt["mode"].as_str().unwrap() {
        "fast" => ("nanoda", 120.0),
        "official" => ("official_export", 240.0),
        mode => panic!("{label}: unexpected proof mode {mode}"),
    };
    let replay = receipt["phases"]
        .as_array()
        .unwrap()
        .iter()
        .find(|p| p["phase"] == name)
        .unwrap_or_else(|| panic!("{label}: missing {name}"));
    let elapsed = replay["wall_seconds"].as_f64().unwrap();
    let target = limit / 1.2;
    eprintln!(
        "{label} {name}: {elapsed:.2} s of {limit:.0} s, {:.2} s left, target <= {target:.0} s",
        limit - elapsed
    );
    assert!(
        elapsed <= target,
        "{label} {name}: this run took {elapsed:.2} s, above the {target:.0} s needed \
         to tolerate a 20% slowdown within {limit:.0} s. Check runner load and replay cost."
    );
}

/// Needs the pinned Lean toolchain and the built proof oracle; the compiler
/// proof jobs of CI run it. Both modes prove the S3 opposite program and the
/// closure Monad of the Kleisli example with the standard library. The kernel
/// checks, runs and prints each complete finite module.
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn finite_category_programs_prove_their_modules_in_both_modes() {
    let s = Scratch::empty("verification mode finite");
    s.copy_stdlib(&common::STDLIB_PACKAGES, &[]);
    s.copy_sources(&common::root().join("monad"), "monad", &[]);
    s.write_package(
        "s3",
        include_str!("../llvm/fixtures/opposite-s3/main.vast"),
        "std = { path = \"../stdlib\" }",
    );
    s.write_package(
        "closure",
        include_str!("../examples/packages/finite-kleisli/src/main.vast"),
        "std = { path = \"../stdlib\" }\nmonad = { path = \"../monad\" }",
    );
    for (package, value) in [("s3", "42"), ("closure", "0")] {
        let manifest = format!("{package}/Vastitas.toml");
        let receipt = |mode| {
            let started = std::time::Instant::now();
            let output = s
                .cli()
                .args(["check", "--manifest-path", &manifest, mode])
                .args(TARGET)
                .output()
                .unwrap();
            let seconds = started.elapsed().as_secs_f64();
            common::success(&output);
            let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(receipt["status"], "passed", "{receipt}");
            assert_eq!(
                receipt["endpoint"],
                "execution model and complete LLVM bytes"
            );
            assert_eq!(receipt["runtime_abi"], "hosted i32 exit status");
            assert_eq!(receipt["public_source_program_checked"], true);
            assert_eq!(receipt["integer_result"], value);
            let label = format!("{package} {mode}");
            print_workers(&label, seconds, &receipt);
            finite_replay_margin(&label, &receipt);
            receipt
        };
        let fast = receipt("--mode=fast");
        let official = receipt("--mode=official");
        assert_eq!(official["official_replay"], true);
        for field in [
            "llvm_sha256",
            "revision_sha256",
            "certificate",
            "bytes",
            "functions",
            "exported_declarations",
            "physical_inputs",
        ] {
            assert!(!fast[field].is_null(), "{field}");
            assert_eq!(fast[field], official[field], "{field}");
        }
    }
}

/// Needs the pinned Lean toolchain and the built proof oracle; the compiler
/// proof jobs of CI run it. Both modes prove a signed literal exit status
/// beyond 64 bits from a flat file, a folded entry and an assembled Bool
/// dispatch from packages. The kernel compares each status with the value and
/// prints the complete module.
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn entry_and_dispatch_programs_prove_their_modules_in_both_modes() {
    let s = Scratch::empty("verification mode entry");
    s.write(
        "main.vast",
        include_str!("../llvm/fixtures/ExitStatus.vast"),
    );
    s.write_package(
        "folded",
        include_str!("../llvm/fixtures/FoldedArithmetic.vast"),
        "",
    );
    s.write_package(
        "assembled",
        include_str!("../llvm/fixtures/AssembledBool.vast"),
        "",
    );
    for (input, value, functions) in [
        (
            &["main.vast"][..],
            "-340282366920938463463374607431768211457",
            1,
        ),
        (&["--manifest-path", "folded/Vastitas.toml"], "10", 1),
        (&["--manifest-path", "assembled/Vastitas.toml"], "42", 3),
    ] {
        let receipt = |mode| {
            let started = std::time::Instant::now();
            let output = s
                .cli()
                .arg("check")
                .args(input)
                .arg(mode)
                .args(TARGET)
                .output()
                .unwrap();
            let seconds = started.elapsed().as_secs_f64();
            common::success(&output);
            let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(receipt["status"], "passed", "{receipt}");
            assert_eq!(
                receipt["endpoint"],
                "execution model and complete LLVM bytes"
            );
            assert_eq!(receipt["runtime_abi"], "hosted i32 exit status");
            assert_eq!(receipt["public_source_program_checked"], true);
            assert_eq!(receipt["integer_result"], value);
            assert_eq!(receipt["functions"], functions);
            print_workers(
                &format!("{} {mode}", input[input.len() - 1]),
                seconds,
                &receipt,
            );
            receipt
        };
        let fast = receipt("--mode=fast");
        let official = receipt("--mode=official");
        assert_eq!(official["official_replay"], true);
        for field in [
            "llvm_sha256",
            "revision_sha256",
            "certificate",
            "bytes",
            "functions",
            "exported_declarations",
            "physical_inputs",
        ] {
            assert!(!fast[field].is_null(), "{field}");
            assert_eq!(fast[field], official[field], "{field}");
        }
    }
}

/// Needs the pinned Lean toolchain and the built proof oracle; the compiler
/// proof jobs of CI run it. Both modes prove libraries without `main`: a flat
/// Int function, boxed Nat and Int arithmetic and an Int predicate from
/// packages, a unary table lookup on an empty carrier, the binary composition
/// table of S3, and a static call that forwards to a unary table lookup. The
/// kernel checks the body lines of each boxed module and prints each table
/// module. A library has no integer result.
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn library_programs_prove_their_modules_in_both_modes() {
    let s = Scratch::empty("verification mode library");
    s.write("lib.vast", "fn helper(x: Int) -> Int { x + 1 }\n");
    s.write_package(
        "arithmetic",
        include_str!("../llvm/fixtures/BoxedArithmetic.vast"),
        "",
    );
    s.write_package(
        "predicate",
        include_str!("../llvm/fixtures/IntegerPredicate.vast"),
        "",
    );
    // The retained certificate fixture embeds the original CallComparison source.
    let forward: serde_json::Value =
        serde_json::from_str(include_str!("fixtures/verification/static-call.json")).unwrap();
    s.write_package("forward", forward["source_texts"][0].as_str().unwrap(), "");
    s.write_package(
        "empty",
        include_str!("../llvm/fixtures/EmptyLookup.vast"),
        "",
    );
    s.write_package(
        "s3",
        include_str!("../llvm/fixtures/S3Composition.vast"),
        "",
    );
    let boxed = "boxed execution model and complete LLVM bytes";
    let table = "unary table lookup model and complete LLVM bytes";
    let binary = "binary table lookup model and complete LLVM bytes";
    for (input, endpoint, functions) in [
        (&["lib.vast"][..], boxed, 1),
        (&["--manifest-path", "arithmetic/Vastitas.toml"], boxed, 1),
        (&["--manifest-path", "predicate/Vastitas.toml"], boxed, 1),
        (&["--manifest-path", "empty/Vastitas.toml"], table, 1),
        (&["--manifest-path", "s3/Vastitas.toml"], binary, 1),
        (&["--manifest-path", "forward/Vastitas.toml"], table, 2),
    ] {
        let receipt = |mode| {
            let started = std::time::Instant::now();
            let output = s
                .cli()
                .arg("check")
                .args(input)
                .arg(mode)
                .args(TARGET)
                .output()
                .unwrap();
            let seconds = started.elapsed().as_secs_f64();
            common::success(&output);
            let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(receipt["status"], "passed", "{receipt}");
            assert_eq!(receipt["endpoint"], endpoint);
            assert_eq!(receipt["public_source_program_checked"], true);
            assert!(receipt["integer_result"].is_null(), "{receipt}");
            assert_eq!(receipt["functions"], functions);
            print_workers(
                &format!("{} {mode}", input[input.len() - 1]),
                seconds,
                &receipt,
            );
            receipt
        };
        let fast = receipt("--mode=fast");
        let official = receipt("--mode=official");
        assert_eq!(official["official_replay"], true);
        for field in [
            "llvm_sha256",
            "revision_sha256",
            "certificate",
            "bytes",
            "functions",
            "exported_declarations",
            "physical_inputs",
        ] {
            assert!(!fast[field].is_null(), "{field}");
            assert_eq!(fast[field], official[field], "{field}");
        }
    }
}

/// A flat library of one Int function with `bindings` additions, about 245
/// LLVM bytes each.
fn library_bindings(bindings: usize) -> String {
    let body: String = (1..=bindings)
        .map(|i| format!("    let a{i} = a{} + {i};\n", i - 1))
        .collect();
    format!("fn f(a0: Int) -> Int {{\n{body}    a{bindings}\n}}\n")
}

/// A library whose one function composes two arrows of the cyclic group of
/// `order` elements as a one-object category, a binary table of `order`
/// squared entries.
fn cyclic_group(order: usize) -> String {
    let arrows: Vec<String> = (0..order).map(|i| format!("a{i}")).collect();
    let ends: String = arrows
        .iter()
        .map(|a| format!("    ({a}) => o;\n"))
        .collect();
    let mut comp = String::new();
    for i in 0..order {
        for j in 0..order {
            comp.push_str(&format!("    (a{i}, a{j}) => a{};\n", (i + j) % order));
        }
    }
    format!(
        "indexed schema GroupCategory = finite_category;\n\
         pub indexed finite Obj {{ o; }}\n\
         indexed finite Arr {{ {}; }}\n\
         indexed table sourceOf(Arr) -> Obj {{\n{ends}}}\n\
         indexed table targetOf(Arr) -> Obj {{\n{ends}}}\n\
         indexed table ids(Obj) -> Arr {{ (o) => a0; }}\n\
         indexed table comp(Arr, Arr) -> Arr where composable(sourceOf, targetOf) {{\n{comp}}}\n\
         pub indexed instance C : GroupCategory = finite_graph(Obj, Arr, sourceOf, targetOf, ids, comp);\n\
         pub fn composeArrow(g: Hom<C, Obj::o, Obj::o>, f: Hom<C, Obj::o, Obj::o>) \
         -> Hom<C, Obj::o, Obj::o> {{\n    finite::lookup::<C::composition>(g, f)\n}}\n",
        arrows.join("; ")
    )
}

/// The kernel prints a library module of at most 16,384 bytes. A library of
/// 80 additions and the composition table of the cyclic group of order 20
/// print longer modules.
#[test]
fn library_modules_beyond_the_kernel_bound_fail_before_any_proof() {
    let s = Scratch::empty("verification mode library bound");
    s.write("lib.vast", &library_bindings(80));
    s.write_package("group", &cyclic_group(20), "");
    for mode in ["--mode=fast", "--mode=official"] {
        for input in [
            &["lib.vast"][..],
            &["--manifest-path", "group/Vastitas.toml"],
        ] {
            let output = s
                .cli()
                .arg("check")
                .args(input)
                .arg(mode)
                .args(TARGET)
                .output()
                .unwrap();
            let stderr = expect_code(&output, "E_VERIFY");
            assert!(
                stderr.contains("library LLVM modules of at most 16384 bytes"),
                "{stderr}"
            );
            assert!(output.stdout.is_empty());
        }
    }
}

/// Needs the pinned Lean toolchain and the built proof oracle; the compiler
/// proof jobs of CI run it. Both modes prove libraries just below the kernel
/// bound of 16,384 bytes: 64 additions, about 15,800 bytes, and the
/// composition table of the cyclic group of order 16, about 14,600 bytes.
/// Every proof worker stays within its time and memory budget.
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn libraries_prove_up_to_the_kernel_bound() {
    let s = Scratch::empty("verification mode library budget");
    s.write("lib.vast", &library_bindings(64));
    s.write_package("group", &cyclic_group(16), "");
    for input in [
        &["lib.vast"][..],
        &["--manifest-path", "group/Vastitas.toml"],
    ] {
        let receipt = |mode| {
            let started = std::time::Instant::now();
            let output = s
                .cli()
                .arg("check")
                .args(input)
                .arg(mode)
                .args(TARGET)
                .output()
                .unwrap();
            let seconds = started.elapsed().as_secs_f64();
            common::success(&output);
            let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(receipt["status"], "passed", "{receipt}");
            assert!(receipt["integer_result"].is_null(), "{receipt}");
            let bytes = receipt["bytes"].as_u64().unwrap();
            assert!((14_000..=16_384).contains(&bytes), "{bytes}");
            print_workers(
                &format!("{} {mode}", input[input.len() - 1]),
                seconds,
                &receipt,
            );
            receipt
        };
        let fast = receipt("--mode=fast");
        let official = receipt("--mode=official");
        for field in ["llvm_sha256", "revision_sha256", "certificate"] {
            assert_eq!(fast[field], official[field], "{field}");
        }
    }
}

/// Needs the pinned Lean toolchain and the built proof oracle; the compiler
/// proof jobs of CI run it. Both modes prove a program whose addition table on
/// 22 values fills the bound on the declarations of a module, 380 KB of 393 KB.
/// Every proof worker stays within its time and memory budget.
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn finite_tables_prove_up_to_the_declaration_bound() {
    let s = Scratch::empty("verification mode finite budget");
    s.write_package("app", &finite_table(22), "");
    let receipt = |mode| {
        let started = std::time::Instant::now();
        let output = s
            .cli()
            .args(["check", "--manifest-path", "app/Vastitas.toml", mode])
            .args(TARGET)
            .output()
            .unwrap();
        let seconds = started.elapsed().as_secs_f64();
        common::success(&output);
        let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(receipt["status"], "passed", "{receipt}");
        assert_eq!(receipt["integer_result"], "1", "{receipt}");
        let label = format!("table of 22 values {mode}");
        print_workers(&label, seconds, &receipt);
        finite_replay_margin(&label, &receipt);
        receipt
    };
    let fast = receipt("--mode=fast");
    let official = receipt("--mode=official");
    for field in ["llvm_sha256", "revision_sha256", "certificate"] {
        assert_eq!(fast[field], official[field], "{field}");
    }
}

/// The kernel prints a storage module of at most 10,240 bytes. The numerical
/// example of the book prints 13,773 bytes (#1071).
#[test]
fn storage_modules_beyond_the_kernel_bound_fail_before_any_proof() {
    let s = Scratch::empty("verification mode storage bound");
    s.copy_sources(
        &common::root().join("examples/packages/numerical/numerical"),
        "app",
        &[],
    );
    for mode in ["--mode=fast", "--mode=official"] {
        let output = s
            .cli()
            .args(["check", "--manifest-path", "app/Vastitas.toml", mode])
            .args(TARGET)
            .output()
            .unwrap();
        let stderr = expect_code(&output, "E_VERIFY");
        assert!(
            stderr.contains("storage LLVM modules of at most 10240 bytes"),
            "{stderr}"
        );
        assert!(output.stdout.is_empty());
    }
}

/// Needs the pinned Lean toolchain and the built proof oracle; the compiler
/// proof jobs of CI run it. Both modes prove two storage programs of the
/// resources row, owned F64 and complex payloads and a nested literal branch
/// with a shared join, and two of the tensor row, the complex binary32
/// matrix-column contraction and the real rank-three packing and contraction
/// of the book's example. The numerical example selects the diagonal
/// adjoint without the pairing. The kernel checks the step graph and prints
/// every byte of each storage module.
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn storage_programs_prove_their_modules_in_both_modes() {
    let s = Scratch::empty("verification mode storage");
    let root = common::root();
    let packing = root.join("examples/packages/numerical/tensor-packing/src");
    s.copy_sources(
        &root.join("examples/packages/storage/payloads"),
        "payloads",
        &[],
    );
    s.write_package(
        "branch",
        include_str!("../llvm/fixtures/StorageBranch.vast"),
        "",
    );
    s.copy_sources(&root.join("llvm/fixtures/tensor-column"), "column", &[]);
    // The proof fixture selects the real half of the packing example (#1071).
    s.write_package(
        "packing",
        "mod profiles; mod real;\nresource fn main() -> Int {\n    call real::product() -> ();\n    value { 0 }\n}\n",
        "",
    );
    s.copy_sources(&packing.join("profiles"), "packing/profiles", &[]);
    s.copy_sources(&packing.join("real"), "packing/real", &[]);
    let diagonal = root.join("examples/packages/numerical/diagonal-metrics/src");
    s.write_package(
        "adjoint",
        "mod profiles; mod real;\nresource fn main() -> Int {\n    call real::exercise() -> ();\n    value { 0 }\n}\n",
        "",
    );
    s.copy_sources(&diagonal.join("profiles"), "adjoint/profiles", &[]);
    s.write(
        "adjoint/real/mod.vast",
        &common::adjoint_only(&common::read(&diagonal.join("real/mod.vast"))),
    );
    let publication = s
        .command("check", "adjoint/Vastitas.toml")
        .arg("--llvm-proof-input")
        .args(TARGET)
        .output()
        .unwrap();
    common::success(&publication);
    let proof: serde_json::Value = serde_json::from_slice(&publication.stdout).unwrap();
    assert_eq!(proof["llvm"]["kind"], "storage-program");
    let ir = proof["llvm"]["ir"].as_str().unwrap();
    assert!(ir.contains("call i32 @vq_storage_diagonal_adjoint("));
    let digest = format!("{:x}", sha2::Sha256::digest(ir));
    for (package, value) in [
        ("payloads", "0"),
        ("branch", "42"),
        ("column", "0"),
        ("packing", "0"),
        ("adjoint", "0"),
    ] {
        let manifest = format!("{package}/Vastitas.toml");
        let receipt = |mode| {
            let started = std::time::Instant::now();
            let output = s
                .cli()
                .args(["check", "--manifest-path", &manifest, mode])
                .args(TARGET)
                .output()
                .unwrap();
            let seconds = started.elapsed().as_secs_f64();
            common::success(&output);
            let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(receipt["status"], "passed", "{receipt}");
            assert_eq!(
                receipt["endpoint"],
                "checked storage call schedule and complete LLVM bytes"
            );
            assert_eq!(
                receipt["runtime_abi"],
                "hosted storage runtime calls and i32 exit status"
            );
            assert_eq!(receipt["public_source_program_checked"], true);
            assert_eq!(receipt["integer_result"], value);
            if package == "adjoint" {
                assert_eq!(receipt["llvm_sha256"], digest);
            }
            print_workers(&format!("{package} {mode}"), seconds, &receipt);
            receipt
        };
        let fast = receipt("--mode=fast");
        let official = receipt("--mode=official");
        assert_eq!(official["official_replay"], true);
        for field in [
            "llvm_sha256",
            "revision_sha256",
            "certificate",
            "bytes",
            "exported_declarations",
            "physical_inputs",
        ] {
            assert!(!fast[field].is_null(), "{field}");
            assert_eq!(fast[field], official[field], "{field}");
        }
    }
}

/// The proofs import the oracle and the kernel library beside it. Without a
/// usable one the error names what is missing, and no proof worker starts
/// (#1179).
#[test]
fn an_unbuilt_oracle_is_rejected_before_any_proof_worker() {
    let s = Scratch::empty("verification mode oracle");
    s.write("lib.vast", "fn helper(x: Int) -> Int { x + 1 }");
    s.write("main.vast", "fn main() -> Int { helper(2) }");
    s.write("lean/.keep", "");
    for (compiled, reasons) in [
        ("", ["the proof oracle ", "is not built; run `lake -d "]),
        (
            "lean/.lake/build/lib/lean/VastitasOracle/Capture.olean",
            [
                "lean-kernel of the proof oracle is not built",
                "run `lake -d ",
            ],
        ),
        (
            "lean-kernel/.lake/build/lib/lean/VastitasKernel/ExactModelSource.olean",
            ["belongs to another version", "set VASTITAS_ORACLE_ROOT"],
        ),
    ] {
        if !compiled.is_empty() {
            s.write(compiled, "");
        }
        for mode in ["--mode=fast", "--mode=official"] {
            let output = s
                .cli()
                .args(["check", "main.vast", "--lib", "lib.vast", mode])
                .args(TARGET)
                .env("VASTITAS_ORACLE_ROOT", s.0.join("lean"))
                .output()
                .unwrap();
            let stderr = expect_code(&output, "E_VERIFY");
            for reason in reasons {
                assert!(stderr.contains(reason), "{stderr}");
            }
            assert!(output.stdout.is_empty());
        }
    }
}

/// An oracle that was compiled from other sources can state another certificate
/// than the one of this version. The capture worker of such an oracle reports
/// their digest, and the driver starts no proof.
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn an_oracle_of_other_sources_is_rejected_after_its_capture() {
    let s = Scratch::empty("verification mode other oracle");
    s.write("main.vast", "fn main() -> Int { 2 + 3 }");
    // The kernel package is this one, and only the capture module differs.
    std::os::unix::fs::symlink(common::root().join("lean-kernel"), s.0.join("lean-kernel"))
        .unwrap();
    let module = "lean/.lake/build/lib/lean/VastitasOracle/Capture.olean";
    s.write(module, "");
    let toolchain = std::fs::read_to_string(common::root().join("lean-kernel/lean-toolchain"));
    for reported in ["(\"oracle\",\"0123456789abcdef\"),", ""] {
        s.write(
            "Capture.lean",
            &format!(
                "import Lean\nopen Lean\nnamespace VastitasOracle.Capture\n\
                 def run (_ : List String) : IO Unit := IO.println (Json.mkObj [{reported} \
                 (\"kind\",\"program\")]).compress\n"
            ),
        );
        let output = std::process::Command::new("lean")
            .arg(format!("+{}", toolchain.as_ref().unwrap().trim()))
            .args(["Capture.lean", "-o", module])
            .current_dir(&s.0)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        for mode in ["--mode=fast", "--mode=official"] {
            let output = s
                .cli()
                .args(["check", "main.vast", mode])
                .args(TARGET)
                .env("VASTITAS_ORACLE_ROOT", s.0.join("lean"))
                .output()
                .unwrap();
            let stderr = expect_code(&output, "E_VERIFY");
            assert!(
                stderr.contains("was compiled from other sources than those of this compiler"),
                "{stderr}"
            );
            assert!(stderr.contains("run `lake -d "), "{stderr}");
            assert!(output.stdout.is_empty());
        }
    }
}

/// The texts with a decoder trigger share one scan budget, so the public
/// source proof rejects two texts that exceed it together before any proof,
/// though each alone would fit.
#[test]
fn source_texts_with_triggers_beyond_the_scan_budget_fail_closed_before_any_proof() {
    let s = Scratch::empty("verification mode triggers");
    let half = SCANNED_BYTES / 2;
    // A trigger in a comment of the library and in a name of the entry, each
    // padded by a trailing comment.
    s.write(
        "lib.vast",
        &padded(
            "// a resource\nfn helper(x: Int) -> Int { x + 1 }\n//",
            half,
        ),
    );
    s.write(
        "main.vast",
        &padded(
            "fn reindexed(x: Int) -> Int { helper(x) }\nfn main() -> Int { reindexed(2) }\n//",
            half + 1,
        ),
    );
    for mode in ["--mode=fast", "--mode=official"] {
        let output = s
            .cli()
            .args(["check", "main.vast", "--lib", "lib.vast", mode])
            .args(TARGET)
            .output()
            .unwrap();
        let stderr = expect_code(&output, "E_VERIFY");
        assert!(
            stderr.contains("outside the certified source fragment")
                && stderr.contains(&format!("scans at most {SCANNED_BYTES} bytes of texts")),
            "{stderr}"
        );
        assert!(output.stdout.is_empty());
    }
}

/// A program with exact declarations or realizations has a request, and the
/// package walk scans every text with it. A package whose texts exceed the scan
/// budget together fails before any proof, though its library holds no
/// trigger. (The frontend admits a request only in a package.)
#[test]
fn source_requests_beyond_the_scan_budget_fail_closed_before_any_proof() {
    let s = Scratch::empty("verification mode requests");
    let entry = format!(
        "mod quiet;\n{}",
        include_str!("../llvm/fixtures/SingleIdentity.vast")
    );
    s.write_package("app", &entry, "");
    s.write(
        "app/quiet.vast",
        &padded("// quiet\n//", SCANNED_BYTES + 1 - entry.len()),
    );
    for mode in ["--mode=fast", "--mode=official"] {
        let output = s
            .cli()
            .args(["check", "--manifest-path", "app/Vastitas.toml", mode])
            .args(TARGET)
            .output()
            .unwrap();
        let stderr = expect_code(&output, "E_VERIFY");
        assert!(
            stderr.contains("outside the certified source fragment")
                && stderr.contains(&format!("scans at most {SCANNED_BYTES} bytes of texts")),
            "{mode}: {stderr}"
        );
        assert!(output.stdout.is_empty());
    }
}

/// `text` followed by `x` up to `size` bytes.
fn padded(text: &str, size: usize) -> String {
    format!("{text}{}", "x".repeat(size - text.len()))
}

/// `program`, a decoder trigger and comment lines, exactly `size` bytes in
/// all. A function follows each 22 comment lines, about 1 KiB, because the
/// scan reads a run of comments with the token after it as one step. The
/// proof of a program's operator names grows with its functions (#1061), so
/// the text keeps them few and the scan dominates.
fn scan_text(program: &str, size: usize) -> String {
    let mut text = format!("{program}// indexed\n");
    for index in 0.. {
        let unit = format!(
            "{}fn f{index}(x: Int) -> Int {{ x }}\n",
            "// a line of comment text in a scanned file\n".repeat(22)
        );
        if text.len() + unit.len() + 2 > size {
            break;
        }
        text.push_str(&unit);
    }
    text.push_str("//");
    padded(&text, size)
}

/// Needs the pinned Lean toolchain and the built proof oracle; the compiler
/// proof job of CI runs it.
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn both_modes_prove_the_same_obligations_and_name_their_checker() {
    let s = Scratch::empty("verification mode replay");
    s.write(
        "main.vast",
        include_str!("../llvm/fixtures/BoxedProgram.vast"),
    );
    let receipt = |mode| {
        let output = s
            .cli()
            .args(["check", "main.vast", mode])
            .args(TARGET)
            .output()
            .unwrap();
        common::success(&output);
        serde_json::from_slice::<serde_json::Value>(&output.stdout).unwrap()
    };
    let fast = receipt("--mode=fast");
    let official = receipt("--mode=official");
    // A repeated check of the same program reruns every proof phase: no cache
    // hit or digest equality skips a per-build obligation.
    let again = receipt("--mode=fast");
    let phases = |receipt: &serde_json::Value| {
        receipt["phases"]
            .as_array()
            .unwrap()
            .iter()
            .map(|phase| {
                assert_eq!(phase["status"], "passed", "{phase}");
                phase["phase"].as_str().unwrap().to_owned()
            })
            .collect::<Vec<_>>()
    };
    assert!(phases(&fast).iter().any(|phase| phase == "nanoda"));
    assert_eq!(phases(&fast), phases(&again));
    // Both receipts name the versioned Fast coverage ledger they used.
    let ledger = include_bytes!("../config/fast-coverage.json");
    let coverage = serde_json::json!({
        "version": 1,
        "sha256": format!("{:x}", sha2::Sha256::digest(ledger)),
    });
    for (receipt, mode, verifier, official_kernel) in [
        (&fast, "fast", "nanoda 0.4.19", false),
        (&official, "official", "Lean 4.35.0 leanchecker", true),
    ] {
        assert_eq!(receipt["status"], "passed", "{receipt}");
        assert_eq!(receipt["mode"], mode);
        assert_eq!(receipt["verifier"], verifier);
        assert_eq!(receipt["official_kernel_checked"], official_kernel);
        assert_eq!(receipt["official_replay"], official_kernel);
        assert_eq!(receipt["public_source_program_checked"], true);
        assert_eq!(receipt["fast_coverage"], coverage);
        assert_eq!(
            receipt["integer_result"],
            "-226854911280625642308916404954512140972"
        );
    }
    // The two modes seal the same certificate for the same module, revision
    // and physical input; only the checker that replays it differs.
    for field in [
        "llvm_sha256",
        "revision_sha256",
        "certificate",
        "bytes",
        "functions",
        "exported_declarations",
        "physical_inputs",
    ] {
        assert!(!fast[field].is_null(), "{field}");
        assert_eq!(fast[field], official[field], "{field}");
        assert_eq!(fast[field], again[field], "{field}");
    }
}

/// Needs the pinned Lean toolchain and the built proof oracle; the compiler
/// proof job of CI runs it. The capture process also traces the package
/// manifests up to 1 MiB in all, and a larger manifest has a trace process of
/// its own (#1029). The app depends on a package that it never calls and
/// whose root module is one comment; its proof once failed in Lean, with and
/// without the large manifest (#1032).
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn package_manifests_are_traced_with_the_capture_or_alone() {
    let s = Scratch::empty("verification manifest traces");
    s.write_package(
        "app",
        include_str!("../llvm/fixtures/BoxedProgram.vast"),
        "dep = { path = \"../dep\" }",
    );
    s.write_package("dep", "// A dependency.\n", "");
    let receipt = || {
        let output = s
            .cli()
            .args([
                "check",
                "--manifest-path",
                "app/Vastitas.toml",
                "--mode=fast",
            ])
            .args(TARGET)
            .output()
            .unwrap();
        common::success(&output);
        let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(receipt["status"], "passed", "{receipt}");
        assert_eq!(receipt["public_source_program_checked"], true);
        let phases: Vec<String> = receipt["phases"]
            .as_array()
            .unwrap()
            .iter()
            .map(|phase| phase["phase"].as_str().unwrap().to_owned())
            .filter(|phase| phase == "capture" || phase.starts_with("sourcetrace"))
            .collect();
        (receipt, phases)
    };
    let (small, phases) = receipt();
    assert_eq!(phases, ["capture"]);

    // One byte over the budget, with a one-line comment before the package
    // table: the manifest is traced alone, and the proof still covers it.
    let manifest = s.0.join("app/Vastitas.toml");
    let text = std::fs::read_to_string(&manifest).unwrap();
    let pad = (1 << 20) + 1 - text.len() - "# \n".len();
    let comment = format!("# {}{}\n", "é".repeat(pad / 2), "x".repeat(pad % 2));
    std::fs::write(&manifest, comment + &text).unwrap();
    assert_eq!(std::fs::metadata(&manifest).unwrap().len(), (1 << 20) + 1);
    let (large, phases) = receipt();
    assert_eq!(phases, ["capture", "sourcetrace1"]);
    assert_eq!(small["llvm_sha256"], large["llvm_sha256"]);
    assert_ne!(small["certificate"], large["certificate"]);
}

/// Writes a package `app` that depends on `dep` under `dir`, as
/// `source-dependency` in `tests/fixtures/verification` does.
fn write_dependency(s: &Scratch, dir: &str) {
    s.write(
        &format!("{dir}/Vastitas.toml"),
        "[package]\nedition=\"2026\"\nname=\"app\"\nversion=\"0.1.0\"\nroot=\"main.vast\"\n[dependencies]\ndep={path=\"dep\"}\n",
    );
    s.write(
        &format!("{dir}/main.vast"),
        "pub fn main() -> Int { dep::units::helper(21) }\n",
    );
    s.write(
        &format!("{dir}/dep/Vastitas.toml"),
        "[package]\nedition=\"2026\"\nname=\"dep\"\nversion=\"0.1.0\"\nroot=\"main.vast\"\n",
    );
    s.write(&format!("{dir}/dep/main.vast"), "pub mod units;\n");
    s.write(
        &format!("{dir}/dep/units.vast"),
        "pub fn helper(x: Int) -> Int { x + x }\n",
    );
}

/// The request names each file of a package by the package's name and
/// version and the file's path in the package (#1046), so the same packages
/// in two directories give the same proof input, byte for byte.
#[test]
fn packages_at_two_locations_give_one_proof_input() {
    let s = Scratch::empty("verification package location");
    let near = "near";
    let far = "a much longer directory/with spaces and é/near";
    write_dependency(&s, near);
    write_dependency(&s, far);
    let input = |dir: &str| {
        let output = s
            .cli()
            .args(["check", "--manifest-path", &format!("{dir}/Vastitas.toml")])
            .arg("--llvm-proof-input")
            .args(TARGET)
            .output()
            .unwrap();
        common::success(&output);
        output.stdout
    };
    let first = input(near);
    assert_eq!(first, input(far));
    let text = String::from_utf8(first).unwrap();
    assert!(
        text.contains(r#""root":"app@0.1.0/Vastitas.toml""#),
        "{text}"
    );
    assert!(
        text.contains(r#""target":"dep@0.1.0/Vastitas.toml""#),
        "{text}"
    );
    assert!(!text.contains(s.0.to_str().unwrap()), "{text}");
}

/// Needs the pinned Lean toolchain and the built proof oracle; the compiler
/// proof job of CI runs it. The same packages in two directories seal one
/// certificate with the same revision and declarations (#1046).
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn packages_at_two_locations_seal_one_certificate() {
    let s = Scratch::empty("verification package certificate");
    let near = "near";
    let far = "a much longer directory/with spaces and é/near";
    write_dependency(&s, near);
    write_dependency(&s, far);
    let receipt = |dir: &str| {
        let output = s
            .cli()
            .args(["check", "--manifest-path", &format!("{dir}/Vastitas.toml")])
            .arg("--mode=fast")
            .args(TARGET)
            .output()
            .unwrap();
        common::success(&output);
        let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(receipt["status"], "passed", "{receipt}");
        assert_eq!(receipt["public_source_program_checked"], true);
        assert_eq!(receipt["integer_result"], "42");
        receipt
    };
    let (first, second) = (receipt(near), receipt(far));
    for field in [
        "llvm_sha256",
        "revision_sha256",
        "certificate",
        "exported_declarations",
        "physical_inputs",
    ] {
        assert!(!first[field].is_null(), "{field}");
        assert_eq!(first[field], second[field], "{field}");
    }
}

/// Needs the pinned Lean toolchain and the built proof oracle; the compiler
/// proof job of CI runs it. The kernel scans the entry and the library, whose
/// texts contain decoder triggers, in both modes.
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn both_modes_scan_texts_with_triggers_in_the_kernel() {
    let s = Scratch::empty("verification mode scan");
    s.write(
        "lib.vast",
        "// a resource library\nfn helper(x: Int) -> Int { x + 1 }\n",
    );
    s.write(
        "main.vast",
        "// indexed entry\nfn main() -> Int { helper(41) }\n",
    );
    let receipt = |mode| {
        let output = s
            .cli()
            .args(["check", "main.vast", "--lib", "lib.vast", mode])
            .args(TARGET)
            .output()
            .unwrap();
        common::success(&output);
        let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(receipt["status"], "passed", "{receipt}");
        assert_eq!(receipt["public_source_program_checked"], true);
        assert_eq!(receipt["integer_result"], "42");
        receipt
    };
    let fast = receipt("--mode=fast");
    let official = receipt("--mode=official");
    for field in ["llvm_sha256", "revision_sha256", "certificate"] {
        assert_eq!(fast[field], official[field], "{field}");
    }
}

/// Needs the pinned Lean toolchain and the built proof oracle; CI runs it on
/// Linux for every pull request and on macOS every week (#1038). The kernel
/// checks the scan of a text with a decoder trigger in segments, so both modes
/// prove texts of increasing size up to the scan budget and seal one
/// certificate. A comment longer than a segment is one scan step, so both
/// modes reject it. A file whose only function is `main` is outside the boxed
/// fragment, so the rejected text has a helper. Each mode's workers are
/// printed for the CI log.
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn scanned_texts_prove_in_segments_up_to_the_scan_budget() {
    let s = Scratch::empty("verification mode scan budget");
    for size in [SCANNED_BYTES / 4, SCANNED_BYTES / 2, SCANNED_BYTES] {
        let name = format!("scan{size}.vast");
        s.write(&name, &scan_text("fn main() -> Int { 0 }\n", size));
        let receipt = |mode| {
            let started = std::time::Instant::now();
            let output = s
                .cli()
                .args(["check", &name, mode])
                .args(TARGET)
                .output()
                .unwrap();
            let seconds = started.elapsed().as_secs_f64();
            common::success(&output);
            let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(receipt["status"], "passed", "{receipt}");
            assert_eq!(receipt["public_source_program_checked"], true);
            assert_eq!(receipt["integer_result"], "0");
            print_workers(&format!("{name} {mode}"), seconds, &receipt);
            receipt
        };
        let fast = receipt("--mode=fast");
        let official = receipt("--mode=official");
        for field in ["llvm_sha256", "revision_sha256", "certificate"] {
            assert_eq!(fast[field], official[field], "{name} {field}");
        }
    }
    s.write(
        "step.vast",
        &format!(
            "// indexed\n//{}\nfn keep(x: Int) -> Int {{ x }}\nfn main() -> Int {{ keep(0) }}\n",
            "x".repeat(SCAN_SEGMENT_BYTES)
        ),
    );
    for mode in ["--mode=fast", "--mode=official"] {
        let output = s
            .cli()
            .args(["check", "step.vast", mode])
            .args(TARGET)
            .output()
            .unwrap();
        let stderr = expect_code(&output, "E_VERIFY");
        assert!(
            stderr.contains(&format!(
                "scans at most {SCAN_SEGMENT_BYTES} bytes in one segment"
            )),
            "{stderr}"
        );
        assert!(output.stdout.is_empty());
    }
}

/// Flat programs of `functions` one-line functions, whose `main` returns 0.
fn one_line_functions(functions: usize) -> String {
    use std::fmt::Write as _;
    let mut source = String::new();
    for i in 0..functions {
        writeln!(source, "fn f{i}(x: Int) -> Int {{ x + {i} }}").unwrap();
    }
    writeln!(
        source,
        "fn main() -> Int {{ f{}(1) - {functions} }}",
        functions - 1
    )
    .unwrap();
    source
}

/// Each function has `bindings` consecutive additions. The entry calls
/// the last one and subtracts its value. The proof checks all the bodies.
fn let_bindings(functions: usize, bindings: usize) -> String {
    use std::fmt::Write as _;
    let mut body = String::new();
    let mut sum = 1;
    for i in 0..bindings {
        write!(body, "let a{} = a{i} + {}; ", i + 1, i % 10).unwrap();
        sum += i % 10;
    }
    let mut source = String::new();
    for i in 0..functions {
        writeln!(source, "fn f{i}(a0: Int) -> Int {{ {body}a{bindings} }}").unwrap();
    }
    writeln!(
        source,
        "fn main() -> Int {{ f{}(1) - {sum} }}",
        functions - 1
    )
    .unwrap();
    source
}

/// Needs the pinned Lean toolchain and the built proof oracle; the Linux
/// compiler proof job of CI runs it (#1061, #1068). The number of functions
/// and the statement count of one function grow separately. The 192-binding
/// case used to exceed the operator simplifier's budget, and the 256-binding
/// case the memory of a whole-function printer. The reference capacity test
/// below uses the same assertions for larger modules (#1069).
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn flat_programs_prove_within_the_worker_limits_as_code_grows() {
    let mut programs = Vec::new();
    for functions in [64, 128, 256] {
        programs.push((
            format!("functions{functions}.vast"),
            one_line_functions(functions),
            functions + 1,
        ));
    }
    for bindings in [32, 64, 128, 192, 256] {
        programs.push((
            format!("bindings{bindings}.vast"),
            let_bindings(1, bindings),
            2,
        ));
    }
    check_flat_capacity(programs, 240.0);
}

/// Reference-host measurements, kept separate from the portable runner
/// sizes. The whole sealed export must fit the same time and space budget.
#[test]
#[ignore = "needs the pinned proof tools and a reference capacity run"]
fn flat_programs_prove_beyond_the_original_module_capacity() {
    let mut programs = Vec::new();
    for functions in [520, 780] {
        programs.push((
            format!("functions{functions}.vast"),
            one_line_functions(functions),
            functions + 1,
        ));
    }
    // This shorter source took more memory than 780 one-line functions
    // on the reference Mac before the Fast worker change (#1069).
    let repeated = let_bindings(22, 48);
    assert_eq!(repeated.len(), 20_352);
    programs.push(("long22.vast".into(), repeated, 23));
    // The reference measurements target 120 s even for the replay that has
    // a longer CLI kill limit (#1073).
    check_flat_capacity(programs, 120.0);
}

fn check_flat_capacity(programs: Vec<(String, String, usize)>, official_seconds: f64) {
    const WORKER_BYTES: u64 = 6 << 30;
    let s = Scratch::empty("verification mode code size");
    for (name, source, functions) in programs {
        assert!(!source.contains("resource") && !source.contains("indexed"));
        s.write(&name, &source);
        let receipt = |mode| {
            let started = std::time::Instant::now();
            let output = s
                .cli()
                .args(["check", &name, mode])
                .args(TARGET)
                .output()
                .unwrap();
            let seconds = started.elapsed().as_secs_f64();
            common::success(&output);
            let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(receipt["status"], "passed", "{receipt}");
            assert_eq!(receipt["public_source_program_checked"], true);
            assert_eq!(receipt["integer_result"], "0");
            assert_eq!(receipt["functions"], functions, "{name}");
            assert_eq!(
                receipt["official_kernel_checked"],
                mode == "--mode=official"
            );
            if mode == "--mode=fast" {
                assert!(receipt["exported_declarations"].as_u64().unwrap() > 0);
                assert_eq!(
                    receipt["checked_declarations"],
                    receipt["exported_declarations"]
                );
            }
            print_workers(&format!("{name} {mode}"), seconds, &receipt);
            for phase in receipt["phases"].as_array().unwrap() {
                let label = format!("{name} {mode} {}", phase["phase"]);
                let wall = phase["wall_seconds"].as_f64().unwrap();
                let rss = phase["peak_rss_bytes"].as_u64().unwrap();
                let limit = if phase["phase"] == "official_export" {
                    official_seconds
                } else {
                    120.0
                };
                assert!(wall <= limit, "{label}: {wall} s exceeds {limit} s");
                assert!(rss <= WORKER_BYTES, "{label}: {rss} bytes exceeds 6 GiB");
            }
            receipt
        };
        let fast = receipt("--mode=fast");
        let official = receipt("--mode=official");
        for field in ["llvm_sha256", "revision_sha256", "certificate"] {
            assert!(!fast[field].is_null(), "{name}: missing {field}");
            assert_eq!(fast[field], official[field], "{name} {field}");
        }
    }
}

/// Needs the pinned Lean toolchain and the built proof oracle; CI runs it on
/// Linux for every pull request and on macOS every week (#1039). Ten of the 16
/// standard library modules that the package reads contain a decoder trigger,
/// so the kernel scans their texts (#282). The package's entry has a trigger
/// too, and its comments fill the scan budget exactly (#1038); both modes
/// reject a byte more before any proof (#1062). Both modes must seal the same
/// certificate, and the CLI rejects the program when any proof worker exceeds
/// its 120-second limit. Each mode's workers are printed for the CI log.
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn std_dependent_packages_scan_texts_with_triggers_in_the_kernel() {
    let s = Scratch::empty("verification mode stdlib");
    s.copy_stdlib(&common::STDLIB_PACKAGES, &[]);
    let library = scanned_bytes(&s.0.join("stdlib"));
    let program = "fn keep(x: Int) -> Int { x }\nfn twice(x: Int) -> Int { keep(x) + x }\n\
                   fn main() -> Int { twice(21) - 42 }\n";
    let manifest = "std = { path = \"../stdlib\" }";
    s.write_package(
        "app",
        &scan_text(program, SCANNED_BYTES - library + 1),
        manifest,
    );
    for mode in ["--mode=fast", "--mode=official"] {
        let output = s
            .cli()
            .args(["check", "--manifest-path", "app/Vastitas.toml", mode])
            .args(TARGET)
            .output()
            .unwrap();
        let stderr = expect_code(&output, "E_VERIFY");
        assert!(
            stderr.contains(&format!("scans at most {SCANNED_BYTES} bytes of texts")),
            "{mode}: {stderr}"
        );
        assert!(output.stdout.is_empty(), "{mode}: unexpected proof receipt");
    }
    s.write_package(
        "app",
        &scan_text(program, SCANNED_BYTES - library),
        manifest,
    );
    let receipt = |mode| {
        let started = std::time::Instant::now();
        let output = s
            .cli()
            .args(["check", "--manifest-path", "app/Vastitas.toml", mode])
            .args(TARGET)
            .output()
            .unwrap();
        let seconds = started.elapsed().as_secs_f64();
        common::success(&output);
        let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(receipt["status"], "passed", "{receipt}");
        assert_eq!(receipt["public_source_program_checked"], true);
        assert_eq!(receipt["integer_result"], "0");
        assert_eq!(receipt["physical_inputs"], 23);
        print_workers(mode, seconds, &receipt);
        receipt
    };
    let fast = receipt("--mode=fast");
    let official = receipt("--mode=official");
    for field in [
        "llvm_sha256",
        "revision_sha256",
        "certificate",
        "exported_declarations",
    ] {
        assert_eq!(fast[field], official[field], "{field}");
    }
}

/// The four identity realizations of the numerical row, with the standard
/// library. Each has a request of exact declarations or realizations, so the
/// kernel scans every text of the package walk with it, and both modes replay
/// the same certificate.
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn numerical_identity_programs_prove_their_modules_in_both_modes() {
    let s = Scratch::empty("verification mode numerical");
    s.copy_stdlib(&common::STDLIB_PACKAGES, &[]);
    let root = common::root();
    for (package, source) in [
        ("real64", "examples/packages/float-identity/src/main.vast"),
        (
            "complex64",
            "examples/packages/float-complex-identity/src/main.vast",
        ),
        ("real32", "llvm/fixtures/float32-identity/main.vast"),
        (
            "complex32",
            "llvm/fixtures/float32-complex-identity/main.vast",
        ),
    ] {
        s.write_package(
            package,
            &common::read(&root.join(source)),
            "std = { path = \"../stdlib\" }",
        );
        let manifest = format!("{package}/Vastitas.toml");
        let receipt = |mode| {
            let started = std::time::Instant::now();
            let output = s
                .cli()
                .args(["check", "--manifest-path", &manifest, mode])
                .args(TARGET)
                .output()
                .unwrap();
            let seconds = started.elapsed().as_secs_f64();
            common::success(&output);
            let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(receipt["status"], "passed", "{receipt}");
            assert_eq!(
                receipt["endpoint"],
                "checked storage call schedule and complete LLVM bytes"
            );
            assert_eq!(receipt["public_source_program_checked"], true);
            assert_eq!(receipt["integer_result"], "0");
            print_workers(&format!("{package} {mode}"), seconds, &receipt);
            receipt
        };
        let fast = receipt("--mode=fast");
        let official = receipt("--mode=official");
        assert_eq!(official["official_replay"], true);
        for field in [
            "llvm_sha256",
            "revision_sha256",
            "certificate",
            "bytes",
            "exported_declarations",
            "physical_inputs",
        ] {
            assert!(!fast[field].is_null(), "{field}");
            assert_eq!(fast[field], official[field], "{field}");
        }
    }
}

/// A request makes the kernel scan every text of the package walk, so the
/// standard library and the entry share the scan budget. The complex binary64
/// identity, padded with exact declarations to fill the budget, proves in both
/// modes; one byte more fails before any proof.
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn source_requests_prove_up_to_the_scan_budget() {
    let s = Scratch::empty("verification mode request budget");
    s.copy_stdlib(&common::STDLIB_PACKAGES, &[]);
    let library = source_bytes(&s.0.join("stdlib"));
    let identity = common::read(
        &common::root().join("examples/packages/float-complex-identity/src/main.vast"),
    );
    let manifest = "std = { path = \"../stdlib\" }";
    s.write_package(
        "app",
        &request_text(&identity, SCANNED_BYTES - library + 1),
        manifest,
    );
    for mode in ["--mode=fast", "--mode=official"] {
        let output = s
            .cli()
            .args(["check", "--manifest-path", "app/Vastitas.toml", mode])
            .args(TARGET)
            .output()
            .unwrap();
        let stderr = expect_code(&output, "E_VERIFY");
        assert!(
            stderr.contains(&format!("scans at most {SCANNED_BYTES} bytes of texts")),
            "{mode}: {stderr}"
        );
        assert!(output.stdout.is_empty(), "{mode}: unexpected proof receipt");
    }
    s.write_package(
        "app",
        &request_text(&identity, SCANNED_BYTES - library),
        manifest,
    );
    let receipt = |mode| {
        let started = std::time::Instant::now();
        let output = s
            .cli()
            .args(["check", "--manifest-path", "app/Vastitas.toml", mode])
            .args(TARGET)
            .output()
            .unwrap();
        let seconds = started.elapsed().as_secs_f64();
        common::success(&output);
        let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(receipt["status"], "passed", "{receipt}");
        assert_eq!(receipt["public_source_program_checked"], true);
        assert_eq!(receipt["integer_result"], "0");
        print_workers(mode, seconds, &receipt);
        receipt
    };
    let fast = receipt("--mode=fast");
    let official = receipt("--mode=official");
    for field in [
        "llvm_sha256",
        "revision_sha256",
        "certificate",
        "exported_declarations",
        "physical_inputs",
    ] {
        assert_eq!(fast[field], official[field], "{field}");
    }
}

/// `program`, then exact declarations after runs of comment lines, exactly
/// `size` bytes in all. Each declaration joins the program's request. One
/// follows each 22 comment lines, about 1 KiB, because the scan reads a run of
/// comments with the token after it as one step.
fn request_text(program: &str, size: usize) -> String {
    let mut text = program.to_owned();
    for index in 0.. {
        let unit = format!(
            "{}indexed carrier Pad{index} = cauchy_qq;\n",
            "// a line of comment text in a scanned file\n".repeat(22)
        );
        if text.len() + unit.len() + 2 > size {
            break;
        }
        text.push_str(&unit);
    }
    text.push_str("//");
    padded(&text, size)
}

/// The bytes of the source texts under `directory`.
fn source_bytes(directory: &std::path::Path) -> usize {
    let mut total = 0;
    for entry in std::fs::read_dir(directory).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            total += source_bytes(&path);
        } else if path
            .extension()
            .is_some_and(|extension| extension == "vast")
        {
            total += std::fs::read_to_string(&path).unwrap().len();
        }
    }
    total
}

/// The bytes of the source texts under `directory` that contain a decoder
/// trigger.
fn scanned_bytes(directory: &std::path::Path) -> usize {
    let mut total = 0;
    for entry in std::fs::read_dir(directory).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            total += scanned_bytes(&path);
        } else if path
            .extension()
            .is_some_and(|extension| extension == "vast")
        {
            let text = std::fs::read_to_string(&path).unwrap();
            if text.contains("resource") || text.contains("indexed") {
                total += text.len();
            }
        }
    }
    total
}

/// Prints the wall time, the exported declarations and each proof worker of
/// one mode's receipt.
fn print_workers(mode: &str, seconds: f64, receipt: &serde_json::Value) {
    eprintln!(
        "{mode}: {seconds:.1} s, {} exported declarations, verifier {}",
        receipt["exported_declarations"], receipt["verifier"]
    );
    for phase in receipt["phases"].as_array().unwrap() {
        eprintln!(
            "  {}: {:.1} s, {:.2} GiB peak RSS",
            phase["phase"].as_str().unwrap(),
            phase["wall_seconds"].as_f64().unwrap(),
            phase["peak_rss_bytes"].as_f64().unwrap() / f64::from(1u32 << 30),
        );
    }
}

/// The certificate binds the files as they are when the proof begins. A
/// kernel that changes one after its check stands for any other writer.
#[test]
fn a_source_that_changes_after_the_check_gets_no_certificate() {
    for package in [false, true] {
        let s = Scratch::empty("verification source change");
        let text = "fn main() -> Int { 2 + 3 }";
        s.write("main.vast", text);
        s.write(
            "Vastitas.toml",
            "[package]\nedition = \"2026\"\nname = 'app'\nversion = '0.1.0'\nroot = 'main.vast'\n",
        );
        let kernel = s.0.join("kernel");
        common::executable(
            &kernel,
            &format!(
                "#!/bin/sh\n\"{}\" \"$@\"\nstatus=$?\nprintf '%s' \"$NEXT\" > main.vast\nexit $status\n",
                common::kernel_path().display()
            ),
        );
        for (next, reason) in [
            ("fn main() -> Int { 3 + 2 }", "source bytes changed"),
            ("fn main() -> Int { 2 + 3 } ", "source bytes changed"),
            ("fn main() -> Int {", "E_PARSE"),
        ] {
            s.write("main.vast", text);
            let mut command = s.cli();
            command.arg("check");
            if package {
                command.args(["--manifest-path", "Vastitas.toml"]);
            } else {
                command.arg("main.vast");
            }
            let output = command
                .arg("--mode=fast")
                .args(TARGET)
                .env("VASTITAS_KERNEL", &kernel)
                .env("NEXT", next)
                .output()
                .unwrap();
            let stderr = expect_code(&output, "E_VERIFY");
            assert!(stderr.contains(reason), "{stderr}");
        }
    }
}

/// The same for the files that select the modules of a package.
#[test]
fn a_package_that_changes_after_the_check_gets_no_certificate() {
    for (change, reason) in [
        (
            "echo '# comment' >> app/Vastitas.toml",
            "source bytes changed",
        ),
        (
            "sed 's#\\.\\./dep#../other#' app/Vastitas.toml > new && mv new app/Vastitas.toml",
            "source bytes changed",
        ),
        ("mv other/main.vast dep/main.vast", "source bytes changed"),
        (
            "mkdir app/inner && cp app/inner.vast app/inner/mod.vast",
            "ambiguous module",
        ),
        ("rm app/inner.vast", "E_INPUT"),
    ] {
        let s = Scratch::empty("verification package change");
        s.write_package(
            "app",
            "mod inner;\nuse dep::two;\nfn main() -> Int { two() + 3 }",
            "dep = { path = '../dep' }",
        );
        s.write("app/inner.vast", "pub fn unused() -> Int { 1 }");
        s.write_package("dep", "pub fn two() -> Int { 2 }", "");
        s.write_package("other", "pub fn two() -> Int { 1 + 1 }", "");
        s.write(
            "other/Vastitas.toml",
            &std::fs::read_to_string(s.0.join("dep/Vastitas.toml")).unwrap(),
        );
        let kernel = s.0.join("kernel");
        common::executable(
            &kernel,
            &format!(
                "#!/bin/sh\n\"{}\" \"$@\"\nstatus=$?\n{{ {change}; }} >&2\nexit $status\n",
                common::kernel_path().display()
            ),
        );
        let output = s
            .command("check", "app/Vastitas.toml")
            .arg("--mode=fast")
            .args(TARGET)
            .env("VASTITAS_KERNEL", &kernel)
            .output()
            .unwrap();
        let stderr = expect_code(&output, "E_VERIFY");
        assert!(stderr.contains(reason), "{change}: {stderr}");
    }
}

/// A signal while the files are read again is no failed verification.
#[test]
fn an_interrupted_second_read_is_no_rejection() {
    use nix::sys::signal::{Signal, kill};
    use std::time::{Duration, Instant};
    let s = Scratch::empty("verification interrupt");
    let main = "fn main() -> Int { 2 + 3 }";
    s.write_package("small", main, "");
    let request = common::captured_bytes(s.command("check", "small/Vastitas.toml"));
    let mut proof_input = std::process::Command::new(common::kernel_path())
        .args(["llvm-proof-input", TARGET[1], TARGET[3]])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    std::io::Write::write_all(&mut proof_input.stdin.take().unwrap(), &request).unwrap();
    let response = proof_input.wait_with_output().unwrap().stdout;
    std::fs::write(s.0.join("response"), response).unwrap();
    // The answer for the small package makes the frontend's second run the
    // longest stage. A signal in another stage has the same report.
    let functions: String = (0..20_000)
        .map(|i| format!("fn f{i}(x: Int) -> Int {{ let y = x + {i}; y * 2 + x }}\n"))
        .collect();
    s.write_package("app", &format!("{main}\n{functions}"), "");
    let kernel = s.0.join("kernel");
    common::executable(
        &kernel,
        "#!/bin/sh\ncat > /dev/null\ncat response\n: > answered\n",
    );
    let mut child = s
        .command("check", "app/Vastitas.toml")
        .arg("--mode=fast")
        .args(TARGET)
        .env("VASTITAS_KERNEL", &kernel)
        .env("VASTITAS_ORACLE_ROOT", s.0.join("absent"))
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(60);
    while !s.0.join("answered").exists() {
        assert!(Instant::now() < deadline, "the kernel did not start");
        assert!(child.try_wait().unwrap().is_none());
        std::thread::sleep(Duration::from_millis(2));
    }
    std::thread::sleep(Duration::from_millis(100));
    kill(
        nix::unistd::Pid::from_raw(child.id() as i32),
        Signal::SIGINT,
    )
    .unwrap();
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(130));
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert_eq!(stderr, "E_INTERRUPTED: compilation interrupted\n");
}
