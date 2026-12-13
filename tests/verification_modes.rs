//! Public `check --mode=fast|official` and `build --llvm-preview --mode`
//! (#282): the flag grammar and the fail-closed boundary of the certified
//! fragment. The check replays of accepted programs run in the compiler proof
//! qualification jobs; the native build replays run in the LLVM workflow.
mod common;
use common::{Scratch, expect_code};

const TARGET: [&str; 4] = [
    "--target-triple",
    "aarch64-apple-darwin",
    "--data-layout",
    "e-m:o-i64:64-n32:64-S128",
];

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
        vec!["build", "main.vast", "--mode=fast", "-o", "main"],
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
        let stderr = expect_code(&run(&args), "E_USAGE");
        if args[0] == "build" && args.len() == 5 {
            assert!(
                stderr.contains("build --mode requires --llvm-preview"),
                "{stderr}"
            );
        }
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
        let output = s
            .cli()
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
        assert!(stderr.contains("--features llvm-native"), "{stderr}");
        assert!(output.stdout.is_empty() && !s.0.join("main").exists());
    }
}

#[cfg(feature = "llvm-native")]
#[test]
fn build_modes_install_nothing_outside_the_certified_fragment() {
    let s = Scratch::empty("verification mode native fragment");
    s.write("main.vast", "fn main() -> Int { 2 + 3 }");
    s.write("lib.vast", "fn helper(x: Int) -> Int { x + 1 }");
    // The kernel scans a text with a trigger up to 8,192 bytes; this one has
    // a byte more, in a trailing comment.
    let library = "fn main() -> Int { helper(2) }\n// indexed\n//";
    s.write(
        "library.vast",
        &format!("{library}{}", "x".repeat(8193 - library.len())),
    );
    for mode in ["--mode=fast", "--mode=official"] {
        for (input, expected) in [
            (&["main.vast"][..], "outside the certified fragment"),
            (
                &["library.vast", "--lib", "lib.vast"],
                "scans at most 8192 bytes",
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
            "finite execution model and complete LLVM bytes"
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

#[test]
fn both_modes_fail_closed_outside_the_certified_fragment() {
    let s = Scratch::empty("verification mode fragment");
    s.write("main.vast", "fn main() -> Int { 2 + 3 }");
    s.write_package("app", "fn main() -> Int { 2 + 3 }", "");
    for mode in ["--mode=fast", "--mode=official"] {
        for input in [
            &["main.vast"][..],
            &["--manifest-path", "app/Vastitas.toml"],
        ] {
            let output = s
                .cli()
                .arg("check")
                .args(input)
                .args([mode])
                .args(TARGET)
                .output()
                .unwrap();
            let stderr = expect_code(&output, "E_VERIFY");
            assert!(
                stderr.contains("outside the certified fragment (LLVM publication entry-status)"),
                "{stderr}"
            );
            assert!(output.stdout.is_empty());
        }
    }
}

/// The kernel checks, runs and prints a finite module of at most 8,192 bytes.
/// An addition table on 14 values has 196 rows and a longer module.
#[test]
fn finite_modules_beyond_the_kernel_bound_fail_before_any_proof() {
    let s = Scratch::empty("verification mode finite bound");
    let names: Vec<String> = (0..14).map(|i| format!("d{i}")).collect();
    let mut source = format!(
        "indexed finite D {{ {}; }}\nindexed table plus(D, D) -> D {{\n",
        names.join("; ")
    );
    for (i, a) in names.iter().enumerate() {
        for (j, b) in names.iter().enumerate() {
            source.push_str(&format!("    ({a}, {b}) => d{};\n", (i + j) % 14));
        }
    }
    source.push_str(
        "}\nfn main() -> Int { if finite::lookup::<plus>(D::d5, D::d9) == D::d0 { 0 } else { 1 } }\n",
    );
    s.write_package("app", &source, "");
    for mode in ["--mode=fast", "--mode=official"] {
        let output = s
            .cli()
            .args(["check", "--manifest-path", "app/Vastitas.toml", mode])
            .args(TARGET)
            .output()
            .unwrap();
        let stderr = expect_code(&output, "E_VERIFY");
        assert!(
            stderr.contains("finite LLVM modules of at most 8192 bytes"),
            "{stderr}"
        );
        assert!(output.stdout.is_empty());
    }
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
                "finite execution model and complete LLVM bytes"
            );
            assert_eq!(receipt["runtime_abi"], "hosted i32 exit status");
            assert_eq!(receipt["public_source_program_checked"], true);
            assert_eq!(receipt["integer_result"], value);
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
            "functions",
            "exported_declarations",
            "physical_inputs",
        ] {
            assert!(!fast[field].is_null(), "{field}");
            assert_eq!(fast[field], official[field], "{field}");
        }
    }
}

#[test]
fn an_unbuilt_oracle_is_rejected_before_any_proof_worker() {
    let s = Scratch::empty("verification mode oracle");
    s.write("lib.vast", "fn helper(x: Int) -> Int { x + 1 }");
    s.write("main.vast", "fn main() -> Int { helper(2) }");
    s.write("oracle/.keep", "");
    for mode in ["--mode=fast", "--mode=official"] {
        let output = s
            .cli()
            .args(["check", "main.vast", "--lib", "lib.vast", mode])
            .args(TARGET)
            .env("VASTITAS_ORACLE_ROOT", s.0.join("oracle"))
            .output()
            .unwrap();
        let stderr = expect_code(&output, "E_VERIFY");
        assert!(stderr.contains("is not built"), "{stderr}");
        assert!(output.stdout.is_empty());
    }
}

/// The kernel scans a text with a decoder trigger in one declaration, so the
/// public source proof admits such texts up to 8,192 bytes.
#[test]
fn source_texts_with_triggers_beyond_the_scan_limit_fail_closed_before_any_proof() {
    let s = Scratch::empty("verification mode triggers");
    s.write("lib.vast", "fn helper(x: Int) -> Int { x + 1 }");
    for (name, program) in [
        (
            "comment.vast",
            "// a resource\nfn main() -> Int { helper(2) }\n//",
        ),
        (
            "name.vast",
            "fn reindexed(x: Int) -> Int { helper(x) }\nfn main() -> Int { reindexed(2) }\n//",
        ),
    ] {
        // One byte beyond the limit, in a trailing comment.
        let text = format!("{program}{}", "x".repeat(8193 - program.len()));
        assert_eq!(text.len(), 8193);
        s.write(name, &text);
        for mode in ["--mode=fast", "--mode=official"] {
            let output = s
                .cli()
                .args(["check", name, "--lib", "lib.vast", mode])
                .args(TARGET)
                .output()
                .unwrap();
            let stderr = expect_code(&output, "E_VERIFY");
            assert!(
                stderr.contains("outside the certified source fragment")
                    && stderr.contains("scans at most 8192 bytes"),
                "{name}: {stderr}"
            );
            assert!(output.stdout.is_empty());
        }
    }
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
    }
}

/// Needs the pinned Lean toolchain and the built proof oracle; the compiler
/// proof job of CI runs it. The capture process also traces the package
/// manifests up to 1 MiB in all, and a larger manifest has a trace process of
/// its own (#1029).
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn package_manifests_are_traced_with_the_capture_or_alone() {
    let s = Scratch::empty("verification manifest traces");
    s.write_package(
        "app",
        include_str!("../llvm/fixtures/BoxedProgram.vast"),
        "",
    );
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
            .filter(|phase| phase == "capture" || phase.starts_with("manifesttrace"))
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
    assert_eq!(phases, ["capture", "manifesttrace1"]);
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

/// Needs the pinned Lean toolchain and the built proof oracle; the compiler
/// proof jobs of CI run it on Linux and macOS (#1039). Ten of the 16 standard
/// library modules that the package reads contain a decoder trigger, so the
/// kernel scans their texts (#282). Both modes must seal the same certificate,
/// and the CLI rejects the program when any proof worker exceeds its
/// 120-second limit. Each mode's workers are printed for the CI log.
#[test]
#[ignore = "needs the pinned Lean toolchain and the built proof oracle"]
fn std_dependent_packages_scan_texts_with_triggers_in_the_kernel() {
    let s = Scratch::empty("verification mode stdlib");
    s.copy_stdlib(&common::STDLIB_PACKAGES, &[]);
    s.write_package(
        "app",
        "fn keep(x: Int) -> Int { x }\nfn twice(x: Int) -> Int { keep(x) + x }\n\
         fn main() -> Int { twice(21) - 42 }\n",
        "std = { path = \"../stdlib\" }",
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
