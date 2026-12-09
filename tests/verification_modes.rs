//! Public `check --mode=fast|official` (#282): the flag grammar and the
//! fail-closed boundary of the certified fragment. Replays of accepted
//! programs run in the compiler proof qualification jobs.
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
    ] {
        let stderr = expect_code(&run(&args), "E_USAGE");
        if args[0] == "build" {
            assert!(
                stderr.contains("build does not accept --mode yet"),
                "{stderr}"
            );
        }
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
                stderr.contains(
                    "outside the certified boxed fragment (LLVM publication entry-status)"
                ),
                "{stderr}"
            );
            assert!(output.stdout.is_empty());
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

#[test]
fn source_texts_with_decoder_triggers_fail_closed_before_any_proof() {
    let s = Scratch::empty("verification mode triggers");
    s.write("lib.vast", "fn helper(x: Int) -> Int { x + 1 }");
    for (name, text) in [
        (
            "comment.vast",
            "// a resource\nfn main() -> Int { helper(2) }",
        ),
        (
            "name.vast",
            "fn reindexed(x: Int) -> Int { helper(x) }\nfn main() -> Int { reindexed(2) }",
        ),
    ] {
        s.write(name, text);
        for mode in ["--mode=fast", "--mode=official"] {
            let output = s
                .cli()
                .args(["check", name, "--lib", "lib.vast", mode])
                .args(TARGET)
                .output()
                .unwrap();
            let stderr = expect_code(&output, "E_VERIFY");
            assert!(
                stderr.contains("outside the certified source fragment"),
                "{name}: {stderr}"
            );
            assert!(output.stdout.is_empty());
        }
    }
}
