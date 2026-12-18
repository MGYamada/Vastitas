//! The public compiler has one executable path. Entry checking never renders Lean.
mod common;
use common::{Scratch, cli, expect_code, success};
use std::{fs, process::Command};

#[test]
fn default_and_compatibility_builds_execute_the_same_llvm_program() {
    let scratch = Scratch::empty("LLVM default");
    for inputs in [
        &["tests/fixtures/llvm-cli/main.vast"][..],
        &["--manifest-path", "tests/fixtures/llvm-cli/Vastitas.toml"],
    ] {
        for flags in [&[][..], &["--llvm-preview"]] {
            let output = scratch.0.join("answer");
            let result = cli()
                .arg("build")
                .args(inputs)
                .args(flags)
                .arg("-o")
                .arg(&output)
                .env("PATH", "/usr/bin:/bin")
                .output()
                .unwrap();
            success(&result);
            assert_eq!(Command::new(output).status().unwrap().code(), Some(42));
        }
    }
}

#[test]
fn unsupported_builds_have_no_lean_fallback_and_preserve_output() {
    let scratch = Scratch::empty("LLVM refusal");
    for inputs in [
        &["examples/book/geometry/pointed.vast"][..],
        &[
            "--manifest-path",
            "examples/packages/core/hello/Vastitas.toml",
        ],
    ] {
        success(&cli().arg("check").args(inputs).output().unwrap());
        for flags in [
            &[][..],
            &["--mode=fast"],
            &["--mode", "official"],
            &["--llvm-preview"],
        ] {
            let output = scratch.write("program", "old");
            let result = cli()
                .arg("build")
                .args(inputs)
                .args(flags)
                .arg("-o")
                .arg(&output)
                .env("PATH", "")
                .output()
                .unwrap();
            expect_code(&result, "E_UNSUPPORTED");
            assert!(result.stdout.is_empty());
            assert_eq!(fs::read(output).unwrap(), b"old");
        }
    }
}

#[test]
fn retired_emit_is_rejected_and_entry_checks_return_no_source() {
    let wire = common::request("fn main() -> Int { 42 }", "answer.vast");
    common::assert_wire_rejected(&common::kernel(&wire, "emit"), "E_ARGUMENT");
    let response = common::kernel(wire, "check-entry");
    assert_eq!(response["ok"], true);
    for key in [
        "lean_source",
        "storage_runtime",
        "numerical_runtime",
        "llvm",
    ] {
        assert!(response.get(key).is_none());
    }
}
