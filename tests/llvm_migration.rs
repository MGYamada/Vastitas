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
fn an_explicit_kernel_needs_no_root_for_builds_without_proof_replay() {
    let scratch = Scratch::empty("direct kernel");
    for flags in [&[][..], &["--llvm-preview"]] {
        let output = scratch.0.join("answer");
        let result = cli()
            .args([
                "build",
                "tests/fixtures/llvm-cli/main.vast",
                "--native-cc",
                "cc",
            ])
            .args(flags)
            .arg("-o")
            .arg(&output)
            .env("VASTITAS_KERNEL", common::kernel_path())
            .env("VASTITAS_KERNEL_ROOT", scratch.0.join("absent"))
            .output()
            .unwrap();
        success(&result);
        assert_eq!(Command::new(output).status().unwrap().code(), Some(42));
    }
}

#[test]
fn refused_builds_have_no_lean_fallback_and_preserve_output() {
    let scratch = Scratch::empty("LLVM refusal");
    let source = common::beyond_the_block_slots();
    let flat = scratch.write("main.vast", &source);
    scratch.write_package("app", &source, "");
    let manifest = scratch.0.join("app/Vastitas.toml");
    for inputs in [
        &[flat.as_os_str()][..],
        &["--manifest-path".as_ref(), manifest.as_os_str()],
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
            expect_code(&result, "E_LIMIT");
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

#[test]
fn missing_standard_descriptors_do_not_change_cli_results() {
    use std::os::unix::process::CommandExt;

    let scratch = Scratch::empty("closed standard streams");
    let good = "tests/fixtures/llvm-cli/main.vast";
    scratch.write("bad.vast", "fn main() -> Int { true }");
    let bad = scratch.0.join("bad.vast");
    for closed in [&[1][..], &[2], &[1, 2], &[0, 1, 2]] {
        for (args, code) in [
            (&["--help"][..], 0),
            (&["--version"], 0),
            (&["check"], 1),
            (&["check", good], 0),
            (&["check", bad.to_str().unwrap()], 1),
            (&["build", good], 0),
        ] {
            let mut command = cli();
            command.args(args);
            let program = scratch.0.join(format!("program-{closed:?}"));
            if args[0] == "build" {
                command.arg("-o").arg(&program);
            }
            // SAFETY: after fork the callback only closes fixed standard fds.
            unsafe {
                command.pre_exec(move || {
                    for &fd in closed {
                        nix::libc::close(fd);
                    }
                    Ok(())
                });
            }
            let result = command.output().unwrap();
            assert_eq!(
                result.status.code(),
                Some(code),
                "{closed:?} {args:?}: {result:?}"
            );
            if args[0] == "build" {
                assert_eq!(Command::new(program).status().unwrap().code(), Some(42));
            }
        }
    }
}

#[test]
fn a_closed_pipe_is_an_output_error_without_aborting_or_undoing_a_build() {
    let scratch = Scratch::empty("closed pipe");
    let good = "tests/fixtures/llvm-cli/main.vast";
    let program = scratch.0.join("program");
    for args in [
        &["--help"][..],
        &["--version"],
        &["check", good],
        &["build", good],
    ] {
        let (reader, writer) = nix::unistd::pipe().unwrap();
        drop(reader);
        let mut command = cli();
        command.args(args).stdout(writer);
        if args[0] == "build" {
            command.arg("-o").arg(&program);
        }
        let result = command.output().unwrap();
        assert_eq!(result.status.code(), Some(1), "{args:?}: {result:?}");
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(
            !stderr.contains("panic") && !stderr.contains("uncaught"),
            "{stderr}"
        );
        if matches!(args[0], "check" | "build") {
            expect_code(&result, "E_OUTPUT");
        }
    }
    assert_eq!(Command::new(program).status().unwrap().code(), Some(42));
    let (reader, writer) = nix::unistd::pipe().unwrap();
    drop(reader);
    let result = cli().arg("check").stderr(writer).output().unwrap();
    assert_eq!(result.status.code(), Some(1));
    let (reader, writer) = nix::unistd::pipe().unwrap();
    drop(reader);
    let result = cli()
        .args(["check", "missing.vast"])
        .stderr(writer)
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(1));
}
