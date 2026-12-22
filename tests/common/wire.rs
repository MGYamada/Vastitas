//! Wire requests, the built kernel and the assertions on its responses.
use super::diagnostics::{assert_source_names, expect_code};
use super::process::{Scratch, root};
use serde_json::Value;
use std::fs;
use std::io::{Read, Write};
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

// The macOS arm64 target of the retained LLVM modules in llvm/src.
// Keep these inputs available independently of the experimental Cargo package.
pub const LLVM_TRIPLE: &str = "arm64-apple-darwin27.2.0";
pub const LLVM_LAYOUT: &str =
    "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32";
pub const LLVM_CHECK: [&str; 3] = ["llvm-check", LLVM_TRIPLE, LLVM_LAYOUT];

/// The wire schema epoch (#533): the one protocol that the frontend writes and
/// the kernel accepts.
pub const CURRENT_PROTOCOL: u64 = vastitas::driver::PROTOCOL as u64;

/// The kernel's one definition of the epoch, read from its source:
/// `def currentProtocol : Nat := N` in `VastitasKernel/Protocol.lean`.
pub fn kernel_protocol() -> u64 {
    let source =
        fs::read_to_string(root().join("lean-kernel/VastitasKernel/Protocol.lean")).unwrap();
    let values: Vec<u64> = source
        .lines()
        .filter_map(|line| line.strip_prefix("def currentProtocol : Nat := "))
        .map(|value| value.trim().parse().unwrap())
        .collect();
    assert_eq!(values.len(), 1, "one definition of currentProtocol");
    values[0]
}

/// The kernel's message for a request at `version`, which is not
/// [`CURRENT_PROTOCOL`] (`unsupportedProtocolVersion`).
pub fn other_protocol_message(version: u64) -> String {
    format!(
        "IR protocol version {version} is not protocol {CURRENT_PROTOCOL} of this kernel; \
         the compiler and the kernel must come from the same Vastitas build: rebuild them together"
    )
}

pub fn kernel_path() -> PathBuf {
    root().join("lean-kernel/.lake/build/bin/vastitas-kernel")
}
/// The `kernel` build identity (JSON object text) that the built kernel reports
/// in every response. The driver rejects success responses without it, so mock
/// backends must echo it.
pub fn kernel_identity() -> String {
    static IDENTITY: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    IDENTITY
        .get_or_init(|| {
            let output = kernel_bytes("check", b"{}".to_vec());
            let response: Value = serde_json::from_slice(&output.stdout).unwrap();
            assert!(response["kernel"].is_object(), "{response}");
            response["kernel"].to_string()
        })
        .clone()
}
/// Asserts that a kernel response is a failure whose first diagnostic has
/// exactly `code` and that no generated Lean source escaped with it.
#[track_caller]
pub fn assert_wire_rejected(response: &Value, code: &str) {
    assert_eq!(response["ok"], false, "{response}");
    assert_eq!(response["diagnostics"][0]["code"], code, "{response}");
    assert!(response.get("lean_source").is_none(), "{response}");
    assert_source_names(&response["diagnostics"].to_string());
}
#[track_caller]
fn capture_wire(mut command: impl std::borrow::BorrowMut<Command>, version: u64) -> Scratch {
    let capture = Scratch::empty("capture");
    let stub = capture.0.join("capture");
    super::process::executable(
        &stub,
        &format!(
            "#!/bin/sh\ncat > \"$(dirname \"$0\")/wire.json\"\nprintf '%s\\n' '{{\"version\":{version},\"ok\":false,\"diagnostics\":[{{\"code\":\"E_CAPTURED\",\"message\":\"captured\"}}]}}'\nexit 1\n"
        ),
    );
    let output = command
        .borrow_mut()
        .env("VASTITAS_KERNEL", &stub)
        .output()
        .unwrap();
    let stderr = expect_code(&output, "E_CAPTURED");
    assert!(
        !stderr.contains("incompatible backend protocol version"),
        "captured request does not use protocol {version}: {stderr}"
    );
    capture
}

/// Preserve field order, number spelling and the exact escaping of strings.
#[track_caller]
pub fn captured_bytes(command: impl std::borrow::BorrowMut<Command>) -> Vec<u8> {
    let capture = capture_wire(command, CURRENT_PROTOCOL);
    fs::read(capture.0.join("wire.json")).unwrap()
}

/// Runs `command` against a capture backend and returns the exact wire request
/// the frontend sent. The stub answers with a protocol-`version` failure and
/// has no acceptance authority; callers mutate the captured wire and submit it
/// to the real kernel. The captured request must use `version`.
#[track_caller]
pub fn captured_wire(command: impl std::borrow::BorrowMut<Command>, version: u64) -> Value {
    let capture = capture_wire(command, version);
    let wire: Value = serde_json::from_slice(&fs::read(capture.0.join("wire.json")).unwrap())
        .expect("captured wire request");
    assert_eq!(wire["version"], version, "captured protocol version");
    wire
}
/// An error of the frontend at its place in a flat unit.
#[derive(Debug)]
pub struct Located<'a> {
    pub code: String,
    pub message: String,
    /// The source from the place on.
    pub rest: &'a str,
}

/// The errors of the frontend for the single file `source`. The command has
/// no kernel, so each of them is found before the kernel would run.
#[track_caller]
pub fn flat_errors<'a>(source: &'a str, filename: &str) -> Vec<Located<'a>> {
    let scratch = Scratch::empty("flat errors");
    scratch.write(filename, source);
    let output = scratch
        .cli()
        .args(["check", filename])
        .env("VASTITAS_KERNEL", scratch.0.join("absent"))
        .output()
        .unwrap();
    assert!(!output.status.success(), "accepted {source:?}");
    let stderr = String::from_utf8(output.stderr).unwrap();
    stderr
        .lines()
        .map(|line| {
            let place = line.strip_prefix(&format!("{filename}:"));
            let mut parts = place
                .unwrap_or_else(|| panic!("no place in {stderr}"))
                .splitn(4, ':');
            let mut number = || parts.next().unwrap().parse::<usize>().unwrap();
            let (row, column) = (number(), number());
            let start: usize = source
                .split_inclusive('\n')
                .take(row - 1)
                .map(str::len)
                .sum();
            let ahead = source[start..].chars().take(column - 1);
            Located {
                rest: &source[start + ahead.map(char::len_utf8).sum::<usize>()..],
                code: parts.next().unwrap().trim().to_owned(),
                message: parts.next().unwrap().trim().to_owned(),
            }
        })
        .collect()
}

/// The operations of the frontend's table of indexed primitives, which
/// `scripts/check_primitive_table.py` compares with the kernel's.
pub fn primitive_operations() -> Vec<String> {
    let source = fs::read_to_string(root().join("cli/Frontend/Indexed.lean")).unwrap();
    let table = source.split("def primitives : ").nth(1).unwrap();
    let table = table.split("\n\n").next().unwrap();
    let operations: Vec<String> = table
        .lines()
        .filter_map(|line| line.strip_prefix("  [(\"").or(line.strip_prefix("   (\"")))
        .map(|entry| entry.split('"').next().unwrap().to_owned())
        .collect();
    assert!(operations.len() > 40, "{operations:?}");
    operations
}

/// The request that `vastitas check` writes for the single file `source`,
/// named `filename`: a single package with `legacy_geometry`. Its declarations are in
/// [`flat_module`].
#[track_caller]
pub fn request(source: &str, filename: &str) -> Value {
    let scratch = Scratch::empty("flat request");
    scratch.write(filename, source);
    let mut command = scratch.cli();
    command.args(["check", filename]);
    captured_wire(command, CURRENT_PROTOCOL)
}
/// Replays the request of the single file `source` under the kernel watchdog.
/// It goes from file to file, so that a large graph needs no copy in the test
/// process.
#[track_caller]
pub fn check_wire_file(source: &str, filename: &str) -> Output {
    let scratch = Scratch::empty("scale check");
    scratch.write(filename, source);
    let mut command = scratch.cli();
    command.args(["check", filename]);
    let capture = capture_wire(command, CURRENT_PROTOCOL);
    let file = fs::File::open(capture.0.join("wire.json")).unwrap();
    kernel_with_stdin(&["check"], Stdio::from(file), None)
}
/// The root module of the request of a flat unit ([`request`]): its
/// functions, generics, methods and abstract declarations.
pub fn flat_module(request: &mut Value) -> &mut Value {
    &mut request["packages"][0]["modules"][0]
}
pub fn remove_spans(value: &mut Value) {
    match value {
        Value::Object(fields) => {
            fields.remove("span");
            for child in fields.values_mut() {
                remove_spans(child);
            }
        }
        Value::Array(items) => {
            for child in items {
                remove_spans(child);
            }
        }
        _ => {}
    }
}
pub fn assert_rejected(request: Value, code: &str) -> Value {
    let response = kernel(request, "check-entry");
    assert_wire_rejected(&response, code);
    response
}
/// The response of the built kernel in `mode` to the wire request `request`,
/// whose success must agree with the exit status.
pub fn kernel(request: impl std::borrow::Borrow<Value>, mode: &str) -> Value {
    kernel_with_args(request, &[mode])
}

pub fn kernel_with_args(request: impl std::borrow::Borrow<Value>, args: &[&str]) -> Value {
    let output = kernel_bytes_with_args(args, serde_json::to_vec(request.borrow()).unwrap());
    let response: Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "invalid response: {error}; {}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    assert_eq!(
        output.status.success(),
        response["ok"] == true,
        "{response}"
    );
    response
}
/// Runs the built kernel in `mode` on the bytes `input`, as a tampered or
/// truncated request would arrive, under the 60-second regression deadline.
/// The input must be written whole; returns the exit status and both outputs.
pub fn kernel_bytes(mode: &str, input: Vec<u8>) -> Output {
    kernel_bytes_with_args(&[mode], input)
}

fn kernel_bytes_with_args(args: &[&str], input: Vec<u8>) -> Output {
    kernel_with_stdin(args, Stdio::piped(), Some(input))
}

fn kernel_with_stdin(args: &[&str], stdin: Stdio, input: Option<Vec<u8>>) -> Output {
    let path = kernel_path();
    assert!(
        path.is_file(),
        "Build backend first: lake -d lean-kernel build vastitas-kernel"
    );
    let mut command = Command::new(path);
    command.args(args);
    supervised(&mut command, stdin, input)
}

/// Compare historical renderer fixtures only after real public acceptance.
/// Never give a model response to the driver or compile its text.
#[track_caller]
pub fn renderer_model(request: impl std::borrow::Borrow<Value>) -> Value {
    checked_fixture(request.borrow(), "tests/RendererModel.lean")
}

/// Read the result of main on both sides of the reverse transformation.
#[track_caller]
pub fn reverse_results(wire: &Value) -> (i64, i64) {
    let results = checked_fixture(wire, "tests/ReverseResults.lean");
    (
        results["executable"].as_i64().unwrap(),
        results["compiled"].as_i64().unwrap(),
    )
}

#[track_caller]
fn checked_fixture(wire: &Value, script: &str) -> Value {
    let accepted = kernel(wire, "check-entry");
    assert_eq!(accepted["ok"], true, "{accepted}");
    for key in ["lean_source", "storage_runtime", "numerical_runtime"] {
        assert!(accepted.get(key).is_none(), "{accepted}");
    }
    let output = supervised(
        Command::new("lean")
            .current_dir(root())
            .env("LEAN_PATH", root().join("lean-kernel/.lake/build/lib/lean"))
            .args(["--run", script]),
        Stdio::piped(),
        Some(serde_json::to_vec(wire).unwrap()),
    );
    super::success(&output);
    let mut model: Value = serde_json::from_slice(&output.stdout).unwrap();
    model["ok"] = accepted["ok"].clone();
    model
}

fn supervised(command: &mut Command, stdin: Stdio, input: Option<Vec<u8>>) -> Output {
    let mut child = command
        .stdin(stdin)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let writer = input.map(|bytes| {
        let mut stdin = child.stdin.take().unwrap();
        std::thread::spawn(move || stdin.write_all(&bytes))
    });
    let mut stdout = child.stdout.take().unwrap();
    let reader = std::thread::spawn(move || {
        let mut bytes = Vec::new();
        stdout.read_to_end(&mut bytes).unwrap();
        bytes
    });
    let mut stderr = child.stderr.take().unwrap();
    let errors = std::thread::spawn(move || {
        let mut bytes = Vec::new();
        stderr.read_to_end(&mut bytes).unwrap();
        bytes
    });
    let deadline = Instant::now() + Duration::from_secs(60);
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break Some(status);
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            break None;
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    let write_result = writer.map(|writer| writer.join().unwrap()).transpose();
    let stdout = reader.join().unwrap();
    let stderr = errors.join().unwrap();
    let Some(status) = status else {
        panic!(
            "kernel exceeded 60-second regression deadline: {}",
            String::from_utf8_lossy(&stderr)
        )
    };
    write_result.unwrap();
    Output {
        status,
        stdout,
        stderr,
    }
}

/// Mutate only one nested module in the saved physical file table. Equal byte
/// lengths preserve every enclosing span and isolate the changed operand.
pub fn assert_stale_module_rejected(wire: &Value, suffix: &str, edits: &[(&str, &str)]) {
    let files = wire["root_source"]["files"].as_array().unwrap();
    let matches: Vec<_> = files
        .iter()
        .enumerate()
        .filter(|(_, f)| f["path"].as_str().unwrap().ends_with(suffix))
        .collect();
    let [(index, file)] = matches.as_slice() else {
        panic!("expected one module ending in {suffix}");
    };
    let source = file["text"].as_str().unwrap();
    for &(from, to) in edits {
        let changed = source.replacen(from, to, 1);
        assert_ne!(source, changed, "{from}");
        assert_eq!(source.len(), changed.len(), "{from}");
        let mut stale = wire.clone();
        stale["root_source"]["files"][*index]["text"] = Value::String(changed.clone());
        for mode in ["check", "check-entry"] {
            let response = kernel(&stale, mode);
            assert_wire_rejected(&response, "E_RESOURCE_SOURCE");
            let line = response["diagnostics"][0]["span"]["line"].as_u64().unwrap() as usize;
            assert!(
                changed.lines().nth(line - 1).unwrap().contains(to),
                "{from}: {response}"
            );
        }
    }
}
