//! The fixtures pin the public CLI on 2371a5c2 (the last Rust flat parser).
//! request.json is the kernel's stdin. revision.json is the matching
//! --print-function-revision stdout, including the trailing newline.
mod common;

use common::{Scratch, assert_wire_rejected, captured_bytes, expect_code, kernel, success};
use serde_json::{Value, json};
use std::{fs, process::Command};

const ENTRY: &str = include_str!("fixtures/flat-v012/main.vast");
const COMPUTE: &str = include_str!("fixtures/flat-v012/compute.vast");
const TWICE: &str = include_str!("fixtures/flat-v012/twice.vast");
const REQUEST: &str = include_str!("fixtures/flat-v012/request.json");
const REVISION: &str = include_str!("fixtures/flat-v012/revision.json");

fn unit() -> Scratch {
    let s = Scratch::empty("Lean flat frontend");
    s.write("main.vast", ENTRY);
    s.write("compute.vast", COMPUTE);
    s.write("twice.vast", TWICE);
    s
}

fn command(s: &Scratch, action: &str) -> Command {
    let mut cmd = s.cli();
    cmd.args([
        action,
        "main.vast",
        "--lib",
        "compute.vast",
        "--lib",
        "twice.vast",
    ]);
    if action == "build" {
        cmd.args(["-o", "program"]);
    }
    cmd
}

#[test]
fn check_and_build_send_one_identical_flat_request_for_independent_replay() {
    let s = unit();
    let bytes = captured_bytes(command(&s, "check"));
    assert_eq!(std::str::from_utf8(&bytes).unwrap(), REQUEST);
    assert_eq!(captured_bytes(command(&s, "build")), bytes);
    let checked = common::kernel_bytes("check", bytes.clone());
    success(&checked);
    assert_eq!(
        serde_json::from_slice::<Value>(&checked.stdout).unwrap()["ok"],
        true
    );
    let request: Value = serde_json::from_slice(&bytes).unwrap();
    for (pointer, value, code) in [
        ("/root_source/files/2/offset", json!(0), "E_PROTOCOL"),
        (
            "/root_source/files/2/text",
            json!(TWICE.replace("x + x", "x - x")),
            "E_ASSEMBLY",
        ),
        (
            "/packages/0/modules/0/functions/1/body/result/args/0/right/value",
            json!("2"),
            "E_FUNCTION_SOURCE",
        ),
    ] {
        let mut tampered = request.clone();
        *tampered.pointer_mut(pointer).unwrap() = value;
        assert_wire_rejected(&kernel(tampered, "check"), code);
    }
}

#[test]
fn the_previous_function_revision_replays_through_both_commands() {
    let s = unit();
    let printed = command(&s, "check")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&printed);
    assert_eq!(std::str::from_utf8(&printed.stdout).unwrap(), REVISION);
    s.write("revision.json", REVISION);
    let pinned = |action| {
        command(&s, action)
            .args(["--expect-function-revision", "revision.json"])
            .output()
            .unwrap()
    };
    success(&pinned("check"));
    success(&pinned("build"));
    let binary = s.0.join("program");
    let run = Command::new(&binary).output().unwrap();
    assert_eq!(run.status.code(), Some(42));
    assert_eq!(run.stdout, b"42\n");
    assert_eq!(run.stderr, b"compute( 20) = 42\n");
    let original = fs::read(&binary).unwrap();
    s.write("twice.vast", &TWICE.replace("x + x", "x - x"));
    for action in ["check", "build"] {
        expect_code(&pinned(action), "E_FUNCTION_REVISION");
    }
    assert_eq!(fs::read(binary).unwrap(), original);
}

#[test]
fn library_parse_and_resolution_errors_stay_local_and_never_reach_the_kernel() {
    let s = unit();
    s.write("program", "preserved");
    for (source, location, code) in [
        (
            "// π\nfn twice(x: Int) -> Int { missing }",
            "2:27",
            "E_NAME",
        ),
        (
            "fn twice(x: Int) -> Int { compute(x) }",
            "2:1",
            "E_RECURSION",
        ),
        ("fn main() -> Int { 0 }", "1:1", "E_DUPLICATE"),
        ("// π\nfn twice(x: Int) -> Int {", "2:26", "E_PARSE"),
    ] {
        s.write("twice.vast", source);
        let file = if code == "E_RECURSION" {
            "compute.vast"
        } else {
            "twice.vast"
        };
        let fail = |action| {
            let result = command(&s, action)
                .env("VASTITAS_KERNEL", s.0.join("absent"))
                .output()
                .unwrap();
            let message = expect_code(&result, code);
            assert!(
                message.starts_with(&format!("{file}:{location}: {code}:")),
                "{message}"
            );
            message
        };
        assert_eq!(fail("check"), fail("build"));
        assert_eq!(fs::read(s.0.join("program")).unwrap(), b"preserved");
    }
}

#[test]
fn a_call_chain_can_span_the_full_file_budget() {
    const COUNT: usize = 8192;
    let s = Scratch::empty("file budget");
    s.write("0.vast", "fn main() -> Int { f1() }");
    let mut offset = "fn main() -> Int { f1() }".len() + 1;
    for i in 1..COUNT - 1 {
        let text = format!("fn f{i}() -> Int {{ f{}() }}", i + 1);
        s.write(&format!("{i}.vast"), &text);
        offset += text.len() + 1;
    }
    s.write("8191.vast", "fn f8191() -> Int { 42 }");
    let command = || {
        let mut command = s.cli();
        command.args(["check", "0.vast"]);
        for i in 1..COUNT {
            command.arg("--lib").arg(format!("{i}.vast"));
        }
        command
    };
    let wire = captured_bytes(command());
    let json = std::str::from_utf8(&wire).unwrap();
    assert_eq!(json.matches(r#""params":[]"#).count(), COUNT);
    assert!(json.contains(&format!(r#""path":"8191.vast","offset":{offset},"#)));
    s.write("8191.vast", "fn f8191() -> Int { missing() }");
    let message = expect_code(&command().output().unwrap(), "E_NAME");
    assert!(message.starts_with("8191.vast:1:21: E_NAME:"), "{message}");
    assert_eq!(message.lines().count(), 1, "{message}");
    // One more file is beyond the limit.
    s.write("8192.vast", "");
    let mut beyond = command();
    beyond.args(["--lib", "8192.vast"]);
    let message = expect_code(&beyond.output().unwrap(), "E_LIMIT");
    assert!(message.contains("8192 files"), "{message}");
}

#[test]
fn source_text_keeps_embedded_nuls_and_non_ascii_scalars_across_the_host_call() {
    let text = format!(
        "// {}\0λ🪐\\\"\t\r\n\t fn main() -> Int {{ 42 }}",
        "a".repeat(65_536)
    );
    let request = common::request(&text, "main.vast");
    assert_eq!(request["root_source"]["text"], text);
    let span = &request["packages"][0]["modules"][0]["functions"][0]["span"];
    assert_eq!(span["start"], text.find("fn main").unwrap());
    assert_eq!(span["line"], 2);
    assert_eq!(span["column"], 3);
}

#[test]
fn a_library_scalar_can_cross_a_read_boundary_but_must_be_complete() {
    let s = unit();
    s.write("program", "preserved");
    let file = s.0.join("twice.vast");
    let mut bytes = b"//".to_vec();
    bytes.resize(65_535, b'a');
    bytes.extend_from_slice("🪐\n".as_bytes());
    bytes.extend_from_slice(TWICE.as_bytes());
    fs::write(&file, &bytes).unwrap();
    success(&command(&s, "check").output().unwrap());

    // The first byte of the four-byte scalar is in the first 64 KiB block.
    bytes.truncate(65_537);
    fs::write(&file, bytes).unwrap();
    for action in ["check", "build"] {
        let out = command(&s, action)
            .env("VASTITAS_KERNEL", s.0.join("absent"))
            .output()
            .unwrap();
        let message = expect_code(&out, "E_INPUT");
        assert!(
            message.contains("twice.vast") && message.contains("65535"),
            "{message}"
        );
    }
    assert_eq!(fs::read(s.0.join("program")).unwrap(), b"preserved");
}
