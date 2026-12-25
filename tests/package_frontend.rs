//! The fixtures pin the public CLI on 38f89d9a, the last compiler with a Rust
//! parser for packages. `request.json` is the kernel's stdin for the package
//! `app`, and `revision.json` is its `--print-function-revision` output.
//! `programs.json` holds small programs that together have every form of
//! request and every diagnostic that the test suite of that compiler had,
//! each with the SHA-256 of its request or with its diagnostics. One of them
//! declares every primitive, and others call each primitive with a missing, an
//! additional or an unnamed argument. A diagnostic that depends on the file
//! system of the host is not among them.
mod common;

use common::{
    CURRENT_PROTOCOL, Scratch, assert_wire_rejected, captured_bytes, exits, expect_code, kernel,
    manifest_command, ran, root, success,
};
use serde_json::{Value, json};
use sha2::Digest;
use std::{fs, path::Path, process::Command};

const REQUEST: &str = include_str!("fixtures/packages-v013/request.json");
const REVISION: &str = include_str!("fixtures/packages-v013/revision.json");
const PROGRAMS: &str = include_str!("fixtures/packages-v013/programs.json");

/// A copy of the packages `app`, `edits` and `library`.
fn packages() -> Scratch {
    fn copy(from: &Path, to: &Path) {
        fs::create_dir_all(to).unwrap();
        for entry in fs::read_dir(from).unwrap() {
            let entry = entry.unwrap();
            let target = to.join(entry.file_name());
            if entry.file_type().unwrap().is_dir() {
                copy(&entry.path(), &target);
            } else {
                fs::copy(entry.path(), target).unwrap();
            }
        }
    }
    let s = Scratch::empty("Lean package frontend");
    for package in ["app", "edits", "library"] {
        let fixture = root().join("tests/fixtures/packages-v013").join(package);
        copy(&fixture, &s.0.join(package));
    }
    s
}

#[test]
fn check_and_build_send_one_identical_package_request_for_independent_replay() {
    let s = packages();
    let manifest = s.0.join("app/Vastitas.toml");
    let bytes = captured_bytes(manifest_command("check", &manifest));
    assert_eq!(std::str::from_utf8(&bytes).unwrap(), REQUEST);
    let mut build = manifest_command("build", &manifest);
    build.arg("-o").arg(s.0.join("program"));
    assert_eq!(captured_bytes(build), bytes);
    success(&common::kernel_bytes("check", bytes.clone()));

    let request: Value = serde_json::from_slice(&bytes).unwrap();
    let place = |suffix: &str| {
        let files = request["root_source"]["files"].as_array().unwrap();
        let file = files
            .iter()
            .position(|file| file["path"].as_str().unwrap().ends_with(suffix))
            .unwrap_or_else(|| panic!("no file {suffix}"));
        format!("/root_source/files/{file}")
    };
    let library = place("library@1.0.0-rc.1/src/lib.vast");
    let text = request.pointer(&format!("{library}/text")).unwrap();
    let changed = text.as_str().unwrap().replace("to edits", "to other");
    assert_ne!(text, &changed);
    let target = |edge: usize| format!("/packages/2/dependencies/{edge}/target");
    let targets = [0, 1].map(|edge| request.pointer(&target(edge)).unwrap().clone());
    for changes in [
        vec![(format!("{library}/text"), json!(changed))],
        vec![(format!("{library}/offset"), json!(0))],
        vec![
            (target(0), targets[1].clone()),
            (target(1), targets[0].clone()),
        ],
        vec![(target(0), targets[1].clone())],
        vec![("/packages/2/dependencies".into(), json!([]))],
        vec![("/packages/0/version".into(), json!("9.0.0"))],
        vec![("/packages/1/name".into(), json!("other"))],
    ] {
        let mut tampered = request.clone();
        for (pointer, value) in &changes {
            let field = tampered.pointer_mut(pointer).unwrap();
            assert_ne!(field, value, "{pointer}");
            *field = value.clone();
        }
        let response = kernel(tampered, "check");
        assert_eq!(response["ok"], false, "accepted {changes:?}");
    }
    let mut retired = request.clone();
    retired["version"] = json!(CURRENT_PROTOCOL - 1);
    assert_wire_rejected(&kernel(retired, "check"), "E_PROTOCOL");
}

#[test]
fn the_previous_package_revision_replays_and_covers_every_package() {
    let s = packages();
    let manifest = s.0.join("app/Vastitas.toml");
    let printed = manifest_command("check", &manifest)
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&printed);
    assert_eq!(std::str::from_utf8(&printed.stdout).unwrap(), REVISION);
    let revision = s.0.join("revision.json");
    fs::write(&revision, REVISION).unwrap();
    let program = s.0.join("program");
    let pinned = |action| {
        let mut command = manifest_command(action, &manifest);
        command.arg("--expect-function-revision").arg(&revision);
        if action == "build" {
            command.arg("-o").arg(&program);
        }
        command.output().unwrap()
    };
    success(&pinned("check"));
    // The build with the matching revision runs the resource entry of `app`,
    // whose last statement is `value { 7 }`.
    success(&pinned("build"));
    let result = Command::new(&program).output().unwrap();
    assert_eq!(ran(&result), exits(7));
    fs::write(&program, "installed").unwrap();
    let edits = s.0.join("edits/main.vast");
    let original = fs::read_to_string(&edits).unwrap();
    fs::write(&edits, original.replace("x + y", "x - y")).unwrap();
    for action in ["check", "build"] {
        expect_code(&pinned(action), "E_FUNCTION_REVISION");
    }
    assert_eq!(fs::read(program).unwrap(), b"installed");
}

/// The frontend and the kernel do not import each other.
#[test]
fn the_frontend_reserves_the_strict_keywords_of_the_kernel() {
    let words = |file: &str, name: &str| {
        let module = fs::read_to_string(root().join(file)).unwrap();
        let list = module.split(&format!("def {name} : List String :=")).nth(1);
        let list = list.unwrap_or_else(|| panic!("{file} has no list {name}"));
        let list = list.split(']').next().unwrap();
        let mut words: Vec<String> = list.split('"').skip(1).step_by(2).map(Into::into).collect();
        words.sort();
        words
    };
    let kernel = words("lean-kernel/VastitasKernel/Keywords.lean", "strictKeywords");
    assert_eq!(kernel.len(), 21);
    assert_eq!(words("cli/Frontend/Parser.lean", "keywords"), kernel);
}

/// Every program gives the request or the diagnostics of the Rust frontend.
/// The words of `indexed` declarations have a meaning only at their own places
/// and name modules, functions and parameters elsewhere.
#[test]
fn the_words_of_indexed_declarations_are_ordinary_names() {
    const WORDS: [&str; 25] = [
        "affine",
        "basis",
        "branch",
        "calibration",
        "comparison",
        "cotangent",
        "dataset",
        "endomorphism",
        "family",
        "frame",
        "frame_covector",
        "frame_map",
        "frame_vector",
        "free_module",
        "marker",
        "metric_form",
        "model",
        "morphism",
        "physical_metric",
        "primitive",
        "reading",
        "smooth",
        "spectrum",
        "tangent",
        "transition_average",
    ];
    let mut source = String::new();
    let mut parameters = "mod parameters {\n".to_owned();
    let mut sum = "0".to_owned();
    for (i, word) in WORDS.iter().enumerate() {
        source += &format!("mod {word} {{ pub fn {word}(x: Int) -> Int {{ x }} }}\n");
        parameters += &format!("pub fn f{i}({word}: Int) -> Int {{ {word} }}\n");
        sum += &format!(" + {word}::{word}(parameters::f{i}(1))");
    }
    source += &format!("{parameters}}}\nfn main() -> Int {{ {sum} }}\n");
    let s = Scratch::empty("indexed words");
    s.write(
        "Vastitas.toml",
        "[package]\nedition = \"2026\"\nname = \"app\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n",
    );
    s.write("main.vast", &source);
    success(&s.check_manifest("Vastitas.toml"));
}

#[test]
fn recorded_programs_keep_their_requests_and_diagnostics() {
    let programs: Vec<Value> = serde_json::from_str(PROGRAMS).unwrap();
    assert!(programs.len() > 300);
    let run = |program: &Value| -> Result<(), String> {
        let s = Scratch::empty("pinned program");
        for (name, text) in program["files"].as_object().unwrap() {
            let path = s.0.join(name);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text.as_str().unwrap()).unwrap();
        }
        let mut command = s.cli();
        command.args(["check", "--manifest-path"]);
        command.arg(program["manifest"].as_str().unwrap());
        if let Some(digest) = program["request_sha256"].as_str() {
            let request = captured_bytes(command);
            let found = format!("{:x}", sha2::Sha256::digest(&request));
            if found != digest {
                let request = String::from_utf8_lossy(&request).into_owned();
                return Err(format!("another request for {program}:\n{request}"));
            }
            return Ok(());
        }
        let output = command
            .env("VASTITAS_KERNEL", s.0.join("absent"))
            .output()
            .unwrap();
        let base = format!("{}/", s.0.canonicalize().unwrap().display());
        let stderr = String::from_utf8(output.stderr).unwrap();
        let expected = program["error"].as_str().unwrap();
        if output.status.success() || stderr.replace(&base, "{root}/") != expected {
            return Err(format!("another error for {program}:\n{stderr}"));
        }
        Ok(())
    };
    let failures: Vec<String> = std::thread::scope(|scope| {
        let workers: Vec<_> = programs
            .chunks(programs.len().div_ceil(6))
            .map(|part| scope.spawn(move || part.iter().filter_map(|p| run(p).err()).collect()))
            .collect();
        let results = workers.into_iter().map(|worker| worker.join().unwrap());
        results.flat_map(|part: Vec<String>| part).collect()
    });
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Reading a decimal number takes quadratic time in its length. A number with
/// a bound is therefore refused by its length: these ran for minutes otherwise.
#[test]
fn long_numbers_are_refused_before_they_are_read() {
    let digits = "9".repeat(4_000_000);
    let started = std::time::Instant::now();
    for slots in [format!("{digits}, 1"), format!("0, {digits}")] {
        let s = Scratch::empty("long constraint slot");
        s.write_package(
            "app",
            &format!("indexed family Same(object(Grid), object(Grid)) = token constraints(same_object({slots}));"),
            "",
        );
        let output = manifest_command("check", s.0.join("app/Vastitas.toml"))
            .output()
            .unwrap();
        let error = expect_code(&output, "E_LIMIT");
        assert!(
            error.contains("constraint slot exceeds the supported range"),
            "{error}"
        );
    }
    assert!(started.elapsed().as_secs() < 20, "{:?}", started.elapsed());
}
