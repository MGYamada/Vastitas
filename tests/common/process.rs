//! Scratch directories, the compiler binary and the programs it builds.
use super::diagnostics::expect_code;
use super::wire::captured_wire;
use serde_json::Value;
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

/// Read the installed linker's section with the qualified SDK, independently of
/// the driver's record writer. objcopy writes its output to a scratch copy.
#[cfg(feature = "llvm-native")]
pub fn native_build_record(program: &Path) -> Value {
    let dir = program.parent().unwrap();
    let sdk = PathBuf::from(std::env::var_os("LLVM_SYS_231_PREFIX").expect("qualified LLVM SDK"));
    let section = if cfg!(target_os = "macos") {
        "__TEXT,__vastitas"
    } else {
        ".vastitas.build"
    };
    let dump = Command::new(sdk.join("bin/llvm-objcopy"))
        .current_dir(dir)
        .args(["--dump-section", &format!("{section}=native-build.json")])
        .arg(program)
        .arg("objcopy-program")
        .output()
        .unwrap();
    super::success(&dump);
    serde_json::from_slice(&fs::read(dir.join("native-build.json")).unwrap()).unwrap()
}

/// Install a script without opening the executable for writing in the test
/// runner. A concurrent fork could inherit that descriptor until exec and
/// cause ETXTBSY on Linux, even after this thread closed its copy.
#[track_caller]
pub fn executable(path: &Path, source: &str) {
    use std::os::unix::fs::PermissionsExt;
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    let scratch = Scratch::empty("script source");
    let input = scratch.write("source", source);
    let copied = Command::new("cp").arg(input).arg(path).output().unwrap();
    super::success(&copied);
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

static SERIAL: AtomicU64 = AtomicU64::new(0);
pub struct Scratch(pub PathBuf);
impl Scratch {
    pub fn empty(prefix: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "vastitas {prefix} {} {}",
            std::process::id(),
            SERIAL.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
    pub fn write(&self, name: &str, source: &str) -> PathBuf {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, source).unwrap();
        path
    }
    /// Writes package `name` as `<name>/Vastitas.toml` with root `main.vast`.
    pub fn write_package(&self, name: &str, source: &str, dependencies: &str) {
        self.write(
            &format!("{name}/Vastitas.toml"),
            &format!(
                "[package]\nedition = \"2026\"\nname='{name}'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\n{dependencies}\n"
            ),
        );
        self.write(&format!("{name}/main.vast"), source);
    }
    /// The compiler, run in this directory.
    pub fn cli(&self) -> Command {
        let mut command = cli();
        command.current_dir(&self.0);
        command
    }
    /// `vastitas <mode> --manifest-path <manifest>`, run in this directory, so
    /// that `manifest` and every path the command prints are relative to it.
    pub fn command(&self, mode: &str, manifest: &str) -> Command {
        let mut command = manifest_command(mode, manifest);
        command.current_dir(&self.0);
        command
    }
    /// Checks the package of `manifest`, relative to this directory.
    pub fn check_manifest(&self, manifest: &str) -> Output {
        self.command("check", manifest).output().unwrap()
    }
    /// The wire request that checking the package of `manifest` sends, which
    /// must use protocol `version` (see [`captured_wire`]).
    #[track_caller]
    pub fn captured(&self, manifest: &str, version: u64) -> Value {
        captured_wire(self.command("check", manifest), version)
    }
    /// Builds the package of `manifest` to `program` in this directory and
    /// runs it. The build must succeed; returns what the program did.
    pub fn build_and_run(&self, manifest: &str) -> Run {
        success(
            &self
                .command("build", manifest)
                .args(["-o", "program"])
                .output()
                .unwrap(),
        );
        ran(&Command::new(self.0.join("program")).output().unwrap())
    }
    /// [`Scratch::build_and_run`] after a successful check of `manifest`.
    pub fn check_build_and_run(&self, manifest: &str) -> Run {
        success(&self.check_manifest(manifest));
        self.build_and_run(manifest)
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Port a binary64 fixture whose component values also have exact binary32
/// encodings. Layout offsets, when present, are byte counts chosen by the caller.
pub fn binary32_fixture(source: &str) -> String {
    let mut source = source.replace("F64<", "F32<");
    for (wide, narrow) in [
        ("f64_bits(", "f32_bits("),
        ("complex_bits(", "complex32_bits("),
    ] {
        let mut rest = source.as_str();
        let mut translated = String::new();
        while let Some((prefix, payload)) = rest.split_once(wide) {
            let (components, after) = payload.split_once(')').unwrap();
            let words = components
                .split(',')
                .map(|component| {
                    let bits: u64 = component.trim().parse().unwrap();
                    let value = f64::from_bits(bits) as f32;
                    assert_eq!(
                        f64::from(value).to_bits(),
                        bits,
                        "inexact fixture component"
                    );
                    value.to_bits().to_string()
                })
                .collect::<Vec<_>>();
            translated.push_str(prefix);
            translated.push_str(narrow);
            translated.push_str(&words.join(", "));
            translated.push(')');
            rest = after;
        }
        translated.push_str(rest);
        source = translated;
    }
    source
}

pub fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}
/// The TOML file `path` as JSON, read by Python's `tomllib`.
#[track_caller]
pub fn toml(path: &Path) -> Value {
    let read = "import json, sys, tomllib; json.dump(tomllib.load(sys.stdin.buffer), sys.stdout)";
    let output = Command::new("python3")
        .args(["-c", read])
        .stdin(fs::File::open(path).unwrap())
        .output()
        .unwrap();
    success(&output);
    serde_json::from_slice(&output.stdout).unwrap()
}
pub fn prepare_stdlib_package() {
    static BUILD: std::sync::Once = std::sync::Once::new();
    BUILD.call_once(|| {
        success(
            &Command::new("python3")
                .arg(root().join("scripts/build_stdlib_package.py"))
                .output()
                .unwrap(),
        );
    });
}
/// The compiler that `lake build` makes, or the one that `VASTITAS_TEST_CLI`
/// names. `lake build vastitas-check` makes one without LLVM, which is enough
/// for the tests that only check programs and proofs.
pub fn compiler_path() -> PathBuf {
    if let Some(path) = std::env::var_os("VASTITAS_TEST_CLI") {
        return PathBuf::from(path);
    }
    let path = root().join("target/lake/release/vastitas");
    assert!(path.is_file(), "run `lake build` before the tests");
    path
}

/// The compiler without LLVM.
pub fn check_only_compiler() -> Command {
    let path = root().join("target/lake/release/vastitas-check");
    assert!(
        path.is_file(),
        "run `lake build vastitas-check` before the tests"
    );
    Command::new(path)
}

/// The compiler, without the kernel selection of the environment that runs the
/// tests: `VASTITAS_KERNEL` and `VASTITAS_KERNEL_ROOT` are removed, so the
/// compiler uses the built kernel unless a test sets them on the command.
pub fn cli() -> Command {
    let mut command = Command::new(compiler_path());
    command
        .env_remove("VASTITAS_KERNEL")
        .env_remove("VASTITAS_KERNEL_ROOT");
    command
}
/// `vastitas <mode> --manifest-path <manifest>`, with `manifest` as given:
/// absolute, or relative to the directory that runs the tests.
pub fn manifest_command(mode: &str, manifest: impl AsRef<OsStr>) -> Command {
    let mut command = cli();
    command.args([mode, "--manifest-path"]).arg(manifest);
    command
}
pub fn success(output: &Output) {
    assert!(
        output.status.success(),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}
pub fn check(source: &str, filename: &str) -> Output {
    let scratch = Scratch::empty("check");
    cli()
        .arg("check")
        .arg(scratch.write(filename, source))
        .output()
        .unwrap()
}
#[track_caller]
pub fn reject(source: &str, code: &str, filename: &str) -> String {
    let output = check(source, filename);
    assert!(
        !output.status.success(),
        "accepted invalid source: {source}"
    );
    let message = expect_code(&output, code);
    assert!(
        message.contains(&format!("{filename}:")),
        "missing source location: {message}"
    );
    message
}
/// True when `variable=1` asks a golden test to rewrite its fixture. Refused
/// under CI: the test would then compare the fixture only with itself.
pub fn regenerate_fixture(variable: &str) -> bool {
    let requested = std::env::var_os(variable).as_deref() == Some(std::ffi::OsStr::new("1"));
    assert!(
        !(requested && std::env::var_os("CI").is_some()),
        "{variable}=1 is refused under CI; regenerate fixtures locally and commit them"
    );
    requested
}
/// Replaces `from` with `to`, failing if `from` is absent. A silent no-op
/// replacement would turn a mutation or equivalence test vacuous.
#[track_caller]
pub fn checked_replace(source: &str, from: &str, to: &str) -> String {
    assert!(
        source.contains(from),
        "replacement target is absent: {from:?}"
    );
    source.replace(from, to)
}
/// The pinned OpenBLAS prefix that the numerical CI jobs name in
/// `VASTITAS_TEST_OPENBLAS_PREFIX`. The tests that need it are ignored
/// elsewhere.
pub fn openblas_prefix() -> String {
    std::env::var("VASTITAS_TEST_OPENBLAS_PREFIX").expect("OpenBLAS prefix")
}
/// `--native-cc` with the native compiler that a numerical CI job names in
/// `VASTITAS_TEST_NATIVE_CC`; no option where the job names none.
pub fn native_cc_options() -> Vec<String> {
    let cc = std::env::var("VASTITAS_TEST_NATIVE_CC")
        .ok()
        .filter(|cc| !cc.is_empty());
    cc.map(|cc| vec!["--native-cc".to_owned(), cc])
        .unwrap_or_default()
}
/// The build options of a numerical package in the numerical CI jobs: the
/// pinned OpenBLAS prefix and the native compiler that the job names.
pub fn numerical_build_options() -> Vec<String> {
    let mut options = vec!["--openblas-prefix".to_owned(), openblas_prefix()];
    options.extend(native_cc_options());
    options
}
/// What a built program did (#836): its exit status, which is the `Int`
/// result of `main` modulo 256, and both output streams.
#[derive(Debug, PartialEq, Eq)]
pub struct Run {
    pub status: i32,
    pub stdout: String,
    pub stderr: String,
}
/// A program that exits with `status` and writes nothing on standard output.
pub fn exits(status: i32) -> Run {
    Run {
        status,
        stdout: String::new(),
        stderr: String::new(),
    }
}
/// A program that stops before a storage operation, at a test of a size that
/// only the run knows. `code` is `E_RUNTIME_EXTENT` or `E_RUNTIME_GUARD`.
#[track_caller]
pub fn stops(code: &str) -> Run {
    let reason = match code {
        "E_RUNTIME_EXTENT" => "extent is negative or exceeds the signed native size range",
        "E_RUNTIME_GUARD" => "extent, layout or shape preflight failed",
        other => panic!("{other} is not a refusal of a running program"),
    };
    Run {
        status: 1,
        stdout: String::new(),
        stderr: format!("{code}: {reason}\n"),
    }
}
/// A program that exits with 0, writes nothing on standard output and writes
/// `lines` on standard error, each with a line feed: the `label = value` lines
/// of its `show!` (#840).
pub fn shows(lines: &[&str]) -> Run {
    Run {
        status: 0,
        stdout: String::new(),
        stderr: lines.iter().map(|line| format!("{line}\n")).collect(),
    }
}
/// What the program of `output` did. It must have exited, not stopped at a
/// signal.
#[track_caller]
pub fn ran(output: &Output) -> Run {
    let status = output.status.code().unwrap_or_else(|| {
        panic!(
            "program stopped without an exit status: {}\nstderr:\n{}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        )
    });
    Run {
        status,
        stdout: String::from_utf8(output.stdout.clone()).unwrap(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}
/// Builds the flat program `source` with `libraries` and runs it; it must do
/// what `expected` says.
#[track_caller]
pub fn native(source: &str, libraries: &[PathBuf], expected: Run, filename: &str) {
    let scratch = Scratch::empty("native");
    let output_path = scratch.0.join("native program");
    let mut command = cli();
    command
        .arg("build")
        .arg(scratch.write(filename, source))
        .arg("-o")
        .arg(&output_path);
    for library in libraries {
        command.arg("--lib").arg(library);
    }
    success(&command.output().unwrap());
    let output = Command::new(output_path).output().unwrap();
    assert_eq!(ran(&output), expected, "{source}");
}
/// A program that the checker accepts and that the build refuses with
/// `E_LIMIT`: one block of it needs more than 4096 SSA slots. The entry returns 0.
pub fn beyond_the_block_slots() -> String {
    let mut source = String::from("fn main() -> Int {\nlet x0 = 1;\n");
    for i in 1..4090 {
        source.push_str(&format!("let x{i} = x{} + 1;\n", i - 1));
    }
    source.push_str("if x4089 == 4090 { 0 } else { 1 }\n}");
    source
}

/// A build that ends with the diagnostic `code` and leaves the file at its
/// output path as it was. Refusal is a build outcome, never a successful
/// execution.
#[track_caller]
pub fn refused_build(build: &mut Command, program: &Path, code: &str) -> String {
    fs::write(program, b"previous executable").unwrap();
    let result = build.arg("-o").arg(program).output().unwrap();
    let diagnostic = expect_code(&result, code);
    assert!(result.stdout.is_empty());
    assert_eq!(fs::read(program).unwrap(), b"previous executable");
    diagnostic
}
