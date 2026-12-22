//! Driver and process-handling regressions from the v0.1.0-alpha review
//! (#519, #522, #550, #564), and what the kernel's build identity covers (#724).
//! Process-group signaling (#520) and package-lock fallback classification are
//! unit-tested next to their implementations.
mod common;
use common::{CURRENT_PROTOCOL, Scratch, executable, kernel_identity, kernel_path};
use std::ffi::OsString;
use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::Path;
use std::process::{Command, Output};
use std::time::{Duration, Instant};

fn fixture() -> Scratch {
    let s = Scratch::empty("driver_hardening");
    s.write("main.vast", "fn main() -> Int { 42 }");
    s
}

/// The mock directory `bin` comes first on PATH; real `lean` stays reachable.
fn mock_path(s: &Scratch) -> OsString {
    let mut paths = vec![s.0.join("bin")];
    paths.extend(std::env::split_paths(
        &std::env::var_os("PATH").unwrap_or_default(),
    ));
    std::env::join_paths(paths).unwrap()
}

/// The linker receives the output after its last -o.
fn successful_linker(s: &Scratch) {
    executable(
        &s.0.join("bin/cc"),
        "#!/bin/sh\nset -eu\nfor output do :; done\nprintf '#!/bin/sh\\necho %s\\n' \"$NATIVE_TEXT\" > \"$output\"\nchmod +x \"$output\"\n",
    );
}

fn cli(s: &Scratch) -> Command {
    let mut command = s.cli();
    command
        .env("VASTITAS_KERNEL", kernel_path())
        .env("PATH", mock_path(s));
    command
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn leftovers(directory: &Path) -> Vec<String> {
    fs::read_dir(directory)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .filter(|name| name.starts_with(".vastitas-"))
        .collect()
}

fn running_as_root() -> bool {
    // SAFETY: geteuid has no preconditions and cannot fail.
    unsafe { nix::libc::geteuid() == 0 }
}

// #519: a symlink to a regular file is written through, and protection agrees.
#[test]
fn output_symlink_is_written_through_to_its_target() {
    let s = fixture();
    successful_linker(&s);
    fs::create_dir_all(s.0.join("dist")).unwrap();
    fs::create_dir_all(s.0.join("bin-links")).unwrap();
    fs::write(s.0.join("dist/app"), "old contents\n").unwrap();
    symlink("../dist/app", s.0.join("bin-links/app")).unwrap();
    // A chain of links resolves to the same final target.
    symlink("app", s.0.join("bin-links/chain")).unwrap();
    for (output, text) in [("bin-links/app", "first"), ("bin-links/chain", "second")] {
        let result = cli(&s)
            .args(["build", "main.vast", "-o", output])
            .env("NATIVE_TEXT", text)
            .output()
            .unwrap();
        assert!(result.status.success(), "{}", stderr(&result));
        let link = fs::symlink_metadata(s.0.join(output)).unwrap();
        assert!(link.file_type().is_symlink(), "{output} was replaced");
        let ran = Command::new(s.0.join("dist/app")).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), text);
    }
    assert_eq!(
        fs::read_link(s.0.join("bin-links/app")).unwrap(),
        Path::new("../dist/app")
    );
    assert!(leftovers(&s.0.join("dist")).is_empty());
    assert!(leftovers(&s.0.join("bin-links")).is_empty());

    // Writing through `alias.vast` would replace the input it names, so the
    // refusal matches what installation would do.
    symlink("main.vast", s.0.join("alias.vast")).unwrap();
    let result = cli(&s)
        .args(["build", "main.vast", "-o", "alias.vast"])
        .env("NATIVE_TEXT", "never")
        .output()
        .unwrap();
    assert!(
        stderr(&result).starts_with("E_OUTPUT: output would overwrite input file main.vast"),
        "{}",
        stderr(&result)
    );
    assert_eq!(
        fs::read_to_string(s.0.join("main.vast")).unwrap(),
        "fn main() -> Int { 42 }"
    );
    assert!(
        fs::symlink_metadata(s.0.join("alias.vast"))
            .unwrap()
            .file_type()
            .is_symlink()
    );
}

// #564 (1): the generated Lake project is private regardless of the umask.
#[test]
fn build_directory_is_private_under_a_permissive_umask() {
    let s = fixture();
    let modes = s.0.join("modes");
    executable(
        &s.0.join("bin/cc"),
        "#!/bin/sh\npython3 -c 'import os, stat, sys; print(oct(stat.S_IMODE(os.stat(os.path.dirname(sys.argv[1])).st_mode)))' \"$1\" > \"$MODES\"\nexit 3\n",
    );
    let temp = s.0.join("tmp");
    fs::create_dir(&temp).unwrap();
    // Command cannot set a umask; start the driver from a shell that does. As
    // with common::cli(), the caller's kernel root does not reach the driver.
    let result = Command::new("sh")
        .current_dir(&s.0)
        .args(["-c", "umask 000; exec \"$0\" build main.vast -o program"])
        .arg(common::compiler_path())
        .env_remove("VASTITAS_KERNEL_ROOT")
        .env("VASTITAS_KERNEL", kernel_path())
        .env("PATH", mock_path(&s))
        .env("TMPDIR", &temp)
        .env("MODES", &modes)
        .output()
        .unwrap();
    common::expect_code(&result, "E_BUILD");
    assert_eq!(fs::read_to_string(&modes).unwrap().trim(), "0o700");
    assert_eq!(fs::read_dir(&temp).unwrap().count(), 0);
}

// #564 (2): leftover staging names from a killed run with a reused PID are
// skipped, and an unwritable output directory fails before any build work.
#[test]
fn staging_names_are_retried_and_output_directory_is_probed_first() {
    let s = fixture();
    let out = s.0.join("out");
    fs::create_dir(&out).unwrap();
    // The mock's parent is the driver: leave names that its counter will reach.
    executable(
        &s.0.join("bin/cc"),
        "#!/bin/sh\nset -eu\ni=0\nwhile [ $i -lt 50 ]; do : > \"$OUT/.vastitas-$PPID-$i.tmp\"; i=$((i + 1)); done\nfor output do :; done\nprintf '#!/bin/sh\\necho staged\\n' > \"$output\"\nchmod +x \"$output\"\n",
    );
    let result = cli(&s)
        .args(["build", "main.vast", "-o", "out/program"])
        .env("OUT", &out)
        .output()
        .unwrap();
    assert!(result.status.success(), "{}", stderr(&result));
    let ran = Command::new(out.join("program")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), "staged");
    assert_eq!(leftovers(&out).len(), 50, "stale files must be left alone");

    if running_as_root() {
        eprintln!("skipping unwritable-directory case: root bypasses permissions");
        return;
    }
    let locked = s.0.join("locked");
    fs::create_dir(&locked).unwrap();
    fs::set_permissions(&locked, fs::Permissions::from_mode(0o555)).unwrap();
    let result = cli(&s)
        .args(["build", "main.vast", "-o", "locked/program"])
        .env("VASTITAS_KERNEL", s.0.join("absent-backend"))
        .output()
        .unwrap();
    fs::set_permissions(&locked, fs::Permissions::from_mode(0o755)).unwrap();
    let error = stderr(&result);
    assert!(
        error.starts_with("E_OUTPUT: cannot write to output directory locked"),
        "{error}"
    );
    assert!(!error.contains("E_BACKEND"), "{error}");
}

// #564 (3): diagnostics keep a bounded tail; backend JSON has a hard limit.
#[test]
fn subprocess_output_is_bounded() {
    let s = fixture();
    executable(
        &s.0.join("bin/cc"),
        "#!/bin/sh\nhead -c 40000000 /dev/zero | tr '\\0' x\nhead -c 40000000 /dev/zero | tr '\\0' y >&2\necho last-linker-line >&2\nexit 9\n",
    );
    let result = cli(&s)
        .args(["build", "main.vast", "-o", "program"])
        .output()
        .unwrap();
    let error = stderr(&result);
    assert!(error.starts_with("E_BUILD: LLVM native link failed"));
    assert!(error.len() < 3 * 1024 * 1024, "{} bytes", error.len());
    assert!(error.contains("earlier bytes omitted]"));
    assert!(error.trim_end().ends_with("last-linker-line"));

    let backend = s.0.join("flooding-backend");
    executable(&backend, "#!/bin/sh\ncat >/dev/null\nexec yes\n");
    let start = Instant::now();
    let result = cli(&s)
        .args(["check", "main.vast"])
        .env("VASTITAS_KERNEL", &backend)
        .output()
        .unwrap();
    let error = stderr(&result);
    assert!(
        error.starts_with("E_BACKEND:") && error.contains("wrote more than 256 MiB"),
        "{error}"
    );
    assert!(start.elapsed() < Duration::from_secs(60));
}

// #564 (6): module names are matched byte for byte, also on case-insensitive
// filesystems. These are source → diagnostic-code cases.
#[test]
fn module_files_must_match_module_names_exactly() {
    for (root, files) in [
        (
            "mod Math; fn main() -> Int { 0 }",
            &[("src/math.vast", "")][..],
        ),
        (
            "mod a; mod A; fn main() -> Int { 0 }",
            &[("src/a.vast", "")][..],
        ),
        (
            "mod geo; fn main() -> Int { 0 }",
            &[("src/Geo/mod.vast", "")][..],
        ),
        (
            "mod geo; fn main() -> Int { 0 }",
            &[
                ("src/geo/mod.vast", "mod Shape;"),
                ("src/geo/shape.vast", ""),
            ][..],
        ),
    ] {
        let s = Scratch::empty("driver_hardening modules");
        s.write(
            "app/Vastitas.toml",
            "[package]\nedition = \"2026\"\nname = 'app'\nversion = '0.1.0'\nroot = 'src/main.vast'\n",
        );
        s.write("app/src/main.vast", root);
        for (path, source) in files {
            s.write(&format!("app/{path}"), source);
        }
        let result = common::manifest_command("check", s.0.join("app/Vastitas.toml"))
            .env("VASTITAS_KERNEL", kernel_path())
            .output()
            .unwrap();
        let error = stderr(&result);
        assert!(!result.status.success(), "accepted {root} with {files:?}");
        common::assert_first_code(&error, "E_INPUT");
        // Only a file system that ignores case finds a file at all.
        let reason = if s.0.join("APP").exists() {
            "matches a file only case-insensitively"
        } else {
            "module requires "
        };
        assert!(error.contains(reason), "{error}");
    }
    // The exact spelling still loads.
    let s = Scratch::empty("driver_hardening modules");
    s.write(
        "app/Vastitas.toml",
        "[package]\nedition = \"2026\"\nname = 'app'\nversion = '0.1.0'\nroot = 'src/main.vast'\n",
    );
    s.write("app/src/main.vast", "mod Geo; fn main() -> Int { 0 }");
    s.write("app/src/Geo/mod.vast", "mod Shape;");
    s.write("app/src/Geo/Shape.vast", "");
    let result = common::manifest_command("check", s.0.join("app/Vastitas.toml"))
        .env("VASTITAS_KERNEL", kernel_path())
        .output()
        .unwrap();
    assert!(result.status.success(), "{}", stderr(&result));
}

#[test]
fn explicit_kernel_ignores_unrelated_root_and_environment_toolchain() {
    let s = fixture();
    for tool in ["lake", "lean"] {
        executable(&s.0.join("bin").join(tool), "#!/bin/sh\nexit 1\n");
    }
    let result = cli(&s)
        .args(["build", "main.vast", "-o", "program"])
        .env("VASTITAS_KERNEL_ROOT", s.0.join("absent"))
        .output()
        .unwrap();
    common::success(&result);
    assert_eq!(
        Command::new(s.0.join("program")).status().unwrap().code(),
        Some(42)
    );
}

// #550: only a kernel built from this compiler's kernel sources is accepted.
#[test]
fn kernel_build_identity_fails_closed() {
    let s = fixture();
    let identity = kernel_identity();
    let stale = identity.replace(
        &serde_json::from_str::<serde_json::Value>(&identity).unwrap()["sources"]
            .as_str()
            .unwrap()
            .to_string(),
        "0123456789abcdef",
    );
    let backend = s.0.join("kernel");
    for (response, problem) in [
        (
            format!(r#"{{"version":{CURRENT_PROTOCOL},"ok":true}}"#),
            "did not report a Vastitas kernel build identity",
        ),
        (
            format!(r#"{{"version":{CURRENT_PROTOCOL},"ok":true,"kernel":{stale}}}"#),
            "built from kernel sources 0123456789abcdef",
        ),
        (
            format!(
                r#"{{"version":{CURRENT_PROTOCOL},"ok":true,"kernel":{}}}"#,
                identity.replace("\"lean\":\"", "\"lean\":\"0.")
            ),
            "with Lean 0.",
        ),
    ] {
        executable(
            &backend,
            &format!("#!/bin/sh\ncat >/dev/null\nprintf '%s\\n' '{response}'\n"),
        );
        let result = cli(&s)
            .args(["check", "main.vast"])
            .env("VASTITAS_KERNEL", &backend)
            .output()
            .unwrap();
        let error = stderr(&result);
        assert!(!result.status.success(), "accepted {response}");
        assert!(
            error.starts_with("E_BACKEND: incompatible kernel") && error.contains(problem),
            "{error}"
        );
        assert!(error.contains("Rebuild the kernel"), "{error}");
    }
    // A stale kernel's rejection is shown, with a note about its identity.
    executable(
        &backend,
        &format!(
            "#!/bin/sh\ncat >/dev/null\nprintf '%s\\n' '{{\"version\":{CURRENT_PROTOCOL},\"ok\":false,\"kernel\":{stale},\"diagnostics\":[{{\"code\":\"E_SENTINEL\",\"message\":\"stale rejection\"}}]}}'\nexit 1\n"
        ),
    );
    let result = cli(&s)
        .args(["check", "main.vast"])
        .env("VASTITAS_KERNEL", &backend)
        .output()
        .unwrap();
    let error = stderr(&result);
    assert!(error.contains("E_SENTINEL: stale rejection"), "{error}");
    assert!(
        error.contains("note: these diagnostics may come from a stale or foreign kernel"),
        "{error}"
    );
    // The real kernel reports exactly the identity this driver was built for.
    let result = cli(&s).args(["check", "main.vast"]).output().unwrap();
    assert!(result.status.success(), "{}", stderr(&result));
}

#[test]
fn corrupt_or_ambiguous_envelopes_do_not_replace_output() {
    let s = fixture();
    let identity = kernel_identity();
    let backend = s.0.join("kernel");
    let input = s.0.join("main.vast");
    let before = fs::read(&input).unwrap();
    let program = s.0.join("program");
    fs::write(&program, b"previous program").unwrap();
    let valid = format!(r#""version":{CURRENT_PROTOCOL},"ok":true,"kernel":{identity}"#);
    let repeated = identity.replacen('{', r#"{"sources":"other","#, 1);
    let cases = [
        ("{".into(), 0, "E_PROTOCOL: invalid backend response"),
        (
            format!(r#"{{"ok":false,{valid}}}"#),
            0,
            "E_PROTOCOL: invalid backend response",
        ),
        (
            format!(r#"{{"\u0076ersion":1,{valid}}}"#),
            0,
            "E_PROTOCOL: invalid backend response",
        ),
        (
            format!("{{{}}}", valid.replace(&identity, &repeated)),
            0,
            "E_PROTOCOL: invalid backend response",
        ),
        (
            format!(r#"{{{valid},"llvm":{{"ir":"bad","ir":"good"}}}}"#),
            0,
            "E_PROTOCOL: invalid backend response",
        ),
        (
            format!(r#"{{"version":9,"ok":true,"kernel":{identity}}}"#),
            0,
            "E_PROTOCOL: incompatible backend protocol",
        ),
        (
            format!(r#"{{"version":{CURRENT_PROTOCOL},"ok":1,"kernel":{identity}}}"#),
            0,
            "E_BACKEND: backend failed",
        ),
        (format!("{{{valid}}}"), 17, "E_BACKEND: backend failed"),
    ];
    for (response, status, expected) in cases {
        executable(
            &backend,
            &format!("#!/bin/sh\ncat >/dev/null\nprintf '%s\\n' '{response}'\nexit {status}\n"),
        );
        let result = cli(&s)
            .args(["build", "main.vast", "-o", "program"])
            .env("VASTITAS_KERNEL", &backend)
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(1));
        assert!(result.stdout.is_empty());
        let diagnostic = stderr(&result);
        assert!(diagnostic.starts_with(expected), "{response}: {diagnostic}");
        assert_eq!(fs::read(&input).unwrap(), before);
        assert_eq!(fs::read(&program).unwrap(), b"previous program");
        assert!(leftovers(&s.0).is_empty());
    }
}

// #557: the optional runtime flags of a success response are absent or JSON
// booleans. Any other value fails closed before a native build starts.
#[test]
fn non_boolean_runtime_requirements_are_refused() {
    let s = fixture();
    let identity = kernel_identity();
    let backend = s.0.join("kernel");
    for field in ["storage_runtime", "numerical_runtime"] {
        for value in [r#""true""#, "1", "null", "[true]"] {
            let response = format!(
                r#"{{"version":{CURRENT_PROTOCOL},"ok":true,"kernel":{identity},"lean_source":"","{field}":{value}}}"#
            );
            executable(
                &backend,
                &format!("#!/bin/sh\ncat >/dev/null\nprintf '%s\\n' '{response}'\n"),
            );
            let result = cli(&s)
                .args(["build", "main.vast", "-o", "program"])
                .env("VASTITAS_KERNEL", &backend)
                .output()
                .unwrap();
            let error = stderr(&result);
            assert!(!result.status.success(), "accepted {response}");
            assert_eq!(
                error.trim_end(),
                "E_PROTOCOL: incompatible LLVM checker response"
            );
            assert!(!s.0.join("program").exists(), "{field} = {value}");
        }
    }
}

/// `limits` with the value of `key` raised by one and nothing else changed.
fn raised_limit(limits: &[u8], key: &str) -> Vec<u8> {
    let limits = std::str::from_utf8(limits).unwrap();
    let marker = format!("\"{key}\": ");
    let start = limits.find(&marker).expect("limit") + marker.len();
    let digits = limits[start..]
        .bytes()
        .take_while(u8::is_ascii_digit)
        .count();
    let value: u64 = limits[start..start + digits].parse().expect("limit value");
    format!(
        "{}{}{}",
        &limits[..start],
        value + 1,
        &limits[start + digits..]
    )
    .into_bytes()
}

// #724: `Limits.lean` reads `compiler-limits.json` while it is elaborated, so
// the file is an input of the kernel executable and of its identity. The build
// script digests the files of `executable_inputs`. The kernel digests the same
// files in Lean while `Main` is elaborated, and the built kernel must report
// the digest of this checkout. A kernel root with the same Lean sources and
// another limits file has another digest, and `check` rejects a kernel that
// reports it.
#[test]
fn kernel_build_identity_covers_the_compiler_limits() {
    use common::runtime_inputs::{executable_digest, executable_inputs};
    const LIMITS: &str = "compiler-limits.json";
    let s = fixture();
    let identity = kernel_identity();
    let reported = serde_json::from_str::<serde_json::Value>(&identity).unwrap()["sources"]
        .as_str()
        .unwrap()
        .to_string();
    let kernel = common::root().join("lean-kernel");
    let inputs = executable_inputs(&kernel).unwrap();
    assert!(inputs.contains_key("Main.lean") && inputs.len() > 2);
    assert_eq!(executable_digest(&inputs), reported);

    // A scratch kernel root with the files of the identity.
    let copy = s.0.join("lean-kernel");
    for (relative, bytes) in &inputs {
        let path = copy.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, bytes).unwrap();
    }
    let original = fs::read(kernel.join(LIMITS)).unwrap();
    fs::write(copy.join(LIMITS), &original).unwrap();
    let digest = || executable_digest(&executable_inputs(&copy).unwrap());
    assert_eq!(digest(), reported);

    let backend = s.0.join("kernel");
    // A limit that the kernel reads, a limit that only the frontend reads, and
    // a change of the bytes that changes no limit.
    for limits in [
        raised_limit(&original, "typeNesting"),
        raised_limit(&original, "parseNesting"),
        [original.as_slice(), b"\n"].concat(),
    ] {
        fs::write(copy.join(LIMITS), &limits).unwrap();
        let other = digest();
        assert_ne!(other, reported, "the identity ignores {LIMITS}");
        // What a kernel built from that root answers.
        executable(
            &backend,
            &format!(
                "#!/bin/sh\ncat >/dev/null\nprintf '%s\\n' '{{\"version\":{CURRENT_PROTOCOL},\"ok\":true,\"kernel\":{}}}'\n",
                identity.replace(&reported, &other)
            ),
        );
        let result = cli(&s)
            .args(["check", "main.vast"])
            .env("VASTITAS_KERNEL", &backend)
            .output()
            .unwrap();
        let error = stderr(&result);
        assert!(!result.status.success(), "accepted {other}");
        assert!(
            error.starts_with("E_BACKEND: incompatible kernel")
                && error.contains(&format!("built from kernel sources {other} with Lean"))
                && error.contains(&format!("requires kernel sources {reported} with Lean")),
            "{error}"
        );
    }
    // The root with its limits restored has the identity of this checkout
    // again, and a changed Lean source still changes it.
    fs::write(copy.join(LIMITS), &original).unwrap();
    assert_eq!(digest(), reported);
    let main = copy.join("Main.lean");
    fs::write(&main, [inputs["Main.lean"].as_slice(), b"\n"].concat()).unwrap();
    assert_ne!(digest(), reported);
}

/// The entries of the array of tables `table` in a Lake configuration.
fn lake_entries(configuration: &serde_json::Value, table: &str) -> Vec<serde_json::Value> {
    configuration
        .get(table)
        .and_then(serde_json::Value::as_array)
        .cloned()
        .unwrap_or_default()
}

/// The entry of `table` whose name is `name`.
fn lake_entry(
    configuration: &serde_json::Value,
    table: &str,
    name: &str,
) -> Option<serde_json::Value> {
    lake_entries(configuration, table)
        .into_iter()
        .find(|entry| entry["name"].as_str() == Some(name))
}

// #724: the kernel embeds its digest while `Main` is elaborated. Lake
// elaborates `Main` again when the `.olean` of an imported module changes. A
// comment added after the last declaration of a module changes none, and
// neither does a changed limit that no module reads. The executable must
// therefore need every digested file as an input that Lake tracks by its
// bytes. Otherwise a rebuilt kernel keeps a stale digest.
#[test]
fn kernel_executable_needs_every_file_of_its_identity() {
    use common::runtime_inputs::{ELABORATION_INPUTS, executable_inputs};
    let kernel = common::root().join("lean-kernel");
    let configuration = common::toml(&kernel.join("lakefile.toml"));
    // The inputs that a target needs; none when it states no `needs`.
    let needs = |table: &str, name: &str| -> Vec<String> {
        let target = lake_entry(&configuration, table, name)
            .unwrap_or_else(|| panic!("no {table} named {name}"));
        let needs = target.get("needs").and_then(serde_json::Value::as_array);
        needs
            .into_iter()
            .flatten()
            .map(|need| need.as_str().unwrap().to_string())
            .collect()
    };
    let executable = lake_entry(&configuration, "lean_exe", "vastitas-kernel").unwrap();
    assert_eq!(executable["root"].as_str(), Some("Main"));
    let needed = needs("lean_exe", "vastitas-kernel");
    let mut files = Vec::new();
    let mut directories = Vec::new();
    for need in &needed {
        let file = lake_entry(&configuration, "input_file", need);
        let directory = lake_entry(&configuration, "input_dir", need);
        let input = file
            .as_ref()
            .or(directory.as_ref())
            .unwrap_or_else(|| panic!("{need} is not an input file or directory"));
        // Lake hashes a text input with normalized line endings.
        assert_ne!(
            input.get("text").and_then(serde_json::Value::as_bool),
            Some(true),
            "{need} is not tracked by its bytes"
        );
        let path = input["path"].as_str().unwrap().to_string();
        if file.is_some() {
            files.push(path);
        } else {
            let extensions: Vec<String> = input["filter"]["extension"]
                .as_array()
                .unwrap()
                .iter()
                .map(|extension| extension.as_str().unwrap().to_string())
                .collect();
            directories.push((format!("{path}/"), extensions));
        }
    }
    let inputs = executable_inputs(&kernel).unwrap();
    assert!(inputs.len() > ELABORATION_INPUTS.len() + 1);
    for relative in inputs.keys() {
        let extension = Path::new(relative).extension().unwrap().to_str().unwrap();
        assert!(
            files.contains(relative)
                || directories.iter().any(|(directory, extensions)| {
                    relative.starts_with(directory) && extensions.iter().any(|e| e == extension)
                }),
            "{relative} is in the build identity, but the executable does not need it"
        );
    }
    // A file that the kernel library needs is read while a kernel module is
    // elaborated, so it belongs to the identity as well.
    for need in needs("lean_lib", "VastitasKernel") {
        assert!(
            needed.contains(&need),
            "the executable does not need {need}"
        );
        let path = lake_entry(&configuration, "input_file", &need).unwrap()["path"]
            .as_str()
            .unwrap()
            .to_string();
        assert!(
            ELABORATION_INPUTS.contains(&path.as_str()),
            "{path} is an input of the kernel library, but not of the build identity"
        );
    }
}

// #557: building over an existing regular output replaces its bytes and mode
// and leaves no staging file behind.
#[test]
fn existing_output_is_replaced_with_new_bytes_and_mode() {
    let s = fixture();
    successful_linker(&s);
    let output = s.0.join("program");
    fs::write(&output, "previous output\n").unwrap();
    fs::set_permissions(&output, fs::Permissions::from_mode(0o600)).unwrap();
    for text in ["first", "second"] {
        let result = cli(&s)
            .args(["build", "main.vast", "-o", "program"])
            .env("NATIVE_TEXT", text)
            .output()
            .unwrap();
        assert!(result.status.success(), "{}", stderr(&result));
        let metadata = fs::symlink_metadata(&output).unwrap();
        assert!(metadata.file_type().is_file());
        assert_eq!(
            metadata.permissions().mode() & 0o100,
            0o100,
            "not executable"
        );
        assert_eq!(
            fs::read_to_string(&output).unwrap(),
            format!("#!/bin/sh\necho {text}\n")
        );
        let ran = Command::new(&output).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), text);
        assert!(leftovers(&s.0).is_empty(), "{:?}", leftovers(&s.0));
    }
}

#[test]
fn openblas_requires_a_checked_gemm_and_never_reaches_the_linker() {
    let s = fixture();
    let linked = s.0.join("linked");
    executable(
        &s.0.join("bin/cc"),
        &format!("#!/bin/sh\ntouch '{}'\nexit 1\n", linked.display()),
    );
    s.write("program", "previous output");
    let options = ["--openblas-prefix", "openblas"];
    {
        let result = cli(&s)
            .args(["build", "main.vast", "-o", "program"])
            .args(options)
            .output()
            .unwrap();
        let error = common::expect_code(&result, "E_USAGE");
        assert!(
            error.contains("requires a checked GEMM"),
            "{options:?}: {error}"
        );
        assert!(!linked.exists(), "{options:?} reached linker");
        assert_eq!(fs::read(s.0.join("program")).unwrap(), b"previous output");
    }
}
