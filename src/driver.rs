//! Host driver. Semantic acceptance always comes from the Lean backend.
use crate::sources::{Sources, shown};
use serde_json::Value;
use std::ffi::OsStr;
#[cfg(any(test, feature = "llvm-native"))]
use std::ffi::OsString;
use std::io::Write;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
#[cfg(feature = "llvm-native")]
use std::process::Command;

pub(crate) mod host {
    include!(concat!(env!("OUT_DIR"), "/host_abi.rs"));
}

#[cfg(feature = "llvm-native")]
mod link_input;
mod llvm;
#[cfg(feature = "llvm-native")]
mod llvm_backend;
#[cfg(feature = "llvm-native")]
mod native_record;
#[cfg(feature = "llvm-native")]
mod openblas;
pub(crate) mod revision;
use revision::Wire;

mod limits {
    include!(concat!(env!("OUT_DIR"), "/compiler_limits.rs"));
}

const KERNEL_DIR: &[u8] = concat!(env!("CARGO_MANIFEST_DIR"), "/lean-kernel").as_bytes();
/// The proof oracle that the verification modes import.
const ORACLE_DIR: &[u8] = concat!(env!("CARGO_MANIFEST_DIR"), "/lean").as_bytes();

/// Private record from Vastitas.CLI.Request. Paths and target strings are
/// argv indices. The host never interprets an option or recovers lost bytes.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct CliRequest {
    mode: String,
    verification: Option<String>,
    triple: Option<usize>,
    layout: Option<usize>,
    #[serde(rename = "expectedRevision")]
    expected_revision: Option<usize>,
    input: Option<usize>,
    manifest: Option<usize>,
    libraries: Vec<usize>,
    output: Option<usize>,
    openblas: Option<usize>,
    #[serde(rename = "nativeCC")]
    native_cc: Option<usize>,
}

pub fn execute(request: &[u8], args: &[&OsStr]) -> Result<(), String> {
    let req: CliRequest = serde_json::from_slice(request)
        .map_err(|error| format!("E_BACKEND: invalid CLI request: {error}"))?;
    let invalid = || "E_BACKEND: invalid CLI path reference".to_owned();
    let path = |index: usize| args.get(index).map(PathBuf::from).ok_or_else(invalid);
    let input = req.input.map(path).transpose()?;
    let mode = req.mode.as_str();
    let manifest = req.manifest.map(path).transpose()?;
    let libraries = req
        .libraries
        .into_iter()
        .map(path)
        .collect::<Result<Vec<_>, _>>()?;
    let output = req.output.map(path).transpose()?;
    let openblas = req.openblas.map(path).transpose()?;
    let native_cc = req
        .native_cc
        .map(path)
        .transpose()?
        .map(PathBuf::into_os_string);
    let expected_revision = req.expected_revision.map(path).transpose()?;
    let verification = req.verification;
    let text = |i: usize| {
        args.get(i)
            .and_then(|s| s.to_str())
            .map(str::to_owned)
            .ok_or_else(invalid)
    };
    let llvm_target = match (req.triple, req.layout) {
        (Some(triple), Some(layout)) => Some(llvm::Target {
            triple: text(triple)?,
            layout: text(layout)?,
        }),
        (None, None) => None,
        _ => return Err(invalid()),
    };
    if let Some(output) = &output {
        host::probe(output.as_os_str().as_bytes())?;
    }
    let display_input = manifest
        .as_ref()
        .or(input.as_ref())
        .ok_or_else(invalid)?
        .clone();
    // The input file comes first. A package has no such paths.
    let paths: Vec<&[u8]> = input
        .iter()
        .chain(&libraries)
        .map(|path| path.as_os_str().as_bytes())
        .collect();
    let installed = output
        .as_ref()
        .map_or(&[][..], |path| path.as_os_str().as_bytes());
    // No error of the Lean frontend selects another parser.
    let compiled = match &manifest {
        Some(manifest) => host::packages(manifest.as_os_str().as_bytes(), installed)?,
        None => host::flat(&paths, installed)?,
    };
    let mut sources = Sources::new(compiled.extra())?;
    let shape = Request {
        flat_package: manifest.is_none(),
        observed: compiled.first != 0,
    };
    let mut wire = Wire::Frontend(compiled);
    if let Some(path) = &expected_revision {
        wire = revision::attach(wire, path, &mut sources)?;
        if let Some(path) = &output {
            sources.protect_output(path)?;
        }
    }
    let request = wire.bytes();
    let location = host::locate(KERNEL_DIR)?;
    let executable = Path::new(OsStr::from_bytes(location.data()));
    let root =
        (!location.extra().is_empty()).then(|| Path::new(OsStr::from_bytes(location.extra())));
    // `check --native` takes the target of `build` and ends with the checked
    // module, which it does not print.
    let native = mode == "native-check";
    let mode = if native { "llvm-check" } else { mode };
    let llvm_target = if native || mode == "llvm-build" {
        Some(llvm::host_target()?)
    } else {
        llvm_target
    };
    let (response, printed_revision) = invoke_kernel(
        executable,
        mode,
        llvm_target.as_ref(),
        request,
        &sources,
        root,
        shape,
    )?;
    if mode == "function-revision" {
        return revision::print(printed_revision.as_deref());
    }
    if expected_revision.is_some()
        && response.get("function_revision_matched") != Some(&Value::Bool(true))
    {
        return Err("E_PROTOCOL: kernel did not confirm the expected function revision".into());
    }
    if let Some(target) = llvm_target {
        let artifact = llvm::checked_bytes(&response, &target, output.is_some())?;
        for note in llvm::omitted(&response) {
            eprintln!("{note}");
        }
        if native {
            return writeln!(
                std::io::stdout().lock(),
                "checked {} for {}",
                shown(&display_input),
                target.triple
            )
            .map_err(|e| format!("E_OUTPUT: cannot report the check: {e}"));
        }
        // Prove the publication of an emission and print the receipt.
        let verify = |selected: &str, llvm: &Value, revision: Option<String>| {
            let (head, tail) = revision::proof_input(llvm, revision)?;
            host::verify(
                selected.as_bytes(),
                manifest
                    .as_ref()
                    .map_or(&[], |path| path.as_os_str().as_bytes()),
                &paths,
                &head,
                request,
                &tail,
                target.triple.as_bytes(),
                target.layout.as_bytes(),
                ORACLE_DIR,
                expected_kernel::ORACLE.as_bytes(),
                expected_kernel::FILES,
                expected_kernel::SOURCES.as_bytes(),
            )
            .map(drop)
        };
        if mode == "llvm-proof-input" {
            if let Some(selected) = &verification {
                return verify(selected, &response["llvm"], printed_revision);
            }
            return revision::print_proof_input(request, &response["llvm"], printed_revision);
        }
        if let Some(output) = output {
            // No executable is installed unless its LLVM bytes are proved. The
            // proof input of the same request and target carries the module
            // that `llvm-build` emitted, with the function revision.
            if let Some(selected) = &verification {
                let (proof, revision) = invoke_kernel(
                    executable,
                    "llvm-proof-input",
                    Some(&target),
                    request,
                    &sources,
                    root,
                    shape,
                )?;
                if proof["llvm"] != response["llvm"] {
                    return Err("E_PROTOCOL: the proof input does not carry the built LLVM \
                                module"
                        .into());
                }
                verify(selected, &proof["llvm"], revision)?;
            }
            llvm::build(
                &artifact,
                &output,
                &mut sources,
                native_cc.as_deref(),
                openblas.as_deref(),
            )?;
            writeln!(std::io::stdout().lock(), "built {}", shown(&output)).map_err(|e| {
                format!(
                    "E_OUTPUT: installed {}, cannot report the build: {e}",
                    shown(&output)
                )
            })?;
        } else {
            std::io::stdout()
                .lock()
                .write_all(artifact.bytes)
                .map_err(|e| format!("E_OUTPUT: cannot write LLVM bytes: {e}"))?;
        }
        return Ok(());
    }
    if output.is_some() {
        return Err("E_PROTOCOL: executable request has no checked LLVM artifact".into());
    }
    writeln!(
        std::io::stdout().lock(),
        "checked {}",
        shown(&display_input)
    )
    .map_err(|e| format!("E_OUTPUT: cannot report the check: {e}"))
}

/// The binary distribution launcher supplies its own qualified installation.
/// A pure program never opens its headers or links the archive.
#[cfg(feature = "llvm-native")]
fn bundled_openblas(required: bool) -> Option<PathBuf> {
    required
        .then(|| std::env::var_os("VASTITAS_BUNDLED_OPENBLAS"))
        .flatten()
        .filter(|prefix| !prefix.is_empty())
        .map(PathBuf::from)
}

// Build-time identity of the kernel sources next to this driver (see build.rs).
mod expected_kernel {
    include!(concat!(env!("OUT_DIR"), "/kernel_identity.rs"));
}

/// The wire schema epoch (#533): the one protocol that the frontend writes and
/// the kernel accepts, and the one that `--version` reports.
pub const PROTOCOL: u32 = expected_kernel::PROTOCOL;

/// A place in the compilation unit, with its line and its column in the file.
#[derive(Clone, Copy, serde::Deserialize)]
pub(crate) struct Span {
    pub(crate) start: usize,
    pub(crate) line: usize,
    pub(crate) column: usize,
}

/// What the driver knows of a request that it renders the kernel's
/// diagnostics for (#836).
#[derive(Clone, Copy)]
struct Request {
    /// A flat unit, which is sent as one package (#533).
    flat_package: bool,
    /// A function of the request has output statements.
    observed: bool,
}

/// The kernel's message for legacy geometry without a compatibility export.
const LEGACY_GEOMETRY: &str =
    "legacy geometry syntax requires exactly one explicit library compatibility export";

/// The note that the driver adds to [`LEGACY_GEOMETRY`] in a package that
/// uses output (#836). A flat unit always has the legacy geometry (#533).
const LEGACY_GEOMETRY_WITH_OUTPUT: &str = "help: a package that uses `show!` or `println!` has the legacy geometry only with a `[geometry_compat]` export; use `std::geometry`, declare the export, or omit the output statements";

fn invoke_kernel(
    executable: &Path,
    mode: &str,
    target: Option<&llvm::Target>,
    request: &[u8],
    sources: &Sources,
    root: Option<&Path>,
    shape: Request,
) -> Result<(Value, Option<String>), String> {
    // A flat unit sent as a package names its declarations as the kernel's
    // own adaptation of a flat unit shows them: without the package (#836).
    let shown_message = |message: &str| {
        if shape.flat_package {
            message.replace("legacy_flat::", "")
        } else {
            message.to_owned()
        }
    };
    let target_args = target.map(|t| [t.triple.as_bytes(), t.layout.as_bytes()]);
    let output = host::invoke(
        executable.as_os_str().as_bytes(),
        mode.as_bytes(),
        target_args.as_ref().map_or(&[], |a| a.as_slice()),
        request,
    )?;
    let (response, printed_revision) = revision::decode_response(
        output.data(),
        matches!(mode, "function-revision" | "llvm-proof-input"),
    )
    .map_err(|error| {
        format!(
            "E_PROTOCOL: invalid backend response: {error}\n{}",
            String::from_utf8_lossy(output.extra())
        )
    })?;
    // Extract only the envelope. Missing/wrongly typed fields cannot
    // masquerade as a well-formed version, identity or success flag.
    let identity = response.get("kernel").and_then(|k| {
        Some([
            k.get("sources")?.as_str()?.as_bytes(),
            k.get("lean")?.as_str()?.as_bytes(),
        ])
    });
    let ok: &[u8] = match response.get("ok").and_then(Value::as_bool) {
        Some(true) => b"true",
        Some(false) => b"false",
        None => b"",
    };
    let verdict = host::validate(
        executable.as_os_str().as_bytes(),
        root.map_or(&[], |dir| dir.as_os_str().as_bytes()),
        expected_kernel::SOURCES.as_bytes(),
        expected_kernel::LEAN.as_bytes(),
        identity.as_ref().map_or(&[], |a| a.as_slice()),
        u64::from(PROTOCOL),
        response.get("version").and_then(Value::as_u64).unwrap_or(0),
        ok,
        output.first,
        output.extra(),
    )?;
    drop(output);
    if verdict.first != 0 {
        let diagnostics = response
            .get("diagnostics")
            .and_then(Value::as_array)
            .filter(|items| !items.is_empty())
            .ok_or_else(|| "E_PROTOCOL: backend failure has no diagnostics".to_string())?;
        let mut rendered = diagnostics
            .iter()
            .map(|item| {
                let code = item
                    .get("code")
                    .and_then(Value::as_str)
                    .unwrap_or("E_BACKEND");
                let message = item
                    .get("message")
                    .and_then(Value::as_str)
                    .unwrap_or("backend rejected input");
                let span = item
                    .get("geometry_entry")
                    .and_then(|entry| {
                        sources.geometry_span(
                            entry.get("source")?.as_str()?,
                            entry.get("key")?.as_str()?,
                        )
                    })
                    .unwrap_or_else(|| response_span(item));
                let mut rendered = sources.diagnostic(code, &shown_message(message), span);
                // Output statements suppress implicit legacy geometry in a package (#836).
                if shape.observed && code == "E_TYPE" && message == LEGACY_GEOMETRY {
                    rendered.push('\n');
                    rendered.push_str(&sources.diagnostic(
                        "note",
                        LEGACY_GEOMETRY_WITH_OUTPUT,
                        response_span(item),
                    ));
                }
                if let Some(notes) = item.get("notes").and_then(Value::as_array) {
                    for note in notes {
                        if let Some(message) = note.get("message").and_then(Value::as_str) {
                            rendered.push('\n');
                            rendered.push_str(&sources.diagnostic(
                                "note",
                                &shown_message(message),
                                response_span(note),
                            ));
                        }
                    }
                }
                rendered
            })
            .collect::<Vec<_>>()
            .join("\n");
        rendered.push_str(&String::from_utf8_lossy(verdict.data()));
        return Err(rendered);
    }
    Ok((response, printed_revision))
}

fn response_span(item: &Value) -> Span {
    let span = item.get("span");
    let field = |name, default| {
        span.and_then(|value| value.get(name))
            .and_then(Value::as_u64)
            .and_then(|value| usize::try_from(value).ok())
            .unwrap_or(default)
    };
    Span {
        start: field("start", 0),
        line: field("line", 1),
        column: field("column", 1),
    }
}

/// A private temporary directory, removed when dropped.
#[cfg(any(feature = "llvm-native", all(test, vastitas_test_probes)))]
pub(crate) struct PrivateDirectory(pub(crate) PathBuf);

#[cfg(any(feature = "llvm-native", all(test, vastitas_test_probes)))]
impl PrivateDirectory {
    /// Create one with errors labelled `code` and describing the `purpose`.
    pub(crate) fn create(code: &str, purpose: &str) -> Result<Self, String> {
        let dir = host::temporary().map_err(|e| format!("{code}: cannot create {purpose}: {e}"))?;
        Ok(Self(PathBuf::from(OsStr::from_bytes(dir.data()))))
    }
}

#[cfg(any(feature = "llvm-native", all(test, vastitas_test_probes)))]
impl Drop for PrivateDirectory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The boxed-integer ABI links the Lean runtime from the pinned toolchain.
#[cfg(feature = "llvm-native")]
fn check_lean_version(directory: &Path, toolchain: &str) -> Result<(), String> {
    let expected = expected_kernel::LEAN;
    let mut command = Command::new("lean");
    command.current_dir(directory).arg("--version");
    let result = crate::process::capture(
        command,
        "Lean version query",
        None,
        crate::process::Retention::Complete(64 * 1024),
    )?;
    let text = String::from_utf8_lossy(&result.stdout);
    let reported = text
        .split_once("version ")
        .map(|(_, rest)| rest.split([',', ' ', ')']).next().unwrap_or_default());
    if result.status.success() && reported == Some(expected) {
        return Ok(());
    }
    Err(format!(
        "E_BUILD: Lean toolchain mismatch: `lean --version` reports {}, but the kernel pins {}\n\
         help: use elan's lean and lake (first on PATH) without ELAN_TOOLCHAIN, so the pinned toolchain is selected",
        reported.map_or_else(|| format!("{:?}", text.trim()), str::to_string),
        toolchain.trim()
    ))
}

#[cfg(feature = "llvm-native")]
fn pinned_lean_prefix(directory: &Path) -> Result<PathBuf, String> {
    let mut command = Command::new("lean");
    command
        .current_dir(directory)
        .env_remove("LEAN_SYSROOT")
        .arg("--print-prefix");
    let result = crate::process::capture(
        command,
        "Lean prefix query",
        None,
        crate::process::Retention::Complete(64 * 1024),
    )?;
    if !result.status.success() {
        return Err("E_BUILD: cannot query the pinned Lean installation".into());
    }
    let path = std::str::from_utf8(&result.stdout)
        .map_err(|_| "E_BUILD: invalid Lean installation path".to_owned())?
        .trim();
    if !Path::new(path).is_absolute() {
        return Err("E_BUILD: expected an absolute Lean installation path".into());
    }
    Ok(PathBuf::from(path))
}

/// Resolve relative linker paths before changing the working directory.
#[cfg(any(test, feature = "llvm-native"))]
fn invocation_compiler(compiler: &OsStr) -> Result<OsString, String> {
    let path = Path::new(compiler);
    let is_bare = !compiler.as_bytes().contains(&b'/');
    if path.is_absolute() || is_bare {
        return Ok(compiler.to_owned());
    }
    let directory = std::env::current_dir().map_err(|error| {
        format!(
            "E_BUILD: cannot resolve --native-cc {} against the invocation directory: {error}",
            shown(path)
        )
    })?;
    Ok(directory.join(path).into_os_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    // Resolve relative paths where `vastitas` runs. Bare names keep the PATH lookup.
    #[test]
    fn native_compiler_paths_are_resolved_where_the_cli_runs() {
        let here = std::env::current_dir().unwrap();
        for bare in ["cc", "clang-19"] {
            assert_eq!(invocation_compiler(OsStr::new(bare)).unwrap(), bare);
        }
        assert_eq!(
            invocation_compiler(OsStr::new("/usr/bin/cc")).unwrap(),
            "/usr/bin/cc"
        );
        for relative in ["./localcc", "tools/cc", "../cc"] {
            assert_eq!(
                invocation_compiler(OsStr::new(relative)).unwrap(),
                here.join(relative).into_os_string()
            );
        }
    }
}
