//! Host driver. Semantic acceptance always comes from the Lean backend.
use crate::ir::Span;
use crate::sources::{Sources, shown};
use serde_json::Value;
use std::ffi::OsStr;
#[cfg(any(test, feature = "llvm-native"))]
use std::ffi::OsString;
use std::fs;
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
mod revision;

const KERNEL_DIR: &[u8] = concat!(env!("CARGO_MANIFEST_DIR"), "/lean-kernel").as_bytes();

/// Private record from Vastitas.CLI.Request. Paths and target strings are
/// argv indices. The host never interprets an option or recovers lost bytes.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct CliRequest {
    mode: String,
    verification: Option<crate::verification::Mode>,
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
    // Verification rereads the same physical inputs to bind them to the proof.
    let (manifest_path, flat_input, flat_libraries) =
        (manifest.clone(), input.clone(), libraries.clone());
    let (mut sources, mut request, shape) = if let Some(manifest) = manifest {
        let (sources, module) = crate::packages::load(&manifest, output.as_deref())?;
        let request = kernel_request(&module, &sources, "packages")?;
        let observed = module.observes();
        (
            sources,
            request,
            Request {
                flat_package: false,
                observed,
            },
        )
    } else {
        let sources = Sources::load(input.as_ref().unwrap(), &libraries)?;
        if let Some(output) = &output {
            sources.protect_output(output)?;
        }
        let module = sources.parse()?;
        let observed = module
            .functions
            .iter()
            .any(|function| !function.observations.is_empty());
        // Every flat unit is sent as one package with the legacy geometry,
        // with or without `--lib` and output statements (#533).
        let program = crate::packages::flat_request(module, sources.root_source_at(0));
        let request = kernel_request(&program, &sources, "module")?;
        (
            sources,
            request,
            Request {
                flat_package: true,
                observed,
            },
        )
    };
    if let Some(path) = &expected_revision {
        revision::attach(&mut request, path, &mut sources)?;
        if let Some(path) = &output {
            sources.protect_output(path)?;
        }
    }
    let location = host::locate(KERNEL_DIR)?;
    let executable = Path::new(OsStr::from_bytes(location.data()));
    let root =
        (!location.extra().is_empty()).then(|| Path::new(OsStr::from_bytes(location.extra())));
    let llvm_target = if mode == "llvm-build" {
        Some(llvm::host_target()?)
    } else {
        llvm_target
    };
    let (response, printed_revision) = invoke_kernel(
        executable,
        mode,
        llvm_target.as_ref(),
        &request,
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
        // Prove the publication of an emission and print the receipt.
        let verify = |selected, llvm: &Value, revision: Option<&str>| {
            let kernel = match root {
                Some(root) => root.to_path_buf(),
                None => PathBuf::from(OsStr::from_bytes(host::root(KERNEL_DIR)?.data())),
            };
            crate::verification::run(
                &crate::verification::Invocation {
                    mode: selected,
                    manifest: manifest_path.as_deref(),
                    input: flat_input.as_deref(),
                    libraries: &flat_libraries,
                    triple: &target.triple,
                    layout: &target.layout,
                    kernel: &kernel,
                },
                |out| revision::write_proof_input(out, &request, llvm, revision),
            )
        };
        if mode == "llvm-proof-input" {
            if let Some(selected) = verification {
                return verify(selected, &response["llvm"], printed_revision.as_deref());
            }
            return revision::print_proof_input(
                &request,
                &response["llvm"],
                printed_revision.as_deref(),
            );
        }
        if let Some(output) = output {
            // No executable is installed unless its LLVM bytes are proved. The
            // proof input of the same request and target carries the module
            // that `llvm-build` emitted, with the function revision.
            if let Some(selected) = verification {
                let (proof, revision) = invoke_kernel(
                    executable,
                    "llvm-proof-input",
                    Some(&target),
                    &request,
                    &sources,
                    root,
                    shape,
                )?;
                if proof["llvm"] != response["llvm"] {
                    return Err("E_PROTOCOL: the proof input does not carry the built LLVM \
                                module"
                        .into());
                }
                verify(selected, &proof["llvm"], revision.as_deref())?;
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

/// The kernel's `currentProtocol`, which `build.rs` reads from
/// `lean-kernel/VastitasKernel/Protocol.lean`; `ir::PROTOCOL` must equal it.
pub(crate) const KERNEL_PROTOCOL: u32 = expected_kernel::PROTOCOL;

/// The request of a program, or the limit on the size of a request. The
/// kernel refuses a request beyond `requestBytes` of the compiler limits
/// before it parses it; a program within the limits on its inputs can make
/// one (#740). The frontend reports the limit of the program instead, at the
/// start of the first input like the other limits of a whole program.
fn kernel_request(
    value: &impl serde::Serialize,
    sources: &Sources,
    what: &str,
) -> Result<Vec<u8>, String> {
    kernel_request_within(value, sources, what, crate::limits::MAX_REQUEST_BYTES)
}

/// [`kernel_request`] with the bound `bound`, so that a test can reach the
/// limit with a small request.
fn kernel_request_within(
    value: &impl serde::Serialize,
    sources: &Sources,
    what: &str,
    bound: usize,
) -> Result<Vec<u8>, String> {
    match bounded_json(value, bound) {
        Ok(Some(request)) => Ok(request),
        Ok(None) => Err(sources.diagnostic(
            "E_LIMIT",
            &format!(
                "the request of the program exceeds {bound} bytes, the largest request that the kernel reads"
            ),
            Span {
                start: 0,
                end: 0,
                line: 1,
                column: 1,
            },
        )),
        Err(error) => Err(format!("E_PROTOCOL: cannot encode {what}: {error}")),
    }
}

/// The JSON text of `value`, or `None` when it is longer than `bound` bytes.
/// A first pass counts the bytes without keeping them and stops at the bound,
/// so a text beyond it is never held. A second pass writes the text into a
/// buffer of its exact size.
fn bounded_json(
    value: &impl serde::Serialize,
    bound: usize,
) -> Result<Option<Vec<u8>>, serde_json::Error> {
    struct Counter {
        bytes: usize,
        bound: usize,
    }
    impl Write for Counter {
        fn write(&mut self, buffer: &[u8]) -> std::io::Result<usize> {
            self.bytes = self.bytes.saturating_add(buffer.len());
            if self.bytes > self.bound {
                return Err(std::io::Error::other("the text exceeds its bound"));
            }
            Ok(buffer.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    let mut counter = Counter { bytes: 0, bound };
    match serde_json::to_writer(&mut counter, value) {
        Ok(()) => {}
        Err(_) if counter.bytes > bound => return Ok(None),
        Err(error) => return Err(error),
    }
    let mut text = Vec::with_capacity(counter.bytes);
    serde_json::to_writer(&mut text, value)?;
    debug_assert_eq!(text.len(), counter.bytes);
    Ok(Some(text))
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
            message.replace(&format!("{}::", crate::packages::FLAT_PACKAGE), "")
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
        u64::from(KERNEL_PROTOCOL),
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
        end: field("end", 0),
        line: field("line", 1),
        column: field("column", 1),
    }
}

/// A private temporary directory, removed when dropped.
pub(crate) struct PrivateDirectory(pub(crate) PathBuf);

impl PrivateDirectory {
    /// Create one with errors labelled `code` and describing the `purpose`.
    pub(crate) fn create(code: &str, purpose: &str) -> Result<Self, String> {
        let dir = host::temporary().map_err(|e| format!("{code}: cannot create {purpose}: {e}"))?;
        Ok(Self(PathBuf::from(OsStr::from_bytes(dir.data()))))
    }
}

impl Drop for PrivateDirectory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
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
    use serde_json::json;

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

    // #740: the frontend bounds the request that it writes. A source program
    // within the limits on its inputs needs about a gigabyte of request to
    // reach the bound, so this test gives the counter a small bound; the
    // ignored test `request_bound_is_a_limit_of_the_program` in
    // `tests/input_safety.rs` checks the program of the issue.
    #[test]
    fn bounded_json_stops_at_its_bound() {
        let value = json!({"version": crate::ir::PROTOCOL, "names": ["a", "b", "c"]});
        let text = serde_json::to_vec(&value).unwrap();
        // A text of exactly the bound is within it, and the second pass
        // writes the same text as an unbounded encoding.
        assert_eq!(
            bounded_json(&value, text.len()).unwrap(),
            Some(text.clone())
        );
        assert_eq!(
            bounded_json(&value, usize::MAX).unwrap(),
            Some(text.clone())
        );
        assert_eq!(bounded_json(&value, text.len() - 1).unwrap(), None);
        assert_eq!(bounded_json(&value, 0).unwrap(), None);
        // The real bound is the kernel's: `requestBytes` of the limits file.
        let limits: Value =
            serde_json::from_str(include_str!("../lean-kernel/compiler-limits.json")).unwrap();
        assert_eq!(
            limits["requestBytes"].as_u64(),
            Some(crate::limits::MAX_REQUEST_BYTES as u64)
        );
    }

    // The diagnostic of a request beyond the bound is `E_LIMIT` at the start
    // of the first input, with the bound in its message. A request within the
    // bound is the request text.
    #[test]
    fn a_request_beyond_the_bound_is_a_limit_at_the_first_input() {
        let directory =
            std::env::temp_dir().join(format!("vastitas-request-bound-{}", std::process::id()));
        fs::create_dir_all(&directory).unwrap();
        let manifest = directory.join("Vastitas.toml");
        fs::write(&manifest, "[package]\n").unwrap();
        let mut sources = Sources::empty();
        sources.add(&manifest, None, None).unwrap();
        let value = json!({"version": crate::ir::PROTOCOL, "names": ["a", "b", "c"]});
        let text = serde_json::to_vec(&value).unwrap();
        assert_eq!(
            kernel_request_within(&value, &sources, "packages", text.len()),
            Ok(text.clone())
        );
        let bound = text.len() - 1;
        let error = kernel_request_within(&value, &sources, "packages", bound).unwrap_err();
        assert!(
            error.ends_with(&format!(
                "/Vastitas.toml:1:1: E_LIMIT: the request of the program exceeds {bound} bytes, the largest request that the kernel reads"
            )),
            "{error}"
        );
        assert_eq!(error.lines().count(), 1, "{error}");
        let _ = fs::remove_dir_all(&directory);
    }

    // An error of the encoding is no limit: it stays `E_PROTOCOL`.
    #[test]
    fn bounded_json_reports_an_encoding_error() {
        struct Failing;
        impl serde::Serialize for Failing {
            fn serialize<S: serde::Serializer>(&self, _: S) -> Result<S::Ok, S::Error> {
                Err(serde::ser::Error::custom("not encodable"))
            }
        }
        let error = bounded_json(&Failing, usize::MAX).unwrap_err();
        assert!(error.to_string().contains("not encodable"), "{error}");
    }
}
