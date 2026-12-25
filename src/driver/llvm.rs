//! The executable backend consumes only checked LLVM. The byte endpoint
//! also works in an internal check-only build.
use super::Sources;
use serde_json::Value;
use std::ffi::OsStr;
use std::path::Path;

pub(super) struct Target {
    pub(super) triple: String,
    pub(super) layout: String,
}

/// The parts of the runtime whose symbols the checked module calls.
#[derive(Default)]
#[cfg_attr(not(feature = "llvm-native"), allow(dead_code))]
struct Runtime {
    /// Lean's boxed integers, and the printer and the primitives over them.
    exact: bool,
    output: bool,
    primitive: bool,
    /// Checked storage calls, and the fixed GEMM adapter over them. With
    /// boxed integers, a call can take an extent that the run computed.
    storage: bool,
    gemm: bool,
}

impl Runtime {
    /// Read the names that the checker publishes. An unknown name, a repeated
    /// name or a part without the part under it is an incompatible response.
    fn read(names: &Value) -> Option<Self> {
        let mut runtime = Self::default();
        for name in names.as_array()? {
            let part = match name.as_str()? {
                "exact" => &mut runtime.exact,
                "output" => &mut runtime.output,
                "primitive" => &mut runtime.primitive,
                "storage" => &mut runtime.storage,
                "gemm" => &mut runtime.gemm,
                _ => return None,
            };
            if std::mem::replace(part, true) {
                return None;
            }
        }
        ((runtime.exact || !(runtime.output || runtime.primitive))
            && (runtime.storage || !runtime.gemm))
            .then_some(runtime)
    }
}

pub(super) struct Artifact<'a> {
    #[cfg(feature = "llvm-native")]
    kind: &'a str,
    #[cfg(feature = "llvm-native")]
    target: &'a Target,
    pub(super) bytes: &'a [u8],
    #[cfg(feature = "llvm-native")]
    runtime: Runtime,
}

/// Report each public function of a library that has no symbol.
pub(super) fn omitted(response: &Value) -> impl Iterator<Item = String> + '_ {
    let names = response["llvm"]["omitted"].as_array().into_iter().flatten();
    names.filter_map(Value::as_str).map(|name| {
        format!(
            "note: the library has no symbol for the public function `{name}`: \
             it takes static arguments, and each call selects an instance"
        )
    })
}

/// The names of a list. A program has none.
fn names(field: &Value, allowed: bool) -> bool {
    field.as_array().is_some_and(|names| {
        (allowed || names.is_empty())
            && names
                .iter()
                .all(|name| name.as_str().is_some_and(|name| !name.is_empty()))
    })
}

pub(super) fn checked_bytes<'a>(
    response: &'a Value,
    target: &'a Target,
    executable: bool,
) -> Result<Artifact<'a>, String> {
    let artifact = &response["llvm"];
    let kind = artifact["kind"].as_str();
    let supported = match kind {
        Some("program") => true,
        Some("library") => !executable,
        _ => false,
    };
    let runtime = Runtime::read(&artifact["runtime"]);
    if !supported
        || runtime.is_none()
        || !names(&artifact["omitted"], kind == Some("library"))
        || !artifact["loops"].is_boolean()
        || !artifact["stops"].is_boolean()
        || artifact["triple"] != target.triple.as_str()
        || artifact["layout"] != target.layout.as_str()
        || artifact["verification_endpoint"] != "modeled-llvm-bytes"
        || artifact["verifier"] != "compiled-lean-checker"
        || artifact["official_kernel_checked"] != false
        || artifact["native_generated"] != false
        || ["lean_source", "storage_runtime", "numerical_runtime"]
            .iter()
            .any(|field| response.get(*field).is_some())
    {
        return Err("E_PROTOCOL: incompatible LLVM checker response".into());
    }
    let text = artifact["ir"]
        .as_str()
        .filter(|s| !s.is_empty() && s.is_ascii() && !s.as_bytes().contains(&0))
        .ok_or_else(|| "E_PROTOCOL: missing or invalid complete LLVM text".to_owned())?;
    Ok(Artifact {
        #[cfg(feature = "llvm-native")]
        kind: kind.expect("supported LLVM artifact"),
        #[cfg(feature = "llvm-native")]
        target,
        bytes: text.as_bytes(),
        #[cfg(feature = "llvm-native")]
        runtime: runtime.expect("checked runtime parts"),
    })
}

#[cfg(feature = "llvm-native")]
pub(super) fn host_target() -> Result<Target, String> {
    let (triple, layout) = super::llvm_backend::host_target()
        .map_err(|e| format!("E_BUILD: cannot select LLVM target: {e}"))?;
    Ok(Target { triple, layout })
}

#[cfg(feature = "llvm-native")]
pub(super) fn build(
    artifact: &Artifact<'_>,
    output: &Path,
    sources: &mut Sources,
    cc: Option<&OsStr>,
    openblas: Option<&Path>,
) -> Result<(), String> {
    use crate::process;
    use std::os::unix::ffi::OsStrExt;
    let dir = super::PrivateDirectory::create("E_BUILD", "LLVM build directory")?;
    let mut inputs = super::native_record::Inputs::default();
    let bundled = super::bundled_openblas(artifact.runtime.gemm);
    let provider = match (artifact.runtime.gemm, super::openblas::Provider::select(openblas, bundled.as_deref())) {
        (true, Some(provider)) => {
            stage_gemm_adapter(&dir.0, &mut inputs)?;
            Some(provider.snapshot(&dir.0, sources)?)
        },
        (true, None) => return Err("E_BUILD: numerical program requires --openblas-prefix with pinned sequential LP64 OpenBLAS 0.3.34".into()),
        (_, Some(_)) => return Err("E_USAGE: --openblas-prefix requires a checked GEMM operation in the LLVM program".into()),
        (_, None) => None,
    };
    let ir = std::str::from_utf8(artifact.bytes).expect("checked ASCII LLVM");
    // The GEMM adapter includes headers of the host, which the compiler inside
    // the Lean toolchain does not have.
    let host = OsStr::new("cc");
    let mut command = if artifact.runtime.exact {
        let cc = cc.or(artifact.runtime.gemm.then_some(host));
        boxed_linker(&dir.0, cc, sources, &mut inputs, &artifact.runtime)?
    } else {
        std::process::Command::new(super::invocation_compiler(cc.unwrap_or(host))?)
    };
    sources.protect_output(output)?;
    let bytes = artifact.bytes;
    let handoff = dir.0.join("program.ll");
    let object = dir.0.join("program.o");
    let program = dir.0.join("program");
    super::host::emit(
        bytes,
        handoff.as_os_str().as_bytes(),
        object.as_os_str().as_bytes(),
    )?;
    inputs
        .object(&object)
        .map_err(|e| format!("E_BUILD: cannot identify LLVM object: {e}"))?;
    command.arg(&object);
    if artifact.runtime.exact {
        // Each archive comes before those that define its symbols.
        for name in [PRIMITIVE_ARCHIVE, "libInit.a", "libleanrt.a"] {
            let archive = dir.0.join(name);
            if archive.exists() {
                command.arg(archive);
            }
        }
    }
    if let Some(provider) = &provider {
        command
            .args(["-std=c11", "-O3", "-ffp-contract=off", "-fno-fast-math"])
            .arg("-I")
            .arg(provider.prefix.join("include"))
            .arg(dir.0.join("gemm.c"));
    }
    if artifact.runtime.storage {
        let archive = dir.0.join("libvastitas_llvm_storage.a");
        let contents = include_bytes!(concat!(env!("OUT_DIR"), "/libvastitas_llvm_storage.a"));
        inputs.bytes("libvastitas_llvm_storage.a", contents);
        std::fs::write(&archive, contents)
            .map_err(|e| format!("E_BUILD: cannot stage the storage runtime: {e}"))?;
        command.arg(archive);
    }
    if let Some(blas) = provider {
        inputs.sha256.extend(blas.sha256);
        command
            .arg(blas.prefix.join("lib/libopenblas.a"))
            .args(["-pthread", "-lm"]);
    }
    super::native_record::attach(
        &mut command,
        &dir.0,
        artifact.kind,
        &artifact.target.triple,
        &artifact.target.layout,
        ir,
        inputs,
    )
    .map_err(|e| format!("E_BUILD: cannot record native build: {e}"))?;
    command.arg("-o").arg(&program);
    let result = process::capture(
        command,
        "host linker",
        None,
        process::Retention::Tail(process::DIAGNOSTIC_TAIL),
    )?;
    if !result.status.success() {
        return Err(format!(
            "E_BUILD: LLVM native link failed ({})\n{}{}",
            result.status,
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr),
        ));
    }
    sources.install(&program, output)
}

/// The compiled runtime modules of the indexed primitives (`build.rs`).
#[cfg(feature = "llvm-native")]
const PRIMITIVE_ARCHIVE: &str = "libvastitas_llvm_primitive.a";

/// Link the checked object with the embedded integer shim and the selected Lean
/// runtime. leanc only drives the C linker here. The program body is the LLVM object.
/// A program that calls indexed primitives also links their runtime modules, which
/// use Lean's `Init`.
#[cfg(feature = "llvm-native")]
fn boxed_linker(
    dir: &Path,
    cc: Option<&OsStr>,
    sources: &mut Sources,
    inputs: &mut super::native_record::Inputs,
    parts: &Runtime,
) -> Result<std::process::Command, String> {
    let pin = super::expected_kernel::TOOLCHAIN;
    std::fs::write(dir.join("lean-toolchain"), pin)
        .map_err(|e| format!("E_BUILD: cannot select boxed runtime toolchain: {e}"))?;
    super::check_lean_version(dir, pin)?;
    let prefix = super::pinned_lean_prefix(dir)?;
    let archives: &[&'static str] = if parts.primitive {
        &["libleanrt.a", "libInit.a"]
    } else {
        &["libleanrt.a"]
    };
    for &archive in archives {
        let digest = super::link_input::snapshot(
            &prefix.join("lib/lean").join(archive),
            &dir.join(archive),
            "Lean runtime archive",
            sources,
        )
        .map_err(|e| format!("E_BUILD: cannot stage Lean runtime archive: {e}"))?;
        inputs.sha256.insert(archive, digest);
    }
    inputs.lean_toolchain = Some(pin);
    let mut command = std::process::Command::new(prefix.join("bin/leanc"));
    command
        .current_dir(dir)
        .env("LEAN_SYSROOT", &prefix)
        .env_remove("LEAN_CC");
    if let Some(cc) = cc {
        command.env("LEAN_CC", super::invocation_compiler(cc)?);
        command.arg("-L").arg(prefix.join("lib"));
    }
    command.arg("-O2");
    let mut add_shim = |name: &'static str, contents: &[u8]| -> Result<(), String> {
        let path = dir.join(name);
        inputs.bytes(name, contents);
        std::fs::write(&path, contents)
            .map_err(|e| format!("E_BUILD: cannot write runtime shim {name}: {e}"))?;
        command.arg(path);
        Ok(())
    };
    add_shim("exact.c", include_bytes!("../../llvm/runtime/exact.c"))?;
    if parts.storage {
        add_shim("extent.c", include_bytes!("../../llvm/runtime/extent.c"))?;
    }
    if parts.output {
        add_shim("output.c", include_bytes!("../../llvm/runtime/output.c"))?;
    }
    if parts.primitive {
        add_shim(
            "primitive.c",
            include_bytes!("../../llvm/runtime/primitive.c"),
        )?;
        let contents = include_bytes!(concat!(env!("OUT_DIR"), "/libvastitas_llvm_primitive.a"));
        inputs.bytes(PRIMITIVE_ARCHIVE, contents);
        std::fs::write(dir.join(PRIMITIVE_ARCHIVE), contents)
            .map_err(|e| format!("E_BUILD: cannot stage the primitive runtime: {e}"))?;
    }
    Ok(command)
}

/// The checked LLVM object calls the fixed GEMM adapter compiled by the host.
#[cfg(feature = "llvm-native")]
fn stage_gemm_adapter(dir: &Path, inputs: &mut super::native_record::Inputs) -> Result<(), String> {
    for (name, contents) in [
        (
            "gemm.c",
            &include_bytes!("../../lean-kernel/numerical/gemm.c")[..],
        ),
        (
            "gemm.h",
            include_bytes!("../../lean-kernel/numerical/gemm.h"),
        ),
        (
            "gemm_kernels.inc",
            include_bytes!("../../lean-kernel/numerical/gemm_kernels.inc"),
        ),
        (
            "storage.h",
            include_bytes!("../../lean-kernel/native/storage.h"),
        ),
        (
            "diagonal.h",
            include_bytes!("../../lean-kernel/native/diagonal.h"),
        ),
    ] {
        inputs.bytes(name, contents);
        std::fs::write(dir.join(name), contents).map_err(|e| {
            format!("E_BUILD: cannot stage the fixed numerical adapter {name}: {e}")
        })?;
    }
    Ok(())
}

#[cfg(not(feature = "llvm-native"))]
const MISSING: &str =
    "E_BUILD: LLVM native generation requires LLVM 23.1.4 and a compiler built with lake build";

#[cfg(not(feature = "llvm-native"))]
pub(super) fn host_target() -> Result<Target, String> {
    Err(MISSING.into())
}

#[cfg(not(feature = "llvm-native"))]
pub(super) fn build(
    _: &Artifact<'_>,
    _: &Path,
    _: &mut Sources,
    _: Option<&OsStr>,
    _: Option<&Path>,
) -> Result<(), String> {
    Err(MISSING.into())
}
