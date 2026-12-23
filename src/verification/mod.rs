//! Public `--mode=fast` and `--mode=official` verification (#282).
//!
//! Each mode proves, for one checked program, the obligations of the boxed
//! certificate: the protocol-10 input, function revision, typed instruction
//! graph, mathematical integer result and every emitted LLVM byte. Fast
//! replays the sealed export with the pinned toolchain's out-of-process
//! `nanoda_bin`; Official replays it with the pinned `leanchecker`. Programs
//! outside the certified fragment fail closed. This is a port of the
//! qualification under `experiments/compiler_validation`, which stays as the
//! differential reference. The workers, the coverage ledger and the stages
//! from the exports to the replay are in `cli/Verification`.
mod decode;
mod generate;
#[cfg(all(test, vastitas_test_probes))]
mod host_tests;
mod source_program;

use decode::{Json, parse_json};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::ffi::OsString;
use std::fmt;
use std::fs::{self, File};
use std::io::{self, Write};
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};

/// Why a verification stage stopped.
#[derive(Debug)]
enum Error {
    Rejected(String),
    /// A signal asked the compiler to stop. Every worker was killed and
    /// reaped first.
    Interrupted,
}

impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Rejected(reason) => formatter.write_str(reason),
            Self::Interrupted => formatter.write_str("verification interrupted"),
        }
    }
}

/// Reject with `message` unless `condition` holds (`require` in `fast_check.py`).
fn require(condition: bool, message: impl Into<String>) -> Result<(), Error> {
    if condition {
        Ok(())
    } else {
        Err(Error::Rejected(message.into()))
    }
}

/// Label an operating-system error with what was being done.
fn io_error(context: impl Into<String>) -> impl FnOnce(io::Error) -> Error {
    let context = context.into();
    move |error| Error::Rejected(format!("{context}: {error}"))
}

/// The verifier that `--mode` selects.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Deserialize)]
#[serde(rename_all = "lowercase")]
pub(crate) enum Mode {
    /// The pinned toolchain's out-of-process `nanoda_bin`.
    Fast,
    /// The pinned official Lean kernel, through `leanchecker --from-export`.
    Official,
}

impl Mode {
    fn name(self) -> &'static str {
        match self {
            Self::Fast => "fast",
            Self::Official => "official",
        }
    }
}

/// One `check --mode` invocation, with the paths as the user gave them.
pub(crate) struct Invocation<'a> {
    pub(crate) mode: Mode,
    pub(crate) manifest: Option<&'a Path>,
    pub(crate) input: Option<&'a Path>,
    pub(crate) libraries: &'a [PathBuf],
    /// The request of the program that these files gave.
    pub(crate) request: &'a [u8],
    pub(crate) triple: &'a str,
    pub(crate) layout: &'a str,
    /// The kernel root, whose built library the proofs import.
    pub(crate) kernel: &'a Path,
}

/// Reads and parses the program again: the request that the certificate binds
/// is the one of the files as they are now.
fn check_inputs(invocation: &Invocation) -> Result<(), Error> {
    let program = crate::driver::compile(
        invocation.manifest,
        invocation.input,
        invocation.libraries,
        None,
    )
    .map_err(|error| {
        if crate::process::interrupted() {
            Error::Interrupted
        } else {
            Error::Rejected(error)
        }
    })?;
    require(
        invocation.request == program.data(),
        "source bytes changed during certificate preparation",
    )
}

/// Wall milliseconds of each capture or elaboration worker.
const TIMEOUT_MS: u64 = 120_000;
/// The Lean memory limit (`-M`) of each capture or elaboration worker. The
/// Linux qualification jobs run the reference verifier with the same limit;
/// a source package module exceeds 1536 MiB there.
const MEMORY_MIB: u32 = 6144;
/// Consecutive generated modules that one Lean process elaborates.
const MODULES_PER_WORKER: usize = 4;
/// The package manifests and scanned source texts that one Lean process
/// traces, and their bytes in all. A larger one has a process of its own. The
/// command names each input relative to the proof directory, so its length
/// stays bounded.
const TRACES_PER_WORKER: usize = 1024;
const TRACE_BYTES_PER_WORKER: usize = 1 << 20;
/// The script that recovers the checked model from the public publication
/// and proposes the cursor transitions of package manifests.
const CAPTURE: &str = include_str!("Capture.lean");

/// Only a module that calls indexed primitives has this declaration. The proof
/// that a certificate states would evaluate the calls in the Lean kernel.
const PRIMITIVE_CALLS: &str = "\ndeclare void @vastitas_initialize_primitives_v1(";
/// The oracle modules that the generated proofs import, with their imports.
const ORACLE_MODULES: [&str; 12] = [
    "VastitasOracle.BoxedCertificate",
    "VastitasOracle.FlowCertificate",
    "VastitasOracle.FiniteCertificate",
    "VastitasOracle.StorageCertificate",
    "VastitasOracle.EntryCertificate",
    "VastitasOracle.DispatchCertificate",
    "VastitasOracle.LibraryCertificate",
    "VastitasOracle.ForwardCertificate",
    "VastitasOracle.LookupCertificate",
    "VastitasOracle.BinaryCertificate",
    "VastitasOracle.CertificatePublicSource",
    "VastitasOracle.ManifestCursor",
];
/// The goal of a certificate that includes the public source-program proof.
const SOURCE_GOAL: &str = "VastitasProof.sourceObligation";

/// Verifies the publication that `publication` writes and prints the receipt
/// on standard output. Every failure is an `E_VERIFY` error; no mode falls
/// back to the other.
pub(crate) fn run(
    invocation: &Invocation,
    publication: impl FnOnce(&mut dyn Write) -> Result<(), String>,
) -> Result<(), String> {
    let work = crate::driver::PrivateDirectory::create("E_VERIFY", "proof directory")?;
    let mut report = Report::new(invocation);
    verify(invocation, &work.0, publication, &mut report).map_err(|error| match error {
        // Every proof worker was killed and reaped before this returns.
        Error::Interrupted => "E_INTERRUPTED: compilation interrupted".to_owned(),
        error => format!("E_VERIFY: {error}"),
    })?;
    drop(work);
    let receipt = report.finish(invocation.mode);
    let mut out = std::io::stdout().lock();
    serde_json::to_writer_pretty(&mut out, &receipt)
        .map_err(std::io::Error::from)
        .and_then(|()| out.write_all(b"\n"))
        .and_then(|()| out.flush())
        .map_err(|error| format!("E_OUTPUT: cannot write the verification receipt: {error}"))
}

/// The built proof oracle: `VASTITAS_ORACLE_ROOT`, or `lean/` next to this
/// compiler's sources. The modes import its certificate modules.
fn oracle_root() -> Result<PathBuf, Error> {
    let selected = std::env::var_os("VASTITAS_ORACLE_ROOT")
        .filter(|root| !root.is_empty())
        .map(PathBuf::from);
    let root = locate_oracle(
        selected.as_deref(),
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("lean"),
    )?;
    let built = ORACLE_MODULES.iter().all(|module| {
        let path = module.replace('.', "/");
        root.join(format!(".lake/build/lib/lean/{path}.olean"))
            .is_file()
    });
    if !built {
        return Err(Error::Rejected(format!(
            "the proof oracle {} is not built; run `lake -d {} build {}`",
            root.display(),
            root.display(),
            ORACLE_MODULES.join(" ")
        )));
    }
    Ok(root)
}

/// The directory of the selected oracle, or else of `default`. A release binary
/// has no sources next to it: `default` then names a directory of the machine
/// that built it, which says nothing to the user, so the message omits it.
fn locate_oracle(selected: Option<&Path>, default: &Path) -> Result<PathBuf, Error> {
    match selected {
        Some(root) => root.canonicalize().map_err(io_error(format!(
            "cannot locate the proof oracle {} of VASTITAS_ORACLE_ROOT",
            root.display()
        ))),
        None => default.canonicalize().map_err(|_| {
            Error::Rejected(
                "the verification modes need the proof oracle, which this installation does not \
                 contain; build it in a full checkout of the same version and set \
                 VASTITAS_ORACLE_ROOT to its `lean` directory"
                    .into(),
            )
        }),
    }
}

/// The Oracle namespace of the certificate of a model kind.
fn certificate_namespace(graph: &str) -> &'static str {
    match graph {
        "flow" => "FlowCertificate",
        "finite" => "FiniteCertificate",
        "storage" => "StorageCertificate",
        "entry" => "EntryCertificate",
        "dispatch" => "DispatchCertificate",
        "library" => "LibraryCertificate",
        "forward" => "ForwardCertificate",
        "lookup" => "LookupCertificate",
        "binary" => "BinaryCertificate",
        _ => "BoxedCertificate",
    }
}

/// The receipt, filled as the stages pass.
struct Report {
    fields: Map<String, Value>,
    phases: Vec<Value>,
}

impl Report {
    fn new(invocation: &Invocation) -> Self {
        let verifier = match invocation.mode {
            Mode::Fast => "nanoda 0.4.19",
            Mode::Official => "Lean 4.35.0 leanchecker",
        };
        let Value::Object(fields) = json!({
            "mode": invocation.mode.name(),
            "endpoint": "boxed execution model and complete LLVM bytes",
            "verifier": verifier,
            "target_triple": invocation.triple,
            "data_layout": invocation.layout,
            "runtime_abi": "boxed integer shim v1",
            "native_generated": false,
            "official_replay": false,
            "lean_memory_limit_mib": MEMORY_MIB,
        }) else {
            unreachable!("a JSON object literal")
        };
        Self {
            fields,
            phases: Vec::new(),
        }
    }

    fn set(&mut self, key: &str, value: impl serde::Serialize) -> Result<(), Error> {
        let value = serde_json::to_value(value)
            .map_err(|error| Error::Rejected(format!("cannot record {key}: {error}")))?;
        self.fields.insert(key.to_owned(), value);
        Ok(())
    }

    /// Add the fields and phases of the stages in `cli/Verification`.
    fn merge(&mut self, record: &[u8]) -> Result<(), Error> {
        let record: Map<String, Value> = record_of(record)?;
        for (key, value) in record {
            match (key.as_str(), value) {
                ("fields", Value::Object(fields)) => self.fields.extend(fields),
                ("phases", Value::Array(phases)) => self.phases.extend(phases),
                (key, _) => return Err(rejected(format!("unknown audit record {key}"))),
            }
        }
        Ok(())
    }

    fn finish(mut self, mode: Mode) -> Value {
        self.fields.insert(
            "official_kernel_checked".into(),
            Value::Bool(mode == Mode::Official),
        );
        self.fields.insert("phases".into(), self.phases.into());
        self.fields.insert("status".into(), "passed".into());
        Value::Object(self.fields)
    }
}

/// Read a record of `cli/Verification`.
fn record_of<T: serde::de::DeserializeOwned>(record: &[u8]) -> Result<T, Error> {
    serde_json::from_slice(record).map_err(|error| rejected(format!("invalid record: {error}")))
}

/// An error of `cli/Verification`. After a signal it is that signal's.
fn host_error(error: String) -> Error {
    if crate::process::interrupted() {
        Error::Interrupted
    } else {
        Error::Rejected(error)
    }
}

/// Runs measured workers in the private directory with one environment.
struct Workers<'a> {
    work: &'a Path,
    /// The directory of the pinned toolchain.
    prefix: PathBuf,
    /// The directories of the Lean modules that the workers import.
    modules: Vec<PathBuf>,
    lean: Vec<OsString>,
}

impl Workers<'_> {
    fn modules(&self) -> Vec<&[u8]> {
        self.modules
            .iter()
            .map(|path| path.as_os_str().as_bytes())
            .collect()
    }

    /// Run one worker within [`TIMEOUT_MS`] and return its standard output. A
    /// failure is a rejection naming the phase.
    fn phase(
        &self,
        report: &mut Report,
        name: &str,
        command: &[OsString],
    ) -> Result<String, Error> {
        let command: Vec<&[u8]> = command.iter().map(|word| word.as_bytes()).collect();
        let reply = crate::host::worker(
            self.work.as_os_str().as_bytes(),
            self.prefix.as_os_str().as_bytes(),
            &self.modules(),
            name.as_bytes(),
            &command,
            TIMEOUT_MS,
        )
        .map_err(host_error)?;
        report.phases.push(record_of(reply.data())?);
        String::from_utf8(reply.extra().to_vec())
            .map_err(|_| rejected(format!("{name} output is not UTF-8")))
    }

    /// Export, seal, audit and replay the proof of `goal` in `module`.
    fn audit(
        &self,
        report: &mut Report,
        mode: Mode,
        module: &str,
        roots: &[String],
        goal: &str,
    ) -> Result<(), Error> {
        let roots: Vec<&[u8]> = roots.iter().map(|root| root.as_bytes()).collect();
        let reply = crate::host::audit(
            mode.name().as_bytes(),
            self.work.as_os_str().as_bytes(),
            self.prefix.as_os_str().as_bytes(),
            &self.modules(),
            module.as_bytes(),
            &roots,
            goal.as_bytes(),
            generate::THEOREM.as_bytes(),
        )
        .map_err(host_error)?;
        report.merge(reply.data())
    }

    /// Elaborate `work/<module>.lean` into its `.olean`.
    fn compile(
        &self,
        report: &mut Report,
        phase: &str,
        module: &str,
        text: &str,
    ) -> Result<String, Error> {
        let source = format!("{module}.lean");
        fs::write(self.work.join(&source), text)
            .map_err(io_error(format!("cannot write {source}")))?;
        let mut command = self.lean.clone();
        command.extend([
            "-DwarningAsError=true".into(),
            "-o".into(),
            format!("{module}.olean").into(),
            source.into(),
        ]);
        self.phase(report, phase, &command)
    }

    /// Elaborate a batch module (`Batches`) in a phase named after it.
    fn elaborate<'r>(
        &'r self,
        report: &'r mut Report,
    ) -> impl FnMut(&str, &str) -> Result<(), Error> + 'r {
        move |name, text| {
            self.compile(report, &name.to_lowercase(), name, text)
                .map(drop)
        }
    }
}

/// Groups the package manifests and scanned source texts, given by their
/// sizes in bytes, for the Lean processes that trace them; a group holds
/// positions in `sizes`. The first group, which may be empty, goes with the
/// capture. Up to `TRACES_PER_WORKER` inputs share a process up to
/// `TRACE_BYTES_PER_WORKER` bytes in all, and a larger input is traced alone,
/// so each process traces a bounded input or a single one.
fn trace_groups(sizes: impl IntoIterator<Item = usize>) -> Vec<Vec<usize>> {
    let mut groups = vec![Vec::new()];
    let (mut current, mut used) = (0, 0);
    for (index, size) in sizes.into_iter().enumerate() {
        if size > TRACE_BYTES_PER_WORKER {
            groups.push(vec![index]);
            continue;
        }
        if used + size > TRACE_BYTES_PER_WORKER || groups[current].len() == TRACES_PER_WORKER {
            groups.push(Vec::new());
            (current, used) = (groups.len() - 1, 0);
        }
        groups[current].push(index);
        used += size;
    }
    groups
}

/// Elaborates generated modules in batches of up to `MODULES_PER_WORKER`
/// consecutive modules, one Lean process per batch. Each generator bounds the
/// size of its modules, so a batch stays bounded; a process imports the oracle
/// once for the whole batch. A batch is named after its last module, and
/// `elaborate(name, text)` elaborates it.
#[derive(Default)]
struct Batches {
    pending: Vec<(String, String)>,
    /// Each elaborated module, mapped to the batch module that holds it.
    merged: HashMap<String, String>,
}

/// The function that elaborates one batch module from its name and text.
type Elaborate<'e> = dyn FnMut(&str, &str) -> Result<(), Error> + 'e;

impl Batches {
    fn push(
        &mut self,
        module: String,
        text: String,
        elaborate: &mut Elaborate,
    ) -> Result<(), Error> {
        self.pending.push((module, text));
        if self.pending.len() == MODULES_PER_WORKER {
            self.flush(elaborate)?;
        }
        Ok(())
    }

    fn flush(&mut self, elaborate: &mut Elaborate) -> Result<(), Error> {
        let Some((name, _)) = self.pending.last() else {
            return Ok(());
        };
        let name = name.clone();
        elaborate(&name, &batch_source(&self.pending, &self.merged))?;
        for (module, _) in self.pending.drain(..) {
            self.merged.insert(module, name.clone());
        }
        Ok(())
    }

    /// Elaborate the last batch; `last` must be the module that ends it.
    fn finish(mut self, last: &str, elaborate: &mut Elaborate) -> Result<(), Error> {
        self.flush(elaborate)?;
        require(
            self.merged.get(last).map(String::as_str) == Some(last),
            "the generated modules must end with the exported module",
        )
    }
}

/// The text of one Lean module that elaborates `modules` in order. Its header
/// holds their imports outside the batch once each, with a module of an
/// earlier batch replaced by that batch (`merged`). Each module's text follows
/// in its own section, so that its options, `open`s and local attributes end
/// with it, as they ended with its own file.
fn batch_source(modules: &[(String, String)], merged: &HashMap<String, String>) -> String {
    let members: HashSet<&str> = modules.iter().map(|(module, _)| module.as_str()).collect();
    let mut imports: Vec<&str> = Vec::new();
    let mut bodies = String::new();
    for (_, text) in modules {
        let mut rest = text.as_str();
        while let Some(line) = rest.strip_prefix("import ") {
            let (target, tail) = line.split_once('\n').unwrap_or((line, ""));
            let target = target.trim();
            if !members.contains(target) {
                let target = merged.get(target).map_or(target, String::as_str);
                if !imports.contains(&target) {
                    imports.push(target);
                }
            }
            rest = tail;
        }
        bodies.push_str("section\n");
        bodies.push_str(rest);
        if !rest.is_empty() && !rest.ends_with('\n') {
            bodies.push('\n');
        }
        bodies.push_str("end\n");
    }
    let mut out = String::with_capacity(bodies.len() + 64 * imports.len());
    for target in imports {
        out.push_str("import ");
        out.push_str(target);
        out.push('\n');
    }
    out.push_str(&bodies);
    out
}

fn rejected(error: String) -> Error {
    Error::Rejected(error)
}

impl From<String> for Error {
    fn from(error: String) -> Self {
        Error::Rejected(error)
    }
}

/// The stages of `verify()` in `verify.py`, without its candidate options.
/// The generated modules are the reference's, elaborated in `Batches`.
fn verify(
    invocation: &Invocation,
    work: &Path,
    publication: impl FnOnce(&mut dyn Write) -> Result<(), String>,
    report: &mut Report,
) -> Result<(), Error> {
    // The publication of this invocation's own emission.
    let proof_input = work.join("proof-input.json");
    {
        let mut file =
            File::create(&proof_input).map_err(io_error("cannot create the proof input"))?;
        publication(&mut file).map_err(rejected)?;
    }
    let text = fs::read_to_string(&proof_input).map_err(io_error("cannot read the proof input"))?;
    let publication = parse_json(&text).map_err(rejected)?;
    drop(text);
    let revision = publication.field("revision").map_err(rejected)?;
    let llvm = publication.field("llvm").map_err(rejected)?;
    let wire = revision.field("input").map_err(rejected)?;
    require(
        wire.field("version").map_err(rejected)?.as_u64() == Some(10),
        "expected wire 10",
    )?;

    // Programs outside the certified fragment fail closed before any proof.
    let kind = llvm.str_field("kind").map_err(rejected)?;
    let graph = match kind {
        "boxed-control-flow" => "flow",
        "boxed-exact-program" => "program",
        "finite-program" => "finite",
        "storage-program" | "storage-gemm-program" => "storage",
        "entry-status" => "entry",
        "assembled-bool" => "dispatch",
        "boxed-exact-library" => "library",
        "static-call" => "forward",
        "unary-lookup" => "lookup",
        "binary-lookup" => "binary",
        _ => {
            return Err(Error::Rejected(format!(
                "the program is outside the certified fragment (LLVM publication {kind})"
            )));
        }
    };
    // The versioned Fast coverage ledger must cover this publication kind with
    // this certificate (#282); both modes record the ledger they used.
    let certificate = format!("VastitasOracle.{}", certificate_namespace(graph));
    let coverage =
        crate::host::coverage(kind.as_bytes(), certificate.as_bytes()).map_err(host_error)?;
    report.set("fast_coverage", record_of::<Value>(coverage.data())?)?;
    if graph == "finite" {
        report.set("endpoint", "finite execution model and complete LLVM bytes")?;
        report.set("runtime_abi", "hosted i32 exit status")?;
    }
    if graph == "entry" || graph == "dispatch" {
        report.set(
            "endpoint",
            "exit-status entry model and complete LLVM bytes",
        )?;
        report.set("runtime_abi", "hosted i32 exit status")?;
    }
    if graph == "storage" {
        report.set(
            "endpoint",
            "checked storage call schedule and complete LLVM bytes",
        )?;
        report.set(
            "runtime_abi",
            "hosted storage runtime calls and i32 exit status",
        )?;
    }
    let flag = |key: &str| llvm.get(key) == Some(&Json::Bool(false));
    require(
        llvm.get("triple").and_then(Json::as_str) == Some(invocation.triple)
            && llvm.get("layout").and_then(Json::as_str) == Some(invocation.layout)
            && llvm.get("verification_endpoint").and_then(Json::as_str)
                == Some("modeled-llvm-bytes")
            && llvm.get("verifier").and_then(Json::as_str) == Some("compiled-lean-checker")
            && flag("official_kernel_checked")
            && flag("native_generated"),
        "expected the compiled checker's LLVM publication for this target",
    )?;
    let ir = llvm.str_field("ir").map_err(rejected)?;
    if ir.contains(PRIMITIVE_CALLS) {
        return Err(Error::Rejected(
            "the program is outside the certified fragment: no certificate covers the runtime \
             calls of indexed primitives"
                .into(),
        ));
    }
    let data = ir.as_bytes();
    if graph == "storage" && data.len() > generate::STORAGE_MODULE_BYTES {
        return Err(Error::Rejected(format!(
            "the program is outside the certified fragment: the kernel prints \
             storage LLVM modules of at most {} bytes, and this one has {}",
            generate::STORAGE_MODULE_BYTES,
            data.len()
        )));
    }
    if matches!(graph, "forward" | "lookup" | "binary") {
        let endpoint = if graph == "binary" {
            "binary table lookup model and complete LLVM bytes"
        } else {
            "unary table lookup model and complete LLVM bytes"
        };
        report.set("endpoint", endpoint)?;
        report.set(
            "runtime_abi",
            "i32 carrier tags with the 0xFFFFFFFF sentinel",
        )?;
    }
    let no_main = matches!(graph, "library" | "forward" | "lookup" | "binary");
    if no_main && data.len() > generate::LIBRARY_MODULE_BYTES {
        return Err(Error::Rejected(format!(
            "the program is outside the certified fragment: the kernel prints \
             library LLVM modules of at most {} bytes, and this one has {}",
            generate::LIBRARY_MODULE_BYTES,
            data.len()
        )));
    }
    if graph == "dispatch" && data.len() > generate::DISPATCH_MODULE_BYTES {
        return Err(Error::Rejected(format!(
            "the program is outside the certified fragment: the kernel prints \
             Bool dispatch modules of at most {} bytes, and this one has {}",
            generate::DISPATCH_MODULE_BYTES,
            data.len()
        )));
    }
    if graph == "finite" && data.len() > generate::FINITE_MODULE_BYTES {
        return Err(Error::Rejected(format!(
            "the program is outside the certified fragment: the kernel evaluates \
             finite LLVM modules of at most {} bytes, and this one has {}",
            generate::FINITE_MODULE_BYTES,
            data.len()
        )));
    }

    check_inputs(invocation)?;
    let sources = generate::physical_inputs(wire).map_err(rejected)?;
    report.set("physical_inputs", sources.files.len())?;
    // The source-program proof covers every text outside the package
    // manifests. The kernel scans each text with a scan trigger, and texts
    // with more than `SCANNED_BYTES` in all are outside the certified fragment.
    let manifest = invocation.manifest.is_some();
    // With exact declarations or realizations, the package walk scans every
    // text with the program's request, so the capture traces the whole walk.
    let request = generate::has_request(wire);
    let texts = generate::source_texts(&sources, manifest, request).map_err(|error| {
        Error::Rejected(format!(
            "the program is outside the certified source fragment: {error}"
        ))
    })?;
    let package_paths: Vec<Vec<u8>> = if manifest {
        sources
            .graph
            .packages
            .iter()
            .map(|package| package.path.as_bytes().to_vec())
            .collect()
    } else {
        Vec::new()
    };

    let oracle = oracle_root()?;
    let prefix = crate::host::pinned(invocation.mode.name().as_bytes()).map_err(host_error)?;
    let prefix = Path::new(std::ffi::OsStr::from_bytes(prefix.data())).to_path_buf();
    let modules = vec![
        work.to_path_buf(),
        oracle.join(".lake/build/lib/lean"),
        invocation.kernel.join(".lake/build/lib/lean"),
        prefix.join("lib/lean"),
    ];
    let lean = vec![
        prefix.join("bin/lean").into_os_string(),
        "-M".into(),
        MEMORY_MIB.to_string().into(),
    ];
    let workers = Workers {
        work,
        prefix,
        modules,
        lean,
    };

    // The public wire program decoder accepts the physical files and
    // manifests. Each manifest's cursor proposals, and the segment proposals
    // of each other text with a scan trigger, are checked in Lean.
    let manifests: HashSet<&[u8]> = package_paths.iter().map(Vec::as_slice).collect();
    let (mut traces, mut scan_traces) = (BTreeMap::new(), BTreeMap::new());
    // The 1-based file index, size and Capture.lean arguments of each trace.
    let mut traced: Vec<(usize, usize, Vec<String>)> = Vec::new();
    for (index, file) in sources.files.iter().enumerate() {
        let file_index = index + 1;
        let arguments = if manifests.contains(file.name.as_slice()) {
            let physical = work.join(format!("manifest{file_index}.toml"));
            fs::write(&physical, &file.text).map_err(io_error("cannot write a manifest copy"))?;
            traces.insert(
                file.name.clone(),
                work.join(format!("manifest{file_index}.jsonl")),
            );
            vec![
                format!("manifest{file_index}.toml"),
                format!("manifest{file_index}.jsonl"),
            ]
        } else if !request && !generate::quiet(&file.text) {
            let physical = work.join(format!("scan{file_index}.txt"));
            fs::write(&physical, &file.text).map_err(io_error("cannot write a source copy"))?;
            scan_traces.insert(
                file.name.clone(),
                work.join(format!("scan{file_index}.jsonl")),
            );
            vec![
                "scan".into(),
                format!("scan{file_index}.txt"),
                file.offset.to_string(),
                format!("scan{file_index}.jsonl"),
            ]
        } else {
            continue;
        };
        traced.push((file_index, file.text.len(), arguments));
    }
    let groups = trace_groups(traced.iter().map(|(_, size, _)| *size));
    let request_trace = request.then(|| work.join("requests.jsonl"));
    let script = work.join("Capture.lean");
    fs::write(&script, CAPTURE).map_err(io_error("cannot write the capture script"))?;
    let command = |mode: &str, group: &[usize]| {
        let mut command = workers.lean.clone();
        command.extend(["--run".into(), script.clone().into_os_string(), mode.into()]);
        if mode == "capture" {
            command.extend([
                proof_input.clone().into_os_string(),
                invocation.triple.into(),
                invocation.layout.into(),
                graph.into(),
            ]);
            if request_trace.is_some() {
                command.extend(["requests".into(), "requests.jsonl".into()]);
            }
        }
        // The worker runs in the proof directory.
        for &position in group {
            command.extend(traced[position].2.iter().map(Into::into));
        }
        command
    };

    // Recover the checked model with the oracle and compare every LLVM byte.
    // The same process traces the first group of manifests and texts.
    let captured = workers.phase(report, "capture", &command("capture", &groups[0]))?;
    let model = parse_json(&captured).map_err(rejected)?;
    drop(captured);
    require(
        model.get("kind").and_then(Json::as_str) == Some(graph)
            && model.get("ir").and_then(Json::as_str).map(str::as_bytes) == Some(data),
        "captured model and public LLVM bytes differ",
    )?;
    for group in &groups[1..] {
        let name = format!("sourcetrace{}", traced[group[0]].0);
        workers.phase(report, &name, &command("trace", group))?;
    }
    report.set("bytes", data.len())?;
    report.set("llvm_sha256", format!("{:x}", Sha256::digest(data)))?;
    report.set("revision_sha256", python_digest(revision))?;
    report.set(
        "functions",
        model.array_field("functions").map_err(rejected)?.len(),
    )?;
    // A library has no integer result.
    match model.field("value").map_err(rejected)? {
        Json::Null if no_main => report.set("integer_result", serde_json::Value::Null)?,
        value => report.set(
            "integer_result",
            generate::integer(value).map_err(rejected)?,
        )?,
    }

    // The declaration and authority modules, then the flow helpers and the
    // source-program modules, elaborated in batches of consecutive modules.
    let mut batches = Batches::default();
    let mut modules = decode::declaration_modules(wire).map_err(rejected)?;
    modules.extend(
        generate::authority_modules(
            revision,
            &model,
            invocation.triple,
            invocation.layout,
            data,
            &sources,
            &texts,
        )
        .map_err(rejected)?,
    );
    for (module, text) in modules {
        batches.push(module, text, &mut workers.elaborate(report))?;
    }
    let namespace = certificate_namespace(graph);
    let mut roots: Vec<String> = generate::ROOTS
        .iter()
        .map(|root| root.replace("BoxedCertificate", namespace))
        // The finite, entry, dispatch and forwarding printers need no line lemma.
        .filter(|root| {
            !matches!(
                graph,
                "finite" | "entry" | "dispatch" | "forward" | "lookup" | "binary"
            ) || !root.ends_with(".printedLines")
        })
        .collect();
    for (_, module, text) in generate::helper_modules(&model).map_err(rejected)? {
        batches.push(module.to_owned(), text, &mut workers.elaborate(report))?;
    }
    let (module, proof) = match graph {
        "flow" => {
            roots.extend([
                "VastitasProof.evaluated".into(),
                "VastitasProof.printed".into(),
            ]);
            ("FlowPrinting", generate::FLOW_PROOF)
        }
        "finite" => {
            roots.extend([
                "VastitasProof.typed".into(),
                "VastitasProof.evaluated".into(),
                "VastitasProof.printed".into(),
            ]);
            ("FinitePrinting", generate::FINITE_PROOF)
        }
        "storage" => {
            roots.extend([
                "VastitasProof.linesChecked".into(),
                "VastitasProof.graphChecked".into(),
                "VastitasProof.statusChecked".into(),
            ]);
            ("StorageGraph", generate::STORAGE_PROOF)
        }
        "entry" | "dispatch" => {
            roots.extend([
                "VastitasProof.evaluated".into(),
                "VastitasProof.printed".into(),
            ]);
            let module = if graph == "entry" {
                "EntryPrinting"
            } else {
                "DispatchPrinting"
            };
            (module, generate::ENTRY_PROOF)
        }
        "library" => {
            roots.push("VastitasProof.linesChecked".into());
            ("LibraryPrinting", generate::LIBRARY_PROOF)
        }
        "forward" | "lookup" | "binary" => {
            roots.push("VastitasProof.printed".into());
            let module = match graph {
                "forward" => "ForwardPrinting",
                "lookup" => "LookupPrinting",
                _ => "BinaryPrinting",
            };
            (module, generate::TABLE_PROOF)
        }
        _ => {
            roots.extend([
                "VastitasProof.linesChecked".into(),
                "VastitasProof.typed".into(),
                "VastitasProof.evaluated".into(),
            ]);
            ("Authority", generate::PROOF)
        }
    };

    source_program::program_modules(
        &sources.files,
        module,
        &traces,
        &scan_traces,
        request_trace.as_deref(),
        &package_paths,
        &texts,
        &mut |name: String, text: String| batches.push(name, text, &mut workers.elaborate(report)),
    )?;
    roots.extend([
        "And.intro".into(),
        "VastitasProof.publicSource".into(),
        SOURCE_GOAL.into(),
    ]);
    let (module, proof, goal) = (
        "SourceProgram",
        format!("⟨publicSource, {proof}⟩"),
        SOURCE_GOAL,
    );
    batches.finish(module, &mut workers.elaborate(report))?;
    let short_goal = goal.rsplit('.').next().unwrap_or(goal);
    let axioms = workers.compile(
        report,
        "proof",
        "Certificate",
        &generate::certificate(&proof, module, short_goal),
    )?;
    require(certified_axioms(&axioms), "unexpected proof axioms")?;

    // Export the authority, then the proof, seal their extension and replay it.
    workers.audit(report, invocation.mode, module, &roots, goal)?;
    report.set("public_source_program_checked", true)?;
    Ok(())
}

const AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// The `#print axioms` report of the certificate names only standard axioms.
fn certified_axioms(output: &str) -> bool {
    let Some(rest) = output.trim_end().strip_prefix("'VastitasProof.checked' ") else {
        return false;
    };
    if rest == "does not depend on any axioms" {
        return true;
    }
    rest.strip_prefix("depends on axioms: [")
        .and_then(|rest| rest.strip_suffix(']'))
        .is_some_and(|names| {
            !names.contains(']')
                && names
                    .split(", ")
                    .filter(|name| !name.is_empty())
                    .all(|name| AXIOMS.contains(&name))
        })
}

/// SHA-256 of `json.dumps(value, ensure_ascii=False, sort_keys=True,
/// separators=(",", ":"))`, the reference's revision digest.
fn python_digest(value: &Json) -> String {
    let mut hasher = Sha256::new();
    python_json(value, &mut |piece: &[u8]| hasher.update(piece));
    format!("{:x}", hasher.finalize())
}

fn python_json(value: &Json, out: &mut dyn FnMut(&[u8])) {
    match value {
        Json::Null => out(b"null"),
        Json::Bool(true) => out(b"true"),
        Json::Bool(false) => out(b"false"),
        Json::Int(text) | Json::Float(text) => out(text.as_bytes()),
        Json::Str(text) => python_string(text, out),
        Json::Arr(items) => {
            out(b"[");
            for (index, item) in items.iter().enumerate() {
                if index > 0 {
                    out(b",");
                }
                python_json(item, out);
            }
            out(b"]");
        }
        Json::Obj(fields) => {
            out(b"{");
            for (index, (key, item)) in fields.iter().enumerate() {
                if index > 0 {
                    out(b",");
                }
                python_string(key, out);
                out(b":");
                python_json(item, out);
            }
            out(b"}");
        }
    }
}

fn python_string(text: &str, out: &mut dyn FnMut(&[u8])) {
    out(b"\"");
    let mut start = 0;
    for (index, byte) in text.bytes().enumerate() {
        let escape: Option<&[u8]> = match byte {
            b'"' => Some(b"\\\""),
            b'\\' => Some(b"\\\\"),
            b'\n' => Some(b"\\n"),
            b'\r' => Some(b"\\r"),
            b'\t' => Some(b"\\t"),
            0x08 => Some(b"\\b"),
            0x0c => Some(b"\\f"),
            _ => None,
        };
        if escape.is_some() || byte < 0x20 {
            out(&text.as_bytes()[start..index]);
            match escape {
                Some(escape) => out(escape),
                None => out(format!("\\u{byte:04x}").as_bytes()),
            }
            start = index + 1;
        }
    }
    out(&text.as_bytes()[start..]);
    out(b"\"");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_missing_oracle_names_the_variable_and_no_build_path() {
        let directory =
            crate::driver::PrivateDirectory::create("E_TEST", "test directory").unwrap();
        let absent = directory.0.join("build machine/lean");
        let error = locate_oracle(None, &absent).unwrap_err();
        let text = error.to_string();
        assert!(matches!(error, Error::Rejected(_)), "{text}");
        assert!(text.contains("set VASTITAS_ORACLE_ROOT"), "{text}");
        assert!(!text.contains("build machine"), "{text}");
        let error = locate_oracle(Some(&absent), &directory.0).unwrap_err();
        let text = error.to_string();
        let start = format!(
            "cannot locate the proof oracle {} of VASTITAS_ORACLE_ROOT: ",
            absent.display()
        );
        assert!(text.starts_with(&start), "{text}");
        let found = directory.0.canonicalize().unwrap();
        assert_eq!(locate_oracle(None, &directory.0).unwrap(), found);
        assert_eq!(locate_oracle(Some(&directory.0), &absent).unwrap(), found);
    }

    #[test]
    fn revision_digest_matches_python_compact_json() {
        // python3 -c 'import hashlib, json; print(hashlib.sha256(json.dumps(
        //   {"b": [1, -2, "q\"\\\n\x01\x7fé"], "a": None, "c": True},
        //   ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()).hexdigest())'
        let value = parse_json(r#"{"b":[1,-2,"q\"\\\n\u0001\u007fé"],"a":null,"c":true}"#).unwrap();
        let mut text = Vec::new();
        python_json(&value, &mut |piece: &[u8]| text.extend_from_slice(piece));
        assert_eq!(
            String::from_utf8(text).unwrap(),
            "{\"a\":null,\"b\":[1,-2,\"q\\\"\\\\\\n\\u0001\u{7f}\u{e9}\"],\"c\":true}"
        );
        assert_eq!(python_digest(&value), PYTHON_DIGEST);
    }

    const PYTHON_DIGEST: &str = "238aed5230de82299c182022316c12b2b9ca3b7dda5717d236b6fe5bbc5126a6";

    #[test]
    fn only_standard_axioms_certify() {
        assert!(certified_axioms(
            "'VastitasProof.checked' does not depend on any axioms\n"
        ));
        assert!(certified_axioms(
            "'VastitasProof.checked' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        ));
        for output in [
            "'VastitasProof.checked' depends on axioms: [propext, sorryAx]\n",
            "'VastitasProof.other' does not depend on any axioms\n",
            "'VastitasProof.checked' depends on axioms: [propext]] [x]\n",
            "",
        ] {
            assert!(!certified_axioms(output), "{output}");
        }
    }

    /// The batches that `push` and `finish` elaborate for `modules`, where
    /// module `i` imports `Oracle` and module `i - 1`.
    fn batches_of(modules: usize, last: &str) -> Result<Vec<(String, String)>, Error> {
        let mut elaborated = Vec::new();
        let mut record = |name: &str, text: &str| {
            elaborated.push((name.to_owned(), text.to_owned()));
            Ok(())
        };
        let mut batches = Batches::default();
        for i in 0..modules {
            let previous = i
                .checked_sub(1)
                .map_or(String::new(), |p| format!("import M{p}\n"));
            let text = format!(
                "import Oracle\n{previous}namespace P\ntheorem t{i} : True := trivial\nend P\n"
            );
            batches.push(format!("M{i}"), text, &mut record)?;
        }
        batches.finish(last, &mut record)?;
        Ok(elaborated)
    }

    #[test]
    fn consecutive_modules_share_one_worker_and_the_export_ends_the_last() {
        let elaborated = batches_of(6, "M5").unwrap();
        let names: Vec<&str> = elaborated.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(names, ["M3", "M5"]);
        let section = |i: usize| {
            format!("section\nnamespace P\ntheorem t{i} : True := trivial\nend P\nend\n")
        };
        let first: String = (0..4).map(section).collect();
        assert_eq!(elaborated[0].1, format!("import Oracle\n{first}"));
        // A later batch imports the earlier batch in place of its modules.
        let second: String = (4..6).map(section).collect();
        assert_eq!(
            elaborated[1].1,
            format!("import Oracle\nimport M3\n{second}")
        );
        // Exactly a full batch leaves nothing for `finish`.
        let full = batches_of(MODULES_PER_WORKER, &format!("M{}", MODULES_PER_WORKER - 1)).unwrap();
        assert_eq!(full.len(), 1);
    }

    #[test]
    fn batches_must_end_with_the_exported_module() {
        for last in ["M4", "M9", "Certificate"] {
            assert_eq!(
                batches_of(6, last).unwrap_err().to_string(),
                "the generated modules must end with the exported module",
                "{last}"
            );
        }
        let none = Batches::default().finish("M0", &mut |_: &str, _: &str| Ok(()));
        assert!(none.is_err());
    }

    #[test]
    fn small_manifests_go_with_the_capture_up_to_the_byte_budget() {
        let limit = TRACE_BYTES_PER_WORKER;
        assert_eq!(trace_groups([]), vec![Vec::<usize>::new()]);
        assert_eq!(trace_groups([77, 120, 64]), vec![vec![0, 1, 2]]);
        // The budget is inclusive; the next byte starts a trace-only group.
        assert_eq!(
            trace_groups([limit - 1, 1, 1, limit]),
            vec![vec![0, 1], vec![2], vec![3]]
        );
        assert_eq!(
            trace_groups([limit / 2; 5]),
            vec![vec![0, 1], vec![2, 3], vec![4]]
        );
    }

    #[test]
    fn a_process_traces_a_bounded_number_of_manifests() {
        let count = TRACES_PER_WORKER;
        let groups = trace_groups(vec![80; 2 * count + 1]);
        assert_eq!(groups.len(), 3);
        assert_eq!(groups[0], (0..count).collect::<Vec<_>>());
        assert_eq!(groups[1], (count..2 * count).collect::<Vec<_>>());
        assert_eq!(groups[2], vec![2 * count]);
        // The arguments of each input are at most 44 bytes with their
        // separators: offsets stay below the 64 MiB input limit.
        let longest = "scan scan8192.txt 67108864 scan8192.jsonl ".len();
        assert!(longest <= 44 && count * longest < 64 << 10);
    }

    #[test]
    fn a_manifest_over_the_byte_budget_is_traced_alone() {
        let limit = TRACE_BYTES_PER_WORKER;
        // The first one leaves the capture without manifests; the small ones
        // keep filling the open group.
        assert_eq!(
            trace_groups([16 << 20, 10, limit + 1, 20]),
            vec![vec![1, 3], vec![0], vec![2]]
        );
        let groups = trace_groups([16 << 20; 4]);
        assert_eq!(groups, vec![vec![], vec![0], vec![1], vec![2], vec![3]]);
        // Every manifest is traced exactly once, and every group after the
        // first is either within the budget or a single manifest.
        let sizes = [3, limit, 9, limit + 7, 1 << 19, 1 << 19, 5];
        let groups = trace_groups(sizes);
        let mut seen: Vec<usize> = groups.iter().flatten().copied().collect();
        seen.sort_unstable();
        assert_eq!(seen, (0..sizes.len()).collect::<Vec<_>>());
        for group in &groups {
            let bytes: usize = group.iter().map(|&position| sizes[position]).sum();
            assert!(bytes <= limit || group.len() == 1, "{groups:?}");
        }
        assert!(groups[1..].iter().all(|group| !group.is_empty()));
    }

    #[test]
    fn a_batch_scopes_each_module_and_imports_once() {
        let merged = HashMap::from([("Early".to_owned(), "Batch".to_owned())]);
        let modules = [
            (
                "A".to_owned(),
                "import Oracle.One\nimport Early\nset_option autoImplicit false\nnamespace P\nend P".to_owned(),
            ),
            (
                "B".to_owned(),
                "import A\nimport Oracle.Two\nimport Oracle.One\nattribute [local irreducible] f\n".to_owned(),
            ),
            ("C".to_owned(), "import B\nimport Batch\n".to_owned()),
        ];
        assert_eq!(
            batch_source(&modules, &merged),
            "import Oracle.One\nimport Batch\nimport Oracle.Two\n\
             section\nset_option autoImplicit false\nnamespace P\nend P\nend\n\
             section\nattribute [local irreducible] f\nend\n\
             section\nend\n"
        );
    }
}
