//! Kernel executable identity, shared by the host build and regression tests.
//! Only the transitive imports of Main and its elaboration inputs contribute.
use std::collections::BTreeMap;
use std::path::Path;
use std::{fs, io};

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;

/// FNV-1a, 64-bit; `VastitasKernel/BuildIdentity.lean` uses the same function.
/// It detects stale and mixed source trees; it is not collision resistant.
pub fn fnv1a(mut hash: u64, bytes: &[u8]) -> u64 {
    for byte in bytes {
        hash = (hash ^ u64::from(*byte)).wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash
}

/// Digest of named byte strings in the given order, each hashed as
/// `name NUL size NUL bytes`. The kernel's build identity uses this encoding.
pub fn digest<'a>(entries: impl IntoIterator<Item = (&'a str, &'a [u8])>) -> String {
    let mut hash = FNV_OFFSET;
    for (name, bytes) in entries {
        hash = fnv1a(hash, name.as_bytes());
        hash = fnv1a(hash, &[0]);
        hash = fnv1a(hash, bytes.len().to_string().as_bytes());
        hash = fnv1a(hash, &[0]);
        hash = fnv1a(hash, bytes);
    }
    format!("{hash:016x}")
}

/// Files of the kernel root, other than Lean sources, that a module of the
/// kernel executable reads while it is elaborated: `Limits.lean` reads the
/// compiler limits (`compiler_limit%`). `VastitasKernel/BuildIdentity.lean`
/// holds the same list.
pub const ELABORATION_INPUTS: &[&str] = &["compiler-limits.json"];

/// The files that the kernel executable of `kernel_root` is elaborated from,
/// by relative path: `Main.lean`, each module of its import closure that has a
/// source in the root, and `ELABORATION_INPUTS`. An imported module without a
/// source there belongs to the toolchain.
// `build.rs` and the tests call this; the compiler embeds the result.
#[allow(dead_code)]
pub fn executable_inputs(kernel_root: &Path) -> io::Result<BTreeMap<String, Vec<u8>>> {
    let mut files = BTreeMap::new();
    let mut pending = vec!["Main.lean".to_string()];
    while let Some(relative) = pending.pop() {
        let path = kernel_root.join(&relative);
        if files.contains_key(&relative) || !path.is_file() {
            continue;
        }
        let bytes = fs::read(&path)?;
        let source = std::str::from_utf8(&bytes).map_err(|error| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("{}: {error}", path.display()),
            )
        })?;
        for module in header_imports(source) {
            pending.push(module_file(&module));
        }
        files.insert(relative, bytes);
    }
    for name in ELABORATION_INPUTS {
        files.insert(name.to_string(), fs::read(kernel_root.join(name))?);
    }
    Ok(files)
}

/// The `sources` digest of the kernel's build identity for the files that
/// `executable_inputs` returns. The kernel computes it from the same files
/// while `Main` is elaborated (`kernel_source_digest%`).
#[allow(dead_code)]
pub fn executable_digest(inputs: &BTreeMap<String, Vec<u8>>) -> String {
    digest(
        inputs
            .iter()
            .map(|(relative, bytes)| (relative.as_str(), bytes.as_slice())),
    )
}

/// The directories and files, relative to the checkout, whose sources identify
/// the proof oracle. `lean/VastitasOracle/SourceIdentity.lean` and
/// `scripts/package_source.py` hold the same lists.
pub const ORACLE_DIRECTORIES: &[&str] = &["lean-kernel/VastitasKernel", "lean/VastitasOracle"];
pub const ORACLE_FILES: &[&str] = &["lean-kernel/compiler-limits.json"];

/// `ORACLE_FILES` and every Lean file of `ORACLE_DIRECTORIES`, by relative path.
/// The compiled oracle embeds the `executable_digest` of the same files
/// (`oracle_source_digest%`).
#[allow(dead_code)]
pub fn oracle_inputs(root: &Path) -> io::Result<BTreeMap<String, Vec<u8>>> {
    let mut files = BTreeMap::new();
    let mut pending: Vec<String> = ORACLE_DIRECTORIES.iter().map(|d| d.to_string()).collect();
    while let Some(directory) = pending.pop() {
        for entry in fs::read_dir(root.join(&directory))? {
            let entry = entry?;
            let name = entry.file_name().into_string().map_err(|name| {
                io::Error::new(io::ErrorKind::InvalidData, format!("{name:?} is not UTF-8"))
            })?;
            let relative = format!("{directory}/{name}");
            if entry.file_type()?.is_dir() {
                pending.push(relative);
            } else if name.ends_with(".lean") {
                files.insert(relative, fs::read(entry.path())?);
            }
        }
    }
    for name in ORACLE_FILES {
        files.insert(name.to_string(), fs::read(root.join(name))?);
    }
    Ok(files)
}

/// Modules named by a Lean file header (`import`, optionally `public`/`meta`
/// and `import all`). Lean allows imports only before the first command.
pub fn header_imports(source: &str) -> Vec<String> {
    let mut rest = source;
    let mut modules = Vec::new();
    let mut importing = false;
    loop {
        rest = rest.trim_start();
        if let Some(comment) = rest.strip_prefix("--") {
            rest = comment.split_once('\n').map_or("", |(_, next)| next);
            continue;
        }
        if rest.starts_with("/-") {
            // Lean block comments nest.
            let bytes = rest.as_bytes();
            let (mut depth, mut index) = (0usize, 0usize);
            rest = "";
            while index + 1 < bytes.len() {
                match &bytes[index..index + 2] {
                    b"/-" => {
                        depth += 1;
                        index += 2;
                    }
                    b"-/" => {
                        depth -= 1;
                        index += 2;
                        if depth == 0 {
                            rest = &source[source.len() - bytes.len() + index..];
                            break;
                        }
                    }
                    _ => index += 1,
                }
            }
            continue;
        }
        let end = rest.find(char::is_whitespace).unwrap_or(rest.len());
        let token = &rest[..end];
        rest = &rest[end..];
        match (importing, token) {
            (_, "") => break,
            (true, "all") => {}
            (true, module) => {
                modules.push(module.to_string());
                importing = false;
            }
            (false, "module" | "prelude" | "public" | "meta" | "private") => {}
            (false, "import") => importing = true,
            (false, _) => break,
        }
    }
    modules
}

/// The source file of a module, relative to its package directory.
pub fn module_file(module: &str) -> String {
    format!("{}.lean", module.replace('.', "/"))
}
