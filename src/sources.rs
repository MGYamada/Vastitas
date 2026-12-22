//! The files that the Lean frontend read. The kernel returns places as byte
//! offsets of the compilation unit, in which every file has its own interval,
//! with the line and the column in the file.
use crate::driver::Span;
use crate::host;
use std::ffi::OsString;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::{Path, PathBuf};

/// Text as the compiler shows it on the terminal: a control, format or
/// whitespace character other than a space becomes `<U+001B>`.
pub(crate) fn shown_text(text: &str) -> String {
    displayed(text.as_bytes())
}

/// A path as a diagnostic or a status line shows it; see `shown_text`.
pub(crate) fn shown(path: &Path) -> String {
    displayed(path.as_os_str().as_bytes())
}

fn displayed(text: &[u8]) -> String {
    let reply = host::shown(text).expect("showing text cannot fail");
    String::from_utf8_lossy(reply.data()).into_owned()
}

/// A path in JSON: a string, or the bytes of a path that is not UTF-8.
#[derive(serde::Deserialize)]
#[serde(untagged)]
enum FilePath {
    Utf8(String),
    UnixBytes(Vec<u8>),
}

impl From<FilePath> for PathBuf {
    fn from(path: FilePath) -> Self {
        match path {
            FilePath::Utf8(path) => path.into(),
            FilePath::UnixBytes(path) => OsString::from_vec(path).into(),
        }
    }
}

/// One record of `Vastitas.Frontend.Wire.files`.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceFile {
    /// The path that diagnostics show.
    #[serde(deserialize_with = "file_path")]
    path: PathBuf,
    #[serde(deserialize_with = "file_path")]
    canonical: PathBuf,
    device: u64,
    inode: u64,
    offset: usize,
    /// The name of the file in the request.
    label: String,
    /// The places of the geometry roles that a manifest names.
    roles: Vec<Role>,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Role {
    key: String,
    span: Span,
}

fn file_path<'de, D: serde::Deserializer<'de>>(value: D) -> Result<PathBuf, D::Error> {
    <FilePath as serde::Deserialize>::deserialize(value).map(PathBuf::from)
}

pub(crate) struct Sources {
    files: Vec<SourceFile>,
    protected: Vec<ProtectedInput>,
}

struct ProtectedInput {
    canonical: PathBuf,
    inode: (u64, u64),
    kind: &'static str,
}

impl Sources {
    pub(crate) fn new(table: &[u8]) -> Result<Self, String> {
        let files = serde_json::from_slice(table)
            .map_err(|error| format!("E_BACKEND: invalid table of inputs: {error}"))?;
        Ok(Self {
            files,
            protected: Vec::new(),
        })
    }

    /// The place of a geometry role in the manifest that the request names
    /// `label`. A kernel diagnostic can name only a role that the frontend
    /// read; it cannot supply a path or an offset.
    pub(crate) fn geometry_span(&self, label: &str, key: &str) -> Option<Span> {
        let file = self.files.iter().find(|file| file.label == label)?;
        Some(file.roles.iter().find(|role| role.key == key)?.span)
    }

    pub(crate) fn protect_input(
        &mut self,
        canonical: PathBuf,
        inode: (u64, u64),
        kind: &'static str,
    ) {
        self.protected.push(ProtectedInput {
            canonical,
            inode,
            kind,
        });
    }

    fn inputs(&self) -> Vec<host::Input<'_>> {
        let sources = self.files.iter().map(|file| {
            host::Input::new(
                file.canonical.as_os_str().as_bytes(),
                file.path.as_os_str().as_bytes(),
                "input file",
                (file.device, file.inode),
            )
        });
        self.protected
            .iter()
            .map(|file| {
                let path = file.canonical.as_os_str().as_bytes();
                host::Input::new(path, path, file.kind, file.inode)
            })
            .chain(sources)
            .collect()
    }

    /// The frontend checked its own files against the output. Check again
    /// with the inputs that the driver added.
    pub(crate) fn protect_output(&self, output: &Path) -> Result<(), String> {
        let identity = host::inspect(output.as_os_str().as_bytes())?;
        if !identity.data().is_empty() {
            host::protect(
                identity.data(),
                identity.first,
                identity.second,
                &self.inputs(),
            )?;
        }
        Ok(())
    }

    #[cfg(feature = "llvm-native")]
    pub(crate) fn install(&self, binary: &Path, output: &Path) -> Result<(), String> {
        host::install(
            binary.as_os_str().as_bytes(),
            output.as_os_str().as_bytes(),
            &self.inputs(),
        )?;
        Ok(())
    }

    /// One diagnostic line. The message of a kernel diagnostic can name a
    /// package as its manifest does, so the message is shown like the path.
    pub(crate) fn diagnostic(&self, code: &str, message: &str, span: Span) -> String {
        let after = self.files.partition_point(|f| f.offset <= span.start);
        let path = self
            .files
            .get(after.saturating_sub(1))
            .map_or(Path::new(""), |file| &file.path);
        format!(
            "{}:{}:{}: {code}: {}",
            shown(path),
            span.line,
            span.column,
            shown_text(message)
        )
    }
}
