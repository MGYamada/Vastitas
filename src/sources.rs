//! Explicit compilation inputs and their diagnostic locations.
//!
//! Each input is parsed separately, but byte offsets occupy disjoint intervals
//! in the compilation unit. Lines and columns remain local to each file. The
//! backend can therefore return its usual spans without knowing filesystem paths.
use crate::frontend::{self, SourceInput};
use crate::host;
use crate::ir::Span;
use std::collections::HashSet;
use std::ffi::OsString;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::rc::Rc;

/// Text as the compiler shows it on the terminal. A manifest, a file name and
/// the names a manifest gives reach diagnostics, and a TOML escape or a file
/// name can spell any character. A character that source diagnostics name by
/// code point instead of echoing (`frontend::character`) is named the same
/// way here, as `<U+001B>`, so neither a terminal control nor a forged line
/// reaches the terminal. A space stays as it is, and so does every other
/// character.
pub(crate) fn shown_text(text: &str) -> String {
    let mut named = String::with_capacity(text.len());
    for ch in text.chars() {
        if ch == ' ' || frontend::echoable(ch) {
            named.push(ch);
        } else {
            named.push_str(&format!("<{}>", frontend::character(ch)));
        }
    }
    named
}

/// A path as a diagnostic or a status line shows it; see `shown_text`. Every
/// path is shown this way, whether a manifest, the command line or the
/// environment chose it.
pub(crate) fn shown(path: &Path) -> String {
    shown_text(&path.to_string_lossy())
}

struct SourceFile {
    /// The path that diagnostics show: the command's spelling in flat mode,
    /// the canonical path in manifest mode.
    path: PathBuf,
    canonical: PathBuf,
    identity: (u64, u64),
    /// The name of the file in the request. In flat mode it is `path`; in
    /// manifest mode it is the package label and the path in the package
    /// (`name@version/relative`), so the request does not depend on where
    /// the packages lie (#1046).
    label: OsString,
    name: String,
    geometry: crate::indexed::GeometryPositions,
    // Only manifest modules need the text in Rust after the read.
    package_text: Option<Rc<String>>,
    offset: usize,
}

#[derive(Debug, serde::Serialize)]
pub(crate) struct RootSource {
    offset: usize,
    text: Rc<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    files: Vec<PhysicalFile>,
}

#[derive(Debug, serde::Serialize)]
#[serde(untagged)]
enum InputPath {
    Utf8(String),
    UnixBytes(Vec<u8>),
}

#[derive(Debug, serde::Serialize)]
struct PhysicalFile {
    path: InputPath,
    offset: usize,
    // The entry text already appears in RootSource at this offset.
    #[serde(skip_serializing_if = "Option::is_none")]
    text: Option<Rc<String>>,
}

pub(crate) struct Sources {
    files: Vec<SourceFile>,
    bytes: usize,
    protected: Vec<ProtectedInput>,
}

struct ProtectedInput {
    canonical: PathBuf,
    inode: (u64, u64),
    kind: &'static str,
}

impl SourceFile {
    fn package_text(&self) -> &Rc<String> {
        self.package_text.as_ref().expect("loaded a package module")
    }

    fn protected(&self) -> host::Input<'_> {
        host::Input::new(
            self.canonical.as_os_str().as_bytes(),
            self.path.as_os_str().as_bytes(),
            "input file",
            self.identity,
        )
    }
}

/// The output's identity is stable for a loading pass. Check each newly loaded
/// input once, then refresh the identity before the final atomic installation.
pub(crate) struct OutputIdentity(host::Reply);

impl OutputIdentity {
    pub(crate) fn inspect(output: &Path) -> Result<Option<Self>, String> {
        let reply = host::inspect(output.as_os_str().as_bytes())?;
        Ok((!reply.data().is_empty()).then_some(Self(reply)))
    }

    fn protect(&self, inputs: &[host::Input<'_>]) -> Result<(), String> {
        host::protect(self.0.data(), self.0.first, self.0.second, inputs)?;
        Ok(())
    }
}

impl Sources {
    pub(crate) fn empty() -> Self {
        Self {
            files: Vec::new(),
            bytes: 0,
            protected: Vec::new(),
        }
    }

    /// Every manifest and module participates in the same protection/location
    /// table. Package loading checks cycles but permits reuse by distinct owners.
    /// The file's name in the request is `label`, or `path` until
    /// `relabel_last` names it.
    pub(crate) fn add(
        &mut self,
        path: &Path,
        label: Option<OsString>,
        output: Option<&OutputIdentity>,
    ) -> Result<SourceInput<'_>, String> {
        let canonical = path
            .canonicalize()
            .map_err(|error| format!("E_INPUT: cannot read {}: {error}", shown(path)))?;
        self.push_file(path, canonical, None)?;
        if let Some(label) = label {
            self.relabel_last(label);
        }
        let file = self.files.last().unwrap();
        if let Some(output) = output {
            output.protect(&[file.protected()])?;
        }
        Ok(SourceInput {
            source: file.package_text(),
            file: &file.name,
            offset: file.offset,
        })
    }

    /// Names the last added file in the request by `label` instead of its
    /// path. Diagnostics still show the path.
    pub(crate) fn relabel_last(&mut self, label: OsString) {
        let file = self.files.last_mut().expect("a file was added");
        file.name = label.to_string_lossy().into_owned();
        file.label = label;
    }

    pub(crate) fn record_geometry(&mut self, positions: crate::indexed::GeometryPositions) {
        self.files.last_mut().expect("loaded manifest").geometry = positions;
    }

    /// Locate a role in the TOML already parsed by the loader. A backend
    /// diagnostic cannot make the driver open a path or supply byte offsets.
    pub(crate) fn geometry_span(&self, source: &str, key: &str) -> Option<Span> {
        let file = self.files.iter().find(|file| file.name == source)?;
        let range = file.geometry.get(key)?;
        let before = file.package_text.as_ref()?.get(..range.start)?;
        Some(Span {
            start: file.offset + range.start,
            end: file.offset + range.end,
            line: before.bytes().filter(|&b| b == b'\n').count() + 1,
            column: before.rsplit('\n').next()?.chars().count() + 1,
        })
    }

    fn push_file(
        &mut self,
        path: &Path,
        canonical: PathBuf,
        flat: Option<&mut Vec<host::Text>>,
    ) -> Result<(), String> {
        let read = host::source(
            path.as_os_str().as_bytes(),
            canonical.as_os_str().as_bytes(),
            self.files.len() as u64,
            self.bytes as u64,
        )?;
        let text = std::str::from_utf8(read.data())
            .map_err(|error| format!("E_INPUT: cannot read {}: {error}", shown(path)))?;
        let identity = (read.first, read.second);
        // Each earlier file owns one extra byte separating its spans.
        let offset = self
            .bytes
            .checked_add(self.files.len())
            .ok_or("E_INPUT: compilation unit is too large")?;
        offset
            .checked_add(text.len())
            .and_then(|end| end.checked_add(1))
            .ok_or("E_INPUT: compilation unit is too large")?;
        self.bytes += text.len();
        let package_text = if let Some(texts) = flat {
            texts.push(host::Text::new(text));
            None
        } else {
            Some(Rc::new(text.to_owned()))
        };
        self.files.push(SourceFile {
            path: path.to_path_buf(),
            canonical,
            identity,
            label: path.as_os_str().to_owned(),
            name: path.to_string_lossy().into_owned(),
            geometry: Default::default(),
            package_text,
            offset,
        });
        Ok(())
    }

    pub(crate) fn load(
        input: &Path,
        libraries: &[PathBuf],
        output: Option<&Path>,
    ) -> Result<(Self, frontend::FlatWire), String> {
        let mut seen = HashSet::new();
        let mut sources = Self::empty();
        let mut texts = Vec::new();
        for path in std::iter::once(input).chain(libraries.iter().map(PathBuf::as_path)) {
            if path.extension().is_none_or(|extension| extension != "vast") {
                return Err(format!(
                    "E_INPUT: source filename must have the .vast extension: {}",
                    shown(path)
                ));
            }
            let canonical = path
                .canonicalize()
                .map_err(|error| format!("E_INPUT: cannot read {}: {error}", shown(path)))?;
            if !seen.insert(canonical.clone()) {
                return Err(format!(
                    "E_INPUT: source file supplied more than once: {}",
                    shown(path)
                ));
            }
            sources.push_file(path, canonical, Some(&mut texts))?;
        }
        if let Some(output) = output {
            sources.protect_output(output)?;
        }
        let wire = sources.flat_wire(&texts)?;
        Ok((sources, wire))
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

    /// Retain only the parser's existing path and identity records. Lean
    /// checks them before compilation and again at atomic installation.
    fn inputs(&self) -> Vec<host::Input<'_>> {
        self.protected
            .iter()
            .map(|file| {
                let path = file.canonical.as_os_str().as_bytes();
                host::Input::new(path, path, file.kind, file.inode)
            })
            .chain(self.files.iter().map(SourceFile::protected))
            .collect()
    }

    pub(crate) fn protect_output(&self, output: &Path) -> Result<(), String> {
        if let Some(identity) = OutputIdentity::inspect(output)? {
            identity.protect(&self.inputs())?;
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

    fn flat_wire(&self, texts: &[host::Text]) -> Result<frontend::FlatWire, String> {
        let paths: Vec<_> = self
            .files
            .iter()
            .map(|file| file.label.as_bytes())
            .collect();
        frontend::encode_texts(&paths, texts).map_err(|err| match err {
            frontend::FlatError::Host(message) => message,
            frontend::FlatError::Diagnostics(errors) => errors
                .iter()
                .map(|d| self.diagnostic(&d.code, &d.message, d.span))
                .collect::<Vec<_>>()
                .join("\n"),
        })
    }

    fn file_index(&self, offset: usize) -> usize {
        self.files
            .partition_point(|file| file.offset <= offset)
            .saturating_sub(1)
    }

    /// The lexer's original UTF-8 file and its position in this compilation.
    /// Read from the retained input so a later file change cannot affect assembly.
    pub(crate) fn root_source_at(&self, offset: usize) -> RootSource {
        let file = &self.files[self.file_index(offset)];
        // A single UTF-8 entry is already identified by the request's file
        // field. Multi-file requests bind even manifests and unused libraries.
        let files = if self.files.len() == 1 && file.label.to_str().is_some() {
            Vec::new()
        } else {
            self.files
                .iter()
                .map(|input| PhysicalFile {
                    path: match input.label.to_str() {
                        Some(label) => InputPath::Utf8(label.to_owned()),
                        None => InputPath::UnixBytes(input.label.as_bytes().to_vec()),
                    },
                    offset: input.offset,
                    text: (input.offset != file.offset).then(|| Rc::clone(input.package_text())),
                })
                .collect()
        };
        RootSource {
            offset: file.offset,
            text: Rc::clone(file.package_text()),
            files,
        }
    }

    /// One diagnostic line. The message of a kernel diagnostic can name a
    /// package as its manifest does, so the message is shown like the path.
    pub(crate) fn diagnostic(&self, code: &str, message: &str, span: Span) -> String {
        let file = &self.files[self.file_index(span.start)];
        format!(
            "{}:{}:{}: {code}: {}",
            shown(&file.path),
            span.line,
            span.column,
            shown_text(message)
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    #[test]
    fn shown_text_names_controls_formats_and_whitespace_other_than_spaces() {
        let plain = "a b/é数 → `c`.vast";
        assert_eq!(shown_text(plain), plain);
        assert_eq!(
            shown_text(
                "\u{1b}[2J\u{7}\n\r\t\u{7f}\u{9b}\u{a0}\u{2028}\u{3000}\u{202e}\u{200b}\u{feff}"
            ),
            "<U+001B>[2J<U+0007><U+000A><U+000D><U+0009><U+007F><U+009B><U+00A0><U+2028><U+3000><U+202E><U+200B><U+FEFF>"
        );
        // A name holds no character that is named again.
        let named = shown_text("x\u{1b}\u{e0001}y");
        assert_eq!(named, "x<U+001B><U+E0001>y");
        assert_eq!(shown_text(&named), named);
        assert_eq!(
            shown(Path::new("d\u{1b}[2J/a b.vast")),
            "d<U+001B>[2J/a b.vast"
        );
        // A path that is not UTF-8 is shown with replacement characters.
        assert_eq!(
            shown(Path::new(OsStr::from_bytes(b"a\xff\x1b"))),
            "a\u{fffd}<U+001B>"
        );
    }
}
