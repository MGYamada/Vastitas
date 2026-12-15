//! The public source-program proof (`--require-source-program`).
//!
//! A port of `program_modules` of
//! `experiments/compiler_validation/boxed_certificate/source_program.py` and of
//! the manifest cursor proofs of `manifest_source.py`. The modules prove that
//! the public wire program decoder accepts the physical source files and
//! package manifests. The proofs depend on the exact text, so every module is
//! the reference's, byte for byte, in the reference's order.
//!
//! Each manifest's cursor trace is an untrusted proposal: every transition
//! becomes a Lean equation that the kernel checks against the physical
//! manifest. The trace is read a line at a time and each proof module is
//! handed on as soon as it is complete. Where the reference accepts a
//! malformed trace loosely (extra fields, objects or strings where it iterates
//! a list, longer tuples, a carriage return or a missing final newline), this
//! port rejects it. It also checks that the texts, manifests and traces it is
//! given describe the same physical files before it emits any module.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use super::decode::{INLINE_PACKAGES, Json, lean_string, parse_json};
use super::generate::{
    BIND_TEXT_CHARS, INLINE_TEXT_CHARS, PhysicalFile, SCAN_CHUNK_BYTES, SCAN_SEGMENT_BYTES,
    SCANNER, TEXT_CHARS_PER_LEAF, TEXT_NODES_PER_MODULE, UNPACK_CHARS, char_literal, chars_literal,
    head, literal_tree, packed_chars, quiet, slot_numeral, string_literal, tail,
};

/// Upper bound on the character set proposed to the kernel for a subtree.
const MANIFEST_ALPHABET_LIMIT: usize = 32;
/// Cursor transitions proved in one module.
const STEPS_PER_MODULE: usize = 8;
const FIELDS: [&str; 3] = ["name", "version", "edition"];
const TABLE_FORMS: [&str; 4] = ["implicitParent", "header", "dotted", "inlineTable"];
const FIELD_NAMES: [&str; 8] = [
    "root",
    "package",
    "name",
    "version",
    "edition",
    "sourceRoot",
    "dependencies",
    "geometry",
];
/// Fields of a proposed cursor (`cursorRow` in `Capture.lean`).
const CURSOR_KEYS: [&str; 10] = [
    "tableField",
    "inlineTables",
    "hasSourceRoot",
    "endValue",
    "tables",
    "dependency",
    "geometry",
    "name",
    "version",
    "edition",
];

type Emit<'a, E> = dyn FnMut(String, String) -> Result<(), E> + 'a;

fn fail<E: From<String>>(message: &str) -> E {
    E::from(message.to_owned())
}

fn require<E: From<String>>(condition: bool, message: &str) -> Result<(), E> {
    if condition {
        Ok(())
    } else {
        Err(fail(message))
    }
}

/// Whether `text` has more than `chars` characters (`len(text) > chars`).
fn longer_than(text: &str, chars: usize) -> bool {
    text.len() > chars && text.chars().nth(chars).is_some()
}

/// The scan theorem of a source text: long texts are bound in the authority
/// module, short ones in the `SourceText` modules.
fn quiet_name(text: &str, index: usize) -> String {
    let scope = if longer_than(text, INLINE_TEXT_CHARS) {
        ""
    } else {
        "SourceText."
    };
    format!("{scope}sourceQuiet{index}")
}

/// Spells the Lean modules of the public source-program proof and hands each
/// `(module name, Lean text)` to `emit` in the reference's order, ending with
/// `SourceProgram`. `model_module` is the module of the stage proof,
/// `manifest_traces` maps each package manifest path to the JSON-lines file of
/// its `Capture.lean` trace, `scan_traces` maps the path of each other text
/// with a scan trigger to its segment trace, `package_paths` lists the package
/// manifests in package order, and `texts` is [`source_texts`] of the same
/// inputs. `requests` is the trace of the package walk of a program with
/// exact declarations or realizations, which then has no `scan_traces`.
///
/// [`source_texts`]: super::generate::source_texts
#[allow(clippy::too_many_arguments)]
pub(super) fn program_modules<E: From<String>>(
    files: &[PhysicalFile],
    model_module: &str,
    manifest_traces: &BTreeMap<Vec<u8>, PathBuf>,
    scan_traces: &BTreeMap<Vec<u8>, PathBuf>,
    requests: Option<&Path>,
    package_paths: &[Vec<u8>],
    texts: &[String],
    emit: &mut dyn FnMut(String, String) -> Result<(), E>,
) -> Result<(), E> {
    require(!files.is_empty(), "missing physical inputs")?;
    let mut packages: HashMap<&[u8], usize> = HashMap::new();
    for (index, path) in package_paths.iter().enumerate() {
        require(
            packages.insert(path.as_slice(), index).is_none(),
            "repeated package manifest",
        )?;
    }
    for path in manifest_traces.keys() {
        require(
            packages.contains_key(path.as_slice()),
            "manifest trace of a file that is no package manifest",
        )?;
    }
    let mut manifest_rows: HashMap<&[u8], usize> = HashMap::new();
    for file in files {
        if packages.contains_key(file.name.as_slice()) {
            *manifest_rows.entry(file.name.as_slice()).or_default() += 1;
        }
    }
    for path in package_paths {
        require(
            manifest_traces.contains_key(path),
            "missing manifest trace of a package manifest",
        )?;
        require(
            manifest_rows.get(path.as_slice()) == Some(&1),
            "a package manifest must be exactly one physical input",
        )?;
    }
    // `texts` holds every physical text outside the manifests once, in order.
    let mut ordinals: HashMap<&str, usize> = HashMap::with_capacity(texts.len());
    for file in files {
        if !packages.contains_key(file.name.as_slice())
            && !ordinals.contains_key(file.text.as_str())
        {
            let ordinal = ordinals.len();
            require(
                texts.get(ordinal) == Some(&file.text),
                "source texts differ from the physical files",
            )?;
            ordinals.insert(&file.text, ordinal);
        }
    }
    require(
        ordinals.len() == texts.len(),
        "source texts differ from the physical files",
    )?;
    require(
        files.len() > 1 || texts.first() == Some(&files[0].text),
        "a single physical input must be a source text",
    )?;
    let manifest = !package_paths.is_empty();

    let mut previous = model_module.to_owned();
    // The package walk of a request scans every text, so no row needs a
    // checked quiet text.
    if requests.is_none() {
        text_modules(texts, &mut previous, emit)?;
    }
    let mut scan = String::new();
    if files.len() == 1 {
        scan = format!("singleFlat (by decide) {}", quiet_name(&files[0].text, 0));
    }
    if manifest {
        let rows: Vec<(&[u8], usize)> = files
            .iter()
            .enumerate()
            .filter(|(_, file)| packages.contains_key(file.name.as_slice()))
            .map(|(row, file)| (file.name.as_slice(), row))
            .collect();
        index_modules(&mut previous, rows, emit)?;
    }
    let scanned: Vec<usize> = files
        .iter()
        .enumerate()
        .filter(|(_, file)| {
            requests.is_none() && !packages.contains_key(file.name.as_slice()) && !quiet(&file.text)
        })
        .map(|(index, _)| index + 1)
        .collect();
    let names: BTreeSet<&[u8]> = scanned
        .iter()
        .map(|&row| files[row - 1].name.as_slice())
        .collect();
    require(
        scan_traces
            .keys()
            .map(Vec::as_slice)
            .eq(names.iter().copied()),
        "scan traces differ from the scanned texts",
    )?;
    for &row in &scanned {
        let file = &files[row - 1];
        let trace = &scan_traces[&file.name];
        scanned_file(&mut previous, row, file.offset, &file.text, trace, emit)?;
    }
    if !scanned.is_empty() && files.len() == 1 {
        scan = "singleSkip (Scan1.skip (by with_unfolding_all rfl))".into();
    }
    let walk = match requests {
        Some(trace) => {
            require(
                manifest,
                "public source proof scans exact declarations and realizations only in package \
                 programs",
            )?;
            Some(request_scans(&mut previous, files, &packages, trace, emit)?)
        }
        None => None,
    };
    // Rows with a manifest or a scanned text use CanSkip; otherwise every row
    // is quiet.
    let skips = manifest || !scanned.is_empty();
    if files.len() > 1 {
        let condition = if skips {
            "CanSkip Source.raw f"
        } else {
            "AssemblyText.mayHaveExactHeaders f.text = false"
        };
        let step = if skips { "sourcePush" } else { "quietPush" };
        // The package walk of a request replaces the quiet rows.
        let mut definitions = Vec::new();
        if walk.is_none() {
            definitions.push(format!(
                "theorem quietRows0 : ∀ f ∈ expectedFiles0, {condition} := by simp [expectedFiles0]"
            ));
        }
        if manifest {
            definitions.push(
                "theorem fromDisk : (Source.raw.root == flatPackageId.source) = false := by decide"
                    .into(),
            );
            definitions.push(
                "theorem manifestRow0 : ManifestIndex.Covers expectedFiles0 ManifestLookup.byPath := \
                 ManifestIndex.coversEmpty _"
                    .into(),
            );
        }
        for (index, file) in files.iter().enumerate() {
            let row = index + 1;
            let package = packages.get(file.name.as_slice()).copied();
            let last = match package {
                Some(pkg) => format!(
                    "(manifestCanSkip (pkg := Source.packageResult{pkg}.val) (n := {pkg}) \
                     fromDisk (by with_unfolding_all rfl) (by with_unfolding_all rfl))"
                ),
                None if !quiet(&file.text) => {
                    format!("(Scan{row}.skip (by with_unfolding_all rfl))")
                }
                None => {
                    let checked = quiet_name(&file.text, ordinals[file.text.as_str()]);
                    if skips {
                        format!("(Or.inl {checked})")
                    } else {
                        checked
                    }
                }
            };
            if walk.is_none() {
                definitions.push(format!(
                    "theorem quietRows{row} : ∀ f ∈ expectedFiles{row}, {condition} := \
                     {step} quietRows{} {last}",
                    row - 1
                ));
            }
            if manifest {
                let side = if package.is_some() { "right" } else { "left" };
                let read_path = if std::str::from_utf8(&file.name).is_ok() {
                    "rw [ManifestIndex.fromPath]; "
                } else {
                    ""
                };
                definitions.push(format!(
                    "theorem manifestRow{row} : ManifestIndex.Covers expectedFiles{row} \
                     ManifestLookup.byPath := ManifestIndex.coversPush manifestRow{} \
                     (by {side}; {read_path}with_unfolding_all rfl)",
                    row - 1
                ));
            }
            if row % TEXT_NODES_PER_MODULE == 0 || row == files.len() {
                let name = format!("QuietFiles{row}");
                let rows = definitions.join("\n");
                emit(
                    name.clone(),
                    format!(
                        "import {previous}
import {model_module}
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace VastitasProof
open VastitasKernel VastitasOracle VastitasOracle.CertificatePublicSource
{rows}
end VastitasProof
"
                    ),
                )?;
                previous = name;
                definitions.clear();
            }
        }
        let rule = if skips {
            "sourceLayout"
        } else {
            "flatLayout (by decide)"
        };
        scan = format!("{rule} quietRows{}", files.len());
    }
    for (index, file) in files.iter().enumerate() {
        let Some(&pkg) = packages.get(file.name.as_slice()) else {
            continue;
        };
        let ordinal = index + 1;
        let (reader, budget_proof, _) = manifest_reader(
            &mut previous,
            &format!("Manifest{ordinal}"),
            &file.text,
            emit,
        )?;
        let trace = &manifest_traces[&file.name];
        manifest_steps(
            &mut previous,
            trace,
            ordinal,
            file.text.len(),
            reader,
            budget_proof,
            emit,
        )?;
        let module = format!("MatchedManifest{ordinal}");
        let count = files.len();
        emit(
            module.clone(),
            format!(
                "import {previous}
import {model_module}
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace VastitasProof
open VastitasKernel VastitasOracle VastitasOracle.CertificatePublicSource
theorem metadata{pkg} : MetadataMatches sources Source.packageResult{pkg}.val := by
  apply metadataOfRead (text := Manifest{ordinal}.physical)
  · exact ManifestIndex.coveredText (file := Manifest{ordinal}.file) manifestRow{count}
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  · exact Manifest{ordinal}.parsed
end VastitasProof
"
            ),
        )?;
        previous = module;
    }
    let sites = match walk {
        Some(walk) => Sites::Walk(walk),
        None => Sites::Scan(scan),
    };
    emit(
        "SourceProgram".into(),
        public_program(&previous, model_module, &sites, package_paths.len()),
    )
}

/// The proof of `ExactModelSource.check` in `SourceProgram`.
enum Sites {
    /// The proof of the scan of the empty request.
    Scan(String),
    /// The `AllHold` proof of the package walk of a nonempty request.
    Walk(String),
}

// --- Short source texts ------------------------------------------------------

/// A checked piece of a short source text and its first and last characters.
#[derive(Clone)]
struct Scanned {
    id: usize,
    first: Vec<char>,
    last: Vec<char>,
}

#[derive(Default)]
struct ScannedPieces {
    leaves: HashMap<String, Scanned>,
    joins: HashMap<(usize, usize), Scanned>,
    pending: Vec<String>,
}

impl ScannedPieces {
    fn record(
        &mut self,
        term: String,
        proof: String,
        first: Vec<char>,
        last: Vec<char>,
    ) -> Scanned {
        let id = self.leaves.len() + self.joins.len();
        let reversed: Vec<char> = last.iter().rev().copied().collect();
        self.pending.push(format!(
            "def piece{id} : String := {term}\ntheorem piece{id}Checked : Checked piece{id} {} {} := {proof}",
            chars_literal(&first),
            chars_literal(&reversed)
        ));
        Scanned { id, first, last }
    }

    fn leaf(&mut self, value: &[char]) -> Scanned {
        let text: String = value.iter().collect();
        if let Some(node) = self.leaves.get(&text) {
            return node.clone();
        }
        let proof = format!(
            "leaf (chars := {}) (by with_unfolding_all rfl) (by decide)",
            packed_chars(&text)
        );
        let node = self.record(lean_string(&text), proof, head(value), tail(value));
        self.leaves.insert(text, node.clone());
        node
    }

    fn join(&mut self, left: &Scanned, right: &Scanned) -> Scanned {
        let key = (left.id, right.id);
        if let Some(node) = self.joins.get(&key) {
            return node.clone();
        }
        let (a, b) = key;
        let node = self.record(
            format!("piece{a} ++ piece{b}"),
            format!("append piece{a}Checked piece{b}Checked (by decide)"),
            head(&[left.first.as_slice(), right.first.as_slice()].concat()),
            tail(&[left.last.as_slice(), right.last.as_slice()].concat()),
        );
        self.joins.insert(key, node.clone());
        node
    }
}

/// `text_modules`: checks the source texts whose physical bindings carry no
/// extent proofs, at most [`TEXT_NODES_PER_MODULE`] definitions per module.
/// Updates `previous` to the last module emitted.
fn text_modules<E: From<String>>(
    texts: &[String],
    previous: &mut String,
    emit: &mut Emit<'_, E>,
) -> Result<(), E> {
    let state = RefCell::new(ScannedPieces::default());
    let mut predecessor = SCANNER.to_owned();
    let mut index = 0;
    let mut flush = |last: bool| -> Result<(), E> {
        loop {
            let mut pieces = state.borrow_mut();
            let pending = &mut pieces.pending;
            if !(pending.len() >= TEXT_NODES_PER_MODULE || (last && !pending.is_empty())) {
                return Ok(());
            }
            let take = pending.len().min(TEXT_NODES_PER_MODULE);
            let mut body = pending[..take].join("\n");
            pending.drain(..take);
            drop(pieces);
            if predecessor == SCANNER {
                body = format!("{UNPACK_CHARS}\n{body}");
            }
            let name = format!("SourceText{index}");
            emit(
                name.clone(),
                format!(
                    "import {predecessor}
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof.SourceText
open {SCANNER}
{body}
end VastitasProof.SourceText
"
                ),
            )?;
            predecessor.clone_from(&name);
            *previous = name;
            index += 1;
        }
    };
    for (ordinal, text) in texts.iter().enumerate() {
        if longer_than(text, INLINE_TEXT_CHARS) || !quiet(text) {
            continue;
        }
        let chars: Vec<char> = text.chars().collect();
        let root = if chars.len() <= BIND_TEXT_CHARS {
            state.borrow_mut().leaf(&chars)
        } else {
            literal_tree(
                &chars,
                &mut |part| state.borrow_mut().leaf(part),
                &mut |a, b| state.borrow_mut().join(&a, &b),
            )
        };
        let id = root.id;
        state.borrow_mut().pending.push(format!(
            "theorem sourceQuiet{ordinal} : VastitasKernel.AssemblyText.mayHaveExactHeaders \
             piece{id} = false := noExactHeaders piece{id}Checked"
        ));
        flush(false)?;
    }
    flush(true)
}

// --- Manifest lookup ---------------------------------------------------------

/// The hexadecimal digits of `int.from_bytes(path + b"\x01", "little")`.
fn path_key(path: &[u8]) -> String {
    let mut key = String::with_capacity(2 * path.len() + 1);
    key.push('1');
    for byte in path.iter().rev() {
        let _ = write!(key, "{byte:02x}");
    }
    key
}

/// The balanced search tree over `entries[lo..hi]`, its definitions appended
/// to `lines` children first.
fn find_tree(entries: &[(&[u8], usize)], lo: usize, hi: usize, lines: &mut Vec<String>) -> String {
    if lo == hi {
        return "none".into();
    }
    let middle = (lo + hi) / 2;
    let (path, row) = entries[middle];
    let left = find_tree(entries, lo, middle, lines);
    let right = find_tree(entries, middle + 1, hi, lines);
    lines.push(format!(
        "def find{middle} (key : Nat) : Option Nat := match compare key 0x{} with \
         | .lt => {left} | .eq => some {row} | .gt => {right}",
        path_key(path)
    ));
    format!("find{middle} key")
}

/// `index_modules`: a search tree that only proposes the physical row of each
/// manifest path. `ManifestIndex.Covers` checks every row against it.
fn index_modules<E: From<String>>(
    previous: &mut String,
    mut entries: Vec<(&[u8], usize)>,
    emit: &mut Emit<'_, E>,
) -> Result<(), E> {
    // Python orders the little-endian numerals: shorter paths first, then the
    // reversed bytes.
    entries.sort_by(|(a, _), (b, _)| {
        a.len()
            .cmp(&b.len())
            .then_with(|| a.iter().rev().cmp(b.iter().rev()))
    });
    let mut lines = Vec::new();
    let root = find_tree(&entries, 0, entries.len(), &mut lines);
    lines.push(format!(
        "def byPath (owner : String) : Option Nat := \
         let key := VastitasOracle.CertificateManifests.key owner; {root}"
    ));
    for (batch, chunk) in lines.chunks(TEXT_NODES_PER_MODULE).enumerate() {
        let name = format!("ManifestLookup{}", batch * TEXT_NODES_PER_MODULE);
        let mut text = format!(
            "import {previous}\nimport VastitasOracle.CertificateManifests\n\
             namespace VastitasProof.ManifestLookup\n"
        );
        for line in chunk {
            text.push_str(line);
            text.push('\n');
        }
        text.push_str("end VastitasProof.ManifestLookup\n");
        emit(name.clone(), text)?;
        *previous = name;
    }
    Ok(())
}

// --- Manifest text -----------------------------------------------------------

/// A piece of a manifest: its definition, UTF-8 width and proposed alphabet.
#[derive(Clone)]
struct Piece {
    id: usize,
    width: usize,
    alphabet: Option<Vec<char>>,
}

#[derive(Default)]
struct ManifestPieces {
    count: usize,
    lines: Vec<String>,
    leaves: HashMap<String, Piece>,
    joins: HashMap<(usize, usize), Piece>,
}

impl ManifestPieces {
    fn record(
        &mut self,
        term: String,
        width: usize,
        alphabet: Option<Vec<char>>,
        proof: String,
    ) -> Piece {
        let id = self.count;
        self.count += 1;
        let alphabet = alphabet.filter(|chars| chars.len() <= MANIFEST_ALPHABET_LIMIT);
        let Some(chars) = &alphabet else {
            self.lines
                .push(format!("def piece{id} : Piece {width} := {term}"));
            return Piece {
                id,
                width,
                alphabet,
            };
        };
        let spelling: Vec<String> = chars.iter().copied().map(char_literal).collect();
        let spelling = format!("[{}]", spelling.join(", "));
        self.lines.extend([
            format!("def piece{id}Raw : Piece {width} := {term}"),
            format!(
                "theorem piece{id}Alphabet : ∀ c ∈ piece{id}Raw.chars, c ∈ ({spelling} : List Char) := {proof}"
            ),
            format!(
                "def piece{id} : Piece {width} := piece{id}Raw.withAlphabet {spelling} piece{id}Alphabet"
            ),
        ]);
        Piece {
            id,
            width,
            alphabet,
        }
    }

    fn leaf(&mut self, value: &str) -> Piece {
        if let Some(piece) = self.leaves.get(value) {
            return piece.clone();
        }
        let characters: Vec<String> = value.chars().map(char_literal).collect();
        let alphabet: BTreeSet<char> = value.chars().collect();
        let piece = self.record(
            format!(
                "Piece.literal {} [{}] rfl rfl",
                lean_string(value),
                characters.join(", ")
            ),
            value.len(),
            Some(alphabet.into_iter().collect()),
            "by decide".into(),
        );
        self.leaves.insert(value.to_owned(), piece.clone());
        piece
    }

    fn join(&mut self, a: &Piece, b: &Piece) -> Piece {
        let key = (a.id, b.id);
        if let Some(piece) = self.joins.get(&key) {
            return piece.clone();
        }
        let alphabet = match (&a.alphabet, &b.alphabet) {
            (Some(x), Some(y)) => {
                let union: BTreeSet<char> = x.iter().chain(y).copied().collect();
                Some(union.into_iter().collect())
            }
            _ => None,
        };
        let (x, y) = key;
        let piece = self.record(
            format!("piece{x}.append piece{y}"),
            a.width + b.width,
            alphabet,
            format!(
                "alphabetAppend (a := piece{x}) (b := piece{y}) \
                 piece{x}Alphabet piece{y}Alphabet (by decide) (by decide)"
            ),
        );
        self.joins.insert(key, piece.clone());
        piece
    }
}

/// `sized_nodes`: the leaves of at most [`TEXT_CHARS_PER_LEAF`] characters,
/// then each level of balanced joins, visiting every new node. Returns the
/// last node, the root.
fn sized_nodes<N: Clone, E>(
    value: &str,
    leaf: &mut dyn FnMut(&str) -> N,
    join: &mut dyn FnMut(&N, &N) -> N,
    visit: &mut dyn FnMut() -> Result<(), E>,
) -> Result<Option<N>, E> {
    let mut level = Vec::new();
    let mut last = None;
    let mut start = 0;
    let mut chars = 0;
    for (index, _) in value.char_indices() {
        if chars == TEXT_CHARS_PER_LEAF {
            let node = leaf(&value[start..index]);
            level.push(node.clone());
            last = Some(node);
            visit()?;
            start = index;
            chars = 0;
        }
        chars += 1;
    }
    if chars > 0 {
        let node = leaf(&value[start..]);
        level.push(node.clone());
        last = Some(node);
        visit()?;
    }
    while level.len() > 1 {
        let mut parents = Vec::with_capacity(level.len().div_ceil(2));
        for [left, right] in level.as_chunks::<2>().0 {
            let node = join(left, right);
            parents.push(node.clone());
            last = Some(node);
            visit()?;
        }
        if level.len() % 2 == 1 {
            parents.push(level[level.len() - 1].clone());
        }
        level = parents;
    }
    Ok(last)
}

/// The fields of a source file row of a request trace.
const REQUEST_FIELDS: [&str; 7] = [
    "after", "before", "entry", "external", "path", "pkg", "scan",
];
/// The fields of a segment boundary of a request trace.
const REQUEST_SEGMENT_FIELDS: [&str; 9] = [
    "calls", "column", "headers", "line", "path", "pos", "pushed", "scope", "steps",
];

/// `request_scans`: emits `SourceRequest`, whose `request` the kernel decodes
/// from the program, and for each physical source file `Scan{row}`, whose
/// `holds` proves its scan with that request in the package walk from the
/// segments that `trace` proposes. Returns the `AllHold` proof of the walk in
/// file order. Updates `previous`.
fn request_scans<E: From<String>>(
    previous: &mut String,
    files: &[PhysicalFile],
    packages: &HashMap<&[u8], usize>,
    trace: &Path,
    emit: &mut Emit<'_, E>,
) -> Result<String, E> {
    emit(
        "SourceRequest".into(),
        format!(
            "import {previous}
import VastitasOracle.KernelDecode
import VastitasOracle.ScanRequests
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof.Source
open VastitasKernel
def request : {{r : ExactModelSource.Request // ExactModelSource.request raw = .ok r}} :=
  kernel_decode% (ExactModelSource.request raw)
end VastitasProof.Source
"
        ),
    )?;
    *previous = "SourceRequest".into();
    // Request keys are byte offsets of the layout.
    let extent = files
        .iter()
        .map(|file| {
            usize::try_from(file.offset)
                .unwrap_or(usize::MAX)
                .saturating_add(file.text.len())
        })
        .max()
        .unwrap_or(0);
    let mut rows = Trace::open(trace, "request trace")?;
    let mut walk = Vec::with_capacity(files.len());
    for (index, file) in files.iter().enumerate() {
        let row = index + 1;
        let manifest = packages.contains_key(file.name.as_slice());
        let Some(fields) = request_row(&mut rows, manifest)? else {
            walk.push(None);
            continue;
        };
        let scope = format!("Scan{row}");
        let text = request_module(previous, row, file, &fields, extent)?;
        emit(scope.clone(), text)?;
        *previous = scope;
        walk.push(Some(row));
    }
    require(
        rows.next_line()?.is_none(),
        "request trace must end with the last physical file",
    )?;
    let mut term = "(.nil _)".to_owned();
    for entry in walk.iter().rev() {
        term = match entry {
            None => format!("(.manifest {term})"),
            Some(row) => format!("(.source (Scan{row}.holds (by with_unfolding_all rfl)) {term})"),
        };
    }
    Ok(term)
}

/// `request_row`: the next row of a request trace, `None` for a package
/// manifest, else the fields of a source file.
fn request_row(rows: &mut Trace, manifest: bool) -> Result<Option<BTreeMap<String, Json>>, String> {
    let Some(Json::Obj(fields)) = rows.next_row()? else {
        return Err("invalid request trace row".into());
    };
    if manifest {
        require::<String>(
            fields.len() == 1 && fields.get("manifest") == Some(&Json::Bool(true)),
            "request trace differs from the package manifests",
        )?;
        return Ok(None);
    }
    require::<String>(
        fields.len() == REQUEST_FIELDS.len()
            && REQUEST_FIELDS.iter().all(|&key| fields.contains_key(key)),
        "unexpected request trace field",
    )?;
    Ok(Some(fields))
}

/// `request_keys`: the request keys that a table no longer holds, increasing
/// offsets within the layout, as the Lean table.
fn request_keys(value: &Json, table: &str, extent: usize) -> Result<String, String> {
    let keys = value.as_array().ok_or("invalid request keys")?;
    let mut spelled = Vec::with_capacity(keys.len());
    let mut least = 0;
    for key in keys {
        let key = position(key, least, extent).ok_or("invalid request keys")?;
        spelled.push(key.to_string());
        least = key + 1;
    }
    Ok(format!("eraseAll {table} [{}]", spelled.join(", ")))
}

/// `request_tables`: both tables of a trace field, as Lean tables.
fn request_tables(value: &Json, extent: usize) -> Result<(String, String), String> {
    let tables = value
        .as_object()
        .filter(|tables| tables.len() == 2)
        .ok_or("invalid request tables")?;
    let [headers, calls] =
        ["headers", "calls"].map(|key| tables.get(key).ok_or("invalid request tables"));
    Ok((
        request_keys(headers?, "headers", extent)?,
        request_keys(calls?, "calls", extent)?,
    ))
}

/// `pushed_modules`: the external module paths of a trace field, each as a
/// Lean `List String`. The kernel pushes the module path `prefix` of the
/// scanned file, which the row bounds, followed by the enclosing inline
/// modules and the declared module, names of the file's text of `size` bytes.
/// Each path keeps `prefix` and adds one to `size` names of at most `size`
/// bytes in all, and a text of `size` bytes declares at most `size` modules.
fn pushed_modules(value: &Json, prefix: &[Json], size: usize) -> Result<Vec<String>, String> {
    let paths = value
        .as_array()
        .filter(|paths| paths.len() <= size)
        .ok_or("invalid external modules")?;
    paths
        .iter()
        .map(|path| {
            let names = path
                .as_array()
                .and_then(|names| names.strip_prefix(prefix))
                .filter(|names| !names.is_empty())
                .ok_or("invalid external modules")?;
            let (_, bytes) = scan_path(&Json::Arr(names.to_vec()), size)?;
            require::<String>(bytes <= size, "invalid external modules")?;
            // Both parts are bounded, so the whole path needs no further one.
            Ok(scan_path(path, usize::MAX)?.0)
        })
        .collect()
}

/// `request_module`: the kernel scans the text of source file `row` (from 1)
/// with the request tables of the package walk, in the segments that the
/// trace row `fields` proposes, through the slot tree reader of its
/// characters. The module `Scan{row}`, after `previous`, whose `holds` proves
/// the scan of the walk's file `row - 1` for every file at its offset whose
/// text the row proves equal to `physical`.
fn request_module(
    previous: &str,
    row: usize,
    file: &PhysicalFile,
    fields: &BTreeMap<String, Json>,
    extent: usize,
) -> Result<String, String> {
    let size = file.text.len();
    let pkg = fields["pkg"]
        .as_str()
        .filter(|pkg| pkg.len() <= size + extent)
        .ok_or("invalid request package")?;
    let (path, _) = scan_path(&fields["path"], size + extent)?;
    let prefix = fields["path"].as_array().unwrap_or_default();
    let Json::Bool(entry) = fields["entry"] else {
        return Err("invalid request entry".into());
    };
    let external = pushed_modules(&fields["external"], prefix, size)?;
    let (before_headers, before_calls) = request_tables(&fields["before"], extent)?;
    let (after_headers, after_calls) = request_tables(&fields["after"], extent)?;
    let scan = fields["scan"]
        .as_object()
        .filter(|scan| scan.len() == 2)
        .ok_or("invalid request scan")?;
    let segments = scan
        .get("segments")
        .and_then(Json::as_array)
        .ok_or("invalid request scan")?;
    let last = scan
        .get("last")
        .and_then(Json::as_object)
        .filter(|last| last.len() == 2)
        .ok_or("invalid request scan")?;
    let offset = file.offset;
    let index = row - 1;
    let (binding, mut lines) = scanned_reader::<String>(&file.text)?;
    lines.push(format!(
        "abbrev file : SourceText.File := ⟨input, {offset}⟩"
    ));
    lines.push(
        "abbrev headers : AssemblyText.OffsetTable AssemblyText.ExactHeader := \
         Source.request.val.headers"
            .into(),
    );
    lines.push(
        "abbrev calls : AssemblyText.OffsetTable AssemblyText.RealizationCall := \
         Source.request.val.calls"
            .into(),
    );
    lines.push(format!(
        "def row : FileScan := ⟨{}, {path}, {entry}, {before_headers}, {before_calls}, \
         #[{}], {after_headers}, {after_calls}⟩",
        lean_string(pkg),
        external.join(", ")
    ));
    lines.push(format!(
        "abbrev base : AssemblyText.SourceChecks := row.input {index}"
    ));
    lines.push("abbrev mark0 : Mark := row.start".into());
    // The steps and pushed modules of each segment.
    let mut counts: Vec<(usize, Vec<String>)> = Vec::new();
    let (mut pos, mut total, mut start_path) = (0, 0, row_path_bytes(&fields["path"]));
    for segment in segments {
        let fields = segment.as_object().ok_or("invalid request segment")?;
        require::<String>(
            fields.len() == REQUEST_SEGMENT_FIELDS.len()
                && REQUEST_SEGMENT_FIELDS
                    .iter()
                    .all(|&key| fields.contains_key(key)),
            "unexpected request segment field",
        )?;
        let steps =
            position(&fields["steps"], 1, size + 1 - total).ok_or("invalid scan segment steps")?;
        total += steps;
        let (stop, boundary, path_bytes) = scan_boundary(fields, pos, size)?;
        scan_segment(stop - pos, start_path)?;
        let (headers, calls) = (
            request_keys(&fields["headers"], "headers", extent)?,
            request_keys(&fields["calls"], "calls", extent)?,
        );
        let pushed = pushed_modules(&fields["pushed"], prefix, size)?;
        let mark = counts.len() + 1;
        lines.push(format!(
            "def mark{mark} : Mark := ⟨{boundary}, {headers}, {calls}⟩"
        ));
        lines.push(format!(
            "theorem segment{} : reaches file row.pkg {steps} (mark{}.state base) mark{mark} [{}] \
             = true := by decide +kernel",
            mark - 1,
            mark - 1,
            pushed.join(", ")
        ));
        counts.push((steps, pushed));
        pos = stop;
        start_path = path_bytes;
    }
    let steps = last
        .get("steps")
        .and_then(|steps| position(steps, 1, size + 1 - total))
        .ok_or("invalid scan segment steps")?;
    let mut tail = pushed_modules(
        last.get("pushed").ok_or("invalid request scan")?,
        prefix,
        size,
    )?;
    scan_segment(size - pos, start_path)?;
    let final_mark = counts.len();
    let pushed = tail.join(", ");
    lines.push(format!(
        "theorem last : finishes file row.pkg row.headersAfter row.callsAfter {steps} \
         (mark{final_mark}.state base) [{pushed}] = true := by decide +kernel"
    ));
    lines.push(format!(
        "theorem ends{final_mark} : Scans file row.pkg base {steps} mark{final_mark} [{pushed}] \
         row.headersAfter row.callsAfter := Scans.finish rfl last"
    ));
    // The modules pushed from each segment to the end of the scan.
    let mut rest = steps;
    for mark in (0..final_mark).rev() {
        let (steps, pushed) = &counts[mark];
        rest += steps;
        tail.splice(0..0, pushed.iter().cloned());
        lines.push(format!(
            "theorem ends{mark} : Scans file row.pkg base {rest} mark{mark} [{}] \
             row.headersAfter row.callsAfter := Scans.step rfl segment{mark} ends{} rfl",
            tail.join(", "),
            mark + 1
        ));
    }
    let lines = lines.join("\n");
    let scope = format!("Scan{row}");
    Ok(format!(
        "import {previous}
import VastitasOracle.CertificatePublicSource
import VastitasOracle.ScanRequests
import VastitasOracle.ManifestCursor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof.{scope}
open VastitasKernel VastitasKernel.ManifestMetadata VastitasOracle.ManifestCursor \
VastitasOracle.ScanRequests
abbrev physical : String := {binding}
{lines}
theorem holds {{path : ByteArray}} {{text : String}} (same : text = physical) :
    row.Holds ⟨path, {offset}, text⟩ {index} := by
  subst same
  exact FileScan.holds reader ends0 (by decide +kernel) rfl
end VastitasProof.{scope}
"
    ))
}

/// The bytes of the module path names of a request trace row.
fn row_path_bytes(value: &Json) -> usize {
    value
        .as_array()
        .map(|names| names.iter().filter_map(Json::as_str).map(str::len).sum())
        .unwrap_or(0)
}

/// `scanned_file`: the kernel scans the source text of file `row` (from 1),
/// which contains a trigger, in the segments that `trace` proposes, through
/// the slot tree reader of its characters. Emits `Scan{row}`, whose `skip` proves `CanSkip` for every file at
/// `offset` whose text the row proves equal to `physical`, so no module looks
/// a row up by its index. Updates `previous`.
fn scanned_file<E: From<String>>(
    previous: &mut String,
    row: usize,
    offset: u64,
    text: &str,
    trace: &Path,
    emit: &mut Emit<'_, E>,
) -> Result<(), E> {
    let scope = format!("Scan{row}");
    let (binding, mut lines) = scanned_reader(text)?;
    lines.push(format!(
        "abbrev file : SourceText.File := ⟨input, {offset}⟩"
    ));
    lines.extend(scan_segments(trace, text.len()).map_err(E::from)?);
    let lines = lines.join("\n");
    emit(
        scope.clone(),
        format!(
            "import {previous}
import VastitasOracle.CertificatePublicSource
import VastitasOracle.ManifestCursor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof.{scope}
open VastitasKernel VastitasKernel.ManifestMetadata VastitasOracle.ManifestCursor \
VastitasOracle.CertificatePublicSource
open VastitasOracle.ScanSegments
abbrev physical : String := {binding}
{lines}
theorem skip {{p : ResourceSource.Program}} {{path : ByteArray}} {{text : String}} (same : text = physical) :
    CanSkip p ⟨path, {offset}, text⟩ := by
  subst same
  exact segmentedCanSkip reader ends0 (by decide +kernel)
end VastitasProof.{scope}
"
        ),
    )?;
    *previous = scope;
    Ok(())
}

/// The places of the exact-declaration scan (`AssemblyText.Place`).
const SCAN_PLACES: [&str; 5] = ["declaration", "afterPub", "modKeyword", "modName", "other"];
/// The fields of a scan boundary in a trace.
const SCAN_FIELDS: [&str; 6] = ["column", "line", "path", "pos", "scope", "steps"];

/// `scan_path`: a trace module path as a Lean `List String`, and the bytes of
/// its names, which the kernel compares at the boundary.
fn scan_path(value: &Json, size: usize) -> Result<(String, usize), String> {
    let names = value
        .as_array()
        .filter(|names| names.len() <= size)
        .ok_or("invalid scan path")?;
    let mut spelled = Vec::with_capacity(names.len());
    let mut bytes = 0;
    for name in names {
        let name = name
            .as_str()
            .filter(|name| name.len() <= size)
            .ok_or("invalid scan path")?;
        bytes += name.len();
        spelled.push(lean_string(name));
    }
    Ok((format!("[{}]", spelled.join(", ")), bytes))
}

/// The kernel's work for a segment grows with its bytes and with the module
/// path at its start, at most [`SCAN_SEGMENT_BYTES`] together.
fn scan_segment(bytes: usize, path: usize) -> Result<(), String> {
    require(
        bytes + path <= SCAN_SEGMENT_BYTES,
        &format!(
            "public source proof scans at most {SCAN_SEGMENT_BYTES} bytes in one segment of a \
             text with the resource or indexed triggers"
        ),
    )
}

/// `scan_boundary`: the state that a scan trace row proposes after a segment
/// that starts at byte `pos` of a text of `size` bytes, as a Lean `Boundary`,
/// with its byte position and the bytes of its module path.
fn scan_boundary(
    fields: &BTreeMap<String, Json>,
    pos: usize,
    size: usize,
) -> Result<(usize, String, usize), String> {
    let stop = position(&fields["pos"], pos + 1, size).ok_or("invalid scan position")?;
    let [line, column] = [&fields["line"], &fields["column"]]
        .map(|value| position(value, 1, size + 1).ok_or("invalid scan line"));
    let (line, column) = (line?, column?);
    let scope = fields["scope"]
        .as_array()
        .filter(|scope| scope.len() == 7)
        .ok_or("invalid scan scope")?;
    let place = scope[4]
        .as_str()
        .filter(|place| SCAN_PLACES.contains(place))
        .ok_or("invalid scan scope")?;
    let mut counters = Vec::with_capacity(6);
    for (index, value) in scope.iter().enumerate() {
        if index != 4 {
            counters.push(position(value, 0, size).ok_or("invalid scan scope")?);
        }
    }
    let (path, path_bytes) = scan_path(&fields["path"], size)?;
    let [modules, braces, parens, brackets, edit_depth, events] = counters[..] else {
        unreachable!("six scope counters")
    };
    Ok((
        stop,
        format!(
            "⟨⟨⟨{stop}⟩, {line}, {column}⟩, \
             ⟨{modules}, {braces}, {parens}, {brackets}, .{place}, {edit_depth}, {events}⟩, \
             {path}⟩"
        ),
        path_bytes,
    ))
}

/// `scan_segments`: the checked segments of the empty-request scan of a text
/// of `size` bytes. The untrusted trace proposes the state after each segment
/// without its request, and the steps of each segment. The kernel checks each
/// segment with one evaluation of `reaches` from the previous boundary, and
/// the last one with `finishes`; the chain `ends0` needs no more steps than
/// the public scan's fuel.
fn scan_segments(trace: &Path, size: usize) -> Result<Vec<String>, String> {
    let mut lines = vec!["abbrev boundary0 : Boundary := .initial".to_owned()];
    let mut counts: Vec<usize> = Vec::new();
    let (mut pos, mut total, mut start_path) = (0, 0, 0);
    let mut proposals = Trace::open(trace, "scan trace")?;
    loop {
        let Some(row) = proposals.next_row()? else {
            return Err("incomplete scan trace".into());
        };
        let Some(fields) = row.as_object() else {
            return Err("invalid scan trace row".into());
        };
        let steps = fields
            .get("steps")
            .and_then(|steps| position(steps, 1, size + 1 - total))
            .ok_or("invalid scan segment steps")?;
        total += steps;
        counts.push(steps);
        if fields.len() == 2 && fields.contains_key("done") {
            require::<String>(
                fields["done"] == Json::Bool(true) && proposals.next_line()?.is_none(),
                "scan trace must end with its last segment",
            )?;
            scan_segment(size - pos, start_path)?;
            break;
        }
        require::<String>(
            fields.len() == SCAN_FIELDS.len()
                && SCAN_FIELDS.iter().all(|&key| fields.contains_key(key)),
            "unexpected scan trace field",
        )?;
        let (stop, boundary, path_bytes) = scan_boundary(fields, pos, size)?;
        scan_segment(stop - pos, start_path)?;
        let index = counts.len();
        lines.push(format!("def boundary{index} : Boundary := {boundary}"));
        lines.push(format!(
            "theorem segment{} : reaches file {steps} boundary{}.state boundary{index} \
             = true := by decide +kernel",
            index - 1,
            index - 1
        ));
        pos = stop;
        start_path = path_bytes;
    }
    let last = counts.len() - 1;
    lines.push(format!(
        "theorem last : finishes file {} boundary{last}.state = true := by decide +kernel",
        counts[last]
    ));
    lines.push(format!(
        "theorem ends{last} : Ends file {} boundary{last} := Ends.finish last",
        counts[last]
    ));
    let mut rest = counts[last];
    for index in (0..last).rev() {
        rest += counts[index];
        lines.push(format!(
            "theorem ends{index} : Ends file {rest} boundary{index} := \
             Ends.step segment{index} ends{}",
            index + 1
        ));
    }
    Ok(lines)
}

/// `scanned_reader`: the physical binding of a scanned text and the
/// definitions of its slot tree reader `input` with `reader`. The binding has
/// the shape of the text's own binding: balanced halves of short literals up
/// to [`INLINE_TEXT_CHARS`] characters, and sized nodes above that. Each leaf
/// literal spells a character list, and the spellings and a checked slot tree
/// join along the same tree, so no declaration spells or encodes the whole
/// text at once. A slot leaf covers a binding subtree of at most
/// [`TEXT_CHARS_PER_LEAF`] characters and holds the slots of its characters
/// from byte 0, so the kernel checks it alone, and equal subtrees share one
/// check. The reader peeks through a tree of chunks: each subtree of at most
/// [`SCAN_CHUNK_BYTES`] bytes is read through its numeral, which the kernel
/// assembles from the checked leaves and which no declaration writes out, and
/// a larger one through its halves. A peek then costs the same in a text of
/// any size.
fn scanned_reader<E: From<String>>(text: &str) -> Result<(String, Vec<String>), E> {
    /// A node of the binding: its literal, its characters, the proof of its
    /// spelling, its text, and its halves when it joins two nodes.
    struct Spelled {
        literal: String,
        chars: String,
        spelling: String,
        part: String,
        halves: Option<(Rc<Spelled>, Rc<Spelled>)>,
    }
    /// The checked slot tree of `node`, emitted after those of its halves.
    fn slot(
        node: &Spelled,
        trees: &mut HashMap<String, (String, String, usize)>,
        lines: &mut Vec<String>,
    ) -> (String, String, usize) {
        if let Some(found) = trees.get(&node.chars) {
            return found.clone();
        }
        let size = node.part.len();
        let (definition, proof) = match &node.halves {
            Some((left, right)) if longer_than(&node.part, TEXT_CHARS_PER_LEAF) => {
                let (left, left_holds, left_size) = slot(left, trees, lines);
                let (right, right_holds, _) = slot(right, trees, lines);
                (
                    format!(".node {left} {left_size} {right} {size}"),
                    format!(".node {left_holds} {right_holds} rfl rfl"),
                )
            }
            _ => (
                format!(".leaf {} {size}", slot_numeral(&node.part)),
                ".check (by decide +kernel)".to_owned(),
            ),
        };
        let index = trees.len();
        lines.push(format!("def tree{index} : SlotTree := {definition}"));
        lines.push(format!(
            "theorem holds{index} : tree{index}.Spells {} := {proof}",
            node.chars
        ));
        let made = (format!("tree{index}"), format!("holds{index}"), size);
        trees.insert(node.chars.clone(), made.clone());
        made
    }
    /// The reading tree of `node`, whose slot tree is checked, and its proof:
    /// a chunk through its numeral, or a node over the reading trees of its
    /// halves.
    fn reading(
        node: &Spelled,
        trees: &HashMap<String, (String, String, usize)>,
        reads: &mut HashMap<String, (String, String)>,
        lines: &mut Vec<String>,
    ) -> (String, String) {
        if let Some(found) = reads.get(&node.chars) {
            return found.clone();
        }
        let (tree, holds, size) = &trees[&node.chars];
        let made = match &node.halves {
            Some((left, right)) if *size > SCAN_CHUNK_BYTES => {
                let (left_read, left_holds) = reading(left, trees, reads, lines);
                let (right_read, right_holds) = reading(right, trees, reads, lines);
                let index = reads.len();
                lines.push(format!(
                    "def read{index} : SlotTree := .node {left_read} {} {right_read} {size}",
                    left.part.len()
                ));
                lines.push(format!(
                    "theorem readHolds{index} : read{index}.Spells {} := \
                     .node {left_holds} {right_holds} rfl rfl",
                    node.chars
                ));
                (format!("read{index}"), format!("readHolds{index}"))
            }
            _ => (
                format!("(.leaf {tree}.numeral {size})"),
                format!("{holds}.collapse"),
            ),
        };
        reads.insert(node.chars.clone(), made.clone());
        made
    }
    let mut lines = Vec::new();
    let root = {
        let mut leaves: HashMap<String, Rc<Spelled>> = HashMap::new();
        let mut leaf = |part: &str| -> Rc<Spelled> {
            if let Some(node) = leaves.get(part) {
                return node.clone();
            }
            let index = leaves.len();
            let literal = lean_string(part);
            let characters: Vec<String> = part.chars().map(char_literal).collect();
            lines.push(format!(
                "def chars{index} : List Char := [{}]",
                characters.join(", ")
            ));
            lines.push(format!(
                "theorem spell{index} : {literal} = String.ofList chars{index} := by with_unfolding_all rfl"
            ));
            let node = Rc::new(Spelled {
                literal,
                chars: format!("chars{index}"),
                spelling: format!("spell{index}"),
                part: part.to_owned(),
                halves: None,
            });
            leaves.insert(part.to_owned(), node.clone());
            node
        };
        let mut join = |a: &Rc<Spelled>, b: &Rc<Spelled>| -> Rc<Spelled> {
            Rc::new(Spelled {
                literal: format!("({} ++ {})", a.literal, b.literal),
                chars: format!("({} ++ {})", a.chars, b.chars),
                spelling: format!("(spelledAppend {} {})", a.spelling, b.spelling),
                part: format!("{}{}", a.part, b.part),
                halves: Some((a.clone(), b.clone())),
            })
        };
        if longer_than(text, INLINE_TEXT_CHARS) {
            sized_nodes(text, &mut leaf, &mut join, &mut || Ok::<(), E>(()))?
                .ok_or_else(|| fail::<E>("empty scanned text"))?
        } else {
            let characters: Vec<char> = text.chars().collect();
            literal_tree(
                &characters,
                &mut |part| leaf(&part.iter().collect::<String>()),
                &mut |a, b| join(&a, &b),
            )
        }
    };
    let mut trees = HashMap::new();
    slot(&root, &mut trees, &mut lines);
    let (read, holds) = reading(&root, &trees, &mut HashMap::new(), &mut lines);
    lines.extend([
        format!("def chars : List Char := {}", root.chars),
        format!(
            "theorem spelling : physical = String.ofList chars := {}",
            root.spelling
        ),
        format!("def input := treeReader chars {read}"),
        format!(
            "theorem reader : Reader.ofString physical = input := treeReader_eq physical spelling {holds}"
        ),
    ]);
    Ok((root.literal.clone(), lines))
}

/// `manifest_reader`: binds the characters of a manifest to the same literal
/// tree as its physical binding, in namespace
/// `VastitasProof.{scope}`. Returns the reader definitions, the proof of the
/// step budget and the spelling of that tree; updates `previous` to the last
/// module emitted.
fn manifest_reader<E: From<String>>(
    previous: &mut String,
    scope: &str,
    text: &str,
    emit: &mut Emit<'_, E>,
) -> Result<(Vec<String>, &'static str, String), E> {
    let size = text.len();
    if !longer_than(text, TEXT_CHARS_PER_LEAF) {
        let (string, proof) = if longer_than(text, BIND_TEXT_CHARS) {
            (
                string_literal(text),
                "  simp only [String.toList_append] <;> rfl",
            )
        } else {
            (lean_string(text), "  rfl")
        };
        let characters: Vec<String> = text.chars().map(char_literal).collect();
        let definitions = vec![
            format!("def chars : List Char := [{}]", characters.join(", ")),
            "theorem spelling : physical.toList = chars := by".into(),
            format!("  change ({string}).toList = _"),
            proof.into(),
            format!("def input := charReader chars {size}"),
            "theorem reader : Reader.ofString physical = input := reader_eq physical spelling (by decide)"
                .into(),
        ];
        return Ok((definitions, "by decide", string));
    }

    let pieces = RefCell::new(ManifestPieces::default());
    let mut flush = |previous: &mut String, last: bool| -> Result<(), E> {
        let mut state = pieces.borrow_mut();
        if !(state.lines.len() >= TEXT_NODES_PER_MODULE || (last && !state.lines.is_empty())) {
            return Ok(());
        }
        let module = format!("{scope}Text{}", state.count);
        let mut body = format!(
            "import {previous}\nimport VastitasOracle.ManifestCursor\nset_option Elab.async false\n\
             set_option maxRecDepth 65536\nset_option maxHeartbeats 8000000\n\
             namespace VastitasProof.{scope}\nopen VastitasOracle.ManifestCursor\n"
        );
        for line in &state.lines {
            body.push_str(line);
            body.push('\n');
        }
        let _ = writeln!(body, "end VastitasProof.{scope}");
        state.lines.clear();
        drop(state);
        emit(module.clone(), body)?;
        *previous = module;
        Ok(())
    };
    // The physical binding uses balanced short literals up to
    // INLINE_TEXT_CHARS and sized nodes above that. The same tree makes
    // `physicalPiece` reflexive.
    let root = if longer_than(text, INLINE_TEXT_CHARS) {
        sized_nodes(
            text,
            &mut |chunk| pieces.borrow_mut().leaf(chunk),
            &mut |a, b| pieces.borrow_mut().join(a, b),
            &mut || flush(previous, false),
        )?
        .ok_or_else(|| fail::<E>("empty manifest text"))?
    } else {
        let chars: Vec<char> = text.chars().collect();
        let root = literal_tree(
            &chars,
            &mut |part| pieces.borrow_mut().leaf(&part.iter().collect::<String>()),
            &mut |a, b| pieces.borrow_mut().join(&a, &b),
        );
        flush(previous, false)?;
        root
    };
    flush(previous, true)?;
    let name = format!("piece{}", root.id);
    let definitions = vec![
        format!("theorem physicalPiece : physical = {name}.text := by with_unfolding_all rfl"),
        format!(
            "theorem extent : physical.utf8ByteSize = {size} := physicalPiece ▸ {name}.byteSize"
        ),
        format!("def input := {name}.reader"),
        format!(
            "theorem reader : Reader.ofString physical = input := {name}.reader_eq physical physicalPiece extent"
        ),
    ];
    Ok((definitions, "by rw [extent]", format!("{name}.text")))
}

// --- Manifest cursor trace -----------------------------------------------------

/// The JSON-lines trace of one manifest or scanned text by `Capture.lean`,
/// read a line at a time. `what` names the trace in rejections.
struct Trace {
    reader: BufReader<File>,
    line: Vec<u8>,
    what: &'static str,
}

impl Trace {
    fn open(path: &Path, what: &'static str) -> Result<Self, String> {
        let file = File::open(path).map_err(|error| format!("cannot read a {what}: {error}"))?;
        Ok(Self {
            reader: BufReader::new(file),
            line: Vec::new(),
            what,
        })
    }

    /// The next line without its newline, or `None` at the end of the trace.
    /// Every line ends with a newline and has no carriage return.
    fn next_line(&mut self) -> Result<Option<&str>, String> {
        self.line.clear();
        let read = self
            .reader
            .read_until(b'\n', &mut self.line)
            .map_err(|error| format!("cannot read a {}: {error}", self.what))?;
        if read == 0 {
            return Ok(None);
        }
        let Some((b'\n', body)) = self.line.split_last() else {
            return Err(format!("{} line without a final newline", self.what));
        };
        if body.contains(&b'\r') {
            return Err(format!("carriage return in a {}", self.what));
        }
        std::str::from_utf8(body)
            .map(Some)
            .map_err(|_| format!("{} is not UTF-8", self.what))
    }

    fn next_row(&mut self) -> Result<Option<Json>, String> {
        match self.next_line()? {
            Some(line) => parse_json(line).map(Some),
            None => Ok(None),
        }
    }
}

/// The values and declarations that later cursors retain.
#[derive(Default)]
struct Retained {
    values: BTreeMap<&'static str, String>,
    tables: Option<String>,
    deps: Option<String>,
    geometry: Option<String>,
}

fn pair(value: &Json) -> Option<(&Json, &Json)> {
    match value.as_array()? {
        [a, b] => Some((a, b)),
        _ => None,
    }
}

/// `a <= b` for canonical nonnegative decimal numerals.
fn numeral_le(a: &str, b: &str) -> bool {
    (a.len(), a) <= (b.len(), b)
}

fn strings(values: &Json) -> Result<String, String> {
    let quoted = values
        .as_array()
        .and_then(|items| {
            items
                .iter()
                .map(|item| item.as_str().map(lean_string))
                .collect::<Option<Vec<_>>>()
        })
        .ok_or("invalid TOML path")?;
    Ok(format!("[{}]", quoted.join(", ")))
}

fn written(value: &Json) -> Result<String, String> {
    if let Some([Json::Str(text), Json::Int(start), Json::Int(stop)]) = value.as_array()
        && !start.starts_with('-')
        && !stop.starts_with('-')
        && numeral_le(start, stop)
    {
        return Ok(format!("⟨{}, {start}, {stop}⟩", lean_string(text)));
    }
    Err("invalid manifest value or span".into())
}

fn field_term(field: &Json) -> Result<String, String> {
    if let Json::Str(name) = field {
        return if FIELD_NAMES.contains(&name.as_str()) {
            Ok(format!(".{name}"))
        } else {
            Err("unknown manifest field".into())
        };
    }
    let Some((Json::Str(tag), value)) = pair(field) else {
        return Err("unknown manifest field".into());
    };
    match (tag.as_str(), value) {
        ("dependency" | "dependencyPath", _) => Ok(format!(".{tag} {}", written(value)?)),
        ("setting", Json::Str(name)) => Ok(format!(".setting {}", lean_string(name))),
        ("role", _) => Ok(format!(".role {}", strings(value)?)),
        _ => Err("unknown manifest field".into()),
    }
}

/// `cursor_fields`: the Lean cursor of one proposal. Definitions that later
/// cursors share go to `lines`.
fn cursor_fields(
    row: &Json,
    retained: &mut Retained,
    lines: &mut Vec<String>,
    index: usize,
) -> Result<String, String> {
    let Json::Obj(cursor) = row else {
        return Err("invalid manifest cursor".into());
    };
    let mut fields = vec![format!(
        "tableField := {}",
        field_term(row.field("tableField")?)?
    )];
    let inline = row
        .field("inlineTables")?
        .as_array()
        .ok_or("unknown manifest field")?
        .iter()
        .map(field_term)
        .collect::<Result<Vec<_>, _>>()?;
    fields.push(format!("inlineTables := [{}]", inline.join(", ")));
    if let Some(tables) = cursor.get("tables") {
        let mut table = retained
            .tables
            .clone()
            .unwrap_or_else(|| "({} : Tables)".into());
        for item in tables.as_array().ok_or("unknown manifest table form")? {
            let Some((path, Json::Str(form))) = pair(item) else {
                return Err("unknown manifest table form".into());
            };
            if !TABLE_FORMS.contains(&form.as_str()) {
                return Err("unknown manifest table form".into());
            }
            table = format!("({table}.insert {} .{form})", strings(path)?);
        }
        retained.tables = Some(format!("tables{index}"));
        lines.push(format!("def tables{index} : Tables := {table}"));
    }
    if let Some(tables) = &retained.tables {
        fields.push(format!("tables := {tables}"));
    }
    if let Some(dependency) = cursor.get("dependency") {
        let Some((Json::Str(alias), value)) = pair(dependency) else {
            return Err("invalid dependency alias".into());
        };
        let dep = match value {
            Json::Null => "none".into(),
            _ => {
                let (alias_span, path) = pair(value).ok_or("invalid manifest value or span")?;
                format!("(some ⟨{}, {}⟩)", written(alias_span)?, written(path)?)
            }
        };
        let deps = retained
            .deps
            .replace(format!("deps{index}"))
            .unwrap_or_else(|| "({} : Std.TreeMap String (Option Dependency))".into());
        lines.push(format!(
            "def deps{index} := {deps}.insert {} {dep}",
            lean_string(alias)
        ));
    }
    if let Some(geometry) = cursor.get("geometry") {
        let roles = geometry
            .as_array()
            .ok_or("invalid TOML path")?
            .iter()
            .map(|role| {
                let (key, value) = pair(role).ok_or("invalid TOML path")?;
                Ok(format!("({}, {})", strings(key)?, written(value)?))
            })
            .collect::<Result<Vec<_>, String>>()?;
        retained.geometry = Some(format!("geometry{index}"));
        lines.push(format!(
            "def geometry{index} : List (List String × Written) := [{}]",
            roles.join(", ")
        ));
    }
    let mut declarations = Vec::new();
    if let Some(deps) = &retained.deps {
        declarations.push(format!("deps := {deps}"));
    }
    if let Some(geometry) = &retained.geometry {
        declarations.push(format!("geometry := some {geometry}"));
    }
    if !declarations.is_empty() {
        fields.push(format!("decls := {{ {} }}", declarations.join(", ")));
    }
    for field in FIELDS {
        if let Some(value) = cursor.get(field) {
            let value = value
                .as_str()
                .filter(|_| !retained.values.contains_key(field))
                .ok_or("repeated or invalid manifest value")?;
            retained.values.insert(field, value.to_owned());
            lines.push(format!(
                "def value_{field} : String := {}",
                lean_string(value)
            ));
        }
        if retained.values.contains_key(field) {
            fields.push(format!("{field} := some value_{field}"));
        }
    }
    for flag in ["hasSourceRoot", "endValue"] {
        match cursor.get(flag) {
            Some(Json::Bool(true)) => fields.push(format!("{flag} := true")),
            Some(Json::Bool(false)) => {}
            _ => return Err("invalid manifest cursor flag".into()),
        }
    }
    if !cursor.keys().all(|key| CURSOR_KEYS.contains(&key.as_str())) {
        return Err("unexpected manifest cursor field".into());
    }
    Ok(format!("{{ {} }}", fields.join(", ")))
}

/// `prefix`: composes the steps since `scanned{start}`.
fn scanned_prefix(
    start: usize,
    count: usize,
    initial: usize,
    stop: usize,
    budget: usize,
) -> Vec<String> {
    let mut lines = vec![
        format!(
            "theorem scanned{count} : Cursor.scan physical {budget} s0 ⟨{initial}⟩ = \
             Cursor.scan physical {} s{count} ⟨{stop}⟩ := by",
            budget - count
        ),
        format!("  refine scanned{start}.trans ?_"),
    ];
    for index in start + 1..count {
        lines.push(format!(
            "  refine (yieldStep (n := {}) step{index}).trans ?_",
            budget - index
        ));
    }
    lines.push(format!(
        "  exact yieldStep (n := {}) step{count}",
        budget - count
    ));
    lines
}

/// A trace position: a JSON integer in `lo..=hi`.
fn position(value: &Json, lo: usize, hi: usize) -> Option<usize> {
    value
        .as_u64()
        .and_then(|value| usize::try_from(value).ok())
        .filter(|value| (lo..=hi).contains(value))
}

/// `manifest_source.modules`: consumes the cursor proposals of one manifest
/// once. Each Lean equation checks one proposal. Updates `previous` to the
/// last module emitted, the manifest's `Reader`.
fn manifest_steps<E: From<String>>(
    previous: &mut String,
    trace: &Path,
    ordinal: usize,
    size: usize,
    reader: Vec<String>,
    budget_proof: &str,
    emit: &mut Emit<'_, E>,
) -> Result<(), E> {
    let scope = format!("Manifest{ordinal}");
    let budget = size + 2;
    let render = |imported: &str, lines: &[String]| {
        let mut text = format!(
            "import {imported}\nimport VastitasOracle.ManifestCursor\nset_option autoImplicit false\n\
             set_option Elab.async false\nset_option maxRecDepth 65536\n\
             set_option maxHeartbeats 8000000\nnamespace VastitasProof.{scope}\n\
             open VastitasKernel.ManifestMetadata VastitasOracle.ManifestCursor\n"
        );
        for line in lines {
            text.push_str(line);
            text.push('\n');
        }
        let _ = writeln!(text, "end VastitasProof.{scope}");
        text
    };
    let mut proposals = Trace::open(trace, "manifest trace")?;
    let initial = proposals
        .next_row()?
        .ok_or_else(|| fail::<E>("incomplete manifest cursor trace"))?;
    let initial = position(&initial, 0, size)
        .ok_or_else(|| fail::<E>("invalid initial manifest position"))?;
    let mut lines = vec![
        format!("abbrev file := manifestFile{ordinal}"),
        "abbrev physical : String := file.text".into(),
    ];
    lines.extend(reader);
    lines.extend([
        "def s0 : Cursor := {}".into(),
        format!(
            "theorem scanned0 : Cursor.scan physical {budget} s0 ⟨{initial}⟩ = \
             Cursor.scan physical {budget} s0 ⟨{initial}⟩ := rfl"
        ),
    ]);
    let mut retained = Retained::default();
    let mut pos = initial;
    let (mut start, mut count) = (0, 0);
    let (done, stop) = loop {
        let row = proposals
            .next_row()?
            .ok_or_else(|| fail::<E>("incomplete manifest cursor trace"))?;
        let Json::Obj(fields) = &row else {
            return Err(fail("invalid manifest trace row"));
        };
        let stop = position(row.field("stop")?, pos, size)
            .filter(|_| count < budget)
            .ok_or_else(|| fail::<E>("invalid manifest position"))?;
        let Some(cursor) = fields.get("cursor") else {
            require(
                stop == size && proposals.next_line()?.is_none(),
                "manifest trace must finish at EOF",
            )?;
            break (row, stop);
        };
        require(pos < stop, "yielding manifest transition must advance")?;
        count += 1;
        let term = cursor_fields(cursor, &mut retained, &mut lines, count)?;
        require(fields.len() == 2, "unexpected manifest trace field")?;
        lines.push(format!("def s{count} : Cursor := {term}"));
        lines.push(format!(
            "theorem step{count} : Cursor.step physical s{} ⟨{pos}⟩ = \
             some (.yield s{count}, ⟨{stop}⟩) := by unfold Cursor.step; rw [reader]; with_unfolding_all rfl",
            count - 1
        ));
        pos = stop;
        if count % STEPS_PER_MODULE == 0 {
            lines.extend(scanned_prefix(start, count, initial, pos, budget));
            let module = format!("{scope}Steps{count}");
            emit(module.clone(), render(previous, &lines))?;
            *previous = module;
            start = count;
            lines.clear();
        }
    };
    if start != count {
        lines.extend(scanned_prefix(start, count, initial, pos, budget));
    }
    require(
        FIELDS.iter().all(|field| {
            retained
                .values
                .get(field)
                .is_some_and(|value| done.get(field).and_then(Json::as_str) == Some(value))
        }),
        "inconsistent final manifest fields",
    )?;
    require(
        done.as_object().is_some_and(|fields| {
            fields
                .keys()
                .all(|key| key == "stop" || FIELDS.contains(&key.as_str()))
        }),
        "unexpected manifest trace field",
    )?;
    let meta = "⟨value_name, value_version, value_edition⟩";
    lines.extend([
        format!(
            "theorem eof : Cursor.step physical s{count} ⟨{pos}⟩ = some (.done s{count}, ⟨{stop}⟩) \
             := by unfold Cursor.step; rw [reader]; with_unfolding_all rfl"
        ),
        format!("theorem parsed : read? physical = some {meta} := "),
        format!("  readMetadataFields (metadata := {meta})"),
        format!(
            "    (by unfold Cursor.start?; rw [reader]; with_unfolding_all rfl) ({budget_proof})"
        ),
        format!(
            "    (scanned{count}.trans (doneStep (n := {}) eof))",
            budget - count - 1
        ),
        "    (by unfold Cursor.document?; rw [reader]; with_unfolding_all rfl)".into(),
    ]);
    let module = format!("{scope}Reader");
    emit(module.clone(), render(previous, &lines))?;
    *previous = module;
    Ok(())
}

// --- The public program ------------------------------------------------------

fn public_program(
    text_module: &str,
    model_module: &str,
    sites: &Sites,
    package_count: usize,
) -> String {
    let (sites, checked) = match sites {
        Sites::Scan(scan) => (
            format!(
                "theorem scanSource : ExactModelSource.scanFiles sources Source.raw AssemblyText.mayHaveExactHeaders {{}} = .ok {{}} :=
  {scan}

attribute [local irreducible] ExactModelSource.scanFiles in
theorem exactSites (layout : PhysicalSources.Layout)
    (checked : ExactModelSource.scanFiles layout Source.raw AssemblyText.mayHaveExactHeaders {{}} = .ok {{}}) :
    ExactModelSource.check layout Source.raw = .ok () := by
  conv => lhs; whnf
  rw (config := {{transparency := .all}}) [checked]
  simp [pure, Except.pure]"
            ),
            "(exactSites sources scanSource)",
        ),
        Sites::Walk(walk) => (
            format!(
                "theorem exactSites : ExactModelSource.check sources Source.raw = .ok () :=
  VastitasOracle.ScanRequests.check_of_replay Source.request.property (by decide +kernel) fromDisk
    {walk}
    (by decide +kernel)"
            ),
            "exactSites",
        ),
    };
    let header_proof = if package_count > INLINE_PACKAGES {
        "sameHeader"
    } else {
        "by with_unfolding_all rfl"
    };
    let metadata = if package_count > 0 {
        let cons: Vec<String> = (0..package_count)
            .map(|i| format!("  refine List.forall_mem_cons.mpr ⟨metadata{i}, ?_⟩"))
            .collect();
        format!(
            "theorem checkedMetadata : Wire.mismatchedManifest? sources Source.raw = none := by
  apply allManifests
{}
  simp",
            cons.join("\n")
        )
    } else {
        "theorem checkedMetadata : Wire.mismatchedManifest? sources Source.raw = none := by
  have flat : (Source.raw.root == flatPackageId.source) = true := by decide
  simp [Wire.mismatchedManifest?, flat]"
            .into()
    };
    format!(
        "import {text_module}
import {model_module}
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
open Lean VastitasKernel ResourceSource VastitasOracle.CertificatePublicSource

{sites}

{metadata}

theorem sourceHeader : Wire.requestFields wire = Wire.requestFields Source.headerWire := {header_proof}

theorem publicSource : (Wire.program wire).isOk = true := by
  apply program_of_sources (raw := Source.raw) _ Source.identities Source.operators physicalInputs
    checkedMetadata {checked}
  calc Wire.decodeFields wire = Wire.decodeFields Source.headerWire := by unfold Wire.decodeFields; rw [sourceHeader]
       _ = _ := Source.fields

def sourceObligation : Prop := (Wire.program wire).isOk = true ∧ obligation
end VastitasProof
"
    )
}

#[cfg(test)]
mod tests {
    use super::super::generate::PhysicalInputs;
    use super::super::generate::tests::{
        Scratch, assert_same, check_generation, file_name, fixture, flat_inputs, package_inputs,
        pairs, recorded_inputs, text, write_files,
    };
    use super::*;
    use std::fs;

    /// Fixtures of `dump_modules.py --require-source-program`.
    const FIXTURES: [&str; 17] = [
        "branch-flow",
        "entry-status",
        "assembled-bool",
        "boxed-library",
        "unary-lookup",
        "binary-lookup",
        "static-call",
        "finite-lookup",
        "storage-payloads",
        "source-package",
        "source-dependency",
        "source-width",
        "source-files",
        "source-texts",
        "source-scanned",
        "source-scanned-single",
        "source-request",
    ];

    type TraceEdit<'a> = Box<dyn FnOnce(&mut Vec<String>) + 'a>;
    type ProgramEdit<'a> = Box<dyn Fn(&mut Program) + 'a>;

    /// The arguments of `program_modules` that a fixture records.
    #[derive(Clone)]
    struct Program {
        inputs: PhysicalInputs,
        model_module: &'static str,
        traces: BTreeMap<Vec<u8>, PathBuf>,
        scan_traces: BTreeMap<Vec<u8>, PathBuf>,
        requests: Option<PathBuf>,
        package_paths: Vec<Vec<u8>>,
        texts: Vec<String>,
    }

    /// The fixture's program, with each recorded trace written to `dir`.
    fn program(fixture: &Json, dir: &Path) -> Program {
        let inputs = recorded_inputs(fixture);
        let package_paths = if fixture.get("manifest") == Some(&Json::Bool(true)) {
            inputs
                .graph
                .packages
                .iter()
                .map(|package| package.path.as_bytes().to_vec())
                .collect()
        } else {
            Vec::new()
        };
        let model = parse_json(fixture.str_field("model").unwrap()).unwrap();
        let model_module = match model.get("kind").and_then(Json::as_str) {
            Some("flow") => "FlowPrinting",
            Some("finite") => "FinitePrinting",
            Some("storage") => "StorageGraph",
            Some("entry") => "EntryPrinting",
            Some("dispatch") => "DispatchPrinting",
            Some("library") => "LibraryPrinting",
            Some("forward") => "ForwardPrinting",
            Some("lookup") => "LookupPrinting",
            Some("binary") => "BinaryPrinting",
            _ => "Authority",
        };
        // Each recorded trace in a file of the scratch directory.
        let traces_of = |field: &str, stem: &str| {
            let mut traces = BTreeMap::new();
            for (index, recorded) in fixture.array_field(field).unwrap().iter().enumerate() {
                let [path, trace] = recorded.as_array().unwrap() else {
                    panic!("expected [path, trace]")
                };
                let file = dir.join(format!("{stem}{index}.jsonl"));
                fs::write(&file, text(trace)).unwrap();
                assert!(traces.insert(file_name(path), file).is_none());
            }
            traces
        };
        let traces = traces_of("manifest_traces", "manifest");
        let scan_traces = traces_of("scan_traces", "scan");
        // The trace of the package walk of a request, when the program has one.
        let requests = fixture.get("request_trace").map(|trace| {
            let file = dir.join("requests.jsonl");
            fs::write(&file, text(trace)).unwrap();
            file
        });
        Program {
            inputs,
            model_module,
            traces,
            scan_traces,
            requests,
            package_paths,
            texts: fixture
                .array_field("source_texts")
                .unwrap()
                .iter()
                .map(text)
                .collect(),
        }
    }

    /// The modules emitted before `program_modules` returned, and its result.
    fn generate(p: &Program) -> (Vec<(String, String)>, Result<(), String>) {
        let mut modules = Vec::new();
        let result = program_modules(
            &p.inputs.files,
            p.model_module,
            &p.traces,
            &p.scan_traces,
            p.requests.as_deref(),
            &p.package_paths,
            &p.texts,
            &mut |name, text| {
                modules.push((name, text));
                Ok::<(), String>(())
            },
        );
        (modules, result)
    }

    fn rejection(p: &Program) -> String {
        generate(p).1.expect_err("expected a rejection")
    }

    #[test]
    fn program_fixtures_match_python() {
        for name in FIXTURES {
            let fixture = fixture(name);
            assert_eq!(
                fixture.get("require_source_program"),
                Some(&Json::Bool(true))
            );
            let recorded = recorded_inputs(&fixture);
            // The physical layout read from disk is the reference's.
            let copy = Scratch::new(name);
            write_files(&fixture, &copy.0);
            let read = if fixture.get("manifest") == Some(&Json::Bool(true)) {
                package_inputs(&fixture, &copy.0).unwrap()
            } else {
                flat_inputs(&fixture, &copy.0).unwrap()
            };
            assert_eq!(read, recorded, "{name}: physical inputs");
            check_generation(name, &fixture, &recorded);
            let traces = Scratch::new(&format!("{name}-traces"));
            let program = program(&fixture, &traces.0);
            let (modules, result) = generate(&program);
            result.unwrap();
            assert_same(
                &modules,
                &pairs(fixture.field("program_modules").unwrap()),
                name,
            );
        }
    }

    /// Expected texts from `manifest_source.cursor_fields` of the reference,
    /// for the geometry, setting and role fields that no boxed source program
    /// can use.
    #[test]
    fn cursor_fields_match_python() {
        let rows = [
            (
                r#"{"tableField": ["setting", "scheme"], "inlineTables": ["geometry", ["role", ["scheme", "origin"]], ["dependencyPath", ["dep", 3, 6]]], "hasSourceRoot": false, "endValue": true, "tables": [[["geometry_compat"], "header"], [["geometry_compat", "scheme"], "dotted"]], "geometry": [[["scheme", "origin"], ["pkg::origin", 10, 21]], [["point"], ["pkg::Point \"q\"", 30, 340282366920938463463374607431768211457]]]}"#,
                r#"{ tableField := .setting "scheme", inlineTables := [.geometry, .role ["scheme", "origin"], .dependencyPath ⟨"dep", 3, 6⟩], tables := tables1, decls := { geometry := some geometry1 }, endValue := true }"#,
            ),
            (
                r#"{"tableField": "dependencies", "inlineTables": [], "hasSourceRoot": true, "endValue": false, "dependency": ["dep", [["dep", 1, 4], ["../dep", 7, 15]]], "name": "app", "version": "0.1.0"}"#,
                "{ tableField := .dependencies, inlineTables := [], tables := tables1, decls := { deps := deps2, geometry := some geometry1 }, name := some value_name, version := some value_version, hasSourceRoot := true }",
            ),
            (
                r#"{"tableField": ["dependency", ["other", 20, 25]], "inlineTables": [], "hasSourceRoot": true, "endValue": false, "dependency": ["other", null], "edition": "2026", "tables": [], "geometry": []}"#,
                r#"{ tableField := .dependency ⟨"other", 20, 25⟩, inlineTables := [], tables := tables3, decls := { deps := deps3, geometry := some geometry3 }, name := some value_name, version := some value_version, edition := some value_edition, hasSourceRoot := true }"#,
            ),
        ];
        let mut retained = Retained::default();
        let mut lines = Vec::new();
        for (index, (row, term)) in rows.iter().enumerate() {
            let row = parse_json(row).unwrap();
            assert_eq!(
                cursor_fields(&row, &mut retained, &mut lines, index + 1).unwrap(),
                *term
            );
        }
        assert_eq!(
            lines,
            [
                r#"def tables1 : Tables := ((({} : Tables).insert ["geometry_compat"] .header).insert ["geometry_compat", "scheme"] .dotted)"#,
                r#"def geometry1 : List (List String × Written) := [(["scheme", "origin"], ⟨"pkg::origin", 10, 21⟩), (["point"], ⟨"pkg::Point \"q\"", 30, 340282366920938463463374607431768211457⟩)]"#,
                r#"def deps2 := ({} : Std.TreeMap String (Option Dependency)).insert "dep" (some ⟨⟨"dep", 1, 4⟩, ⟨"../dep", 7, 15⟩⟩)"#,
                r#"def value_name : String := "app""#,
                r#"def value_version : String := "0.1.0""#,
                "def tables3 : Tables := tables1",
                r#"def deps3 := deps2.insert "other" none"#,
                "def geometry3 : List (List String × Written) := []",
                r#"def value_edition : String := "2026""#,
            ]
        );
    }

    /// Expected texts from `source_program.index_modules` of the reference:
    /// paths of several lengths and a path that is not UTF-8, and enough
    /// manifests to split the lookup modules.
    #[test]
    fn manifest_lookup_matches_python() {
        let rows: Vec<(&[u8], usize)> = vec![
            (b"/p/b/Vastitas.toml", 4),
            (b"/p/Vastitas.toml", 0),
            (b"/p/\xff/Vastitas.toml", 2),
            (b"/p/a/Vastitas.toml", 7),
        ];
        let mut previous = "QuietPrev".to_owned();
        let mut modules = Vec::new();
        index_modules(&mut previous, rows, &mut |name, text| {
            modules.push((name, text));
            Ok::<(), String>(())
        })
        .unwrap();
        let expected = "import QuietPrev
import VastitasOracle.CertificateManifests
namespace VastitasProof.ManifestLookup
def find0 (key : Nat) : Option Nat := match compare key 0x16c6d6f742e73617469747361562f702f with | .lt => none | .eq => some 0 | .gt => none
def find1 (key : Nat) : Option Nat := match compare key 0x16c6d6f742e73617469747361562f612f702f with | .lt => find0 key | .eq => some 7 | .gt => none
def find3 (key : Nat) : Option Nat := match compare key 0x16c6d6f742e73617469747361562fff2f702f with | .lt => none | .eq => some 2 | .gt => none
def find2 (key : Nat) : Option Nat := match compare key 0x16c6d6f742e73617469747361562f622f702f with | .lt => find1 key | .eq => some 4 | .gt => find3 key
def byPath (owner : String) : Option Nat := let key := VastitasOracle.CertificateManifests.key owner; find2 key
end VastitasProof.ManifestLookup
";
        assert_same(
            &modules,
            &[("ManifestLookup0".to_owned(), expected.to_owned())],
            "lookup",
        );
        assert_eq!(previous, "ManifestLookup0");

        let paths: Vec<Vec<u8>> = (0..130)
            .map(|i| format!("/p/{i:03}/Vastitas.toml").into_bytes())
            .collect();
        let rows = paths.iter().map(Vec::as_slice).zip(0..).collect();
        let mut modules = Vec::new();
        index_modules(&mut "X".to_owned(), rows, &mut |name, text| {
            modules.push((name, text.lines().count()));
            Ok::<(), String>(())
        })
        .unwrap();
        assert_eq!(
            modules,
            [
                ("ManifestLookup0".to_owned(), 132),
                ("ManifestLookup128".to_owned(), 7)
            ]
        );
    }

    /// Shapes that the reference accepts loosely or rejects with its own
    /// messages. Each fails closed here.
    #[test]
    fn cursor_fields_reject_malformed_proposals() {
        let base = r#""tableField": "package", "inlineTables": [], "hasSourceRoot": false, "endValue": false"#;
        let cases = [
            // The reference iterates an object's keys or ignores extra items.
            (r#""inlineTables": {"root": 1}"#, "unknown manifest field"),
            (
                r#""tableField": {"setting": 1, "abc": 2}"#,
                "unknown manifest field",
            ),
            (r#""tableField": ["setting", 1]"#, "unknown manifest field"),
            (r#""tableField": "other""#, "unknown manifest field"),
            (
                r#""dependency": ["dep", [["dep", 1, 4], ["dep", 5, 8], 0]]"#,
                "invalid manifest value or span",
            ),
            (
                r#""dependency": ["dep", null, 0]"#,
                "invalid dependency alias",
            ),
            (r#""dependency": [1, null]"#, "invalid dependency alias"),
            (
                r#""dependency": ["dep", [["dep", 4, 1], ["dep", 5, 8]]]"#,
                "invalid manifest value or span",
            ),
            (
                r#""dependency": ["dep", [["dep", -1, 1], ["dep", 5, 8]]]"#,
                "invalid manifest value or span",
            ),
            (
                r#""dependency": ["dep", [["dep", 1.0, 2], ["dep", 5, 8]]]"#,
                "invalid manifest value or span",
            ),
            (
                r#""tables": [[["package"], "header", 0]]"#,
                "unknown manifest table form",
            ),
            (
                r#""tables": [[["package"], "other"]]"#,
                "unknown manifest table form",
            ),
            (r#""tables": [["package", "header"]]"#, "invalid TOML path"),
            (r#""tables": "ab""#, "unknown manifest table form"),
            (
                r#""geometry": [[["a"], ["b", 0, 1], 2]]"#,
                "invalid TOML path",
            ),
            (r#""name": 1"#, "repeated or invalid manifest value"),
            (r#""hasSourceRoot": 1"#, "invalid manifest cursor flag"),
            (r#""extra": true"#, "unexpected manifest cursor field"),
        ];
        for (change, message) in cases {
            let key = &change[..change.find(':').unwrap()];
            let fields: Vec<&str> = base
                .split(", ")
                .filter(|field| !field.starts_with(key))
                .chain([change])
                .collect();
            let row = parse_json(&format!("{{{}}}", fields.join(", "))).unwrap();
            let error = cursor_fields(&row, &mut Retained::default(), &mut Vec::new(), 1)
                .expect_err(change);
            assert_eq!(error, message, "{change}");
        }
        // A value may not repeat.
        let mut retained = Retained::default();
        let row = parse_json(&format!(r#"{{{base}, "name": "a"}}"#)).unwrap();
        cursor_fields(&row, &mut retained, &mut Vec::new(), 1).unwrap();
        assert_eq!(
            cursor_fields(&row, &mut retained, &mut Vec::new(), 2).unwrap_err(),
            "repeated or invalid manifest value"
        );
    }

    /// The `source-dependency` program with the root manifest's trace
    /// replaced by `edit` of its lines.
    fn edited(
        p: &Program,
        dir: &Path,
        edit: impl FnOnce(&mut Vec<String>),
    ) -> (Program, Vec<(String, String)>, String) {
        let root = p.package_paths[1].clone();
        let mut lines: Vec<String> = fs::read_to_string(&p.traces[&root])
            .unwrap()
            .lines()
            .map(str::to_owned)
            .collect();
        edit(&mut lines);
        let file = dir.join("edited.jsonl");
        fs::write(
            &file,
            lines
                .iter()
                .map(|line| format!("{line}\n"))
                .collect::<String>(),
        )
        .unwrap();
        let mut q = p.clone();
        q.traces.insert(root, file);
        let (modules, result) = generate(&q);
        (q, modules, result.expect_err("expected a rejection"))
    }

    #[test]
    fn malformed_traces_fail_closed() {
        let fixture = fixture("source-dependency");
        let scratch = Scratch::new("traces");
        let p = program(&fixture, &scratch.0);
        let root = &p.inputs.files[0];
        assert_eq!(root.name, p.package_paths[1]);
        assert_eq!(root.text.len(), 101);
        let replace = |line: usize, from: &'static str, to: &'static str| {
            move |lines: &mut Vec<String>| {
                assert!(lines[line].contains(from), "{from}");
                lines[line] = lines[line].replacen(from, to, 1);
            }
        };
        let last = |lines: &mut Vec<String>| lines.len() - 1;
        let cases: Vec<(TraceEdit<'_>, &str)> = vec![
            (
                Box::new(|l| l[0] = "\"0\"".into()),
                "invalid initial manifest position",
            ),
            (
                Box::new(|l| l[0] = "0.0".into()),
                "invalid initial manifest position",
            ),
            (
                Box::new(|l| l[0] = "-1".into()),
                "invalid initial manifest position",
            ),
            (
                Box::new(|l| l[0] = "102".into()),
                "invalid initial manifest position",
            ),
            (
                Box::new(|l| l[0] = "true".into()),
                "invalid initial manifest position",
            ),
            (
                Box::new(replace(1, "\"stop\":9}", "\"stop\":102}")),
                "invalid manifest position",
            ),
            (
                Box::new(replace(1, "\"stop\":9}", "\"stop\":\"9\"}")),
                "invalid manifest position",
            ),
            (
                Box::new(replace(2, "\"stop\":10}", "\"stop\":5}")),
                "invalid manifest position",
            ),
            (
                Box::new(replace(1, "\"stop\":9}", "\"stop\":0}")),
                "yielding manifest transition must advance",
            ),
            (
                Box::new(replace(1, "\"stop\":9}", "\"stop\":9,\"extra\":0}")),
                "unexpected manifest trace field",
            ),
            (
                Box::new(|l| l[1] = "[9]".into()),
                "invalid manifest trace row",
            ),
            (
                Box::new(|l| l.truncate(1)),
                "incomplete manifest cursor trace",
            ),
            (Box::new(|l| l.clear()), "incomplete manifest cursor trace"),
            (
                Box::new(move |l| {
                    let n = last(l);
                    l.truncate(n)
                }),
                "incomplete manifest cursor trace",
            ),
            (
                Box::new(|l| l.push(String::new())),
                "manifest trace must finish at EOF",
            ),
            (
                Box::new(|l| {
                    let done = l[l.len() - 1].clone();
                    l.push(done)
                }),
                "manifest trace must finish at EOF",
            ),
            (
                Box::new(move |l| {
                    let n = last(l);
                    l[n] = l[n].replacen("\"stop\":101", "\"stop\":100", 1)
                }),
                "invalid manifest position",
            ),
            (
                // The document ends before the physical end of the manifest.
                Box::new(move |l| {
                    let n = last(l);
                    assert!(l[n - 1].ends_with("\"stop\":101}"));
                    l[n] = l[n].replacen("\"stop\":101", "\"stop\":100", 1);
                    l.remove(n - 1);
                }),
                "manifest trace must finish at EOF",
            ),
            (
                Box::new(move |l| {
                    let n = last(l);
                    l[n] = l[n].replacen("\"app\"", "\"other\"", 1)
                }),
                "inconsistent final manifest fields",
            ),
            (
                Box::new(move |l| {
                    let n = last(l);
                    l[n] = l[n].replacen("\"name\":\"app\",", "", 1)
                }),
                "inconsistent final manifest fields",
            ),
            (
                Box::new(move |l| {
                    let n = last(l);
                    l[n] = l[n].replacen("{", "{\"extra\":0,", 1)
                }),
                "unexpected manifest trace field",
            ),
            (
                Box::new(|l| l[1].push('\r')),
                "carriage return in a manifest trace",
            ),
            (Box::new(|l| l[1].push_str(" {}")), "invalid JSON"),
        ];
        for (index, (edit, message)) in cases.into_iter().enumerate() {
            let (_, _, error) = edited(&p, &scratch.0, edit);
            assert!(error.contains(message), "case {index}: {error}");
        }
        // A trace without its final newline, and one that is not UTF-8.
        let root_path = p.package_paths[1].clone();
        let mut bytes = fs::read(&p.traces[&root_path]).unwrap();
        bytes.pop();
        for (contents, message) in [
            (bytes.clone(), "manifest trace line without a final newline"),
            (
                [b"0\n\xff\n".as_slice(), &bytes].concat(),
                "manifest trace is not UTF-8",
            ),
        ] {
            let file = scratch.0.join("bytes.jsonl");
            fs::write(&file, contents).unwrap();
            let mut q = p.clone();
            q.traces.insert(root_path.clone(), file);
            assert_eq!(rejection(&q), message);
        }
        // A missing trace file.
        let mut q = p.clone();
        q.traces
            .insert(root_path.clone(), scratch.0.join("missing.jsonl"));
        assert!(rejection(&q).starts_with("cannot read a manifest trace"));
        // The modules before the failing proposal are already handed on, in
        // the reference's order.
        let (_, modules, _) = edited(&p, &scratch.0, |l| {
            let n = l.len() - 1;
            l.truncate(n);
        });
        let expected = pairs(fixture.field("program_modules").unwrap());
        let names: Vec<&str> = modules.iter().map(|m| m.0.as_str()).collect();
        assert_eq!(
            names,
            [
                "SourceText0",
                "ManifestLookup0",
                "QuietFiles5",
                "Manifest1Steps8",
                "Manifest1Steps16"
            ]
        );
        assert_same(&modules, &expected[..modules.len()], "partial");
    }

    #[test]
    fn malformed_request_traces_fail_closed() {
        let fixture = fixture("source-request");
        let scratch = Scratch::new("requests");
        let p = program(&fixture, &scratch.0);
        let trace = p.requests.clone().unwrap();
        let lines: Vec<String> = fs::read_to_string(&trace)
            .unwrap()
            .lines()
            .map(str::to_owned)
            .collect();
        assert_eq!(lines.len(), 4);
        let replace = |line: usize, from: &'static str, to: &'static str| {
            move |lines: &mut Vec<String>| {
                assert!(lines[line].contains(from), "{from}");
                lines[line] = lines[line].replacen(from, to, 1);
            }
        };
        let cases: Vec<(TraceEdit<'_>, &str)> = vec![
            (
                Box::new(replace(0, "true", "1")),
                "request trace differs from the package manifests",
            ),
            (
                Box::new(|l| l.swap(0, 1)),
                "request trace differs from the package manifests",
            ),
            (
                Box::new(replace(1, "\"entry\":true", "\"entry\":true,\"extra\":0")),
                "unexpected request trace field",
            ),
            (
                Box::new(replace(1, "\"entry\":true", "\"entry\":1")),
                "invalid request entry",
            ),
            (
                Box::new(replace(1, "\"headers\":[124,160", "\"headers\":[160,124")),
                "invalid request keys",
            ),
            (
                Box::new(replace(1, "1072,1109]", "1072,5000]")),
                "invalid request keys",
            ),
            (
                Box::new(replace(1, "\"calls\":[]", "\"calls\":{}")),
                "invalid request keys",
            ),
            (
                Box::new(replace(1, "\"before\":{", "\"before\":{\"extra\":[],")),
                "invalid request tables",
            ),
            (
                Box::new(replace(
                    1,
                    "\"external\":[[\"helpers\"]]",
                    "\"external\":[\"helpers\"]",
                )),
                "invalid external modules",
            ),
            (
                Box::new(replace(1, "\"pushed\":[[\"helpers\"]]", "\"pushed\":[[1]]")),
                "invalid scan path",
            ),
            (
                Box::new(replace(1, "\"steps\":12", "\"steps\":0")),
                "invalid scan segment steps",
            ),
            (
                Box::new(replace(1, "\"pos\":285", "\"pos\":2000")),
                "invalid scan position",
            ),
            (
                Box::new(replace(1, "\"steps\":12", "\"steps\":12,\"extra\":0")),
                "unexpected request segment field",
            ),
            (
                Box::new(replace(
                    1,
                    "\"last\":{\"pushed\":[],\"steps\":1}",
                    "\"last\":{\"steps\":1}",
                )),
                "invalid request scan",
            ),
            // The text `mod b;\n` of module `helpers` pushes `helpers::b`,
            // whose names are longer than the text: the row's path is
            // inherited, and only the names after it come from the text.
            (
                Box::new(replace(
                    2,
                    "\"external\":[[\"helpers\",\"b\"]]",
                    "\"external\":[[\"other\",\"b\"]]",
                )),
                "invalid external modules",
            ),
            (
                Box::new(replace(
                    2,
                    "\"pushed\":[[\"helpers\",\"b\"]]",
                    "\"pushed\":[[\"helpers\"]]",
                )),
                "invalid external modules",
            ),
            (
                Box::new(replace(
                    2,
                    "\"pushed\":[[\"helpers\",\"b\"]]",
                    "\"pushed\":[[\"helpers\",\"bbbb\",\"cccc\"]]",
                )),
                "invalid external modules",
            ),
            (Box::new(|l| l.truncate(3)), "invalid request trace row"),
            (
                Box::new(|l| {
                    let row = l[3].clone();
                    l.push(row)
                }),
                "request trace must end with the last physical file",
            ),
        ];
        for (index, (edit, message)) in cases.into_iter().enumerate() {
            let mut edited = lines.clone();
            edit(&mut edited);
            let file = scratch.0.join("edited-requests.jsonl");
            fs::write(
                &file,
                edited
                    .iter()
                    .map(|line| format!("{line}\n"))
                    .collect::<String>(),
            )
            .unwrap();
            let mut q = p.clone();
            q.requests = Some(file);
            let rejected = generate(&q)
                .1
                .expect_err(&format!("case {index} was accepted"));
            assert_eq!(rejected, message, "case {index}");
        }
        // A flat program has no package walk.
        let scanned = program(&self::fixture("source-scanned-single"), &scratch.0);
        let mut flat = scanned.clone();
        flat.scan_traces.clear();
        flat.requests = Some(trace);
        assert_eq!(
            rejection(&flat),
            "public source proof scans exact declarations and realizations only in package programs"
        );
    }

    #[test]
    fn inconsistent_inputs_fail_closed() {
        let fixture = fixture("source-dependency");
        let scratch = Scratch::new("inputs");
        let p = program(&fixture, &scratch.0);
        let root = p.package_paths[1].clone();
        let entry = p
            .inputs
            .files
            .iter()
            .find(|file| file.name == b"app@0.1.0/main.vast")
            .unwrap()
            .name
            .clone();
        let cases: Vec<(ProgramEdit<'_>, &str)> = vec![
            (
                Box::new(|q| q.inputs.files.clear()),
                "missing physical inputs",
            ),
            (
                Box::new(|q| {
                    q.traces.remove(&root);
                }),
                "missing manifest trace of a package manifest",
            ),
            (
                Box::new(|q| {
                    let trace = q.traces[&root].clone();
                    q.traces.insert(entry.clone(), trace);
                }),
                "manifest trace of a file that is no package manifest",
            ),
            (
                Box::new(|q| q.package_paths.push(root.clone())),
                "repeated package manifest",
            ),
            (
                Box::new(|q| {
                    let path = b"none@0.1.0/Vastitas.toml".to_vec();
                    let trace = q.traces[&root].clone();
                    q.traces.insert(path.clone(), trace);
                    q.package_paths.push(path);
                }),
                "a package manifest must be exactly one physical input",
            ),
            (
                Box::new(|q| {
                    let file = q.inputs.files[0].clone();
                    q.inputs.files.push(file);
                }),
                "a package manifest must be exactly one physical input",
            ),
            (
                Box::new(|q| {
                    q.texts.pop();
                }),
                "source texts differ from the physical files",
            ),
            (
                Box::new(|q| q.texts.push("// not a physical file\n".into())),
                "source texts differ from the physical files",
            ),
            (
                Box::new(|q| q.texts.swap(0, 1)),
                "source texts differ from the physical files",
            ),
            (
                Box::new(|q| q.texts[0].push(' ')),
                "source texts differ from the physical files",
            ),
            // A manifest is no source text, and a flat program has no manifest.
            (
                Box::new(|q| {
                    let manifest = q.inputs.files[0].text.clone();
                    q.texts.insert(0, manifest);
                }),
                "source texts differ from the physical files",
            ),
            (
                Box::new(|q| q.package_paths.clear()),
                "manifest trace of a file that is no package manifest",
            ),
        ];
        for (index, (edit, message)) in cases.into_iter().enumerate() {
            let mut q = p.clone();
            edit(&mut q);
            let (modules, result) = generate(&q);
            assert_eq!(result.unwrap_err(), message, "case {index}");
            assert!(
                modules.is_empty(),
                "case {index}: no module before the checks"
            );
        }
        // A single physical input must be the one source text.
        let mut single = p.clone();
        single.inputs.files.truncate(1);
        single.traces.clear();
        single.package_paths.clear();
        single.texts = vec![single.inputs.files[0].text.clone()];
        let (_, result) = generate(&single);
        result.unwrap();
        single.texts.clear();
        assert_eq!(
            rejection(&single),
            "source texts differ from the physical files"
        );
        // A package manifest alone has no source text to scan.
        let mut manifest_only = p.clone();
        manifest_only.inputs.files.truncate(1);
        manifest_only.package_paths.remove(0);
        manifest_only.traces.retain(|path, _| *path == root);
        manifest_only.texts.clear();
        let (modules, result) = generate(&manifest_only);
        assert_eq!(
            result.unwrap_err(),
            "a single physical input must be a source text"
        );
        assert!(modules.is_empty());
    }
}
