//! Explicit path-package loading. Namespace references remain unresolved in the
//! wire request: only Lean can accept them and assign function identities.
use crate::frontend;
use crate::ir::{PROTOCOL, Span};
use crate::limits::{MAX_MODULE_NESTING, MAX_PACKAGE_NESTING};
use crate::namespace::Module;
use crate::sources::{OutputIdentity, RootSource, Sources, shown, shown_text};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::ffi::OsString;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

/// The sole admitted source edition, including synthesized flat packages.
const EDITION: &str = "2026";

#[derive(Debug, Serialize)]
struct Dependency {
    alias: String,
    target: String,
}

#[derive(Debug, Serialize)]
struct Package {
    source: String,
    name: String,
    version: String,
    edition: String,
    dependencies: Vec<Dependency>,
    modules: Vec<Module>,
    #[serde(skip_serializing_if = "Option::is_none")]
    geometry_compat: Option<crate::indexed::WireGeometryProfile>,
}

/// A request of the wire schema epoch `ir::PROTOCOL` (#533): every request
/// is a package request.
#[derive(Debug, Serialize)]
pub(crate) struct Program {
    version: u32,
    file: String,
    root: String,
    root_source: RootSource,
    packages: Vec<Package>,
    /// The optional field `legacy_geometry`: the kernel appends its
    /// compatibility profile of the legacy geometry (`Scheme`, `Point`, …) to
    /// the program ([`legacy_geometry`]). Written only when it is `true`.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    legacy_geometry: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    package: Metadata,
    #[serde(default)]
    dependencies: BTreeMap<String, PathDependency>,
    geometry_compat: Option<crate::indexed::GeometryProfile>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Metadata {
    name: String,
    version: String,
    root: PathBuf,
    edition: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PathDependency {
    path: PathBuf,
}

struct Loader {
    sources: Sources,
    packages: Vec<Package>,
    // Sources of `packages`, so a shared dependency is found in constant time,
    // each with the number of packages on the longest chain of dependencies
    // that starts at it, itself included. A shared package counts toward
    // `MAX_PACKAGE_NESTING` on every chain that reaches it, not only on the
    // chain that loads it first (#828).
    loaded: HashMap<String, usize>,
    /// The label of each loaded manifest by its canonical path, so that one
    /// manifest that two aliases reach is one package.
    labels: HashMap<PathBuf, String>,
    /// The canonical manifest of each label. Two manifests with one name and
    /// version are an error, since their labels would coincide (#1046).
    manifests: HashMap<String, PathBuf>,
    active: HashSet<PathBuf>,
    output: Option<OutputIdentity>,
    module_count: usize,
    /// On-disk entry names per directory, read once for exact-name lookup.
    listings: HashMap<PathBuf, HashSet<OsString>>,
}

// Count logical modules across the selected closure, including inline modules
// and independent uses of the same file. A depth limit alone cannot bound fanout.
const MAX_LOADED_MODULES: usize = 4096;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Existence {
    Missing,
    Exact,
    /// The path resolves, but some component's on-disk name differs (in case).
    CaseMismatch,
}

/// Whether `base` joined with `names` exists with exactly these entry names.
/// Case-insensitive filesystems (default macOS APFS) would otherwise resolve
/// `mod Math;` to `math.vast`, or load one file for both `mod a;` and `mod A;`.
/// Directory listings are cached, so sibling modules cost one `read_dir`.
/// A path whose directory component is a regular file is missing: an
/// unrelated file `math` rules out `math/mod.vast`, not `math.vast` (#795).
/// A path that ends at a directory is missing as well: a directory
/// `math.vast` is no source file and leaves `math/mod.vast` the only
/// candidate of `mod math;` (#830).
fn existence(
    listings: &mut HashMap<PathBuf, HashSet<OsString>>,
    base: &Path,
    names: &[OsString],
) -> std::io::Result<Existence> {
    let path = names
        .iter()
        .fold(base.to_path_buf(), |path, name| path.join(name));
    match std::fs::metadata(&path) {
        Ok(metadata) if metadata.is_dir() => return Ok(Existence::Missing),
        Ok(_) => {}
        Err(error)
            if matches!(
                error.kind(),
                std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
            ) =>
        {
            return Ok(Existence::Missing);
        }
        Err(error) => return Err(error),
    }
    let mut directory = base.to_path_buf();
    for name in names {
        if !listings.contains_key(&directory) {
            let entries = std::fs::read_dir(&directory)?
                .map(|entry| entry.map(|entry| entry.file_name()))
                .collect::<std::io::Result<HashSet<_>>>()?;
            listings.insert(directory.clone(), entries);
        }
        if !listings[&directory].contains(name) {
            return Ok(Existence::CaseMismatch);
        }
        directory.push(name);
    }
    Ok(Existence::Exact)
}

/// The message of a TOML error as an `E_MANIFEST` error shows it. toml puts
/// the parts of a message on lines of their own, and a message can quote a key
/// or a string of the manifest. A key or a string holds a line feed only
/// through an escape or in a multi-line string. So in a manifest without a
/// backslash and without a multi-line string, every line feed of the message
/// is toml's own and stays a line break. In any other manifest a line feed may
/// be manifest text, and each one is named like every other control.
fn shown_message(source: &str, message: &str) -> String {
    if source.contains('\\') || source.contains("\"\"\"") || source.contains("'''") {
        shown_text(message)
    } else {
        let lines: Vec<String> = message.split('\n').map(shown_text).collect();
        lines.join("\n")
    }
}

/// The four lines that toml writes ahead of the message of an error with a
/// position, shown as `shown_text` shows manifest text:
///
/// ```text
/// TOML parse error at line 4, column 22
///   |
/// 4 | root = "main.vast" # …
///   |                      ^
/// ```
///
/// The third quotes the line of the manifest, and the carets of the fourth
/// mark the place in it. A name such as `<U+001B>` is wider than the character
/// it replaces. The carets therefore move right by what the names ahead of the
/// place add, and widen by what the names under them add. A line without such
/// characters is shown as toml renders it: toml counts the place in bytes, so
/// its carets run past a place that holds characters of several bytes, and
/// they still do. The carriage return of a CR LF line end is no part of the
/// quoted line. `None` when `rendered` has another shape or does not quote
/// the line of `source` that it numbers.
fn shown_position(source: &str, rendered: &str) -> Option<String> {
    let mut lines = rendered.splitn(5, '\n');
    let (header, bar, quoted, marks) = (lines.next()?, lines.next()?, lines.next()?, lines.next()?);
    // The message follows.
    lines.next()?;
    let (number, line) = quoted.split_once(" | ")?;
    let (margin, marks) = marks.split_once('|')?;
    let carets = marks.trim_start_matches(' ');
    // The caret under the first character of the line follows one space.
    let column = (marks.len() - carets.len()).checked_sub(1)?;
    let index = number.parse::<usize>().ok()?.checked_sub(1)?;
    if !header.starts_with(&format!("TOML parse error at line {number}, column "))
        || bar.trim_start_matches(' ') != "|"
        || !margin.bytes().all(|byte| byte == b' ')
        || carets.is_empty()
        || !carets.bytes().all(|byte| byte == b'^')
        || source.split('\n').nth(index) != Some(line)
    {
        return None;
    }
    let line = line.strip_suffix('\r').unwrap_or(line);
    let ahead: String = line.chars().take(column).collect();
    let marked: String = line.chars().skip(column).take(carets.len()).collect();
    let widening = |text: &str| shown_text(text).chars().count() - text.chars().count();
    Some(format!(
        "{}\n{bar}\n{number} | {}\n{margin}|{}{}",
        shown_text(header),
        shown_text(line),
        " ".repeat(column + 1 + widening(&ahead)),
        "^".repeat(carets.len() + widening(&marked)),
    ))
}

/// A TOML error as an `E_MANIFEST` error shows it: toml's rendering, with the
/// text of the manifest shown as `shown_text` shows it. A manifest without a
/// character that `shown_text` names prints as toml renders it, apart from
/// the carriage returns of CR LF line ends.
fn manifest_error(source: &str, error: &toml::de::Error) -> String {
    let rendered = error.to_string();
    let position = error.span().and_then(|_| shown_position(source, &rendered));
    match position {
        Some(position) => format!("{position}\n{}\n", shown_message(source, error.message())),
        // Without a position toml writes the message and the keys that lead
        // to the place, which are manifest text as well.
        None => {
            let text = rendered.strip_suffix('\n').unwrap_or(&rendered);
            format!("{}\n", shown_message(source, text))
        }
    }
}

fn canonical(path: &Path) -> Result<PathBuf, String> {
    path.canonicalize()
        .map_err(|error| format!("E_INPUT: cannot read {}: {error}", shown(path)))
}

/// Whether `name` can name a package: ASCII letters, digits, `_` and `-`. A
/// package's label `name@version/` starts the names of its files in the
/// request, so a name holds no `@`, `/` or `:` (#1046).
fn package_name(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'-')
}

fn identifier(name: &str) -> bool {
    let mut chars = name.chars();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

impl Loader {
    fn package(&mut self, manifest: &Path) -> Result<String, String> {
        if manifest
            .file_name()
            .is_none_or(|name| name != "Vastitas.toml")
        {
            return Err("E_INPUT: package manifest must be named Vastitas.toml".into());
        }
        let manifest = canonical(manifest)?;
        manifest
            .to_str()
            .ok_or("E_INPUT: manifest path must be UTF-8")?;
        if self.active.contains(&manifest) {
            return Err(format!(
                "E_CYCLE: cyclic package dependency at {}",
                shown(&manifest)
            ));
        }
        if let Some(source) = self.labels.get(&manifest) {
            if self.active.len() + self.loaded[source] > MAX_PACKAGE_NESTING {
                return Err(format!(
                    "E_LIMIT: package dependency nesting exceeds {MAX_PACKAGE_NESTING}"
                ));
            }
            return Ok(source.clone());
        }
        if self.active.len() >= MAX_PACKAGE_NESTING {
            return Err(format!(
                "E_LIMIT: package dependency nesting exceeds {MAX_PACKAGE_NESTING}"
            ));
        }
        self.active.insert(manifest.clone());
        let input = self.sources.add(&manifest, None, self.output.as_ref())?;
        let parsed: Manifest = toml::from_str(input.source).map_err(|error| {
            format!(
                "{}: E_MANIFEST: {}",
                shown(&manifest),
                manifest_error(input.source, &error)
            )
        })?;
        if parsed.package.edition != EDITION {
            return Err(format!(
                "{}: E_MANIFEST: package edition must be \"{EDITION}\"",
                shown(&manifest)
            ));
        }
        if parsed.package.name.is_empty() {
            return Err(format!(
                "{}: E_MANIFEST: package name must not be empty",
                shown(&manifest)
            ));
        }
        if !package_name(&parsed.package.name) {
            return Err(format!(
                "{}: E_MANIFEST: package name must consist of ASCII letters, digits, '_' and '-'",
                shown(&manifest)
            ));
        }
        semver::Version::parse(&parsed.package.version).map_err(|error| {
            format!(
                "{}: E_MANIFEST: invalid SemVer: {}",
                shown(&manifest),
                shown_text(&error.to_string())
            )
        })?;
        // The request names the package and its files by its name and
        // version, not by where it lies (#1046). A SemVer version holds only
        // ASCII letters, digits, `.`, `+` and `-`.
        let prefix = format!("{}@{}/", parsed.package.name, parsed.package.version);
        let source = format!("{prefix}Vastitas.toml");
        if let Some(other) = self.manifests.get(&source) {
            return Err(format!(
                "{}: E_DUPLICATE: package {} {} is also loaded from {}",
                shown(&manifest),
                shown_text(&parsed.package.name),
                parsed.package.version,
                shown(other)
            ));
        }
        self.sources.relabel_last(source.clone().into());
        self.manifests.insert(source.clone(), manifest.clone());
        let directory = manifest.parent().unwrap();
        let root = canonical(&directory.join(&parsed.package.root))?;
        self.inside(&root, directory)?;
        let mut dependencies = Vec::new();
        for (alias, dep) in parsed.dependencies {
            if !identifier(&alias) {
                return Err(format!(
                    "{}: E_MANIFEST: dependency alias must be an ASCII identifier",
                    shown(&manifest)
                ));
            }
            if frontend::reserved(&alias)
                || matches!(
                    alias.as_str(),
                    "mod" | "use" | "pub" | "self" | "super" | "package"
                )
            {
                return Err(format!(
                    "{}: E_MANIFEST: dependency alias '{alias}' is reserved",
                    shown(&manifest)
                ));
            }
            let target = self.package(&directory.join(dep.path).join("Vastitas.toml"))?;
            dependencies.push(Dependency { alias, target });
        }
        let mut modules = Vec::new();
        let mut seen = HashSet::new();
        self.module_file(
            &root,
            root.parent().unwrap(),
            directory,
            &prefix,
            Vec::new(),
            true,
            None,
            &mut seen,
            &mut modules,
        )?;
        let height = 1 + dependencies
            .iter()
            .map(|dependency| self.loaded[&dependency.target])
            .max()
            .unwrap_or(0);
        self.loaded.insert(source.clone(), height);
        self.labels.insert(manifest.clone(), source.clone());
        self.packages.push(Package {
            source: source.clone(),
            name: parsed.package.name,
            version: parsed.package.version,
            edition: parsed.package.edition,
            dependencies,
            modules,
            geometry_compat: parsed.geometry_compat.map(Into::into),
        });
        self.active.remove(&manifest);
        Ok(source)
    }

    fn inside(&self, source: &Path, package: &Path) -> Result<(), String> {
        if !source.starts_with(package) {
            return Err(format!(
                "E_INPUT: module file escapes package directory: {}",
                shown(source)
            ));
        }
        if source.extension().is_none_or(|ext| ext != "vast") {
            return Err(format!(
                "E_INPUT: module filename must have the .vast extension: {}",
                shown(source)
            ));
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn module_file(
        &mut self,
        file: &Path,
        base: &Path,
        package: &Path,
        prefix: &str,
        path: Vec<String>,
        public: bool,
        declaration: Option<Span>,
        seen: &mut HashSet<(u64, u64)>,
        modules: &mut Vec<Module>,
    ) -> Result<(), String> {
        if self.module_count >= MAX_LOADED_MODULES {
            return Err(format!(
                "E_LIMIT: package closure exceeds {MAX_LOADED_MODULES} logical modules"
            ));
        }
        if path.len() > MAX_MODULE_NESTING {
            return Err(format!(
                "E_LIMIT: module nesting exceeds {MAX_MODULE_NESTING}"
            ));
        }
        let file = canonical(file)?;
        self.inside(&file, package)?;
        let metadata = std::fs::metadata(&file)
            .map_err(|error| format!("E_INPUT: cannot inspect {}: {error}", shown(&file)))?;
        let identity = (metadata.dev(), metadata.ino());
        if !seen.insert(identity) {
            return Err(format!("E_CYCLE: cyclic module loading: {}", shown(&file)));
        }
        let mut label = OsString::from(prefix);
        label.push(file.strip_prefix(package).expect("inside the package"));
        let input = self.sources.add(&file, Some(label), self.output.as_ref())?;
        let parsed =
            frontend::parse_module_source(input, path, public, declaration).map_err(|error| {
                self.sources
                    .diagnostic(&error.code, &error.message, error.span)
            })?;
        if parsed.modules.len() > MAX_LOADED_MODULES - self.module_count {
            return Err(format!(
                "E_LIMIT: package closure exceeds {MAX_LOADED_MODULES} logical modules"
            ));
        }
        self.module_count += parsed.modules.len();
        modules.extend(parsed.modules);
        for external in parsed.external {
            let logical = external
                .path
                .iter()
                .fold(base.to_path_buf(), |dir, part| dir.join(part));
            let flat = logical.with_extension("vast");
            let nested = logical.join("mod.vast");
            let (leaf, parents) = external.path.split_last().expect("module path");
            let flat_names: Vec<OsString> = parents
                .iter()
                .map(OsString::from)
                .chain([OsString::from(format!("{leaf}.vast"))])
                .collect();
            let nested_names: Vec<OsString> = external
                .path
                .iter()
                .map(OsString::from)
                .chain([OsString::from("mod.vast")])
                .collect();
            use Existence::{CaseMismatch, Exact, Missing};
            let file = match (
                existence(&mut self.listings, base, &flat_names).ok(),
                existence(&mut self.listings, base, &nested_names).ok(),
            ) {
                (Some(Exact), Some(Missing | CaseMismatch)) => flat,
                (Some(Missing | CaseMismatch), Some(Exact)) => nested,
                (Some(flat_state), Some(nested_state))
                    if flat_state == CaseMismatch || nested_state == CaseMismatch =>
                {
                    let spelled = if flat_state == CaseMismatch {
                        &flat
                    } else {
                        &nested
                    };
                    return Err(self.sources.diagnostic(
                        "E_INPUT",
                        &format!(
                            "module path {} matches a file only case-insensitively; module names are case-sensitive",
                            shown(spelled)
                        ),
                        external.span,
                    ));
                }
                (Some(Exact), Some(Exact)) => {
                    return Err(self.sources.diagnostic(
                        "E_INPUT",
                        &format!(
                            "ambiguous module: both {} and {} exist",
                            shown(&flat),
                            shown(&nested)
                        ),
                        external.span,
                    ));
                }
                (Some(Missing), Some(Missing)) => {
                    return Err(self.sources.diagnostic(
                        "E_INPUT",
                        &format!("module requires {} or {}", shown(&flat), shown(&nested)),
                        external.span,
                    ));
                }
                _ => {
                    return Err(self.sources.diagnostic(
                        "E_INPUT",
                        "cannot inspect module candidates",
                        external.span,
                    ));
                }
            };
            self.module_file(
                &file,
                base,
                package,
                prefix,
                external.path,
                external.public,
                Some(external.span),
                seen,
                modules,
            )?;
        }
        seen.remove(&identity);
        Ok(())
    }
}

/// The import paths of every module of the loaded packages: package source,
/// then module path, then the alias of each `use` with its path. An alias
/// keeps its first `use`, as the kernel's index does.
type ModuleImports<'a> = HashMap<&'a str, HashMap<&'a [String], HashMap<&'a str, &'a [String]>>>;

/// The package and path of a module or an editable scalar singleton.
type SourceTarget<'a> = (&'a Package, Vec<String>);
type ImportKey<'a> = (&'a str, &'a [String], &'a str);

/// Use the complete package graph to check reserved module aliases (#759)
/// and identify scalar singletons referenced by edits, including re-exports.
/// Export the original reference path and body for independent resolution,
/// visibility and authority checks in Lean.
fn prepare_function_families(packages: &mut [Package], sources: &Sources) -> Result<(), String> {
    let mut modules: ModuleImports = HashMap::new();
    let mut singletons = HashSet::new();
    for package in packages.iter() {
        let paths = modules.entry(package.source.as_str()).or_default();
        for module in &package.modules {
            let imports = paths.entry(module.path.as_slice()).or_default();
            for import in &module.imports {
                imports
                    .entry(import.alias.as_str())
                    .or_insert(import.path.as_slice());
            }
            for item in &module.functions {
                if frontend::editable_singleton(&item.declaration) {
                    singletons.insert((
                        package.source.as_str(),
                        module.path.as_slice(),
                        item.declaration.name.as_str(),
                    ));
                }
            }
        }
    }
    let mut uses = UseTargets {
        packages: packages.iter().map(|p| (p.source.as_str(), p)).collect(),
        modules,
        singletons,
        resolved: HashMap::new(),
    };
    let mut edited = HashMap::<(String, Vec<String>), HashSet<String>>::new();
    for package in packages.iter() {
        for module in &package.modules {
            for import in &module.imports {
                let Some(place) = import.deferred_name else {
                    continue;
                };
                let Some((owner, path)) = uses.resolve(package, &module.path, &import.path) else {
                    continue;
                };
                if !uses.modules[owner.source.as_str()].contains_key(path.as_slice()) {
                    continue;
                }
                frontend::check_binding_name(&import.alias, place)
                    .map_err(|error| sources.diagnostic(&error.code, &error.message, error.span))?;
            }
            for target in module.edit_targets() {
                let Some((owner, mut path)) = uses.resolve(package, &module.path, &target) else {
                    continue;
                };
                let Some(name) = path.pop() else { continue };
                if uses.singletons.contains(&(
                    owner.source.as_str(),
                    path.as_slice(),
                    name.as_str(),
                )) {
                    edited
                        .entry((owner.source.clone(), path))
                        .or_default()
                        .insert(name);
                }
            }
        }
    }
    for package in packages {
        for module in &mut package.modules {
            let Some(names) = edited.remove(&(package.source.clone(), module.path.clone())) else {
                continue;
            };
            for function in std::mem::take(&mut module.functions) {
                if names.contains(&function.declaration.name) {
                    let (header, method) = frontend::singleton_family(function);
                    module.generics.push(header);
                    module.methods.push(method);
                } else {
                    module.functions.push(function);
                }
            }
        }
    }
    Ok(())
}

/// Follow `use` paths for modules and finite scalar singleton candidates.
/// Lean checks visibility and ownership for every reference independently.
struct UseTargets<'a> {
    packages: HashMap<&'a str, &'a Package>,
    modules: ModuleImports<'a>,
    singletons: HashSet<(&'a str, &'a [String], &'a str)>,
    /// A missing target marks an alias being visited or a failed lookup.
    resolved: HashMap<ImportKey<'a>, Option<SourceTarget<'a>>>,
}

impl<'a> UseTargets<'a> {
    /// Consume a root prefix or dependency alias before looking up members.
    fn path_base<'p>(
        &self,
        package: &'a Package,
        scope: &[String],
        path: &'p [String],
    ) -> Option<(SourceTarget<'a>, &'p [String])> {
        let (first, rest) = path.split_first()?;
        Some(match first.as_str() {
            "package" if !rest.is_empty() => ((package, Vec::new()), rest),
            "self" => ((package, scope.to_vec()), rest),
            "super" => {
                let supers = path.iter().take_while(|name| *name == "super").count();
                let parent = scope.len().checked_sub(supers)?;
                ((package, scope[..parent].to_vec()), &path[supers..])
            }
            _ => match package.dependencies.iter().find(|d| &d.alias == first) {
                Some(dependency) => {
                    let target = *self.packages.get(dependency.target.as_str())?;
                    ((target, Vec::new()), rest)
                }
                None => ((package, scope.to_vec()), path),
            },
        })
    }

    /// Finish each import in its defining scope, then resume the caller's
    /// remaining path. A heap stack handles long re-export chains and each
    /// alias is visited at most once across all edit targets.
    fn resolve(
        &mut self,
        package: &'a Package,
        scope: &[String],
        path: &[String],
    ) -> Option<SourceTarget<'a>> {
        let ((mut owner, mut at), mut remaining) = self.path_base(package, scope, path)?;
        let mut pending = Vec::new();
        loop {
            let Some((name, rest)) = remaining.split_first() else {
                let Some((key, suffix)) = pending.pop() else {
                    return Some((owner, at));
                };
                self.resolved.insert(key, Some((owner, at.clone())));
                remaining = suffix;
                continue;
            };
            let source = owner.source.as_str();
            let modules = self.modules.get(source)?;
            let singleton = self
                .singletons
                .contains(&(source, at.as_slice(), name.as_str()));
            at.push(name.clone());
            if singleton || modules.contains_key(at.as_slice()) {
                remaining = rest;
                continue;
            }
            at.pop();
            let (&scope, imports) = modules.get_key_value(at.as_slice())?;
            let (&alias, &import) = imports.get_key_value(name.as_str())?;
            let key = (source, scope, alias);
            if let Some(cached) = self.resolved.get(&key) {
                (owner, at) = cached.clone()?;
                remaining = rest;
            } else {
                self.resolved.insert(key, None);
                pending.push((key, rest));
                ((owner, at), remaining) = self.path_base(owner, scope, import)?;
            }
        }
    }
}

pub(crate) fn load(manifest: &Path, output: Option<&Path>) -> Result<(Sources, Program), String> {
    let mut loader = Loader {
        sources: Sources::empty(),
        packages: Vec::new(),
        loaded: HashMap::new(),
        labels: HashMap::new(),
        manifests: HashMap::new(),
        active: HashSet::new(),
        output: output.map(OutputIdentity::inspect).transpose()?.flatten(),
        module_count: 0,
        listings: HashMap::new(),
    };
    let root = loader.package(manifest)?;
    prepare_function_families(&mut loader.packages, &loader.sources)?;
    // Only the entry point observes values (#836): `fn main` of the root
    // module of the root package. The parser takes `show!` in the root module
    // of every package.
    for package in loader
        .packages
        .iter()
        .filter(|package| package.source != root)
    {
        let observed = package
            .modules
            .iter()
            .flat_map(|module| &module.functions)
            .flat_map(|function| &function.declaration.observations)
            .next();
        if let Some(observation) = observed {
            return Err(loader.sources.diagnostic(
                "E_UNSUPPORTED",
                frontend::MISPLACED_SHOW,
                observation.span,
            ));
        }
    }
    // The kernel bounds the `value` blocks of all resource functions of the
    // program, and refuses more without a place in the source. The frontend
    // counts the same blocks in the order of the request and reports the
    // function at which the count passes the bound (#704).
    let mut blocks = 0;
    for function in modules(&loader.packages).flat_map(|module| &module.resource_functions) {
        blocks += frontend::value_blocks(&function.declaration);
        if blocks > frontend::MAX_RESOURCE_VALUE_BLOCKS {
            return Err(loader.sources.diagnostic(
                "E_RESOURCE_LIMIT",
                &format!(
                    "the resource functions of the program exceed the limit of {} `value` blocks",
                    frontend::MAX_RESOURCE_VALUE_BLOCKS
                ),
                function.declaration.span,
            ));
        }
    }
    let legacy_geometry = legacy_geometry(&loader.packages);
    // The root module's declaration span starts at its first token (EOF for
    // an empty file). It selects the physical entry among manifests, inline
    // modules, dependency inputs and externally loaded module files.
    let root_module = loader
        .packages
        .iter()
        .find(|p| p.source == root)
        .and_then(|p| p.modules.iter().find(|m| m.path.is_empty()))
        .expect("a loaded root package has a root module");
    let program = Program {
        version: PROTOCOL,
        file: root.clone(),
        root,
        root_source: loader.sources.root_source_at(root_module.span.start),
        packages: loader.packages,
        legacy_geometry,
    };
    Ok((loader.sources, program))
}

impl Program {
    /// Whether a function of the program has `show!` observations (#836).
    pub(crate) fn observes(&self) -> bool {
        modules(&self.packages)
            .flat_map(|module| &module.functions)
            .any(|function| !function.declaration.observations.is_empty())
    }
}

/// The modules of all packages, in the order of the request.
fn modules(packages: &[Package]) -> impl Iterator<Item = &Module> {
    packages.iter().flat_map(|package| &package.modules)
}

/// Whether a package request carries `legacy_geometry`, with which the kernel
/// appends the compatibility profile of the legacy geometry (#533): a program
/// with none of the records of the indexed envelope. A program with named
/// recipients, algebraic forms, the observations of `show!`, resource
/// functions, indexed declarations and implementations, or a
/// `geometry_compat` export of a manifest has none, and has the legacy
/// geometry only from a `geometry_compat` export.
fn legacy_geometry(packages: &[Package]) -> bool {
    // Preserve recipient names verbatim. The kernel alone resolves them in the
    // selected closure; a grant must neither resolve a path nor load a package.
    let named_recipients = modules(packages)
        .any(|m| !m.grants.is_empty() || !m.delegations.is_empty() || !m.transfers.is_empty());
    let indexed = modules(packages).any(|m| m.uses_indexed)
        || packages.iter().any(|p| p.geometry_compat.is_some());
    // The Stage 2 and later forms (`PrimitiveFamily::algebraic`).
    let algebraic = modules(packages)
        .flat_map(|m| &m.indexed_declarations)
        .any(|d| d.declaration.body.is_algebraic());
    let resources = modules(packages).any(|m| !m.resource_functions.is_empty());
    let observed = modules(packages)
        .flat_map(|m| &m.functions)
        .any(|function| !function.declaration.observations.is_empty());
    let implemented = modules(packages).any(|m| {
        m.indexed_declarations.iter().any(|d| {
            matches!(&d.declaration.body, crate::indexed::DeclarationBody::Implementation {
                representation, ..
            } if !matches!(representation, crate::indexed::Representation::AffineDescriptor))
        })
    });
    !(named_recipients || algebraic || observed || resources || implemented || indexed)
}

/// The package of a flat compilation unit in its request: the identity that
/// the kernel reserves for it (`flatPackageId`). The kernel's diagnostics name
/// its functions `legacy_flat::name`, and the driver shows them as the flat
/// unit's names.
pub(crate) const FLAT_PACKAGE: &str = "legacy_flat";
const FLAT_SOURCE: &str = "vastitas:compat:flat";

/// The request of a flat compilation unit, with or without `--lib` inputs and
/// `show!` (#533, #836). Every request is a package request, so the unit
/// becomes the root module of one package, with every declaration public. The
/// request carries `legacy_geometry`, so the kernel also appends the
/// compatibility profile of the legacy geometry (`Scheme`, `Point`, …).
pub(crate) fn flat_request(module: crate::ir::Module, root_source: RootSource) -> Program {
    use crate::namespace::Public;
    fn public<T>(declarations: Vec<T>) -> Vec<Public<T>> {
        declarations
            .into_iter()
            .map(|declaration| Public {
                declaration,
                public: true,
            })
            .collect()
    }
    Program {
        version: PROTOCOL,
        file: module.file,
        root: FLAT_SOURCE.into(),
        root_source,
        packages: vec![Package {
            source: FLAT_SOURCE.into(),
            name: FLAT_PACKAGE.into(),
            version: "1.0.0".into(),
            edition: EDITION.into(),
            dependencies: Vec::new(),
            modules: vec![Module {
                path: Vec::new(),
                public: true,
                imports: Vec::new(),
                functions: public(module.functions),
                resource_functions: Vec::new(),
                generics: public(module.generics),
                methods: module.methods,
                indexed_declarations: Vec::new(),
                uses_indexed: false,
                abstract_types: public(module.abstract_types),
                subtypes: module.subtypes,
                abstract_methods: module.abstract_methods,
                grants: Vec::new(),
                delegations: Vec::new(),
                transfers: Vec::new(),
                contributions: Vec::new(),
                assembly: None,
                span: Span {
                    start: 0,
                    end: 0,
                    line: 1,
                    column: 1,
                },
            }],
            geometry_compat: None,
        }],
        legacy_geometry: true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEAD: &str = "[package]\nname = \"probe\"\nversion = \"0.1.0\"\n";

    fn rejected(source: &str) -> toml::de::Error {
        toml::from_str::<Manifest>(source)
            .err()
            .unwrap_or_else(|| panic!("an accepted manifest: {source:?}"))
    }

    /// The part of the quoted line that the carets are under.
    fn marked(shown: &str) -> String {
        let lines: Vec<&str> = shown.split('\n').collect();
        let start = lines[3].find('^').unwrap();
        let width = lines[3].len() - start;
        lines[2].chars().skip(start).take(width).collect()
    }

    #[test]
    fn manifest_errors_without_named_characters_print_as_toml_renders_them() {
        for source in [
            // No table, a missing key, and a value that is absent at the end
            // of a line and at the end of the file.
            "".to_string(),
            HEAD.to_string(),
            format!("{HEAD}root = \n"),
            format!("{HEAD}root = \"main.vast"),
            format!("{HEAD}root ="),
            // Keys and values that the message quotes.
            format!("{HEAD}root = \"main.vast\"\nextra = 1\n"),
            format!("{HEAD}name = \"again\"\n"),
            format!("{HEAD}root = 1\n"),
            format!("{HEAD}root = \"main.vast\"\ngeometry_compat = \"none\"\n"),
            // A message of two lines, and a place after the first line of
            // an inline table.
            format!("{HEAD}root = \"main.vast\"\n[dependencies]\ndep = {{ path = 1,\n}}\n"),
            // Characters of more than one byte ahead of the place, in it and
            // as the place itself.
            format!("{HEAD}root = \"数学.vast\" x\n"),
            format!("{HEAD}root = \"main.vast\"\n\"数学\" = 1\n"),
            format!("{HEAD}root = 数\n"),
            // A backslash that spells no named character, with a message of
            // one line.
            format!("{HEAD}root = \"main.vast\"\n\"a\\\\b\" = 1\n"),
        ] {
            let error = rejected(&source);
            assert_eq!(
                manifest_error(&source, &error),
                error.to_string(),
                "{source:?}"
            );
        }
    }

    #[test]
    fn manifest_errors_name_controls_and_keep_the_carets_under_the_place() {
        // toml marks the first control of the comment.
        let source = format!("{HEAD}root = \"main.vast\" # \u{1b}[2J\u{1b}[H\n");
        let shown = manifest_error(&source, &rejected(&source));
        assert_eq!(
            shown,
            concat!(
                "TOML parse error at line 4, column 22\n",
                "  |\n",
                "4 | root = \"main.vast\" # <U+001B>[2J<U+001B>[H\n",
                "  |                      ^^^^^^^^\n",
                "expected newline, `#`\n",
            )
        );
        assert_eq!(marked(&shown), "<U+001B>");
        // Names ahead of the place: a tab, a right-to-left override and a
        // zero-width space.
        let source = format!("{HEAD}\troot = \"a\u{202e}b\u{200b}.vast\" x\n");
        let shown = manifest_error(&source, &rejected(&source));
        assert_eq!(marked(&shown), "x");
        assert_eq!(
            shown.split('\n').nth(2),
            Some("4 | <U+0009>root = \"a<U+202E>b<U+200B>.vast\" x")
        );
        // Names in the place: the carets cover the whole key.
        let source = format!("{HEAD}root = \"main.vast\"\n\"a\tb\" = 1\n");
        let shown = manifest_error(&source, &rejected(&source));
        assert_eq!(marked(&shown), "\"a<U+0009>b\"");
        assert!(
            shown.ends_with(
                "\nunknown field `a<U+0009>b`, expected one of `name`, `version`, `root`, `edition`\n"
            ),
            "{shown:?}"
        );
        // The carriage return of a CR LF line end is not quoted.
        let source = "[package]\r\nname = \r\n";
        let shown = manifest_error(source, &rejected(source));
        assert_eq!(
            shown,
            concat!(
                "TOML parse error at line 2, column 8\n",
                "  |\n",
                "2 | name = \n",
                "  |        ^\n",
                "invalid string\n",
                "expected `\"`, `'`\n",
            )
        );
    }

    #[test]
    fn manifest_error_messages_name_the_line_feeds_that_a_manifest_can_spell() {
        // The key holds a line feed. Without the name, the message would
        // start a line of its own choice.
        let source = format!("{HEAD}root = \"main.vast\"\n\"k\\nE_FORGED: x\" = 1\n");
        let shown = manifest_error(&source, &rejected(&source));
        assert!(
            shown.ends_with("\nunknown field `k<U+000A>E_FORGED: x`, expected one of `name`, `version`, `root`, `edition`\n"),
            "{shown:?}"
        );
        assert_eq!(shown.split('\n').count(), 6, "{shown:?}");
        // A backslash or a string of several lines anywhere in the manifest:
        // the line feed between the two parts of toml's message is named as
        // well, because the message does not say which line feeds are its own.
        for root in [
            "\"a\\\\b.vast\"",
            "'''a\nb.vast'''",
            "\"\"\"a\nb.vast\"\"\"",
        ] {
            let source = format!("{HEAD}root = {root}\nextra = \n");
            let shown = manifest_error(&source, &rejected(&source));
            assert!(
                shown.ends_with("\ninvalid string<U+000A>expected `\"`, `'`\n"),
                "{shown:?}"
            );
        }
        // An error without a position has no quoted line.
        let custom = <toml::de::Error as serde::de::Error>::custom("a\u{1b}\nb");
        assert_eq!(manifest_error("", &custom), "a<U+001B>\nb\n");
        assert_eq!(manifest_error("\\", &custom), "a<U+001B><U+000A>b\n");
    }

    #[test]
    fn another_rendering_of_the_position_is_not_reshaped() {
        let source = format!("{HEAD}root = \n");
        let rendered = rejected(&source).to_string();
        assert!(shown_position(&source, &rendered).is_some());
        // Another shape, and a quoted line that is not the numbered line.
        assert_eq!(shown_position(&source, "one line"), None);
        assert_eq!(
            shown_position(&source, &rendered.replace("  |", "  :")),
            None
        );
        assert_eq!(
            shown_position(&source.replace("root", "main"), &rendered),
            None
        );
    }
}
