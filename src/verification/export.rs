//! Certificate audits of public verification (#282): the streaming audit of a
//! Lean4export NDJSON declaration closure, the authority export loop, the
//! nanoda policy and the sealed snapshot of a candidate certificate. A port of
//! `inspect_closure`, `export_roots` and `policy_for` in
//! `experiments/compiler_validation/official_exit/fast_check.py` and of
//! `snapshot` and `private_file_bytes` in `boxed_certificate/verify.py`.
use super::toolchain::{AXIOMS, STANDARD};
use super::worker::{
    Environment, Error, Phase, Status, check_interrupt, io_error, measure, require,
};
use nix::libc;
use serde::Serialize;
use serde::de::{self, Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};
use std::ffi::OsString;
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::Path;
use std::rc::Rc;
use std::time::Duration;

/// Bytes per comparison or copy block.
pub(super) const CHUNK: usize = 1024 * 1024;
/// Largest export or certificate accepted, in bytes.
pub(super) const MAX_EXPORT: u64 = 1024 * CHUNK as u64;
/// Largest number of extra mutual roots, and their bound in bytes (each with
/// one separator byte), over all export passes.
pub(super) const MAX_MUTUAL_ROOTS: usize = 2048;
pub(super) const MAX_MUTUAL_BYTES: usize = 65536;
/// Export passes before a mutual closure is rejected.
const EXPORT_PASSES: usize = 8;
/// Records between interrupt checks of the closure audit.
const INTERRUPT_RECORDS: u64 = 4096;
/// The reviewed upstream nanoda configuration; `policy_for` requires that it
/// equals `policy()`.
pub(super) const POLICY_FILE: &str = include_str!("../../config/nanoda-internal-audit.json");
/// The record forms of a Lean4export closure that the audit admits and nanoda
/// checks, as `(group, forms)`: structured name components, universe levels,
/// expressions and declarations. Any other form is unsupported
/// (`EXPORT_FORMS` of `fast_check.py`).
pub(super) const EXPORT_FORMS: [(&str, &[&str]); 4] = [
    ("names", &["str", "num"]),
    ("levels", &["param", "succ", "max", "imax"]),
    (
        "expressions",
        &[
            "bvar", "sort", "const", "app", "lam", "forallE", "letE", "proj", "natVal", "strVal",
        ],
    ),
    (
        "declarations",
        &["axiom", "def", "thm", "opaque", "quot", "inductive"],
    ),
];

/// Whether `form` of `group` is an admitted export form.
fn admitted(group: &str, form: &str) -> bool {
    EXPORT_FORMS
        .iter()
        .any(|(name, forms)| *name == group && forms.contains(&form))
}
const DUPLICATE_FIELD: &str = "duplicate JSON field";

/// One JSON value of an export record. Objects keep their field order, and a
/// repeated field name is an error (`unique_fields`). Integers outside the
/// 64-bit range, `-0` and non-UTF-8 text are rejected by the parser.
#[derive(Debug, PartialEq)]
enum Json {
    Null,
    Bool(bool),
    /// A nonnegative integer.
    Nat(u64),
    /// A negative integer.
    Neg(i64),
    Float(f64),
    Str(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

static NULL: Json = Json::Null;

impl Json {
    fn fields(&self) -> Option<&[(String, Json)]> {
        match self {
            Self::Object(fields) => Some(fields),
            _ => None,
        }
    }

    fn has(&self, key: &str) -> bool {
        self.fields()
            .is_some_and(|fields| fields.iter().any(|(name, _)| name == key))
    }

    /// The field `key`, or `null` when absent. Callers first establish the
    /// exact field names, so absence does not arise.
    fn get(&self, key: &str) -> &Json {
        self.fields()
            .and_then(|fields| fields.iter().find(|(name, _)| name == key))
            .map_or(&NULL, |(_, value)| value)
    }

    fn nat(&self) -> Option<u64> {
        match self {
            Self::Nat(value) => Some(*value),
            _ => None,
        }
    }

    fn is_empty_array(&self) -> bool {
        matches!(self, Self::Array(items) if items.is_empty())
    }
}

impl<'de> Deserialize<'de> for Json {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserializer.deserialize_any(JsonVisitor)
    }
}

struct JsonVisitor;

impl<'de> Visitor<'de> for JsonVisitor {
    type Value = Json;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("a JSON value")
    }

    fn visit_unit<E>(self) -> Result<Json, E> {
        Ok(Json::Null)
    }

    fn visit_bool<E>(self, value: bool) -> Result<Json, E> {
        Ok(Json::Bool(value))
    }

    fn visit_u64<E>(self, value: u64) -> Result<Json, E> {
        Ok(Json::Nat(value))
    }

    fn visit_i64<E>(self, value: i64) -> Result<Json, E> {
        Ok(u64::try_from(value).map_or(Json::Neg(value), Json::Nat))
    }

    fn visit_f64<E>(self, value: f64) -> Result<Json, E> {
        Ok(Json::Float(value))
    }

    fn visit_str<E>(self, value: &str) -> Result<Json, E> {
        Ok(Json::Str(value.to_owned()))
    }

    fn visit_string<E>(self, value: String) -> Result<Json, E> {
        Ok(Json::Str(value))
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut sequence: A) -> Result<Json, A::Error> {
        let mut items = Vec::new();
        while let Some(item) = sequence.next_element()? {
            items.push(item);
        }
        Ok(Json::Array(items))
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Json, A::Error> {
        let mut fields: Vec<(String, Json)> = Vec::new();
        while let Some(entry) = map.next_entry()? {
            fields.push(entry);
        }
        let mut names: Vec<&str> = fields.iter().map(|(name, _)| name.as_str()).collect();
        names.sort_unstable();
        if names.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(de::Error::custom(DUPLICATE_FIELD));
        }
        Ok(Json::Object(fields))
    }
}

/// Parse one record. Only the duplicate-field check raises a data error.
fn parse_record(line: &[u8]) -> Result<Json, Error> {
    serde_json::from_slice(line).map_err(|error| {
        if error.is_data() && error.to_string().starts_with(DUPLICATE_FIELD) {
            Error::Rejected(DUPLICATE_FIELD.into())
        } else {
            Error::Rejected(format!("invalid JSON record: {error}"))
        }
    })
}

/// `fields`: `node` is an object with exactly the field names `keys`.
fn fields(node: &Json, keys: &[&str]) -> Result<(), Error> {
    let exact = node.fields().is_some_and(|found| {
        found.len() == keys.len() && found.iter().all(|(key, _)| keys.contains(&key.as_str()))
    });
    require(exact, "unknown or ambiguous fields")
}

/// The elements of an array. The reference iterates any value; anything but
/// an array is rejected here with the reason its elements would have met.
fn elements<'j>(value: &'j Json, reason: &str) -> Result<&'j [Json], Error> {
    match value {
        Json::Array(items) => Ok(items),
        _ => Err(Error::Rejected(reason.into())),
    }
}

/// One component of a structured Lean name.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Part {
    Str(Rc<str>),
    Num(u64),
}

impl fmt::Display for Part {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Str(text) => formatter.write_str(text),
            Self::Num(number) => write!(formatter, "{number}"),
        }
    }
}

/// The dotted display of a name (`namestr`).
fn namestr(parts: &[Part]) -> String {
    parts
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(".")
}

/// A name as a `leanexport` root (`mutual_root`): string components in «»,
/// numeric ones bare. A string component containing `»` cannot be escaped.
pub(super) fn mutual_root(parts: &[Part]) -> Result<String, Error> {
    require(
        parts
            .iter()
            .all(|part| !matches!(part, Part::Str(text) if text.contains('»'))),
        "unsupported escape in a mutual declaration name",
    )?;
    Ok(parts
        .iter()
        .map(|part| match part {
            Part::Str(text) => format!("«{text}»"),
            Part::Num(number) => number.to_string(),
        })
        .collect::<Vec<_>>()
        .join("."))
}

/// Statistics of an audited closure, with the reference's fields and order.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub(super) struct Closure {
    pub(super) records: u64,
    pub(super) expressions: u64,
    pub(super) declarations: u64,
    pub(super) standard_axioms: Vec<&'static str>,
    pub(super) closed_references: u64,
}

/// The proof suffix of a sealed certificate: the number of records of its
/// authority prefix and the dotted name of the obligation it proves.
#[derive(Clone, Copy, Debug)]
pub(super) struct ProofSuffix<'a> {
    pub(super) records: u64,
    pub(super) goal: &'a str,
}

const BASE_FIELDS: [&str; 3] = ["name", "type", "levelParams"];

/// The fields of each declaration kind besides `BASE_FIELDS`.
fn declaration_fields(kind: &str) -> &'static [&'static str] {
    match kind {
        "def" => &["value", "hints", "safety", "all"],
        "thm" => &["value", "all"],
        "opaque" => &["value", "isUnsafe", "all"],
        "axiom" => &["isUnsafe"],
        "quot" => &["kind"],
        "types" => &[
            "all",
            "ctors",
            "numParams",
            "numIndices",
            "numNested",
            "isRec",
            "isReflexive",
            "isUnsafe",
        ],
        "ctors" => &["induct", "cidx", "numParams", "numFields", "isUnsafe"],
        "recs" => &[
            "all",
            "rules",
            "numParams",
            "numIndices",
            "numMotives",
            "numMinors",
            "k",
            "isUnsafe",
        ],
        _ => &[],
    }
}

/// The streaming state of `inspect_closure`. Names are kept as a prefix tree
/// of (parent, component) edges, so deep names use memory linear in records.
struct Inspector<'a> {
    names: Vec<(usize, Part)>,
    name_indices: HashMap<(usize, Part), usize>,
    levels: u64,
    exprs: u64,
    records: u64,
    declared: HashMap<usize, &'static str>,
    referenced: HashSet<usize>,
    axioms: Vec<&'static str>,
    expected: Vec<&'a str>,
    goal_parts: Vec<&'a str>,
    goal_name: Option<usize>,
    goal_types: HashSet<u64>,
    suffix: Option<u64>,
    suffix_checked: bool,
    nat_literal: bool,
    string_literal: bool,
}

impl<'a> Inspector<'a> {
    fn new(theorem: &'a str, proof_suffix: Option<ProofSuffix<'a>>) -> Self {
        Self {
            // Index 0 is the anonymous name; its entry is never read.
            names: vec![(0, Part::Num(0))],
            name_indices: HashMap::new(),
            // Level.zero is implicit.
            levels: 1,
            exprs: 0,
            records: 0,
            declared: HashMap::new(),
            referenced: HashSet::new(),
            axioms: Vec::new(),
            expected: theorem.split('.').collect(),
            goal_parts: proof_suffix
                .map_or_else(Vec::new, |suffix| suffix.goal.split('.').collect()),
            goal_name: None,
            goal_types: HashSet::new(),
            suffix: proof_suffix.map(|suffix| suffix.records),
            suffix_checked: false,
            nat_literal: false,
            string_literal: false,
        }
    }

    fn index(n: &Json, bound: u64) -> Result<u64, Error> {
        n.nat()
            .filter(|&n| n < bound)
            .ok_or_else(|| Error::Rejected("dangling or noncanonical index".into()))
    }

    fn name(&self, n: &Json) -> Result<usize, Error> {
        Self::index(n, self.names.len() as u64).map(|n| n as usize)
    }

    fn name_id(&self, parts: &[&str]) -> Option<usize> {
        let mut ident = 0;
        for part in parts {
            ident = *self
                .name_indices
                .get(&(ident, Part::Str(Rc::from(*part))))?;
        }
        Some(ident)
    }

    fn parts_of(&self, mut ident: usize) -> Vec<Part> {
        let mut parts = Vec::new();
        while ident != 0 {
            let (parent, part) = &self.names[ident];
            parts.push(part.clone());
            ident = *parent;
        }
        parts.reverse();
        parts
    }

    fn decl(&mut self, kind: &'static str, node: &Json) -> Result<(), Error> {
        let extra = declaration_fields(kind);
        let exact = node.fields().is_some_and(|found| {
            found.len() == BASE_FIELDS.len() + extra.len()
                && found.iter().all(|(key, _)| {
                    BASE_FIELDS.contains(&key.as_str()) || extra.contains(&key.as_str())
                })
        });
        if !exact {
            return Err(Error::Rejected(format!(
                "unsupported declaration fields for {kind}"
            )));
        }
        if kind == "quot" {
            require(
                matches!(node.get("kind"), Json::Str(primitive) if ["type", "ctor", "lift", "ind"].contains(&primitive.as_str())),
                "unknown quotient primitive",
            )?;
        }
        if kind == "def" {
            let hints = node.get("hints");
            let valid = matches!(hints, Json::Str(hint) if hint == "opaque" || hint == "abbrev")
                || (hints.fields().is_some_and(|fields| fields.len() == 1)
                    && hints.get("regular").nat().is_some());
            require(valid, "invalid reducibility hints")?;
        }
        let ident = self.name(node.get("name"))?;
        if let Some(prefix) = self.suffix
            && self.records > prefix
        {
            let all = node.get("all");
            let subject = kind == "thm"
                && self.name_id(&self.expected) == Some(ident)
                && !self.suffix_checked
                && node
                    .get("type")
                    .nat()
                    .is_some_and(|ty| self.goal_types.contains(&ty))
                && node.get("levelParams").is_empty_array()
                && (all.is_empty_array()
                    || matches!(all, Json::Array(items) if items.len() == 1 && items[0].nat() == Some(ident as u64)));
            require(
                subject,
                "unexpected declaration or proof subject after authority",
            )?;
            self.suffix_checked = true;
        }
        require(
            ident > 0 && !self.declared.contains_key(&ident),
            "duplicate or anonymous declaration",
        )?;
        self.declared.insert(ident, kind);
        Self::index(node.get("type"), self.exprs)?;
        for u in elements(node.get("levelParams"), "dangling or noncanonical index")? {
            self.name(u)?;
        }
        if matches!(kind, "def" | "thm" | "opaque") {
            Self::index(node.get("value"), self.exprs)?;
        }
        // The reference accepts any falsy `isUnsafe`; only `false` is accepted here.
        let safe = (!node.has("isUnsafe") || *node.get("isUnsafe") == Json::Bool(false))
            && (!node.has("safety")
                || matches!(node.get("safety"), Json::Str(safety) if safety == "safe"));
        require(safe, "unsafe or partial declaration")?;
        for field in ["all", "ctors"] {
            if node.has(field) {
                for i in elements(node.get(field), "dangling or noncanonical index")? {
                    let referenced = self.name(i)?;
                    self.referenced.insert(referenced);
                }
            }
        }
        if node.has("induct") {
            let induct = self.name(node.get("induct"))?;
            self.referenced.insert(induct);
        }
        if node.has("rules") {
            for rule in elements(node.get("rules"), "unknown or ambiguous fields")? {
                fields(rule, &["ctor", "nfields", "rhs"])?;
                let ctor = self.name(rule.get("ctor"))?;
                self.referenced.insert(ctor);
                Self::index(rule.get("rhs"), self.exprs)?;
            }
        }
        if kind == "axiom" {
            let axiom = AXIOMS
                .iter()
                .copied()
                .find(|axiom| self.name_id(&axiom.split('.').collect::<Vec<_>>()) == Some(ident));
            let Some(axiom) = axiom else {
                return Err(Error::Rejected(
                    "nonstandard or ambiguously named axiom".into(),
                ));
            };
            self.axioms.push(axiom);
        }
        Ok(())
    }

    fn record(&mut self, node: &Json) -> Result<(), Error> {
        let Some(object) = node.fields() else {
            return Err(Error::Rejected("ambiguous record".into()));
        };
        let mut kinds = object
            .iter()
            .map(|(key, _)| key.as_str())
            .filter(|key| !matches!(*key, "in" | "ie" | "il"));
        let (Some(kind), None) = (kinds.next(), kinds.next()) else {
            return Err(Error::Rejected("ambiguous record".into()));
        };
        let val = node.get(kind);
        if node.has("in") {
            fields(node, &["in", kind])?;
            require(
                node.get("in").nat() == Some(self.names.len() as u64) && admitted("names", kind),
                "invalid name record",
            )?;
            let component = if kind == "str" { "str" } else { "i" };
            fields(val, &["pre", component])?;
            let part = match (kind, val.get(component)) {
                ("str", Json::Str(text)) => Part::Str(Rc::from(text.as_str())),
                ("num", Json::Nat(number)) => Part::Num(*number),
                _ => return Err(Error::Rejected("invalid name component".into())),
            };
            let parent = self.name(val.get("pre"))?;
            let edge = (parent, part);
            require(
                !self.name_indices.contains_key(&edge),
                "duplicate structured name",
            )?;
            let goal_component =
                matches!(&edge.1, Part::Str(text) if self.goal_parts.last() == Some(&&**text));
            self.name_indices.insert(edge.clone(), self.names.len());
            self.names.push(edge);
            if goal_component && self.goal_name.is_none() {
                self.goal_name = self.name_id(&self.goal_parts);
            }
        } else if node.has("il") {
            fields(node, &["il", kind])?;
            require(
                node.get("il").nat() == Some(self.levels),
                "duplicate or skipped universe index",
            )?;
            if !admitted("levels", kind) {
                return Err(Error::Rejected(format!("unsupported universe {kind}")));
            }
            match kind {
                "param" => {
                    self.name(val)?;
                }
                "succ" => {
                    Self::index(val, self.levels)?;
                }
                "max" | "imax" => {
                    let operands = match val {
                        Json::Array(items) if items.len() == 2 => items,
                        _ => return Err(Error::Rejected("invalid universe expression".into())),
                    };
                    for n in operands {
                        Self::index(n, self.levels)?;
                    }
                }
                _ => return Err(Error::Rejected(format!("unsupported universe {kind}"))),
            }
            self.levels += 1;
        } else if node.has("ie") {
            fields(node, &["ie", kind])?;
            require(
                node.get("ie").nat() == Some(self.exprs),
                "duplicate or skipped expression index",
            )?;
            if !admitted("expressions", kind) {
                return Err(Error::Rejected(format!("unsupported expression {kind}")));
            }
            self.expression(kind, val)?;
            self.exprs += 1;
        } else {
            fields(node, &[kind])?;
            if !admitted("declarations", kind) {
                return Err(Error::Rejected(format!("unsupported declaration {kind}")));
            }
            match kind {
                "inductive" => {
                    require(
                        self.suffix.is_none_or(|prefix| self.records <= prefix),
                        "inductive declaration after authority",
                    )?;
                    fields(val, &["types", "ctors", "recs"])?;
                    for (group, entries) in val.fields().unwrap_or_default() {
                        let group = match group.as_str() {
                            "types" => "types",
                            "ctors" => "ctors",
                            _ => "recs",
                        };
                        let reason = format!("unsupported declaration fields for {group}");
                        for item in elements(entries, &reason)? {
                            self.decl(group, item)?;
                        }
                    }
                }
                "axiom" => self.decl("axiom", val)?,
                "def" => self.decl("def", val)?,
                "thm" => self.decl("thm", val)?,
                "opaque" => self.decl("opaque", val)?,
                "quot" => self.decl("quot", val)?,
                _ => return Err(Error::Rejected(format!("unsupported declaration {kind}"))),
            }
        }
        Ok(())
    }

    fn expression(&mut self, kind: &str, val: &Json) -> Result<(), Error> {
        match kind {
            "const" => {
                fields(val, &["name", "us"])?;
                let constant = self.name(val.get("name"))?;
                self.referenced.insert(constant);
                if self.suffix.is_some()
                    && Some(constant) == self.goal_name
                    && val.get("us").is_empty_array()
                {
                    self.goal_types.insert(self.exprs);
                }
                for n in elements(val.get("us"), "dangling or noncanonical index")? {
                    Self::index(n, self.levels)?;
                }
            }
            "proj" => {
                fields(val, &["idx", "struct", "typeName"])?;
                require(val.get("idx").nat().is_some(), "invalid projection index")?;
                let type_name = self.name(val.get("typeName"))?;
                self.referenced.insert(type_name);
                Self::index(val.get("struct"), self.exprs)?;
            }
            "sort" => {
                Self::index(val, self.levels)?;
            }
            "lam" | "forallE" | "letE" | "app" => {
                let children: &[&str] = if kind == "app" {
                    fields(val, &["fn", "arg"])?;
                    &["fn", "arg"]
                } else {
                    let children: &[&str] = if kind == "letE" {
                        fields(val, &["name", "type", "value", "body", "nondep"])?;
                        &["type", "body", "value"]
                    } else {
                        fields(val, &["name", "type", "body", "binderInfo"])?;
                        require(
                            matches!(val.get("binderInfo"), Json::Str(binder) if ["default", "implicit", "strictImplicit", "instImplicit"].contains(&binder.as_str())),
                            "unknown binder",
                        )?;
                        &["type", "body"]
                    };
                    self.name(val.get("name"))?;
                    children
                };
                for field in children {
                    Self::index(val.get(field), self.exprs)?;
                }
            }
            "natVal" | "strVal" => {
                let valid = match val {
                    Json::Str(literal) => {
                        kind != "natVal"
                            || (!literal.is_empty() && literal.bytes().all(|b| b.is_ascii_digit()))
                    }
                    _ => false,
                };
                require(valid, "invalid literal")?;
                if kind == "natVal" {
                    self.nat_literal = true;
                } else {
                    self.string_literal = true;
                }
            }
            "bvar" => require(val.nat().is_some(), "invalid de Bruijn index")?,
            _ => return Err(Error::Rejected(format!("unsupported expression {kind}"))),
        }
        Ok(())
    }

    fn finish(
        self,
        expected_kind: &str,
        pending: Option<&mut Vec<Vec<Part>>>,
    ) -> Result<Closure, Error> {
        let mut missing: Vec<usize> = self
            .referenced
            .iter()
            .filter(|ident| !self.declared.contains_key(ident))
            .copied()
            .collect();
        missing.sort_unstable();
        match pending {
            None => {
                if !missing.is_empty() {
                    let shown = missing
                        .iter()
                        .take(3)
                        .map(|&ident| namestr(&self.parts_of(ident)))
                        .collect::<Vec<_>>()
                        .join(", ");
                    return Err(Error::Rejected(format!(
                        "missing {} transitive declarations, including {shown}",
                        missing.len()
                    )));
                }
            }
            Some(pending) => {
                require(
                    missing.len() <= MAX_MUTUAL_ROOTS,
                    "unsupported size of mutual closure",
                )?;
                let mut root_bytes = 0;
                for &ident in &missing {
                    let parts = self.parts_of(ident);
                    root_bytes += mutual_root(&parts)?.len() + 1;
                    require(
                        root_bytes < MAX_MUTUAL_BYTES,
                        "unsupported size of mutual closure",
                    )?;
                    pending.push(parts);
                }
            }
        }
        let literal = |used: bool, name: &str| {
            !used
                || self
                    .name_id(&[name])
                    .is_some_and(|ident| self.declared.contains_key(&ident))
        };
        require(
            literal(self.nat_literal, "Nat") && literal(self.string_literal, "String"),
            "missing literal type",
        )?;
        let mut axioms = self.axioms.clone();
        axioms.sort_unstable();
        let mut standard = AXIOMS.to_vec();
        standard.sort_unstable();
        require(axioms == standard, "missing or duplicated standard axiom")?;
        require(
            self.name_id(&self.expected)
                .and_then(|ident| self.declared.get(&ident))
                .is_some_and(|kind| *kind == expected_kind),
            "missing required declaration",
        )?;
        require(
            self.suffix.is_none() || self.suffix_checked,
            "missing proof of the current obligation",
        )?;
        Ok(Closure {
            records: self.records,
            expressions: self.exprs,
            declarations: self.declared.len() as u64,
            standard_axioms: axioms,
            closed_references: self.referenced.len() as u64,
        })
    }
}

/// Audit the reference index and declaration graph of a Lean4export NDJSON
/// file independently of nanoda (`inspect_closure`), in one pass with memory
/// linear in the records. The file starts with the pinned `STANDARD` bytes;
/// every record is newline-terminated JSON without repeated fields; name,
/// universe and expression indices are dense and refer only backwards;
/// declarations are safe, named once, of reviewed shapes, and their axioms
/// are exactly the three standard ones, once each; `theorem` is declared with
/// `expected_kind`. With `pending`, missing referenced declarations are
/// appended to it as names (within the mutual-root bounds) instead of
/// rejected. With `proof_suffix`, the only declaration after the authority
/// prefix is the theorem `theorem`, whose type is the goal constant.
pub(super) fn inspect_closure(
    path: &Path,
    theorem: &str,
    pending: Option<&mut Vec<Vec<Part>>>,
    expected_kind: &str,
    proof_suffix: Option<ProofSuffix>,
) -> Result<Closure, Error> {
    let file = File::open(path).map_err(io_error("cannot open the export"))?;
    let mut stream = BufReader::with_capacity(1 << 16, file);
    let mut prefix = Vec::with_capacity(STANDARD.len());
    (&mut stream)
        .take(STANDARD.len() as u64)
        .read_to_end(&mut prefix)
        .map_err(io_error("cannot read the export"))?;
    require(prefix == STANDARD, "standard axiom closure mismatch")?;
    stream
        .seek(SeekFrom::Start(0))
        .map_err(io_error("cannot read the export"))?;
    let mut inspector = Inspector::new(theorem, proof_suffix);
    let mut line = Vec::new();
    loop {
        line.clear();
        let count = stream
            .read_until(b'\n', &mut line)
            .map_err(io_error("cannot read the export"))?;
        if count == 0 {
            break;
        }
        inspector.records += 1;
        if inspector.records.is_multiple_of(INTERRUPT_RECORDS) {
            check_interrupt()?;
        }
        require(line.ends_with(b"\n"), "unterminated record")?;
        let node = parse_record(&line)?;
        if inspector.records == 1 {
            fields(&node, &["meta"])?;
            continue;
        }
        inspector.record(&node)?;
    }
    inspector.finish(expected_kind, pending)
}

/// An authority export and its closure (`export_roots`), with the
/// reference's fields and order.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub(super) struct ExportedClosure {
    #[serde(flatten)]
    pub(super) closure: Closure,
    pub(super) additional_roots: usize,
    pub(super) export_passes: usize,
    pub(super) bytes: u64,
    pub(super) export_measurements: Vec<Phase>,
}

/// An authority export request of `export_roots`.
#[derive(Clone, Copy, Debug)]
pub(super) struct Export<'a> {
    pub(super) work: &'a Path,
    pub(super) env: &'a Environment,
    pub(super) prefix: &'a Path,
    /// Where the export is written; each pass replaces it.
    pub(super) image: &'a Path,
    pub(super) module: &'a str,
    pub(super) roots: &'a [String],
    /// The declaration the closure must contain, with `kind`.
    pub(super) target: &'a str,
    pub(super) kind: &'a str,
    /// Names the measured phases `export_<profile>_<pass>`.
    pub(super) profile: &'a str,
    pub(super) timeout: Duration,
}

/// Export `module` from `roots` with the toolchain's `leanexport` under
/// `measure` (`export_roots`). Each pass must pass and write at most
/// `MAX_EXPORT` bytes, and its image is audited by `inspect_closure`. While
/// declarations are missing (members of mutual blocks), they are added as
/// roots and the export repeats, for at most `EXPORT_PASSES` passes and
/// within the mutual-root bounds; a requested root that is still missing is
/// rejected. Returns the closure of the complete image and all of its roots.
pub(super) fn export_roots(request: &Export) -> Result<(ExportedClosure, Vec<String>), Error> {
    let mut additional: Vec<String> = Vec::new();
    let mut requested: HashSet<String> = HashSet::new();
    let mut phases = Vec::new();
    let leanexport = request.prefix.join("bin/leanexport");
    for attempt in 0..EXPORT_PASSES {
        let mut command: Vec<OsString> = vec![
            leanexport.clone().into(),
            request.module.into(),
            "--".into(),
        ];
        command.extend(request.roots.iter().chain(&additional).map(OsString::from));
        let result = measure(
            &command,
            request.work,
            request.env,
            &format!("export_{}_{attempt}", request.profile),
            request.timeout,
            Some(request.image),
            None,
        )?;
        let passed = result.status == Status::Passed;
        phases.push(result);
        let bounded = passed
            && fs::metadata(request.image)
                .map_err(io_error("cannot inspect the authority export"))?
                .len()
                <= MAX_EXPORT;
        require(
            bounded,
            format!(
                "failed or oversized authority export for {}",
                request.profile
            ),
        )?;
        let mut missing = Vec::new();
        let stats = inspect_closure(
            request.image,
            request.target,
            Some(&mut missing),
            request.kind,
            None,
        )?;
        if missing.is_empty() {
            let bytes = fs::metadata(request.image)
                .map_err(io_error("cannot inspect the authority export"))?
                .len();
            let closure = ExportedClosure {
                closure: stats,
                additional_roots: additional.len(),
                export_passes: attempt + 1,
                bytes,
                export_measurements: phases,
            };
            let mut roots = request.roots.to_vec();
            roots.extend(additional);
            return Ok((closure, roots));
        }
        for parts in &missing {
            let root = mutual_root(parts)?;
            require(
                requested.insert(root.clone()),
                "pinned exporter did not emit a requested declaration",
            )?;
            additional.push(root);
        }
        require(
            additional.len() <= MAX_MUTUAL_ROOTS
                && additional.iter().map(|root| root.len() + 1).sum::<usize>() < MAX_MUTUAL_BYTES,
            "unsupported size of mutual closure",
        )?;
    }
    Err(Error::Rejected(
        "mutual closure exceeds qualification bound".into(),
    ))
}

/// The reviewed nanoda policy (`POLICY`): the three standard axioms only, an
/// unpermitted axiom is a hard error, no permit-all, a file input, one thread
/// and the exact success message.
fn policy() -> Value {
    json!({
        "use_stdin": false,
        "permitted_axioms": AXIOMS,
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "num_threads": 1,
        "print_axioms": false,
        "print_success_message": true,
    })
}

/// The nanoda configuration for the export at `path` (`policy_for`): the
/// checked-in `config/nanoda-internal-audit.json`, which must equal `policy()`,
/// with `export_file_path`. The path must be UTF-8 to be passed in JSON.
pub(super) fn policy_for(path: &Path) -> Result<String, Error> {
    policy_from(POLICY_FILE, path)
}

fn policy_from(text: &str, path: &Path) -> Result<String, Error> {
    let configured: Value = serde_json::from_str(text)
        .map_err(|error| Error::Rejected(format!("invalid nanoda policy: {error}")))?;
    require(configured == policy(), "nanoda policy drift")?;
    let Value::Object(mut config) = configured else {
        return Err(Error::Rejected("nanoda policy drift".into()));
    };
    let export = path.to_str().ok_or_else(|| {
        Error::Rejected("the export path must be UTF-8 to be passed to nanoda".into())
    })?;
    config.insert("export_file_path".into(), Value::String(export.into()));
    serde_json::to_string(&Value::Object(config))
        .map_err(|error| Error::Rejected(format!("cannot encode the nanoda policy: {error}")))
}

/// A sealed certificate (`snapshot`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub(super) struct Sealed {
    pub(super) bytes: u64,
    pub(super) sha256: String,
}

/// Read until `buffer` is full or the end of the file, retrying `EINTR`.
fn read_full(file: &mut File, buffer: &mut [u8]) -> io::Result<usize> {
    let mut filled = 0;
    while filled < buffer.len() {
        match file.read(&mut buffer[filled..]) {
            Ok(0) => break,
            Ok(count) => filled += count,
            Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
            Err(error) => return Err(error),
        }
    }
    Ok(filled)
}

/// Seal a candidate certificate (`snapshot`). The candidate, opened without
/// blocking, must be a regular file of at most `MAX_EXPORT` bytes that starts
/// with every byte of the private `authority` image and continues with a
/// nonempty proof suffix. The suffix is appended to the image, which is then
/// hard-linked as `destination`, a new name in the same private directory.
/// After the comparison, any failure (including a signal) truncates the image
/// back to the authority bytes. Returns the size and SHA-256 of the whole.
pub(super) fn snapshot(
    candidate: &Path,
    authority: &Path,
    destination: &Path,
) -> Result<Sealed, Error> {
    let mut digest = Sha256::new();
    let mut source = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NONBLOCK)
        .open(candidate)
        .map_err(io_error("cannot open the candidate certificate"))?;
    let mut image = OpenOptions::new()
        .read(true)
        .write(true)
        .open(authority)
        .map_err(io_error("cannot open the authority image"))?;
    let info = source
        .metadata()
        .map_err(io_error("cannot inspect the candidate certificate"))?;
    let prefix_size = image
        .metadata()
        .map_err(io_error("cannot inspect the authority image"))?
        .len();
    let size = info.len();
    require(
        info.file_type().is_file() && size <= MAX_EXPORT,
        "expected bounded regular certificate with a proof suffix",
    )?;
    require(
        size >= prefix_size,
        "declaration environment differs from current input: incomplete prefix",
    )?;
    let mut expected = vec![0; CHUNK];
    let mut block = vec![0; CHUNK];
    loop {
        check_interrupt()?;
        let count = read_full(&mut image, &mut expected)
            .map_err(io_error("cannot read the authority image"))?;
        if count == 0 {
            break;
        }
        let supplied = read_full(&mut source, &mut block[..count])
            .map_err(io_error("cannot read the candidate certificate"))?;
        require(
            supplied == count && block[..count] == expected[..count],
            "declaration environment differs from current input",
        )?;
        digest.update(&expected[..count]);
    }
    require(
        size > prefix_size,
        "expected a certificate with a proof suffix",
    )?;
    let mut total = prefix_size;
    let appended = (|| {
        loop {
            check_interrupt()?;
            let count = read_full(&mut source, &mut block)
                .map_err(io_error("cannot read the candidate certificate"))?;
            if count == 0 {
                break;
            }
            total += count as u64;
            require(total <= size, "certificate grew during snapshot")?;
            digest.update(&block[..count]);
            let written = loop {
                match image.write(&block[..count]) {
                    Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
                    written => break written,
                }
            }
            .map_err(io_error("cannot write the private certificate"))?;
            require(written == count, "incomplete private certificate write")?;
        }
        require(total == size, "truncated certificate")?;
        // Both names are in the verifier's private directory. The caller drops
        // the authority name before launching the independent checker.
        fs::hard_link(authority, destination)
            .map_err(io_error("cannot link the sealed certificate"))
    })();
    if let Err(error) = appended {
        if let Err(truncation) = image.set_len(prefix_size) {
            return Err(Error::Io(
                format!("{error}; restoring the authority image failed"),
                truncation,
            ));
        }
        return Err(error);
    }
    Ok(Sealed {
        bytes: total,
        sha256: format!("{:x}", digest.finalize()),
    })
}

/// Logical bytes of the regular files directly in `work`, without following
/// links and counting each inode once (`private_file_bytes`).
pub(super) fn private_file_bytes(work: &Path) -> Result<u64, Error> {
    let mut seen = HashSet::new();
    let mut total = 0;
    for entry in fs::read_dir(work).map_err(io_error("cannot list the private directory"))? {
        let entry = entry.map_err(io_error("cannot list the private directory"))?;
        let info = fs::symlink_metadata(entry.path())
            .map_err(io_error("cannot inspect a private file"))?;
        if info.file_type().is_file() && seen.insert((info.dev(), info.ino())) {
            total += info.len();
        }
    }
    Ok(total)
}

#[cfg(test)]
mod tests {
    use super::super::toolchain::digest;
    use super::super::worker::testing::{executable, workspace};
    use super::*;
    use std::os::unix::ffi::OsStrExt;
    use std::path::PathBuf;

    /// The next name and expression indices after the standard prefix.
    const NEXT_NAME: u64 = 40;
    const NEXT_EXPR: u64 = 171;
    const STANDARD_RECORDS: u64 = 225;
    const STANDARD_DECLARATIONS: u64 = 16;
    const STANDARD_REFERENCES: u64 = 8;

    fn line(record: &Value) -> Vec<u8> {
        let mut bytes = serde_json::to_vec(record).unwrap();
        bytes.push(b'\n');
        bytes
    }

    /// The standard prefix followed by `records`, each a JSON value or raw text.
    fn image(path: &Path, records: &[Value]) -> PathBuf {
        let mut bytes = STANDARD.to_vec();
        for record in records {
            match record {
                Value::String(raw) => bytes.extend_from_slice(raw.as_bytes()),
                record => bytes.extend(line(record)),
            }
        }
        fs::write(path, bytes).unwrap();
        path.to_path_buf()
    }

    fn named(id: u64, text: &str) -> Value {
        json!({"in": id, "str": {"pre": 0, "str": text}})
    }

    fn theorem(name: u64, ty: u64) -> Value {
        json!({"thm": {"name": name, "type": ty, "value": 0, "levelParams": [], "all": [name]}})
    }

    fn definition(name: u64) -> Value {
        json!({"def": {"name": name, "type": 0, "value": 0, "levelParams": [], "hints": "abbrev", "safety": "safe", "all": [name]}})
    }

    fn rejection(result: Result<Closure, Error>) -> String {
        match result {
            Err(Error::Rejected(reason)) => reason,
            other => panic!("expected a rejection, got {other:?}"),
        }
    }

    fn check(path: &Path, theorem: &str, kind: &str) -> Result<Closure, Error> {
        inspect_closure(path, theorem, None, kind, None)
    }

    #[test]
    fn closure_accepts_the_standard_environment_and_a_theorem() {
        let directory = workspace();
        let standard = image(&directory.0.join("standard.ndjson"), &[]);
        let closure = check(&standard, "Classical.choice", "axiom").unwrap();
        assert_eq!(
            closure,
            Closure {
                records: STANDARD_RECORDS,
                expressions: NEXT_EXPR,
                declarations: STANDARD_DECLARATIONS,
                standard_axioms: vec!["Classical.choice", "Quot.sound", "propext"],
                closed_references: STANDARD_REFERENCES,
            }
        );
        assert_eq!(
            rejection(check(&standard, "Classical.choice", "thm")),
            "missing required declaration"
        );

        let path = image(
            &directory.0.join("theorem.ndjson"),
            &[
                named(NEXT_NAME, "T"),
                json!({"ie": NEXT_EXPR, "bvar": 0}),
                theorem(NEXT_NAME, 0),
            ],
        );
        let closure = check(&path, "T", "thm").unwrap();
        assert_eq!(
            closure,
            Closure {
                records: STANDARD_RECORDS + 3,
                expressions: NEXT_EXPR + 1,
                declarations: STANDARD_DECLARATIONS + 1,
                standard_axioms: vec!["Classical.choice", "Quot.sound", "propext"],
                closed_references: STANDARD_REFERENCES + 1,
            }
        );
        let record = serde_json::to_value(&closure).unwrap();
        assert_eq!(
            record["standard_axioms"],
            json!(["Classical.choice", "Quot.sound", "propext"])
        );
    }

    #[test]
    fn closure_rejects_repeated_json_fields() {
        let directory = workspace();
        let path = directory.0.join("duplicate.ndjson");
        for raw in [
            "{\"in\":40,\"str\":{\"pre\":0,\"str\":\"T\",\"str\":\"U\"}}\n",
            "{\"ie\":171,\"ie\":171,\"bvar\":0}\n",
        ] {
            image(&path, &[Value::String(raw.into())]);
            assert_eq!(
                rejection(check(&path, "Classical.choice", "axiom")),
                DUPLICATE_FIELD
            );
        }
        image(
            &path,
            &[Value::String("{\"ie\":171,\"bvar\":0.0}\n".into())],
        );
        assert_eq!(
            rejection(check(&path, "Classical.choice", "axiom")),
            "invalid de Bruijn index"
        );
        image(
            &path,
            &[Value::String("{\"ie\":171,\"bvar\":NaN}\n".into())],
        );
        assert!(
            rejection(check(&path, "Classical.choice", "axiom"))
                .starts_with("invalid JSON record: ")
        );
    }

    #[test]
    fn closure_rejects_dangling_and_noncanonical_indices() {
        let directory = workspace();
        let path = directory.0.join("dangling.ndjson");
        let dangling = "dangling or noncanonical index";
        for (record, reason) in [
            (
                json!({"ie": NEXT_EXPR, "app": {"fn": NEXT_EXPR, "arg": 0}}),
                dangling,
            ),
            (json!({"ie": NEXT_EXPR, "sort": 5}), dangling),
            (
                json!({"ie": NEXT_EXPR, "const": {"name": NEXT_NAME, "us": []}}),
                dangling,
            ),
            (
                json!({"in": NEXT_NAME, "str": {"pre": NEXT_NAME, "str": "x"}}),
                dangling,
            ),
            (
                json!({"ie": NEXT_EXPR, "app": {"fn": -1, "arg": 0}}),
                dangling,
            ),
            (
                json!({"ie": NEXT_EXPR + 1, "bvar": 0}),
                "duplicate or skipped expression index",
            ),
            (
                json!({"il": 6, "succ": 0}),
                "duplicate or skipped universe index",
            ),
            (
                json!({"in": 1, "str": {"pre": 0, "str": "alias"}}),
                "invalid name record",
            ),
            (
                json!({"in": NEXT_NAME, "str": {"pre": 0, "str": "Iff"}}),
                "duplicate structured name",
            ),
            (
                json!({"ie": NEXT_EXPR, "future": {}}),
                "unsupported expression future",
            ),
            (json!({"future": true}), "unsupported declaration future"),
            (
                json!({"ie": NEXT_EXPR, "in": NEXT_NAME, "bvar": 0}),
                "unknown or ambiguous fields",
            ),
            (json!([1]), "ambiguous record"),
        ] {
            image(&path, std::slice::from_ref(&record));
            assert_eq!(
                rejection(check(&path, "Classical.choice", "axiom")),
                reason,
                "{record}"
            );
        }
    }

    #[test]
    fn closure_rejects_other_axioms() {
        let directory = workspace();
        let path = directory.0.join("axiom.ndjson");
        for name in ["Unapproved", "Classical.choice"] {
            image(
                &path,
                &[
                    named(NEXT_NAME, name),
                    json!({"axiom": {"name": NEXT_NAME, "levelParams": [], "type": 0, "isUnsafe": false}}),
                ],
            );
            assert_eq!(
                rejection(check(&path, "Classical.choice", "axiom")),
                "nonstandard or ambiguously named axiom"
            );
        }
        // Redeclaring a standard axiom is a duplicate declaration.
        image(
            &path,
            &[json!({"axiom": {"name": 39, "levelParams": [], "type": 0, "isUnsafe": false}})],
        );
        assert_eq!(
            rejection(check(&path, "Classical.choice", "axiom")),
            "duplicate or anonymous declaration"
        );
    }

    #[test]
    fn closure_reports_missing_transitive_declarations() {
        let directory = workspace();
        let path = image(
            &directory.0.join("missing.ndjson"),
            &[
                named(NEXT_NAME, "Missing"),
                json!({"ie": NEXT_EXPR, "const": {"name": NEXT_NAME, "us": []}}),
            ],
        );
        assert_eq!(
            rejection(check(&path, "Classical.choice", "axiom")),
            "missing 1 transitive declarations, including Missing"
        );

        // String and numeric components stay distinct, also as export roots.
        let path = image(
            &directory.0.join("mutual.ndjson"),
            &[
                named(NEXT_NAME, "part.with.dot"),
                json!({"in": NEXT_NAME + 1, "num": {"pre": NEXT_NAME, "i": 7}}),
                json!({"in": NEXT_NAME + 2, "str": {"pre": NEXT_NAME, "str": "7"}}),
                json!({"ie": NEXT_EXPR, "const": {"name": NEXT_NAME + 1, "us": []}}),
                json!({"ie": NEXT_EXPR + 1, "const": {"name": NEXT_NAME + 2, "us": []}}),
            ],
        );
        let mut pending = Vec::new();
        inspect_closure(&path, "Classical.choice", Some(&mut pending), "axiom", None).unwrap();
        let text = |text: &str| Part::Str(Rc::from(text));
        assert_eq!(
            pending,
            [
                vec![text("part.with.dot"), Part::Num(7)],
                vec![text("part.with.dot"), text("7")]
            ]
        );
        let roots: Vec<_> = pending
            .iter()
            .map(|parts| mutual_root(parts).unwrap())
            .collect();
        assert_eq!(roots, ["«part.with.dot».7", "«part.with.dot».«7»"]);
        assert_eq!(
            rejection(check(&path, "Classical.choice", "axiom")),
            "missing 2 transitive declarations, including part.with.dot.7, part.with.dot.7"
        );
        assert!(mutual_root(&[text("a»b")]).is_err());

        let path = image(
            &directory.0.join("literal.ndjson"),
            &[json!({"ie": NEXT_EXPR, "strVal": "text"})],
        );
        assert_eq!(
            rejection(check(&path, "Classical.choice", "axiom")),
            "missing literal type"
        );
        for (literal, reason) in [
            (json!("42"), "missing literal type"),
            (json!(""), "invalid literal"),
            (json!("4a"), "invalid literal"),
            (json!("\u{664}"), "invalid literal"),
            (json!(42), "invalid literal"),
        ] {
            let path = image(
                &directory.0.join("literal.ndjson"),
                &[json!({"ie": NEXT_EXPR, "natVal": literal})],
            );
            assert_eq!(rejection(check(&path, "Classical.choice", "axiom")), reason);
        }
    }

    #[test]
    fn closure_rejects_unsafe_declarations() {
        let directory = workspace();
        let path = directory.0.join("unsafe.ndjson");
        let mut unsafe_def = definition(NEXT_NAME);
        unsafe_def["def"]["safety"] = json!("unsafe");
        let mut partial = definition(NEXT_NAME);
        partial["def"]["safety"] = json!("partial");
        let unsafe_opaque = json!({"opaque": {"name": NEXT_NAME, "type": 0, "value": 0, "levelParams": [], "isUnsafe": true, "all": [NEXT_NAME]}});
        let falsy_opaque = json!({"opaque": {"name": NEXT_NAME, "type": 0, "value": 0, "levelParams": [], "isUnsafe": 0, "all": [NEXT_NAME]}});
        for record in [unsafe_def, partial, unsafe_opaque, falsy_opaque] {
            image(&path, &[named(NEXT_NAME, "U"), record.clone()]);
            assert_eq!(
                rejection(check(&path, "Classical.choice", "axiom")),
                "unsafe or partial declaration",
                "{record}"
            );
        }
        let mut extra = definition(NEXT_NAME);
        extra["def"]["future"] = json!(true);
        image(&path, &[named(NEXT_NAME, "U"), extra]);
        assert_eq!(
            rejection(check(&path, "Classical.choice", "axiom")),
            "unsupported declaration fields for def"
        );
        let mut hints = definition(NEXT_NAME);
        hints["def"]["hints"] = json!({"regular": -1});
        image(&path, &[named(NEXT_NAME, "U"), hints]);
        assert_eq!(
            rejection(check(&path, "Classical.choice", "axiom")),
            "invalid reducibility hints"
        );
        image(&path, &[named(NEXT_NAME, "U"), definition(NEXT_NAME)]);
        check(&path, "U", "def").unwrap();
    }

    /// The authority prefix declares `Goal`; a proof suffix proves it as `Proof`.
    fn authority(path: &Path, suffix: &[Value]) -> (PathBuf, u64) {
        let mut records = vec![named(NEXT_NAME, "Goal"), definition(NEXT_NAME)];
        let prefix = STANDARD_RECORDS + records.len() as u64;
        records.extend_from_slice(suffix);
        (image(path, &records), prefix)
    }

    #[test]
    fn closure_admits_only_the_proof_after_the_authority_prefix() {
        let directory = workspace();
        let path = directory.0.join("sealed.ndjson");
        let goal = json!({"ie": NEXT_EXPR, "const": {"name": NEXT_NAME, "us": []}});
        let proof = [
            named(NEXT_NAME + 1, "Proof"),
            goal.clone(),
            theorem(NEXT_NAME + 1, NEXT_EXPR),
        ];
        let (path_ok, records) = authority(&path, &proof);
        let suffix = Some(ProofSuffix {
            records,
            goal: "Goal",
        });
        let closure = inspect_closure(&path_ok, "Proof", None, "thm", suffix).unwrap();
        assert_eq!(closure.records, records + 3);

        let unexpected = "unexpected declaration or proof subject after authority";
        for (records_after, reason) in [
            (
                vec![
                    named(NEXT_NAME + 1, "Proof"),
                    goal.clone(),
                    definition(NEXT_NAME + 1),
                ],
                unexpected,
            ),
            (
                vec![
                    named(NEXT_NAME + 1, "Proof"),
                    goal.clone(),
                    theorem(NEXT_NAME + 1, 0),
                ],
                unexpected,
            ),
            (
                vec![
                    named(NEXT_NAME + 1, "Proof"),
                    named(NEXT_NAME + 2, "Other"),
                    goal.clone(),
                    theorem(NEXT_NAME + 1, NEXT_EXPR),
                    theorem(NEXT_NAME + 2, NEXT_EXPR),
                ],
                unexpected,
            ),
            (
                vec![json!({"inductive": {"types": [], "ctors": [], "recs": []}})],
                "inductive declaration after authority",
            ),
            (vec![], "missing required declaration"),
        ] {
            let (path, records) = authority(&path, &records_after);
            let suffix = Some(ProofSuffix {
                records,
                goal: "Goal",
            });
            assert_eq!(
                rejection(inspect_closure(&path, "Proof", None, "thm", suffix)),
                reason
            );
        }
        // Inside the suffix even the goal's own definition is unexpected.
        let (path, _) = authority(&path, &[]);
        let suffix = Some(ProofSuffix {
            records: STANDARD_RECORDS,
            goal: "Goal",
        });
        assert_eq!(
            rejection(inspect_closure(&path, "Goal", None, "def", suffix)),
            unexpected
        );
    }

    #[test]
    fn closure_rejects_altered_standard_bytes_and_unterminated_records() {
        let directory = workspace();
        let path = directory.0.join("altered.ndjson");
        let mut altered = STANDARD.to_vec();
        let offset = altered
            .windows(11)
            .position(|window| window == b"\"str\":\"Iff\"")
            .unwrap();
        altered[offset + 7] = b'X';
        fs::write(&path, &altered).unwrap();
        assert_eq!(
            rejection(check(&path, "Classical.choice", "axiom")),
            "standard axiom closure mismatch"
        );
        fs::write(&path, &STANDARD[..STANDARD.len() - 1]).unwrap();
        assert_eq!(
            rejection(check(&path, "Classical.choice", "axiom")),
            "standard axiom closure mismatch"
        );
        image(&path, &[Value::String("{\"ie\":171,\"bvar\":0}".into())]);
        assert_eq!(
            rejection(check(&path, "Classical.choice", "axiom")),
            "unterminated record"
        );
    }

    #[test]
    fn deep_names_stay_linear() {
        let directory = workspace();
        let path = directory.0.join("deep.ndjson");
        let records: Vec<Value> = (0..8192)
            .map(|depth| {
                let pre = if depth == 0 { 0 } else { NEXT_NAME + depth - 1 };
                json!({"in": NEXT_NAME + depth, "str": {"pre": pre, "str": "part"}})
            })
            .collect();
        image(&path, &records);
        let closure = check(&path, "Classical.choice", "axiom").unwrap();
        assert_eq!(closure.records, STANDARD_RECORDS + 8192);
    }

    #[test]
    fn snapshot_seals_only_an_extension_of_the_authority() {
        let directory = workspace();
        let work = &directory.0;
        let authority = work.join("authority.ndjson");
        let candidate = work.join("candidate.ndjson");
        let sealed = work.join("sealed.ndjson");
        let prefix = b"{\"a\":1}\n{\"b\":2}\n";

        fs::write(&authority, prefix).unwrap();
        fs::write(&candidate, b"{\"a\":1}\n{\"b\":3}\n{\"c\":4}\n").unwrap();
        let error = snapshot(&candidate, &authority, &sealed).unwrap_err();
        assert_eq!(
            error.to_string(),
            "declaration environment differs from current input"
        );
        fs::write(&candidate, &prefix[..5]).unwrap();
        let error = snapshot(&candidate, &authority, &sealed).unwrap_err();
        assert_eq!(
            error.to_string(),
            "declaration environment differs from current input: incomplete prefix"
        );
        fs::write(&candidate, prefix).unwrap();
        let error = snapshot(&candidate, &authority, &sealed).unwrap_err();
        assert_eq!(
            error.to_string(),
            "expected a certificate with a proof suffix"
        );
        let error = snapshot(work, &authority, &sealed).unwrap_err();
        assert_eq!(
            error.to_string(),
            "expected bounded regular certificate with a proof suffix"
        );
        assert_eq!(fs::read(&authority).unwrap(), prefix);
        assert!(!sealed.exists());

        let complete = [prefix.as_slice(), b"{\"proof\":true}\n"].concat();
        fs::write(&candidate, &complete).unwrap();
        // A failure after the comparison restores the authority image.
        fs::write(&sealed, b"occupied").unwrap();
        let error = snapshot(&candidate, &authority, &sealed).unwrap_err();
        assert!(matches!(error, Error::Io(..)), "{error}");
        assert_eq!(fs::read(&authority).unwrap(), prefix);
        fs::remove_file(&sealed).unwrap();

        let certificate = snapshot(&candidate, &authority, &sealed).unwrap();
        assert_eq!(
            certificate,
            Sealed {
                bytes: complete.len() as u64,
                sha256: digest(&complete)
            }
        );
        assert_eq!(fs::read(&sealed).unwrap(), complete);
        assert_eq!(
            fs::metadata(&sealed).unwrap().ino(),
            fs::metadata(&authority).unwrap().ino()
        );
    }

    #[test]
    fn private_file_bytes_counts_each_regular_inode_once() {
        let directory = workspace();
        let work = &directory.0;
        fs::write(work.join("a"), b"abc").unwrap();
        fs::hard_link(work.join("a"), work.join("b")).unwrap();
        fs::write(work.join("c"), b"12345").unwrap();
        std::os::unix::fs::symlink(work.join("c"), work.join("d")).unwrap();
        fs::create_dir(work.join("nested")).unwrap();
        fs::write(work.join("nested/e"), b"ignored").unwrap();
        assert_eq!(private_file_bytes(work).unwrap(), 8);
    }

    #[test]
    fn policy_matches_the_reviewed_configuration() {
        let path = Path::new("/private/work/sealed.ndjson");
        let config: Value = serde_json::from_str(&policy_for(path).unwrap()).unwrap();
        let mut expected = policy();
        expected["export_file_path"] = json!(path.to_str().unwrap());
        assert_eq!(config, expected);

        let reordered = POLICY_FILE.replace(
            "\"propext\",\n    \"Classical.choice\"",
            "\"Classical.choice\",\n    \"propext\"",
        );
        assert_ne!(reordered, POLICY_FILE);
        for drifted in [
            POLICY_FILE.replace("\"num_threads\": 1", "\"num_threads\": 2"),
            POLICY_FILE.replace("\"num_threads\": 1", "\"num_threads\": 1.0"),
            POLICY_FILE.replace(
                "\"unsafe_permit_all_axioms\": false",
                "\"unsafe_permit_all_axioms\": 0",
            ),
            POLICY_FILE.replace(
                "\"print_success_message\": true",
                "\"print_success_message\": true, \"extra\": 1",
            ),
            reordered,
        ] {
            assert_ne!(drifted, POLICY_FILE);
            let error = policy_from(&drifted, path).unwrap_err();
            assert_eq!(error.to_string(), "nanoda policy drift");
        }
        let foreign = Path::new(std::ffi::OsStr::from_bytes(b"/work/\xff.ndjson"));
        assert!(policy_for(foreign).is_err());
    }

    /// A fake toolchain whose `leanexport` prints `first`, or `second` once
    /// the root `«Missing»` is requested.
    fn exporter(work: &Path, first: &[Value], second: &[Value]) -> PathBuf {
        let prefix = work.join("toolchain");
        fs::create_dir_all(prefix.join("bin")).unwrap();
        let first = image(&work.join("first.fixture"), first);
        let second = image(&work.join("second.fixture"), second);
        executable(
            &prefix.join("bin/leanexport"),
            &format!(
                "#!/bin/sh\n[ \"$1 $2 $3\" = 'Module -- Goal' ] || exit 9\n\
                 case \"$*\" in *Missing*) exec cat '{}';; *) exec cat '{}';; esac\n",
                second.display(),
                first.display()
            ),
        );
        prefix
    }

    #[test]
    fn export_roots_adds_mutual_roots_until_the_closure_is_complete() {
        let directory = workspace();
        let work = &directory.0;
        let incomplete = [
            named(NEXT_NAME, "Goal"),
            named(NEXT_NAME + 1, "Missing"),
            json!({"ie": NEXT_EXPR, "const": {"name": NEXT_NAME + 1, "us": []}}),
            definition(NEXT_NAME),
        ];
        let mut complete = incomplete.to_vec();
        complete.push(definition(NEXT_NAME + 1));
        let prefix = exporter(work, &incomplete, &complete);
        let env: Environment = std::env::vars_os().collect();
        let roots = vec!["Goal".to_owned()];
        let request = Export {
            work,
            env: &env,
            prefix: &prefix,
            image: &work.join("authority.ndjson"),
            module: "Module",
            roots: &roots,
            target: "Goal",
            kind: "def",
            profile: "boxed",
            timeout: Duration::from_secs(30),
        };
        let (closure, all) = export_roots(&request).unwrap();
        assert_eq!(all, ["Goal", "«Missing»"]);
        assert_eq!((closure.export_passes, closure.additional_roots), (2, 1));
        assert_eq!(closure.closure.declarations, STANDARD_DECLARATIONS + 2);
        assert_eq!(
            closure.bytes,
            fs::metadata(work.join("authority.ndjson")).unwrap().len()
        );
        let phases: Vec<_> = closure
            .export_measurements
            .iter()
            .map(|phase| phase.phase.as_str())
            .collect();
        assert_eq!(phases, ["export_boxed_0", "export_boxed_1"]);
        let record = serde_json::to_value(&closure).unwrap();
        assert_eq!(record["records"], json!(STANDARD_RECORDS + 5));
        assert!(work.join("export_boxed_1.stderr").exists());

        // An exporter that never emits a requested root is rejected.
        let prefix = exporter(work, &incomplete, &incomplete);
        let request = Export {
            prefix: &prefix,
            ..request
        };
        let error = export_roots(&request).unwrap_err();
        assert_eq!(
            error.to_string(),
            "pinned exporter did not emit a requested declaration"
        );

        // A failing exporter is rejected before any audit.
        executable(&prefix.join("bin/leanexport"), "#!/bin/sh\nexit 1\n");
        let error = export_roots(&request).unwrap_err();
        assert_eq!(
            error.to_string(),
            "failed or oversized authority export for boxed"
        );
    }
}
