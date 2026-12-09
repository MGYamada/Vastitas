//! Closed witnesses for the protocol-10 declaration decoder.
//!
//! A port of `experiments/compiler_validation/boxed_certificate/source_decode.py`
//! and of the JSON and string spellings of `official_exit/run.py`. Each package
//! carries an equation between its encoded fields and bodies and the decoded
//! package. Long body lists receive checked row witnesses, eight per worker.
//! The generated text must equal the Python reference byte for byte.
//!
//! JSON is read with [`parse_json`], which keeps the guarantees the Python
//! reference relies on: a repeated object key is rejected at every depth and
//! integers keep their exact value.

use std::collections::BTreeMap;
use std::fmt::Write as _;

/// Bodies per row worker.
pub(crate) const ROWS_PER_WORKER: usize = 8;
/// Packages whose identities replay directly. Larger inputs check each
/// package's owner and dependency targets in its own worker.
pub(crate) const INLINE_PACKAGES: usize = 3;
const ORACLE: &str = "import VastitasOracle.CertificatePackages";
/// Wire field, decoder and decoded type, in the reference's order.
const DECODERS: [(&str, &str, &str); 5] = [
    (
        "indexed_declarations",
        "Indexed.Wire.declaration",
        "Indexed.Source.Declaration",
    ),
    (
        "functions",
        "Indexed.Wire.function",
        "Indexed.FunctionSource.Function",
    ),
    (
        "methods",
        "Indexed.Wire.method",
        "Indexed.DispatchSource.Method",
    ),
    (
        "contributions",
        "Indexed.Wire.contribution",
        "Indexed.DispatchSource.Contribution",
    ),
    (
        "resource_functions",
        "Wire.function",
        "ResourceSource.Function",
    ),
];

/// Nested arrays and objects accepted by [`parse_json`]. The reference renders
/// every nested value recursively and stops near 500 levels.
pub(crate) const MAX_JSON_DEPTH: usize = 1024;
/// Python's default limit on the digits of an integer literal.
const MAX_INT_DIGITS: usize = 4300;

/// A JSON value with the distinctions of Python's `json` module.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Json {
    Null,
    Bool(bool),
    /// An integer in canonical decimal, as Python's `str(int)` spells it.
    Int(String),
    /// A number with a fraction or an exponent, as spelled.
    Float(String),
    Str(String),
    Arr(Vec<Json>),
    /// Object fields. Python sorts keys by code point; so does `String`.
    Obj(BTreeMap<String, Json>),
}

impl Json {
    pub(crate) fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Obj(fields) => fields.get(key),
            _ => None,
        }
    }

    /// `value[key]` of the reference: a missing key or a non-object fails.
    pub(crate) fn field(&self, key: &str) -> Result<&Json, String> {
        match self {
            Json::Obj(fields) => fields
                .get(key)
                .ok_or_else(|| format!("missing JSON field {key:?}")),
            _ => Err(format!("expected a JSON object with field {key:?}")),
        }
    }

    pub(crate) fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(text) => Some(text),
            _ => None,
        }
    }

    pub(crate) fn as_array(&self) -> Option<&[Json]> {
        match self {
            Json::Arr(items) => Some(items),
            _ => None,
        }
    }

    pub(crate) fn as_object(&self) -> Option<&BTreeMap<String, Json>> {
        match self {
            Json::Obj(fields) => Some(fields),
            _ => None,
        }
    }

    /// An integer that fits in `i128`. Booleans and floats are not integers.
    pub(crate) fn as_i128(&self) -> Option<i128> {
        match self {
            Json::Int(text) => text.parse().ok(),
            _ => None,
        }
    }

    pub(crate) fn as_u64(&self) -> Option<u64> {
        match self {
            Json::Int(text) => text.parse().ok(),
            _ => None,
        }
    }

    pub(crate) fn str_field(&self, key: &str) -> Result<&str, String> {
        self.field(key)?
            .as_str()
            .ok_or_else(|| format!("expected a string in JSON field {key:?}"))
    }

    pub(crate) fn array_field(&self, key: &str) -> Result<&[Json], String> {
        self.field(key)?
            .as_array()
            .ok_or_else(|| format!("expected an array in JSON field {key:?}"))
    }
}

/// Parses one JSON document. Rejects a repeated key in any object, nesting
/// beyond [`MAX_JSON_DEPTH`], integers of more than 4,300 digits, unpaired
/// surrogate escapes and the non-standard `NaN` and `Infinity` tokens.
pub(crate) fn parse_json(text: &str) -> Result<Json, String> {
    Parser {
        bytes: text.as_bytes(),
        pos: 0,
    }
    .document()
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

enum Frame {
    Array(Vec<Json>),
    Object(BTreeMap<String, Json>, String),
}

impl Parser<'_> {
    fn error(&self, what: &str) -> String {
        format!("invalid JSON at byte {}: {what}", self.pos)
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn next(&mut self) -> Option<u8> {
        let byte = self.peek()?;
        self.pos += 1;
        Some(byte)
    }

    fn whitespace(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.pos += 1;
        }
    }

    // Values nest through an explicit stack, so deep input needs no native recursion.
    fn document(mut self) -> Result<Json, String> {
        let mut stack: Vec<Frame> = Vec::new();
        self.whitespace();
        'value: loop {
            let mut value = match self.peek() {
                Some(b'{') => {
                    self.pos += 1;
                    self.whitespace();
                    if self.peek() == Some(b'}') {
                        self.pos += 1;
                        Json::Obj(BTreeMap::new())
                    } else {
                        if stack.len() >= MAX_JSON_DEPTH {
                            return Err(self.error("nesting limit exceeded"));
                        }
                        let key = self.key()?;
                        stack.push(Frame::Object(BTreeMap::new(), key));
                        continue 'value;
                    }
                }
                Some(b'[') => {
                    self.pos += 1;
                    self.whitespace();
                    if self.peek() == Some(b']') {
                        self.pos += 1;
                        Json::Arr(Vec::new())
                    } else {
                        if stack.len() >= MAX_JSON_DEPTH {
                            return Err(self.error("nesting limit exceeded"));
                        }
                        stack.push(Frame::Array(Vec::new()));
                        continue 'value;
                    }
                }
                Some(b'"') => {
                    self.pos += 1;
                    Json::Str(self.string()?)
                }
                Some(b't') => self.literal("true", Json::Bool(true))?,
                Some(b'f') => self.literal("false", Json::Bool(false))?,
                Some(b'n') => self.literal("null", Json::Null)?,
                Some(b'-' | b'0'..=b'9') => self.number()?,
                _ => return Err(self.error("expected a value")),
            };
            loop {
                self.whitespace();
                match stack.last_mut() {
                    None => {
                        if self.pos != self.bytes.len() {
                            return Err(self.error("trailing data"));
                        }
                        return Ok(value);
                    }
                    Some(Frame::Array(items)) => {
                        items.push(value);
                        match self.next() {
                            Some(b',') => {
                                self.whitespace();
                                continue 'value;
                            }
                            Some(b']') => {
                                let Some(Frame::Array(items)) = stack.pop() else {
                                    unreachable!("the innermost frame is an array")
                                };
                                value = Json::Arr(items);
                            }
                            _ => return Err(self.error("expected ',' or ']'")),
                        }
                    }
                    Some(Frame::Object(fields, key)) => {
                        let key = std::mem::take(key);
                        if fields.contains_key(&key) {
                            return Err(format!("duplicate JSON field {key:?}"));
                        }
                        fields.insert(key, value);
                        match self.next() {
                            Some(b',') => {
                                self.whitespace();
                                let next = self.key()?;
                                if let Some(Frame::Object(_, key)) = stack.last_mut() {
                                    *key = next;
                                }
                                continue 'value;
                            }
                            Some(b'}') => {
                                let Some(Frame::Object(fields, _)) = stack.pop() else {
                                    unreachable!("the innermost frame is an object")
                                };
                                value = Json::Obj(fields);
                            }
                            _ => return Err(self.error("expected ',' or '}'")),
                        }
                    }
                }
            }
        }
    }

    fn key(&mut self) -> Result<String, String> {
        if self.next() != Some(b'"') {
            return Err(self.error("expected a string key"));
        }
        let key = self.string()?;
        self.whitespace();
        if self.next() != Some(b':') {
            return Err(self.error("expected ':'"));
        }
        self.whitespace();
        Ok(key)
    }

    fn literal(&mut self, word: &str, value: Json) -> Result<Json, String> {
        if self.bytes[self.pos..].starts_with(word.as_bytes()) {
            self.pos += word.len();
            Ok(value)
        } else {
            Err(self.error("expected a value"))
        }
    }

    fn digits(&mut self) -> usize {
        let start = self.pos;
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        self.pos - start
    }

    fn number(&mut self) -> Result<Json, String> {
        let start = self.pos;
        let negative = self.peek() == Some(b'-');
        if negative {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => self.pos += 1,
            Some(b'1'..=b'9') => {
                self.digits();
            }
            _ => return Err(self.error("expected a digit")),
        }
        let integer_end = self.pos;
        let mut float = false;
        if self.peek() == Some(b'.') && matches!(self.bytes.get(self.pos + 1), Some(b'0'..=b'9')) {
            self.pos += 1;
            self.digits();
            float = true;
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            let mark = self.pos;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if self.digits() == 0 {
                self.pos = mark;
            } else {
                float = true;
            }
        }
        // The number is ASCII, a slice of valid UTF-8.
        let text = String::from_utf8_lossy(&self.bytes[start..self.pos]).into_owned();
        if float {
            return Ok(Json::Float(text));
        }
        let digits = integer_end - start - usize::from(negative);
        if digits > MAX_INT_DIGITS {
            return Err(self.error("integer literal exceeds 4300 digits"));
        }
        Ok(Json::Int(if text == "-0" { "0".into() } else { text }))
    }

    fn hex4(&mut self) -> Result<u32, String> {
        let digits = self
            .bytes
            .get(self.pos..self.pos + 4)
            .ok_or_else(|| self.error("truncated unicode escape"))?;
        let text = std::str::from_utf8(digits).map_err(|_| self.error("invalid unicode escape"))?;
        if !text.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(self.error("invalid unicode escape"));
        }
        self.pos += 4;
        u32::from_str_radix(text, 16).map_err(|_| self.error("invalid unicode escape"))
    }

    // The opening quote is consumed. Runs between escapes are copied whole.
    fn string(&mut self) -> Result<String, String> {
        let mut out = Vec::new();
        loop {
            let start = self.pos;
            while let Some(byte) = self.peek() {
                if byte == b'"' || byte == b'\\' || byte < 0x20 {
                    break;
                }
                self.pos += 1;
            }
            out.extend_from_slice(&self.bytes[start..self.pos]);
            match self.next() {
                Some(b'"') => break,
                Some(b'\\') => {
                    let escaped = match self.next() {
                        Some(b'"') => '"',
                        Some(b'\\') => '\\',
                        Some(b'/') => '/',
                        Some(b'b') => '\u{8}',
                        Some(b'f') => '\u{c}',
                        Some(b'n') => '\n',
                        Some(b'r') => '\r',
                        Some(b't') => '\t',
                        Some(b'u') => {
                            let high = self.hex4()?;
                            let code = if (0xd800..0xdc00).contains(&high) {
                                if !self.bytes[self.pos..].starts_with(b"\\u") {
                                    return Err(self.error("unpaired surrogate escape"));
                                }
                                self.pos += 2;
                                let low = self.hex4()?;
                                if !(0xdc00..0xe000).contains(&low) {
                                    return Err(self.error("unpaired surrogate escape"));
                                }
                                0x10000 + ((high - 0xd800) << 10) + (low - 0xdc00)
                            } else {
                                high
                            };
                            char::from_u32(code)
                                .ok_or_else(|| self.error("unpaired surrogate escape"))?
                        }
                        _ => return Err(self.error("invalid escape")),
                    };
                    let mut buffer = [0; 4];
                    out.extend_from_slice(escaped.encode_utf8(&mut buffer).as_bytes());
                }
                Some(_) => return Err(self.error("control character in string")),
                None => return Err(self.error("unterminated string")),
            }
        }
        String::from_utf8(out).map_err(|_| self.error("invalid UTF-8 in string"))
    }
}

/// A Lean string literal: control characters and DEL as `\uXXXX`, quotes
/// and backslashes escaped, everything else verbatim (`run.py` `lean_string`).
pub(crate) fn lean_string(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for ch in text.chars() {
        let code = u32::from(ch);
        if code < 32 || code == 127 {
            let _ = write!(out, "\\u{code:04x}");
        } else if ch == '"' || ch == '\\' {
            out.push('\\');
            out.push(ch);
        } else {
            out.push(ch);
        }
    }
    out.push('"');
    out
}

/// A Lean `Json` term for `value`. Strings go through `quote`; object keys are
/// always literals, in sorted order (`run.py` `json_term`).
pub(crate) fn json_term(
    value: &Json,
    quote: &mut dyn FnMut(&str) -> String,
) -> Result<String, String> {
    enum Task<'a> {
        Value(&'a Json),
        Text(&'static str),
        Key(&'a str),
    }
    let mut out = String::new();
    let mut stack = vec![Task::Value(value)];
    while let Some(task) = stack.pop() {
        match task {
            Task::Text(text) => out.push_str(text),
            Task::Key(key) => {
                out.push('(');
                out.push_str(&lean_string(key));
                out.push_str(", ");
            }
            Task::Value(value) => match value {
                Json::Null => out.push_str(".null"),
                Json::Bool(value) => {
                    out.push_str(if *value { ".bool true" } else { ".bool false" })
                }
                Json::Int(value) => {
                    let _ = write!(out, "(toJson ({value} : Int))");
                }
                Json::Float(_) => return Err("unsupported protocol-10 JSON type float".into()),
                Json::Str(value) => {
                    out.push_str(".str ");
                    out.push_str(&quote(value));
                }
                Json::Arr(items) => {
                    out.push_str(".arr #[");
                    stack.push(Task::Text("]"));
                    for (i, item) in items.iter().enumerate().rev() {
                        stack.push(Task::Value(item));
                        if i > 0 {
                            stack.push(Task::Text(", "));
                        }
                    }
                }
                Json::Obj(fields) => {
                    out.push_str("(Json.mkObj [");
                    stack.push(Task::Text("])"));
                    for (i, (key, item)) in fields.iter().enumerate().rev() {
                        stack.push(Task::Text(")"));
                        stack.push(Task::Value(item));
                        stack.push(Task::Key(key));
                        if i > 0 {
                            stack.push(Task::Text(", "));
                        }
                    }
                }
            },
        }
    }
    Ok(out)
}

/// [`json_term`] with every string as a literal.
pub(crate) fn json_literal(value: &Json) -> Result<String, String> {
    json_term(value, &mut |text| lean_string(text))
}

/// An object term whose listed fields are replaced by closed terms. Keys
/// without a field are ignored (`source_decode.py` `json_object`).
pub(crate) fn json_object(
    fields: &BTreeMap<String, Json>,
    replacements: &[(&str, &str)],
    quote: &mut dyn FnMut(&str) -> String,
) -> Result<String, String> {
    let mut pairs = Vec::with_capacity(fields.len());
    for (key, value) in fields {
        let term = match replacements.iter().find(|(name, _)| name == key) {
            Some((_, term)) => (*term).to_owned(),
            None => json_term(value, quote)?,
        };
        pairs.push(format!("({}, {term})", lean_string(key)));
    }
    Ok(format!("(Json.mkObj [{}])", pairs.join(", ")))
}

fn module(imports: &str, body: &str) -> String {
    format!(
        "{imports}
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof.Source
open Lean VastitasKernel VastitasKernel.ResourceSource
{body}
end VastitasProof.Source
"
    )
}

fn witness(name: &str, result_type: &str, expression: &str) -> String {
    format!(
        "def {name} : {{ p : {result_type} // {expression} = .ok p }} := by
  have decoded := Eq.refl ({expression})
  conv at decoded => rhs; cbv
  exact ⟨_, decoded⟩"
    )
}

fn object<'a>(value: &'a Json, what: &str) -> Result<&'a BTreeMap<String, Json>, String> {
    value
        .as_object()
        .ok_or_else(|| format!("expected a JSON object for {what}"))
}

/// A typed value and its decoder equation for a package containing only
/// module envelopes, or `None` when the package needs the general witness.
fn empty_package_witness(package: &Json) -> Result<Option<(String, String)>, String> {
    let fields = object(package, "a package")?;
    if fields.contains_key("geometry_compat") {
        return Ok(None);
    }
    let modules_json = package.array_field("modules")?;
    let mut modules = Vec::new();
    let mut equation = String::from("by with_unfolding_all rfl");
    for m in modules_json {
        let entries = object(m, "a module")?;
        if entries.iter().any(|(key, value)| {
            !matches!(key.as_str(), "path" | "public" | "span") && *value != Json::Arr(Vec::new())
        }) {
            return Ok(None);
        }
        let span = m.field("span")?;
        let mut positions = Vec::new();
        for key in ["start", "end", "line", "column"] {
            positions.push(span.field(key)?);
        }
        let public = m.field("public")?;
        let Json::Bool(public) = public else {
            return Ok(None);
        };
        let mut numbers = Vec::new();
        for position in positions {
            match position {
                Json::Int(text) if !text.starts_with('-') => numbers.push(text.as_str()),
                _ => return Ok(None),
            }
        }
        let span_term = format!("⟨{}⟩", numbers.join(", "));
        let path = m
            .array_field("path")?
            .iter()
            .map(|part| part.as_str().map(lean_string))
            .collect::<Option<Vec<_>>>()
            .ok_or("expected a module path of strings")?;
        let keys: Vec<&str> = entries.keys().map(String::as_str).collect();
        if modules_json.len() == 1
            && *public
            && path.is_empty()
            && keys
                == [
                    "functions",
                    "generics",
                    "imports",
                    "methods",
                    "path",
                    "public",
                    "span",
                ]
        {
            let location = json_literal(span)?;
            equation = format!(
                "VastitasOracle.CertificateEmptyModule.package (location := {location}) \
                 (position := {span_term}) (by with_unfolding_all rfl) (by with_unfolding_all rfl) \
                 (by with_unfolding_all rfl)"
            );
        }
        let envelope = format!(
            "{{path := [{}], isPublic := {public}, span := {span_term}, \
             imports := [], functions := [], generics := [], methods := []}}",
            path.join(", ")
        );
        modules.push(format!(
            "{{pureModule := {{module := {envelope}, declarations := []}}, functions := []}}"
        ));
    }
    let mut identity = Vec::new();
    for key in ["source", "name", "version"] {
        identity.push(lean_string(package.str_field(key)?));
    }
    let mut deps = Vec::new();
    for d in package.array_field("dependencies")? {
        deps.push(format!(
            "⟨{}, {}⟩",
            lean_string(d.str_field("alias")?),
            lean_string(d.str_field("target")?)
        ));
    }
    Ok(Some((
        format!(
            "{{id := ⟨{}⟩, dependencies := [{}], modules := [{}]}}",
            identity.join(", "),
            deps.join(", "),
            modules.join(", ")
        ),
        equation,
    )))
}

/// The stripped function and its named observations, checked in one worker.
fn observed_function_row(label: &str, item: &Json) -> Result<(String, String, String), String> {
    let row = format!("{label}Wire");
    let decoded = format!("{label}Observed");
    let clean = format!("{label}BodyWire");
    let annotations = format!("{label}Annotations");
    let observed_read = format!("{label}ObservedRead");
    let value = format!("{label}Value");
    let body_read = format!("{label}Read");
    let observation_type = "String × List Indexed.Core.Observation";
    let lines = [
        format!("def {row} : Json := {}", json_literal(item)?),
        format!(
            "def {decoded} : {{p : Json × ({observation_type}) // Wire.observedFunction {row} = .ok (p.1, some p.2)}} := by"
        ),
        format!("  have decoded := Eq.refl (Wire.observedFunction {row})"),
        "  conv at decoded => rhs; cbv".into(),
        "  exact ⟨(_, _), decoded⟩".into(),
        format!("def {clean} := {decoded}.val.1"),
        format!("def {annotations} := {decoded}.val.2"),
        format!(
            "theorem {observed_read} : Wire.observedFunction {row} = .ok ({clean}, some {annotations}) := {decoded}.property"
        ),
        witness(
            label,
            "Indexed.FunctionSource.Function",
            &format!("Indexed.Wire.function {clean}"),
        ),
        format!("def {value} := {label}.val"),
        format!(
            "theorem {body_read} : Indexed.Wire.function {clean} = .ok {value} := {label}.property"
        ),
    ];
    let rules = format!(
        "attribute [local cbv_opaque] {row} {clean} {annotations} {value}\n\
         attribute [local cbv_eval] {observed_read} {body_read}"
    );
    Ok((row, lines.join("\n"), rules))
}

fn decoded_row(
    label: &str,
    key: &str,
    decoder: &str,
    result_type: &str,
    item: &Json,
) -> Result<(String, String, String), String> {
    let fields = object(item, "a declaration row")?;
    if key == "functions" && fields.contains_key("observations") {
        return observed_function_row(label, item);
    }
    let row = format!("{label}Wire");
    let value = format!("{label}Value");
    let proof = format!("{label}Read");
    let mut body = vec![
        format!("def {row} : Json := {}", json_literal(item)?),
        witness(label, result_type, &format!("{decoder} {row}")),
        format!("def {value} := {label}.val"),
        format!("theorem {proof} : {decoder} {row} = .ok {value} := {label}.property"),
    ];
    let mut rules = vec![proof];
    if key == "functions" {
        let observation = format!("{label}Observations");
        body.push(format!(
            "theorem {observation} : {row}.getObjVal? \"observations\" = \
             .error \"property not found: observations\" := by with_unfolding_all rfl"
        ));
        rules.push(observation);
    }
    // During package replay cbv uses the row's proved equation. Keeping both
    // endpoints opaque to this tactic avoids reconstructing the body a second time.
    let attributes = format!(
        "attribute [local cbv_opaque] {row} {value}\nattribute [local cbv_eval] {}",
        rules.join(" ")
    );
    Ok((row, body.join("\n"), attributes))
}

fn source_identity(path: &str) -> String {
    match path.strip_prefix('/') {
        Some(rest) => format!("(absoluteSource {})", lean_string(rest)),
        None => "(by cbv)".into(),
    }
}

/// The package module and, for long body lists, its row workers first.
fn package_modules(
    index: usize,
    package: &Json,
    manifest_identities: bool,
) -> Result<Vec<(String, String)>, String> {
    let name = format!("SourcePackage{index}");
    let row = format!("packageRow{index}");
    let result = format!("packageResult{index}");
    let source_modules = package.array_field("modules")?;
    let mut count = 0;
    for m in source_modules {
        let fields = object(m, "a module")?;
        for (key, _, _) in DECODERS {
            if let Some(items) = fields.get(key) {
                count += items
                    .as_array()
                    .ok_or_else(|| format!("expected an array in JSON field {key:?}"))?
                    .len();
            }
        }
    }

    let package_source = |imports: &[String], attributes: &[String], wire: &str| {
        let empty = if manifest_identities && count == 0 {
            empty_package_witness(package)?
        } else {
            None
        };
        let decoded = match empty {
            Some((value, equation)) => format!(
                "def packageValue{index} : Package := {value}\n\
                 def {result} : {{p : Package // Wire.package {row} = .ok p}} := \
                 ⟨packageValue{index}, {equation}⟩"
            ),
            None => {
                let mut decoded = witness(&result, "Package", &format!("Wire.package {row}"));
                if manifest_identities {
                    let _ = write!(decoded, "\nabbrev packageValue{index} := {result}.val");
                }
                decoded
            }
        };
        let mut body: Vec<String> = attributes.to_vec();
        body.push(format!("def {row} : Json := {wire}"));
        body.push(decoded);
        if manifest_identities {
            let deps = package.array_field("dependencies")?;
            let mut targets = String::new();
            for d in deps {
                let _ = write!(
                    targets,
                    "(dependencyIdentity {} ",
                    source_identity(d.str_field("target")?)
                );
            }
            body.push(format!(
                "open VastitasOracle.CertificatePackages in\n\
                 theorem identity{index} : usesReservedIdentity packageValue{index} = false :=\n  \
                 ownerIdentity _ {} {targets}rfl{}",
                source_identity(package.str_field("source")?),
                ")".repeat(deps.len())
            ));
        }
        Ok::<_, String>((name.clone(), module(&imports.join("\n"), &body.join("\n"))))
    };

    let mut out = Vec::new();
    if count <= ROWS_PER_WORKER {
        out.push(package_source(
            &[ORACLE.into()],
            &[],
            &json_literal(package)?,
        )?);
        return Ok(out);
    }
    let mut imports = vec![ORACLE.to_owned()];
    let mut modules = Vec::new();
    let mut attributes = Vec::new();
    let mut chunk = Vec::new();
    for (m, source) in source_modules.iter().enumerate() {
        let source_fields = object(source, "a module")?;
        let mut fields = Vec::new();
        for (key, decoder, result_type) in DECODERS {
            let Some(items) = source_fields.get(key) else {
                continue;
            };
            let mut entries = Vec::new();
            for (i, item) in items.as_array().unwrap_or_default().iter().enumerate() {
                let (entry, evidence, rules) = decoded_row(
                    &format!("p{index}m{m}{key}{i}"),
                    key,
                    decoder,
                    result_type,
                    item,
                )?;
                entries.push(entry);
                chunk.push(evidence);
                attributes.push(rules);
                if chunk.len() == ROWS_PER_WORKER {
                    let part = format!("{name}Rows{}", imports.len());
                    out.push((part.clone(), module(ORACLE, &chunk.join("\n"))));
                    imports.push(format!("import {part}"));
                    chunk.clear();
                }
            }
            fields.push((key, format!(".arr #[{}]", entries.join(", "))));
        }
        let replacements: Vec<(&str, &str)> = fields
            .iter()
            .map(|(key, term)| (*key, term.as_str()))
            .collect();
        modules.push(json_object(source_fields, &replacements, &mut |text| {
            lean_string(text)
        })?);
    }
    if !chunk.is_empty() {
        let part = format!("{name}Rows{}", imports.len());
        out.push((part.clone(), module(ORACLE, &chunk.join("\n"))));
        imports.push(format!("import {part}"));
    }
    let modules_term = format!(".arr #[{}]", modules.join(", "));
    let wire = json_object(
        object(package, "a package")?,
        &[("modules", &modules_term)],
        &mut |text| lean_string(text),
    )?;
    out.push(package_source(&imports, &attributes, &wire)?);
    Ok(out)
}

/// Decodes each package once, then checks the identities and operator names
/// on the recovered program. Returns `(module name, Lean source)` in
/// dependency order: package workers, `SourceFields`, `SourceIdentities`
/// and `SourceOperators` (`source_decode.py` `declaration_modules`).
pub(crate) fn declaration_modules(wire: &Json) -> Result<Vec<(String, String)>, String> {
    let wire_fields = object(wire, "the wire")?;
    let packages = wire.array_field("packages")?;
    let manifest_identities = packages.len() > INLINE_PACKAGES;
    let mut out = Vec::new();
    let mut imports = Vec::new();
    let mut rows = Vec::new();
    let mut values = Vec::new();
    let mut steps = String::new();
    for (i, package) in packages.iter().enumerate() {
        out.extend(package_modules(i, package, manifest_identities)?);
        imports.push(format!("import SourcePackage{i}"));
        rows.push(format!("packageRow{i}"));
        values.push(if manifest_identities {
            format!("packageValue{i}")
        } else {
            format!("packageResult{i}.val")
        });
        let _ = write!(
            steps,
            "VastitasOracle.CertificatePackages.map_row packageResult{i}.property ("
        );
    }
    let package_rows = rows.join(", ");
    let packages_term = format!(".arr #[{package_rows}]");
    let header = json_object(
        wire_fields,
        &[
            ("packages", &packages_term),
            ("root_source", ".null"),
            ("expected_function_revision", ".null"),
        ],
        &mut |text| lean_string(text),
    )?;
    let root = lean_string(wire.str_field("root")?);
    let file = lean_string(wire.str_field("file")?);
    let legacy = if wire.get("legacy_geometry") == Some(&Json::Bool(true)) {
        "true"
    } else {
        "false"
    };
    let mapped = format!("{steps}by rfl{}", ")".repeat(packages.len()));
    let mut field_imports = vec![ORACLE.to_owned()];
    field_imports.extend(imports);
    out.push((
        "SourceFields".into(),
        module(
            &field_imports.join("\n"),
            &format!(
                "def headerWire : Json := {header}
def raw : Program := {{file := {file}, root := {root}, legacyGeometry := {legacy}, packages := [{}]}}
theorem fields : Wire.decodeFields headerWire = .ok raw :=
  VastitasOracle.CertificatePackages.fields_of_packages (rows := [{package_rows}])
    (by with_unfolding_all rfl) ({mapped})",
                values.join(", ")
            ),
        ),
    ));
    let ids = if manifest_identities {
        let per_package: Vec<String> = (0..values.len()).map(|i| format!("identity{i}")).collect();
        format!(
            "\n  apply VastitasOracle.CertificatePackages.manifestIdentities\n  \
             · change VastitasKernel.reservedSource {root} = false; cbv\n  \
             · change List.any [{}] _ = false\n    \
             simp only [List.any_cons, List.any_nil, Bool.false_or, {}]",
            values.join(", "),
            per_package.join(", ")
        )
    } else {
        "cbv".into()
    };
    out.push((
        "SourceIdentities".into(),
        module(
            "import SourceFields",
            &format!(
                "theorem identities : (Wire.reservedIdentities raw.root raw.packages).isOk = true := by {ids}"
            ),
        ),
    ));
    out.push((
        "SourceOperators".into(),
        module(
            "import SourceIdentities",
            "theorem operators : (Wire.operatorNames raw).isOk = true := by cbv
theorem decoded : (Wire.sourceCandidate headerWire).isOk = true :=
  VastitasOracle.CertificatePackages.candidate_of_stages fields identities operators",
        ),
    ));
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture(name: &str) -> Json {
        let path = format!(
            "{}/tests/fixtures/verification/{name}.json",
            env!("CARGO_MANIFEST_DIR")
        );
        let text = std::fs::read_to_string(&path).expect("read fixture");
        parse_json(&text).expect("parse fixture")
    }

    fn expected_modules(fixture: &Json) -> Vec<(String, String)> {
        fixture
            .array_field("modules")
            .unwrap()
            .iter()
            .map(|pair| {
                let pair = pair.as_array().unwrap();
                (
                    pair[0].as_str().unwrap().to_owned(),
                    pair[1].as_str().unwrap().to_owned(),
                )
            })
            .collect()
    }

    #[test]
    fn observed_declarations_match_python() {
        let fixture = fixture("observed-declarations");
        let revision = parse_json(fixture.str_field("revision").unwrap()).unwrap();
        let generated = declaration_modules(revision.field("input").unwrap()).unwrap();
        let expected = expected_modules(&fixture);
        assert_eq!(generated.len(), expected.len());
        for (generated, expected) in generated.iter().zip(&expected) {
            assert_eq!(generated, expected);
        }
        assert!(
            expected
                .iter()
                .any(|(_, text)| text.contains("Wire.observedFunction"))
        );
    }

    #[test]
    fn json_keeps_python_values() {
        let value = parse_json(
            r#" {"b": [1, -0, 2.5, 1e3, true, null, "é🪐\n"], "a": 340282366920938463463374607431768211457} "#,
        )
        .unwrap();
        assert_eq!(
            json_literal(value.field("a").unwrap()).unwrap(),
            "(toJson (340282366920938463463374607431768211457 : Int))"
        );
        let items = value.array_field("b").unwrap();
        assert_eq!(items[1], Json::Int("0".into()));
        assert_eq!(items[2], Json::Float("2.5".into()));
        assert_eq!(items[3], Json::Float("1e3".into()));
        assert_eq!(items[6], Json::Str("é🪐\n".into()));
        assert_eq!(json_literal(&items[6]).unwrap(), ".str \"é🪐\\u000a\"");
        assert!(json_literal(value.field("b").unwrap()).is_err());
        assert_eq!(
            json_literal(&parse_json(r#"{"z": {}, "a": [[], "x"]}"#).unwrap()).unwrap(),
            "(Json.mkObj [(\"a\", .arr #[.arr #[], .str \"x\"]), (\"z\", (Json.mkObj []))])"
        );
    }

    #[test]
    fn json_rejects_ambiguous_documents() {
        for text in [
            r#"{"a": 1, "a": 2}"#,
            r#"[{"x": {"k": 1, "k": 1}}]"#,
            r#""\ud800""#,
            r#""\ude00""#,
            r#""\ud800A""#,
            "NaN",
            "-Infinity",
            "01",
            "1.",
            "[1,]",
            "{} {}",
            "\u{feff}{}",
            "\"\t\"",
        ] {
            assert!(parse_json(text).is_err(), "accepted {text:?}");
        }
        assert!(parse_json(&"1".repeat(4300)).is_ok());
        assert!(parse_json(&"1".repeat(4301)).is_err());
        let deep = |n: usize| format!("{}{}", "[".repeat(n), "]".repeat(n));
        assert!(parse_json(&deep(MAX_JSON_DEPTH + 1)).is_ok());
        assert!(parse_json(&deep(MAX_JSON_DEPTH + 2)).is_err());
    }

    #[test]
    fn lean_strings_escape_controls_quotes_and_backslashes() {
        assert_eq!(
            lean_string("a\"b\\c\n\u{7f}\u{80}λ"),
            "\"a\\\"b\\\\c\\u000a\\u007f\u{80}λ\""
        );
    }

    #[test]
    fn declarations_reject_malformed_packages() {
        let wire = |packages: &str| {
            parse_json(&format!(
                r#"{{"version": 10, "file": "main.vast", "root": "r", "root_source": {{}}, "packages": {packages}}}"#
            ))
            .unwrap()
        };
        assert!(declaration_modules(&wire("[]")).is_ok());
        assert!(declaration_modules(&wire("{}")).is_err());
        assert!(declaration_modules(&wire(r#"[{"modules": [{"functions": "abc"}]}]"#)).is_err());
        assert!(declaration_modules(&wire(r#"[{"modules": [{"functions": [1.5]}]}]"#)).is_err());
        let rows: Vec<String> = (0..9).map(|_| "{}".to_owned()).collect();
        let many = format!(
            r#"[{{"modules": [{{"methods": [{}, 7]}}]}}]"#,
            rows.join(", ")
        );
        assert!(declaration_modules(&wire(&many)).is_err());
    }
}
