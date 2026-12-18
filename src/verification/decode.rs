//! The protocol-10 declaration decoder's proofs.
//!
//! A port of `experiments/compiler_validation/boxed_certificate/source_decode.py`
//! and of the JSON and string spellings of `official_exit/run.py`. Each package
//! carries an equation between its encoded fields and bodies and the decoded
//! package, which the kernel checks by evaluating the decoder once
//! (`VastitasOracle.KernelDecode`, #1039). The generated text must equal the
//! Python reference byte for byte.
//!
//! JSON is read with [`parse_json`], which keeps the guarantees the Python
//! reference relies on: a repeated object key is rejected at every depth and
//! integers keep their exact value.

use std::collections::BTreeMap;
use std::fmt::Write as _;

/// Packages whose identities replay directly. Larger inputs check each
/// package's owner and dependency targets in its own worker.
pub(crate) const INLINE_PACKAGES: usize = 3;
const ORACLE: &str = "import VastitasOracle.CertificatePackages";
const PACKAGES: &str = "VastitasOracle.CertificatePackages";
/// The kernel decodes consecutive function rows of at most this many bytes of
/// Lean text in one declaration and module (#1061); a longer row is decoded
/// alone.
pub(crate) const FUNCTION_CHUNK_BYTES: usize = 49152;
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

/// The proof that a package source or a dependency target is not reserved.
/// A label `name@version/Vastitas.toml` holds no `:`, so evaluation decides
/// it (#1046).
fn source_identity(_path: &str) -> String {
    "(by cbv)".into()
}

/// Right-nests `items` with the binary term `join`, such as `a ++ (b ++ c)`.
fn nested(items: &[String], join: impl Fn(&str, &str) -> String) -> String {
    let mut iter = items.iter().rev();
    let mut term = iter.next().cloned().unwrap_or_default();
    for item in iter {
        term = join(item, &term);
    }
    term
}

/// Whether each module of the package has an array of function rows to split.
/// A malformed package is decoded whole, so that the kernel rejects it
/// (`source_decode.py` `splittable`).
fn splittable(package: &Json) -> bool {
    package
        .get("modules")
        .and_then(Json::as_array)
        .is_some_and(|modules| {
            modules.iter().all(|m| {
                m.as_object().is_some() && m.get("functions").and_then(Json::as_array).is_some()
            })
        })
}

/// One module's function rows: their names in order, and each chunk
/// declaration with the rows that it decodes.
struct ModuleRows {
    unobserved: bool,
    names: Vec<String>,
    chunks: Vec<(String, Vec<String>)>,
}

/// Generated Lean modules, each a name and its text.
type Modules = Vec<(String, String)>;

/// Splits each module's function rows into chunk modules of at most
/// [`FUNCTION_CHUNK_BYTES`] bytes of Lean text, apart from a longer single row
/// (`source_decode.py` `function_chunks`).
fn function_chunks(index: usize, package: &Json) -> Result<(Modules, Vec<ModuleRows>), String> {
    let mut chunks: Modules = Vec::new();
    let mut modules = Vec::new();
    for (m, module_row) in package.array_field("modules")?.iter().enumerate() {
        let functions = module_row.array_field("functions")?;
        let mut rows = ModuleRows {
            unobserved: functions.iter().all(|f| f.get("observations").is_none()),
            names: Vec::new(),
            chunks: Vec::new(),
        };
        let mut pending: Vec<(String, String)> = Vec::new();
        let mut pending_bytes = 0;
        let flush = |pending: &mut Vec<(String, String)>,
                     rows: &mut ModuleRows,
                     chunks: &mut Vec<(String, String)>| {
            if pending.is_empty() {
                return;
            }
            let c = chunks.len();
            let names: Vec<String> = pending.iter().map(|(row, _)| row.clone()).collect();
            let list = names.join(", ");
            let mut body: Vec<String> = pending.iter().map(|(_, text)| text.clone()).collect();
            body.push(format!(
                "def fnChunk{index}_{c} : {{fs : List Indexed.FunctionSource.Function // \
                 [{list}].mapM Indexed.Wire.function = .ok fs}} :=\n  \
                 kernel_decode% ([{list}].mapM Indexed.Wire.function)"
            ));
            if rows.unobserved && pending.len() < functions.len() {
                // Prove each observation scan locally, keeping the module-wide
                // residual independent of all the row bodies (#1069).
                body.push(format!(
                    "theorem fnChunk{index}_{c}Plain : {PACKAGES}.Unobserved [{list}] := by\n  \
                     unfold {PACKAGES}.Unobserved\n  exact kernel_rfl%"
                ));
            }
            chunks.push((
                format!("SourceChunk{index}_{c}"),
                module(ORACLE, &body.join("\n")),
            ));
            rows.chunks.push((format!("fnChunk{index}_{c}"), names));
            pending.clear();
        };
        for (k, function) in functions.iter().enumerate() {
            let mut row = format!("fnRow{index}_{m}_{k}");
            let mut text = format!("def {row} : Json := {}", json_literal(function)?);
            rows.names.push(row.clone());
            if function.get("observations").is_some() {
                // The pure decoder reads the row without its observations.
                let bare = format!("fnBare{index}_{m}_{k}");
                let _ = write!(
                    text,
                    "\ndef {bare} : Json := \
                     ((Wire.observedFunction {row}).map Prod.fst).toOption.getD .null"
                );
                row = bare;
            }
            let size = text.len();
            if !pending.is_empty() && pending_bytes + size > FUNCTION_CHUNK_BYTES {
                flush(&mut pending, &mut rows, &mut chunks);
                pending_bytes = 0;
            }
            pending.push((row, text));
            pending_bytes += size;
        }
        flush(&mut pending, &mut rows, &mut chunks);
        modules.push(rows);
    }
    Ok((chunks, modules))
}

/// Each module's row and its decoder equation from the decoded chunks
/// (`source_decode.py` `module_definitions`).
fn module_definitions(
    index: usize,
    package: &Json,
    modules: &[ModuleRows],
) -> Result<Vec<String>, String> {
    let mut body = Vec::new();
    for (m, (module_row, rows)) in package
        .array_field("modules")?
        .iter()
        .zip(modules)
        .enumerate()
    {
        let row = format!("moduleRow{index}_{m}");
        let functions = format!(".arr #[{}]", rows.names.join(", "));
        body.push(format!(
            "def {row} : Json := {}",
            json_object(
                object(module_row, "a module")?,
                &[("functions", &functions)],
                &mut |text| lean_string(text),
            )?
        ));
        let (list, values, decoded) = if rows.chunks.is_empty() {
            ("[]".to_owned(), "[]".to_owned(), "(by rfl)".to_owned())
        } else {
            let lists: Vec<String> = rows
                .chunks
                .iter()
                .map(|(_, names)| format!("[{}]", names.join(", ")))
                .collect();
            let values: Vec<String> = rows
                .chunks
                .iter()
                .map(|(chunk, _)| format!("{chunk}.val"))
                .collect();
            let decoded: Vec<String> = rows
                .chunks
                .iter()
                .map(|(chunk, _)| format!("{chunk}.property"))
                .collect();
            (
                nested(&lists, |a, b| format!("{a} ++ ({b})")),
                nested(&values, |a, b| format!("{a} ++ ({b})")),
                nested(&decoded, |a, b| format!("({PACKAGES}.append_rows {a} {b})")),
            )
        };
        let result = format!("moduleResult{index}_{m}");
        let (rest, assemble) = if rows.unobserved && rows.chunks.len() > 1 {
            let pieces = rows
                .chunks
                .iter()
                .map(|(chunk, _)| format!("{chunk}Plain"))
                .collect::<Vec<_>>();
            let plain = nested(&pieces, |a, b| {
                format!("({PACKAGES}.unobserved_append {a} {b})")
            });
            (
                format!("{PACKAGES}.residual {row}"),
                format!(
                    "{PACKAGES}.module_unobserved (rows := {list}) kernel_rfl% {plain} kernel_rfl% kernel_rfl%"
                ),
            )
        } else {
            (
                format!("Wire.moduleWith (fun _ => .ok []) {row}"),
                format!("{PACKAGES}.module_of_rows (rows := {list}) kernel_rfl%"),
            )
        };
        body.push(format!(
            "def {result} : {{m : ResourceSource.Module // {rest} = .ok m}} :=\n  \
             kernel_decode% ({rest})"
        ));
        body.push(format!(
            "theorem moduleDecoded{index}_{m} : Wire.module {row} = .ok ({PACKAGES}.fillFunctions {result}.val ({values})) :=\n  \
             {assemble}\n    \
             {decoded} {result}.property"
        ));
    }
    Ok(body)
}

/// The chunk modules of a package's function rows, then the package module,
/// which decodes the rest of the package by kernel evaluation and assembles
/// the package's decoder equation (`source_decode.py` `package_modules`).
fn package_modules(
    index: usize,
    package: &Json,
    manifest_identities: bool,
) -> Result<Vec<(String, String)>, String> {
    let row = format!("packageRow{index}");
    let result = format!("packageResult{index}");
    // A package of module envelopes alone has no rows to decode.
    let empty = if manifest_identities {
        empty_package_witness(package)?
    } else {
        None
    };
    let mut chunks = Vec::new();
    let mut body = Vec::new();
    match empty {
        Some((value, equation)) => {
            body.push(format!("def {row} : Json := {}", json_literal(package)?));
            body.push(format!(
                "def packageValue{index} : Package := {value}\n\
                 def {result} : {{p : Package // Wire.package {row} = .ok p}} := \
                 ⟨packageValue{index}, {equation}⟩"
            ));
        }
        None if !splittable(package) => {
            body.push(format!("def {row} : Json := {}", json_literal(package)?));
            let mut decoded = format!(
                "def {result} : {{p : Package // Wire.package {row} = .ok p}} :=\n  \
                 kernel_decode% (Wire.package {row})"
            );
            if manifest_identities {
                let _ = write!(decoded, "\nabbrev packageValue{index} := {result}.val");
            }
            body.push(decoded);
        }
        None => {
            let modules;
            (chunks, modules) = function_chunks(index, package)?;
            body = module_definitions(index, package, &modules)?;
            let module_rows: Vec<String> = (0..modules.len())
                .map(|m| format!("moduleRow{index}_{m}"))
                .collect();
            let module_rows = module_rows.join(", ");
            let modules_term = format!(".arr #[{module_rows}]");
            body.push(format!(
                "def {row} : Json := {}",
                json_object(
                    object(package, "a package")?,
                    &[("modules", &modules_term)],
                    &mut |text| lean_string(text),
                )?
            ));
            let header = format!("packageHeader{index}");
            body.push(format!(
                "def {header} : {{h : Indexed.Wire.PackageMetadata // \
                 Indexed.Wire.packageMetadata {row} = .ok h}} :=\n  \
                 kernel_decode% (Indexed.Wire.packageMetadata {row})"
            ));
            let mut mapped = String::new();
            for m in 0..modules.len() {
                let _ = write!(mapped, "({PACKAGES}.map_row moduleDecoded{index}_{m} ");
            }
            let _ = write!(mapped, "(by rfl){}", ")".repeat(modules.len()));
            let mut decoded = format!(
                "def {result} : {{p : Package // Wire.package {row} = .ok p}} :=\n  \
                 ⟨_, {PACKAGES}.package_of_modules (rows := [{module_rows}]) kernel_rfl%\n    \
                 {mapped} {header}.property⟩"
            );
            if manifest_identities {
                let _ = write!(decoded, "\nabbrev packageValue{index} := {result}.val");
            }
            body.push(decoded);
        }
    }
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
    let mut imports = vec![ORACLE.to_owned()];
    imports.extend(chunks.iter().map(|(name, _)| format!("import {name}")));
    let package_module = (
        format!("SourcePackage{index}"),
        module(&imports.join("\n"), &body.join("\n")),
    );
    chunks.push(package_module);
    Ok(chunks)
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
    } else if wire.str_field("root")? == super::generate::FLAT_OWNER {
        format!("exact {PACKAGES}.flat_identities (by rfl)")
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
            "theorem operators : (Wire.operatorNames raw).isOk = true := by
  first
  | exact VastitasOracle.CertificateOperators.plain_operators (by rfl)
  | cbv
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
        // The package's observations reach the kernel's decoder unchanged: a
        // chunk decodes the row without them, and the package module reads
        // the rows and observations through `Wire.moduleWith`.
        assert!(
            expected
                .iter()
                .any(|(name, text)| name.starts_with("SourceChunk0_")
                    && text.contains("(\"observations\", .arr #[")
                    && text.contains("(Wire.observedFunction fnRow0_0_"))
        );
        assert!(expected.iter().any(|(name, text)| name == "SourcePackage0"
            && text.contains("module_of_rows")
            && text.contains("kernel_decode% (Wire.moduleWith")));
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
    fn declarations_spell_rows_and_reject_unspellable_packages() {
        let wire = |packages: &str| {
            parse_json(&format!(
                r#"{{"version": 10, "file": "main.vast", "root": "r", "root_source": {{}}, "packages": {packages}}}"#
            ))
            .unwrap()
        };
        assert!(declaration_modules(&wire("[]")).is_ok());
        assert!(declaration_modules(&wire("{}")).is_err());
        assert!(declaration_modules(&wire(r#"[{"modules": [{"functions": [1.5]}]}]"#)).is_err());
        // A malformed row is spelled as it is. The kernel rejects it when it
        // evaluates the decoder, which fails the package's worker.
        let rows: Vec<String> = (0..9).map(|_| "{}".to_owned()).collect();
        let many = format!(
            r#"[{{"modules": [{{"functions": "abc", "methods": [{}, 7]}}]}}]"#,
            rows.join(", ")
        );
        let modules = declaration_modules(&wire(&many)).unwrap();
        let (name, text) = &modules[0];
        assert_eq!(name, "SourcePackage0");
        assert!(text.contains(r#"("functions", .str "abc")"#));
        assert!(text.contains("(Json.mkObj []), (toJson (7 : Int))]"));
        assert!(text.contains("kernel_decode% (Wire.package packageRow0)"));
    }
}
