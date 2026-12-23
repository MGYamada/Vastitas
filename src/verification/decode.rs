//! The JSON values of the verification driver.
//!
//! [`parse_json`] keeps the guarantees that the Python reference relies on: it
//! rejects a repeated object key at every depth, and integers keep their exact
//! value.

use std::collections::BTreeMap;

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

    /// Booleans and floats are not integers.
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_keeps_python_values() {
        let value = parse_json(
            r#" {"b": [1, -0, 2.5, 1e3, true, null, "é🪐\n"], "a": 340282366920938463463374607431768211457} "#,
        )
        .unwrap();
        assert_eq!(
            value.field("a").unwrap(),
            &Json::Int("340282366920938463463374607431768211457".into())
        );
        let items = value.array_field("b").unwrap();
        assert_eq!(items[1], Json::Int("0".into()));
        assert_eq!(items[2], Json::Float("2.5".into()));
        assert_eq!(items[3], Json::Float("1e3".into()));
        assert_eq!(items[6], Json::Str("é🪐\n".into()));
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
}
