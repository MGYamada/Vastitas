//! Package parser and transport to the Lean frontend for explicit inputs.
//! Flat syntax and lexical resolution live in `cli/Flat/`. The parser below
//! only runs for manifest modules.
//!
//! Identifiers are ASCII; offsets are UTF-8 byte offsets and diagnostic columns
//! count Unicode scalar values. No source fragment is ever emitted as Lean code.

use std::collections::HashMap;

mod authority;
mod declarations;
mod exact_float;
mod expressions;
mod families;
pub(crate) use families::{editable_singleton, singleton_family};
mod indexed_parser;
mod numerical_representation;
mod resource_parser;
mod types;
use crate::storage::source::NumericalRepresentation;
pub(crate) use resource_parser::{MAX_RESOURCE_VALUE_BLOCKS, value_blocks};

pub use crate::ir::Diagnostic;
use crate::ir::{
    AbstractMethod, AbstractType, Block, Expr, ExprKind, Function, Generic, GenericParam, Index,
    Method, MetricSelection, Param, Span, Statement, StatementKind, StaticBinder, StaticIndices,
    Subtype, Type, TypePath,
};

const BUILTINS: &[&str] = &[
    "Affine",
    "Base",
    "origin",
    "id",
    "compose",
    "apply",
    "dim",
    "int",
    "pair",
    "pair_first",
    "pair_second",
];
// The seven geometric operations of `BUILTINS`. A module may take one of these
// names, as in `mod dim;`; every other declaration and binding may not.
// `dimension` is none of them: it is an ordinary name, as in
// `nature::dimension` (#778). Mirrors `geometricOperation` in the kernel's
// NamespaceResolve.
const GEOMETRIC_OPERATIONS: &[&str] =
    &["Affine", "Base", "origin", "id", "compose", "apply", "dim"];
// Reserved spellings that may name actual indexed declarations, as in
// `pub use super::Point;`. Mirrors `indexedSpelling` in the kernel's
// NamespaceResolve; the kernel's namespace checker validates such imports.
const INDEXED_SPELLINGS: &[&str] = &[
    "Scheme",
    "CInfScheme",
    "Point",
    "Morphism",
    "Pointed",
    "QQ",
    "CInfReal",
    "Affine",
    "Base",
    "origin",
    "id",
    "compose",
    "apply",
    "dim",
];
const KEYWORDS: &[&str] = &[
    "fn", "let", "unpack", "as", "pack", "if", "else", "true", "false", "return", "while", "for",
    "loop", "mut", "generic", "method", "domain", "requires", "abstract", "type", "subtype",
];
const TYPES: &[&str] = &[
    "Nat",
    "Int",
    "Bool",
    "Unit",
    "Scheme",
    "CInfScheme",
    "Point",
    "Morphism",
    "Pointed",
    "Fn",
    "Pair",
    "Any",
    "Number",
];

// Bound recursive descent before it consumes the process stack. The separate
// tree limit also catches left-associated Pratt chains, which are parsed in a
// loop but would otherwise recurse without a bound in resolution and serde.
use crate::limits::{MAX_AST_DEPTH, MAX_MODULE_NESTING, MAX_PARSE_NESTING};

fn diagnostic(code: &str, message: impl Into<String>, span: Span) -> Diagnostic {
    Diagnostic {
        code: code.into(),
        message: message.into(),
        span,
    }
}

/// The diagnostic of `show!` anywhere but as the whole initializer of a
/// top-level `let` of `fn main` (#836).
pub(crate) const MISPLACED_SHOW: &str = "`show!` is allowed only as the whole initializer of a `let` statement at the top level of `fn main`";

pub(crate) const MISPLACED_PRINTLN: &str =
    "`println!` is allowed only as a standalone statement at the top level of `fn main`";

fn misplaced_show(span: Span) -> Diagnostic {
    diagnostic("E_UNSUPPORTED", MISPLACED_SHOW, span)
}

// A macro invocation outside its permitted statement form.
fn unsupported_macro(name: &str, span: Span) -> Diagnostic {
    if name == "show" {
        return misplaced_show(span);
    }
    if name == "println" {
        return diagnostic("E_UNSUPPORTED", MISPLACED_PRINTLN, span);
    }
    diagnostic(
        "E_UNSUPPORTED",
        format!("`{name}!` is not supported: the built-in macros are `show!` and `println!`"),
        span,
    )
}

// `E_RESERVED` for a name with the prefix of compiler-generated names.
fn reserved_prefix(span: Span) -> Diagnostic {
    diagnostic(
        "E_RESERVED",
        "the `__vastitas_` prefix is reserved for compiler-generated names",
        span,
    )
}

pub(crate) fn reserved(name: &str) -> bool {
    name.starts_with("__vastitas_")
        || BUILTINS.contains(&name)
        || KEYWORDS.contains(&name)
        || TYPES.contains(&name)
        || matches!(name, "QQ" | "CInfReal")
}

/// `E_RESERVED` at `span` when `name` may not be the name of a declaration or
/// a binding, including a name that `use` binds.
///
/// The names of modules and paths are reserved in flat mode too. The kernel
/// rejects them as well, at the declaration or the statement that binds
/// them; the frontend reports them at the name (#747).
pub(crate) fn check_binding_name(name: &str, span: Span) -> Result<(), Diagnostic> {
    if reserved(name) || ["mod", "use", "pub", "self", "super"].contains(&name) {
        Err(diagnostic(
            "E_RESERVED",
            if BUILTINS.contains(&name) {
                let reason = match name {
                    "int" => "Nat-to-Int conversion",
                    "pair" | "pair_first" | "pair_second" => "Pair construction or projection",
                    _ => "geometry operations",
                };
                format!(
                    "`{name}` is reserved for builtin {reason}; choose another declaration or binding name"
                )
            } else {
                format!("`{name}` is reserved and cannot be used as a declaration or binding name")
            },
            span,
        ))
    } else {
        Ok(())
    }
}

fn unsupported_keyword(name: &str) -> Option<&'static str> {
    match name {
        "return" => {
            Some("`return` is not supported; the final expression of a block is its result")
        }
        "while" | "for" | "loop" => Some("loops are not supported"),
        "mut" => Some("mutable bindings are not supported"),
        _ => None,
    }
}

// Unicode 16.0 Default_Ignorable_Code_Point
// (scripts/identifier_data/DerivedCoreProperties-16.0.0.txt).
fn default_ignorable(ch: char) -> bool {
    matches!(
        ch as u32,
        0x00AD
            | 0x034F
            | 0x061C
            | 0x115F..=0x1160
            | 0x17B4..=0x17B5
            | 0x180B..=0x180F
            | 0x200B..=0x200F
            | 0x202A..=0x202E
            | 0x2060..=0x206F
            | 0x3164
            | 0xFE00..=0xFE0F
            | 0xFEFF
            | 0xFFA0
            | 0xFFF0..=0xFFF8
            | 0x1BCA0..=0x1BCA3
            | 0x1D173..=0x1D17A
            | 0xE0000..=0xE0FFF
    )
}

// Characters that can make a comment display differently from how the source
// is parsed: every Bidi_Control character (Trojan Source), and invisible
// characters with no text-shaping role. Joiners, variation selectors and tag
// characters remain allowed, since prose and emoji sequences use them.
fn deceptive_in_comment(ch: char) -> bool {
    matches!(
        ch as u32,
        0x061C | 0x200B | 0x200E | 0x200F | 0x202A..=0x202E | 0x2060..=0x206F | 0xFEFF
    )
}

// Whether a diagnostic may echo `ch` to the terminal. Control, format and
// whitespace characters are named by code point instead.
pub(crate) fn echoable(ch: char) -> bool {
    !(ch.is_control() || ch.is_whitespace() || default_ignorable(ch))
}

// Name a source character in a diagnostic without echoing control, format or
// whitespace characters to the terminal.
pub(crate) fn character(ch: char) -> String {
    if echoable(ch) {
        format!("`{ch}` (U+{:04X})", ch as u32)
    } else {
        format!("U+{:04X}", ch as u32)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum TokenKind {
    Name(String),
    Number(String),
    Floating(String),
    // An undecoded string literal. No grammar rule accepts one; the token only
    // lets the parser explain the removed `module("…")` recipient form.
    Text,
    Symbol(String),
    Eof,
}

#[derive(Debug, Clone)]
struct Token {
    kind: TokenKind,
    span: Span,
}

impl Token {
    fn is(&self, value: &str) -> bool {
        match &self.kind {
            TokenKind::Name(name) | TokenKind::Symbol(name) => name == value,
            _ => false,
        }
    }

    fn description(&self) -> String {
        match &self.kind {
            // The lexer admits only ASCII spellings, so tokens never carry
            // control or format characters into diagnostics.
            TokenKind::Name(s)
            | TokenKind::Number(s)
            | TokenKind::Floating(s)
            | TokenKind::Symbol(s) => format!("`{s}`"),
            TokenKind::Text => "a string literal".into(),
            TokenKind::Eof => "end of file".into(),
        }
    }
}

struct Lexer<'a> {
    source: &'a str,
    offset: usize,
    line: usize,
    column: usize,
}

impl<'a> Lexer<'a> {
    fn new(source: &'a str) -> Self {
        Self {
            source,
            offset: 0,
            line: 1,
            column: 1,
        }
    }

    fn span(&self) -> Span {
        Span {
            start: self.offset,
            end: self.offset,
            line: self.line,
            column: self.column,
        }
    }

    fn peek(&self) -> Option<char> {
        self.source[self.offset..].chars().next()
    }

    fn advance(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.offset += ch.len_utf8();
        if ch == '\n' {
            self.line += 1;
            self.column = 1;
        } else {
            self.column += 1;
        }
        Some(ch)
    }

    fn check_line_break(&self, ch: char) -> Result<(), Diagnostic> {
        if (ch == '\r' && !self.source[self.offset..].starts_with("\r\n"))
            || matches!(
                ch,
                '\u{b}' | '\u{c}' | '\u{1c}'..='\u{1e}' | '\u{85}' | '\u{2028}' | '\u{2029}'
            )
        {
            return Err(diagnostic(
                "E_LEX",
                format!(
                    "unsupported line separator U+{:04X}; use LF or CRLF line endings, including in comments",
                    ch as u32
                ),
                Span {
                    end: self.offset + ch.len_utf8(),
                    ..self.span()
                },
            ));
        }
        Ok(())
    }

    fn float_tail(&mut self) {
        if self.peek() == Some('.') {
            self.advance();
            while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                self.advance();
            }
        }
        if matches!(self.peek(), Some('e' | 'E')) {
            self.advance();
            if matches!(self.peek(), Some('+' | '-')) {
                self.advance();
            }
            while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                self.advance();
            }
        }
        if self.source[self.offset..].starts_with("f32")
            || self.source[self.offset..].starts_with("f64")
        {
            for _ in 0..3 {
                self.advance();
            }
        }
    }

    fn float_token(&mut self, span: Span) -> TokenKind {
        self.float_tail();
        TokenKind::Floating(self.source[span.start..self.offset].into())
    }

    fn hex_float_token(&mut self, mut span: Span) -> Result<TokenKind, Diagnostic> {
        self.advance(); // 0
        self.advance(); // x/X
        while self
            .peek()
            .is_some_and(|c| c.is_ascii_hexdigit() || c == '.')
        {
            self.advance();
        }
        if !matches!(self.peek(), Some('p' | 'P')) {
            span.end = self.offset;
            return Err(diagnostic(
                "E_LEX",
                "hexadecimal payloads require a binary exponent (for example f64(0x1.8p0)); integer literals use decimal digits without radix prefixes",
                span,
            ));
        }
        self.advance();
        if matches!(self.peek(), Some('+' | '-')) {
            self.advance();
        }
        while self
            .peek()
            .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            self.advance();
        }
        Ok(TokenKind::Floating(
            self.source[span.start..self.offset].into(),
        ))
    }

    fn tokenize(mut self) -> Result<Vec<Token>, Diagnostic> {
        let mut tokens = Vec::new();
        while let Some(ch) = self.peek() {
            self.check_line_break(ch)?;
            if ch.is_whitespace() {
                self.advance();
                continue;
            }
            if self.source[self.offset..].starts_with("//") {
                while let Some(ch) = self.peek().filter(|ch| *ch != '\n') {
                    self.check_line_break(ch)?;
                    if deceptive_in_comment(ch) {
                        return Err(diagnostic(
                            "E_LEX",
                            format!(
                                "comments cannot contain the bidirectional control or invisible character U+{:04X}; it can make source display differently from how it is parsed",
                                ch as u32
                            ),
                            Span {
                                end: self.offset + ch.len_utf8(),
                                ..self.span()
                            },
                        ));
                    }
                    self.advance();
                }
                continue;
            }
            let mut span = self.span();
            if ch == '\u{feff}' {
                self.advance();
                span.end = self.offset;
                return Err(diagnostic(
                    "E_LEX",
                    "UTF-8 byte order mark (BOM) is not supported; save the source as UTF-8 without BOM",
                    span,
                ));
            }
            if self.source[self.offset..].starts_with("/*") {
                self.advance();
                self.advance();
                span.end = self.offset;
                return Err(diagnostic(
                    "E_UNSUPPORTED",
                    "block comments are not supported; use // line comments",
                    span,
                ));
            }
            let kind = if ch.is_ascii_alphabetic() || ch == '_' {
                while self
                    .peek()
                    .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
                {
                    self.advance();
                }
                let name = &self.source[span.start..self.offset];
                TokenKind::Name(name.into())
            } else if ch == '"' {
                // Never decode the literal: its escapes must not reach
                // diagnostics or terminal output.
                self.advance();
                let mut escaped = false;
                while let Some(c) = self.peek() {
                    self.check_line_break(c)?;
                    self.advance();
                    if !escaped && c == '"' {
                        break;
                    }
                    escaped = !escaped && c == '\\';
                }
                TokenKind::Text
            } else if self.source[self.offset..].starts_with("0x")
                || self.source[self.offset..].starts_with("0X")
            {
                self.hex_float_token(span)?
            } else if ch.is_ascii_digit() {
                while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    self.advance();
                }
                let tail = &self.source[self.offset..];
                if (tail.starts_with('.') && !tail.starts_with(".."))
                    || matches!(self.peek(), Some('e' | 'E'))
                    || tail.starts_with("f32")
                    || tail.starts_with("f64")
                {
                    self.float_token(span)
                } else if self
                    .peek()
                    .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                {
                    while self
                        .peek()
                        .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
                    {
                        self.advance();
                    }
                    span.end = self.offset;
                    return Err(diagnostic(
                        "E_LEX",
                        "integer literals use decimal digits without separators, radix prefixes or type suffixes",
                        span,
                    ));
                } else {
                    TokenKind::Number(self.source[span.start..self.offset].into())
                }
            } else {
                let tail = &self.source[self.offset..];
                if ch == '.' && tail.chars().nth(1).is_some_and(|c| c.is_ascii_digit()) {
                    self.float_token(span)
                } else if ch == '%' || tail.starts_with("/=") {
                    self.advance();
                    if ch == '/' {
                        self.advance();
                    }
                    span.end = self.offset;
                    return Err(diagnostic(
                        "E_UNSUPPORTED",
                        if ch == '%' {
                            "remainder is not supported"
                        } else {
                            "division assignment is not supported"
                        },
                        span,
                    ));
                } else if let Some(op) =
                    ["->", "=>", "==", "!=", "<=", ">=", "&&", "||", "::", "<:"]
                        .into_iter()
                        .find(|op| tail.starts_with(op))
                {
                    self.advance();
                    self.advance();
                    TokenKind::Symbol(op.into())
                } else if "(){}[]<>,:;=+-*/!.^".contains(ch) {
                    self.advance();
                    TokenKind::Symbol(ch.to_string())
                } else {
                    self.advance();
                    span.end = self.offset;
                    return Err(diagnostic(
                        "E_LEX",
                        format!(
                            "unsupported character {}; use ASCII identifiers and integer literals",
                            character(ch)
                        ),
                        span,
                    ));
                }
            };
            span.end = self.offset;
            tokens.push(Token { kind, span });
        }
        tokens.push(Token {
            kind: TokenKind::Eof,
            span: self.span(),
        });
        Ok(tokens)
    }
}

struct Parser {
    tokens: Vec<Token>,
    position: usize,
    split_closer: Option<Token>,
    nesting: usize,
    indexed: bool,
    // Byte position of the innermost active division policy, if any.
    division_policy: Option<usize>,
    // Open `else if` links. Each consumes one level of the nesting budget.
    else_if_links: usize,
    // The source and the byte position of its start, for the labels of
    // `show!` (#836).
    text: String,
    text_offset: usize,
    // The current module is the root module of its package (module path `[]`).
    entry_module: bool,
    // The next block is the body of `fn main` of a root module.
    observing: bool,
    // Output statements in the function being parsed.
    observations: Vec<crate::ir::Observation>,
}

impl Parser {
    fn from_source(input: &SourceInput<'_>) -> Result<Self, Diagnostic> {
        if input.offset.checked_add(input.source.len()).is_none() {
            return Err(diagnostic(
                "E_LIMIT",
                "source byte positions exceed the supported range",
                Span {
                    start: input.offset,
                    end: input.offset,
                    line: 1,
                    column: 1,
                },
            ));
        }
        let shift = |span: &mut Span| {
            span.start += input.offset;
            span.end += input.offset;
        };
        let mut tokens = Lexer::new(input.source).tokenize().map_err(|mut error| {
            shift(&mut error.span);
            error
        })?;
        for token in &mut tokens {
            shift(&mut token.span);
        }
        Ok(Self {
            tokens,
            position: 0,
            split_closer: None,
            nesting: 0,
            indexed: false,
            division_policy: None,
            else_if_links: 0,
            text: input.source.into(),
            text_offset: input.offset,
            entry_module: true,
            observing: false,
            observations: Vec::new(),
        })
    }

    // The source text at `span`, with each run of whitespace replaced by one
    // space and without leading or trailing whitespace: the label of `show!`.
    fn label(&self, span: Span) -> String {
        let text = &self.text[span.start - self.text_offset..span.end - self.text_offset];
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    fn peek(&self) -> &Token {
        &self.tokens[self.position]
    }
    // The token after the current one; none at the end of the file.
    fn peek_second(&self) -> Option<&Token> {
        self.tokens.get(self.position + 1)
    }
    fn second_is(&self, value: &str) -> bool {
        self.peek_second().is_some_and(|token| token.is(value))
    }
    fn previous(&self) -> &Token {
        self.split_closer
            .as_ref()
            .unwrap_or_else(|| &self.tokens[self.position - 1])
    }

    fn advance(&mut self) -> Token {
        let token = self.peek().clone();
        self.split_closer = None;
        if token.kind != TokenKind::Eof {
            self.position += 1;
        }
        token
    }

    fn consume(&mut self, value: &str) -> bool {
        if self.peek().is(value) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, value: &str) -> Result<Token, Diagnostic> {
        if self.peek().is(value) {
            Ok(self.advance())
        } else {
            Err(diagnostic(
                "E_PARSE",
                format!("expected `{value}`, found {}", self.peek().description()),
                self.peek().span,
            ))
        }
    }

    fn type_close(&mut self) -> Result<Token, Diagnostic> {
        // Longest-match lexing is still correct for expressions. Only a type
        // argument list can split `>=` into its closing `>` and an assignment.
        if self.peek().is(">=") {
            let span = self.peek().span;
            let closer = Token {
                kind: TokenKind::Symbol(">".into()),
                span: Span {
                    end: span.start + 1,
                    ..span
                },
            };
            // Leave the unconsumed `=` at the current position. Remember the
            // virtual `>` for previous(), without shifting the token suffix.
            self.tokens[self.position] = Token {
                kind: TokenKind::Symbol("=".into()),
                span: Span {
                    start: span.start + 1,
                    column: span.column + 1,
                    ..span
                },
            };
            self.split_closer = Some(closer.clone());
            return Ok(closer);
        }
        self.expect(">")
    }

    // `open`, items separated by `,` with an optional trailing `,`, and
    // `close`. The list may be empty.
    fn delimited_list<T>(
        &mut self,
        open: &str,
        close: &str,
        item: impl FnMut(&mut Self) -> Result<T, Diagnostic>,
    ) -> Result<Vec<T>, Diagnostic> {
        self.expect(open)?;
        self.delimited_tail(close, item)
    }

    // The items and the `close` of a delimited list whose opener has been
    // consumed.
    fn delimited_tail<T>(
        &mut self,
        close: &str,
        mut item: impl FnMut(&mut Self) -> Result<T, Diagnostic>,
    ) -> Result<Vec<T>, Diagnostic> {
        let mut values = Vec::new();
        if !self.consume(close) {
            loop {
                values.push(item(self)?);
                if self.consume(close) {
                    break;
                }
                self.expect(",")?;
                if self.consume(close) {
                    break;
                }
            }
        }
        Ok(values)
    }

    fn name(&mut self) -> Result<(String, Span), Diagnostic> {
        let token = self.advance();
        match token.kind {
            TokenKind::Name(ref name)
                if matches!(name.as_str(), "while" | "for" | "loop" | "mut") =>
            {
                Err(diagnostic(
                    "E_RESERVED",
                    format!("`{name}` is reserved and cannot be used as a name"),
                    token.span,
                ))
            }
            TokenKind::Name(ref name) if name == "return" => Err(diagnostic(
                "E_UNSUPPORTED",
                unsupported_keyword(name).unwrap(),
                token.span,
            )),
            TokenKind::Name(name) if !KEYWORDS.contains(&name.as_str()) => Ok((name, token.span)),
            _ => Err(diagnostic("E_PARSE", "expected an identifier", token.span)),
        }
    }

    fn binding_name(&mut self) -> Result<(String, Span), Diagnostic> {
        let (name, span) = self.name()?;
        check_binding_name(&name, span)?;
        Ok((name, span))
    }

    // The name of a `mod` declaration. It may be one of the seven geometric
    // operations, which stay reserved for every other declaration and binding,
    // including the name that a `use` binds. The kernel's `moduleName` agrees.
    fn module_name(&mut self) -> Result<(String, Span), Diagnostic> {
        let (name, span) = self.name()?;
        if !GEOMETRIC_OPERATIONS.contains(&name.as_str()) {
            check_binding_name(&name, span)?;
        }
        Ok((name, span))
    }
}

/// One independently parsed source in a compilation unit.
///
/// `offset` allocates the file a nonoverlapping range of byte positions in the
/// driver's source map. Line and column numbers remain local to this file.
pub struct SourceInput<'a> {
    pub source: &'a str,
    pub file: &'a str,
    pub offset: usize,
}

/// The caller borrows the final request while this owner keeps Lean's
/// immutable byte array alive. No Rust syntax tree is built for these inputs.
pub struct FlatWire(crate::host::Reply);

impl FlatWire {
    pub fn bytes(&self) -> &[u8] {
        self.0.data()
    }

    pub(crate) fn observes(&self) -> bool {
        self.0.first != 0
    }
}

#[derive(Debug)]
pub enum FlatError {
    Diagnostics(Vec<Diagnostic>),
    Host(String),
}

/// Encode one explicit unit. The independent kernel still checks every byte.
pub fn encode_flat<'a>(
    files: impl IntoIterator<Item = (&'a std::ffi::OsStr, &'a str)>,
) -> Result<FlatWire, FlatError> {
    use std::os::unix::ffi::OsStrExt;
    let (paths, texts): (Vec<_>, Vec<_>) = files
        .into_iter()
        .map(|(path, text)| (path.as_bytes(), crate::host::Text::new(text)))
        .unzip();
    encode_texts(&paths, &texts)
}

pub(crate) fn encode_texts(
    paths: &[&[u8]],
    texts: &[crate::host::Text],
) -> Result<FlatWire, FlatError> {
    let reply = crate::host::flat(
        paths,
        texts,
        crate::ir::PROTOCOL.into(),
        MAX_PARSE_NESTING as u64,
        MAX_AST_DEPTH as u64,
        crate::limits::MAX_REQUEST_BYTES as u64,
    )
    .map_err(FlatError::Host)?;
    if !reply.extra().is_empty() {
        let errors = serde_json::from_slice(reply.extra())
            .map_err(|_| FlatError::Host("E_PROTOCOL: invalid frontend diagnostics".into()))?;
        return Err(FlatError::Diagnostics(errors));
    }
    if reply.data().is_empty() {
        return Err(FlatError::Host(
            "E_PROTOCOL: missing frontend request".into(),
        ));
    }
    Ok(FlatWire(reply))
}

fn reserve_module(parsed: &mut crate::namespace::Parsed, span: Span) -> Result<(), Diagnostic> {
    parsed.remaining_modules = parsed.remaining_modules.checked_sub(1).ok_or_else(|| {
        diagnostic(
            "E_LIMIT",
            format!(
                "package closure exceeds {} logical modules",
                crate::namespace::MAX_LOADED_MODULES
            ),
            span,
        )
    })?;
    Ok(())
}

#[cfg(test)]
fn parse_module_source(
    input: SourceInput<'_>,
    path: crate::namespace::ModulePath,
    public: bool,
    declaration: Option<Span>,
) -> Result<crate::namespace::Parsed, Diagnostic> {
    parse_module_file(
        input,
        path,
        public,
        declaration,
        crate::namespace::MAX_LOADED_MODULES,
    )
}

/// Parse package syntax without flattening or resolving its namespace. Lean
/// independently accepts names and owners from the preserved package graph.
pub(crate) fn parse_module_file(
    input: SourceInput<'_>,
    path: crate::namespace::ModulePath,
    public: bool,
    declaration: Option<Span>,
    remaining_modules: usize,
) -> Result<crate::namespace::Parsed, Diagnostic> {
    let mut parser = Parser::from_source(&input)?;
    let span = declaration.unwrap_or(parser.peek().span);
    let mut parsed = crate::namespace::Parsed {
        remaining_modules,
        modules: Vec::new(),
        external: Vec::new(),
    };
    // An external file already has a slot from its declaring mod item.
    if declaration.is_none() {
        reserve_module(&mut parsed, span)?;
    }
    parser.namespace(path, public, span, false, &mut parsed)?;
    Ok(parsed)
}

#[cfg(test)]
mod tests;
