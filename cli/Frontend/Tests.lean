import cli.Frontend

/-! Pure frontend regressions. `tests/package_frontend.lean` compares the
requests and diagnostics of whole programs with recorded ones, and the native
CLI tests replay requests through the independent kernel. -/
namespace Vastitas.Frontend.Tests

private def files (texts : Array String) : Array File := Id.run do
  let mut files := #[]
  let mut offset := 0
  for text in texts, i in [:texts.size] do
    files := files.push { path := s!"{i}.vast".toUTF8, text, offset, location := .empty,
                          canonical := .empty, id := default }
    offset := offset + text.utf8ByteSize + 1
  return files

private def unit (texts : Array String) : Except (Array Diagnostic) Module :=
  parse limits ((files texts).map File.toSource)

private def rejects (texts : Array String) (code : String) : Bool :=
  match unit texts with
  | .error #[d] => d.code == code
  | _ => false

#guard !Surface.needed ⟨.empty, "// macro stringify!(x) StdIn\nfn main() -> Int { 0 }", 0⟩
#guard Surface.needed ⟨.empty, "// plain comment\nfn main() -> Int { let _ = stringify!(x); 0 }", 0⟩
#guard !Surface.needed ⟨.empty, "fn f() -> Hidden { pack Hidden { witness: X, fields: [p] } }", 0⟩
#guard !Surface.needed ⟨.empty, "mod m { resource fn f() -> Unit {
  allocate a: F64<RR>[1]; drop(a);
} }", 0⟩
#guard !Surface.needed ⟨.empty, "fn main() -> StdIO<Int> {
  StdIO::from_fn(fn(String: &mut StdOut) -> Int !{io.stdout(String)} {
    String.write_line_or_exit(42); 0
  })
}", 0⟩
#guard !Surface.needed ⟨.empty, "fn main() -> StdIO<Int> {
  if true { let x = 0; } StdIO::pure(0)
}", 0⟩
#guard Surface.needed ⟨.empty, "fn main() -> StdIO<Int> {
  if true { pure(1) } else { pure(0) }
}", 0⟩
#guard !Surface.needed ⟨.empty, "fn f(x: Object<match::g, generic>) -> Int { 0 }", 0⟩
#guard !Surface.needed ⟨.empty, "fn f() -> Hidden { pack Object<OsStr, C::v> { witness: x, fields: [] } }", 0⟩
#guard !Surface.needed ⟨.empty, "fn f(x: Object<File, Base>) -> Int { 0 }", 0⟩
#guard Surface.needed ⟨.empty, "fn f() -> StdIO<File> { pure(open()) }", 0⟩
#guard !Surface.needed ⟨.empty, "fn f() -> StdIO<Int> {
  let a = pure(newmath 3 { 42 }); let b = other(1); b
}", 0⟩
#guard !Surface.needed ⟨.empty, "fn f() -> StdIO<Int> {
  let a = pure(newmath -2 { 42 }); let b = other(1); b
}", 0⟩
#guard Surface.needed ⟨.empty, "fn f(newmath: Int) -> StdIO<Int> {
  let a = pure(newmath - 2); let b = other(1); b
}", 0⟩
#guard !Surface.needed ⟨.empty, "fn f() -> Int { finite::lookup::<Option::generic::q>() }", 0⟩
#guard Surface.needed ⟨.empty, "fn f(x: Option<Int>) -> Int { 0 }", 0⟩
#guard Surface.needed ⟨.empty, "fn f(text: &mut String) -> Int { 0 }", 0⟩
#guard Surface.needed ⟨.empty, "fn f(input: &mut StdIn) -> Int { 0 }", 0⟩
#guard Surface.needed ⟨.empty, "fn main() -> Int { let s = String::new(); 0 }", 0⟩

/-! Words of the IO grammar can name variables of other files, and `let _`
selects no grammar outside a function that returns an action. -/
#guard ["match", "macro", "stringify", "read_token", "next_token", "read_token_into",
    "next_token_into", "read_vec", "_"].all fun name =>
  !Surface.needed ⟨.empty, "fn f(x: Int) -> Int { let " ++ name ++ " = x; while x < 3 { } 0 }", 0⟩
#guard ["match", "macro", "stringify", "read_token", "read_vec"].all fun name =>
  !Surface.needed ⟨.empty, s!"fn f({name}: Fn<Int, Int>) -> Int \{ {name}(1) - {name} (2) }", 0⟩
#guard !Surface.needed ⟨.empty, "fn f(match: Int) -> Int { if match - 1 < match { match } else { match } }", 0⟩
#guard Surface.needed ⟨.empty, "fn main() -> StdIO<Int> { let _ = 1; pure(0) }", 0⟩
#guard Surface.needed ⟨.empty, "pub macro one() -> expr { quote { 1 } }", 0⟩
#guard ["x", "(x)", "-x", "!x", "&x", "{ x }", "3"].all fun value =>
  Surface.needed ⟨.empty, "fn f(x: Int) -> Int { match " ++ value ++ " { _ => 0 } }", 0⟩
#guard ["read_token(input)", "read_vec(3)"].all fun call =>
  Surface.needed ⟨.empty, s!"fn f() -> Int \{ let x = {call}; 0 }", 0⟩

/-! A name such as `fs` or `File` selects the IO grammar only when it can come
from a library. The program can also declare it, in this or another file. -/

private def chooses (text : String) (names : Surface.Names) (choice : Surface.Choice) : Bool :=
  Surface.choose ⟨.empty, text, 0⟩ names == choice

private def package (own : Option (Array String) := none) : Surface.Names :=
  { dependencies := .ofList [("monad", true), ("std", true), ("geo", false)]
    own := own.map (.pure <| .ofArray ·), shared := false }

#guard ["io", "utf8", "error", "fs"].all fun name =>
  let use := fun head => s!"use {head}::{name}::twice; fn main() -> Int \{ twice(0) }"
  chooses ("mod " ++ name ++ "; " ++ use "self") package .indexed &&
  chooses (use "super" ++ " mod " ++ name ++ " { }") package .indexed &&
  chooses (use "package::net") package .depends &&
  chooses (use "package::net") (package (some #[name])) .indexed &&
  chooses (use "package::net") (package (some #[])) .tokens &&
  chooses (use "geo") package .indexed &&
  chooses ("use geo as g; " ++ use "g") package .indexed &&
  chooses (use "monad") (package (some #[name])) .tokens &&
  chooses ("use monad as m; " ++ use "m") (package (some #[name])) .tokens
#guard ["File", "Path", "U8", "ErrorKind", "Option"].all fun name =>
  let same := s!"fn same(x: {name}<>) -> {name}<> \{ x }"
  let declared := " indexed finite " ++ name ++ " { a; }"
  chooses (same ++ declared) package .indexed &&
  chooses (same ++ declared) {} .indexed &&
  chooses same {own := some (.pure <| .ofArray #[name])} .indexed &&
  chooses same (package (some #[name])) .tokens &&
  chooses (s!"use self::board::{name}; " ++ same) package .depends &&
  chooses (s!"use self::board::{name}; " ++ same) (package (some #[name])) .indexed &&
  chooses (s!"use self::board::{name}; " ++ same) (package (some #[])) .tokens &&
  chooses (s!"use geo::{name}; " ++ same) package .indexed &&
  chooses (s!"use std::path::{name}; " ++ same) (package (some #[name])) .tokens
#guard chooses "use self::board::File; fn f() -> Bool { File::a == File::b }"
  (package (some #["File"])) .indexed
#guard chooses "use self::board; fn f() -> Bool { board::File::a == board::File::b }"
  (package (some #["File"])) .indexed

#guard rejects #[] "E_INPUT"
#guard rejects #["fn main() -> Int {", "0 }"] "E_PARSE"
#guard rejects #["", "fn main() -> Int { 0 }"] "E_LIBRARY"
#guard rejects #["", "fn main() -> StdIO<Int> { pure(0) }"] "E_LIBRARY"
#guard rejects #["fn main() -> Int { 1 & 2 }"] "E_LEX"
#guard rejects #["fn main() -> StdIO<Int> {
  StdIO::from_fn(fn(a: &mut StdOut, b: &mut StdOut) -> Int !{io.stdout(a)} { 0 })
}"] "E_EFFECT"
#guard rejects #["fn main() -> StdIO<Int> {
  StdIO::from_fn(fn(a: &mut StdOut, a: &mut StdErr) -> Int !{} { 0 })
}"] "E_EFFECT"
#guard match unit #["fn main() -> StdIO<Int> {
  StdIO::from_fn(fn(dst: // stream
      &mut StdErr) -> Int !{io.stderr(dst)} { let x = dst.show_or_exit(f(1)); x })
}", "fn f(n:Int) -> Int { n+1 }"] with
  | .ok m => m.functions[0]?.any (·.entry == .fromFn none (some "dst"))
  | .error _ => false
#guard rejects #["fn main() -> StdIO<Int> { let _ = pure(1); pure(0) }"] "E_MOVE"
#guard rejects #["fn main() -> StdIO<Int> { let a = pure(1); let b = bind(a, pure); a }"] "E_MOVE"
#guard rejects #["fn action(dst: &mut StdErr) -> Int !{io.stdout(dst)} { 0 }"] "E_EFFECT"
#guard match unit #["fn main() -> StdIO<Int> {
  let a = StdIO::from_fn(program);
  StdIO::bind(bind(a, finish), StdIO::pure)
}", "fn program(dst: &mut StdErr) -> Int !{io.stderr(dst)} { let x = dst.show_or_exit(42); x }
fn finish(x: Int) -> StdIO<Int> { pure(x) }"] with
  | .ok m => m.functions[0]?.any fun f => f.entry == .named &&
      f.plan.groups.map (·.save) == #[some "a", none] &&
      f.plan.groups[1]?.any (fun g => g.continuations.map (·.parts) == #[#["finish"], #["StdIO", "pure"]])
  | .error _ => false
#guard rejects #["fn main() -> Int { let x = show!(1); x }"] "E_EFFECT"
#guard rejects #["fn main() -> Int { println!(42); 0 }"] "E_EFFECT"
#guard rejects #["fn main() -> Int { 1 }", "fn main() -> Int { 2 }"] "E_DUPLICATE"
#guard rejects #["fn a() -> Int { b() }", "fn b() -> Int { a() }"] "E_RECURSION"
#guard rejects #["fn f(x:Int) -> Int { fn() -> Int { x }() }"] "E_CAPTURE"
#guard rejects #["fn main() -> Int { let a = { let t = 1; t }; t }"] "E_NAME"
#guard rejects #["not_a_declaration //\u202e"] "E_LEX"
#guard rejects #["\t  // ASCII text\t\u2066\nfn main() -> Int { 0 }"] "E_LEX"
#guard rejects #["// ASCII text\rfn main() -> Int { 0 }"] "E_LEX"

#guard match unit #["// first\r\n \t   fn f() -> Int { missing }"] with
  | .error #[d] => d.code == "E_NAME" && d.span.line == 2 && d.span.column == 22
  | _ => false

#guard match Parser.parseFile limits ⟨.empty, "x", UInt64.size-1⟩ {} with
  | .error d => d.code == "E_LIMIT"
  | _ => false

#guard match unit #["// α\n", "// β\r\nfn f() -> Int { missing }"] with
  | .error #[d] =>
    d.code == "E_NAME" && d.span.line == 2 && d.span.column == 17 &&
    d.span.start == "// α\n".utf8ByteSize + 1 + "// β\r\nfn f() -> Int { ".utf8ByteSize
  | _ => false

#guard match unit #["fn main() -> Int { f(41) }", "fn f(n:Int) -> Int { n+1 }", "fn f(b:Bool) -> Int { 0 }"] with
  | .ok m => m.functions.size == 1 && m.generics.size == 1 && m.methods.size == 2
  | _ => false

private def closeAssignment : Bool := Id.run do
  let file : Source := ⟨.empty, ">=", 0⟩
  let .ok (token, next) := lex file {} | return false
  let .ok closer state := Parser.closeType.run { limits, file, token, next } | return false
  return closer == (⟨0,1,1,1⟩ : Span) && state.previous == closer &&
    state.token.value == "=" && state.token.span == (⟨1,2,1,2⟩ : Span)

#guard closeAssignment

/-! ## The request -/

private def program (texts : Array String) (name := "entry.vast".toUTF8) : Option Wire.Program := do
  let files := (files texts).modify 0 ({ · with path := name })
  let module ← (unit texts).toOption
  let package := { source := flatPackage, name := "legacy_flat", version := "1.0.0", edition,
                   modules := #[module] }
  return ⟨Host.lossy name, ← files[0]?, files, #[package], true⟩

/-- A request is refused exactly from one byte above the bound on. -/
private def bounded : Bool := Id.run do
  let some program := program #["fn main() -> StdIO<Int> { StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let x = log.show_or_exit(f()); x }) }",
    "// \"quoted\"\\\tπ\nfn f() -> Int { 42 }"] | return false
  let .ok request := Wire.request program | return false
  let .ok exact := Wire.request program request.size | return false
  let .error d := Wire.request program (request.size - 1) | return false
  return request == exact && d.code == "E_LIMIT" && d.span == {}

#guard bounded

/-- The names of Unix files that are no UTF-8 are arrays of bytes, and the
`file` shows them with replacement characters. -/
private def names (bytes : List UInt8) (path file : String) : Bool := Id.run do
  let some program := program #["fn main() -> Int { 0 }", ""] ⟨bytes.toArray⟩ | return false
  let .ok request := Wire.request program | return false
  let some text := String.fromUTF8? request | return false
  return text.contains s!"\"file\":{file}," && text.contains s!"\"path\":{path},"

#guard names "π\"\\\n.vast".toUTF8.toList "\"π\\\"\\\\\\n.vast\"" "\"π\\\"\\\\\\n.vast\""
#guard names ([0x66, 0xff] ++ ".vast".toUTF8.toList) "[102,255,46,118,97,115,116]" "\"f\uFFFD.vast\""

/-! ## Modules of a package -/

private def module (text : String) (offset := 0) : Except Diagnostic Parsed :=
  parseModule limits ⟨.empty, text, offset⟩ #[] true none limits.modules

private def refused (text code : String) (place : String) : Bool :=
  match module text 111 with
  | .error d => d.code == code && d.span.start == 111 + ((text.splitOn place).headD "").utf8ByteSize
  | .ok _ => false

#guard ["delegate d {}", "borrow b {} }", "transfer t; }", "using label;", "return label;",
    "seal f;", "reborrow a via d as b;"].zip ["", "borrow a { ", "borrow a { ", "apply a ", "", "", ""]
  |>.all fun (rest, before) => refused s!"assemble f \{ {before}{rest} }" "E_PARSE" rest
#guard refused "assembly { }" "E_UNSUPPORTED" "assembly"

/-- `apply`, the return of its loan and the seal share the bound on events. -/
private def assembly (events : Nat) : Bool :=
  let applied := ",".intercalate (List.replicate (events - 3) "c")
  match module s!"assemble one \{ borrow grant \{ apply {applied}; } }" with
  | .ok _ => events ≤ limits.events
  | .error d => events > limits.events && d.code == "E_LIMIT"

#guard assembly limits.events
#guard assembly (limits.events + 1)

/-! ## Coefficients: every wrap puts `levels` nodes of the wire above its operand -/

private def coefficient (levels : Nat) (wrap : String → String) (excess : Nat) : Bool :=
  let wraps := (limits.algebraNesting - 1) / levels
  let body := wraps.fold (fun _ _ inner => wrap inner) "e"
  let signs := "".pushn '-' (limits.algebraNesting - 1 - wraps * levels + excess)
  match module s!"indexed primitive p = relative_coefficient(O, D, L, t, {signs}{body});" with
  | .ok _ => excess == 0
  | .error d => excess > 0 && d.code == "E_LIMIT" &&
      d.message == "polynomial expression is nested too deeply"

#guard [0, 1].all fun excess => coefficient 1 (s!"({·} + 1)") excess &&
  coefficient 1 (s!"({·})^1") excess && coefficient 2 (s!"(1 - {·})") excess &&
  coefficient 2 (s!"({·} * 1 + 1)") excess && coefficient 4 (s!"(1 - 2 * ({·})^1)") excess

/-! ## Exact floating-point literals -/

private def bits64 (text : String) (negative := false) : Option Nat :=
  (binary64.payload false negative text).toOption

#guard [("0", 0), ("1.5", 0x3ff8000000000000), (".25", 0x3fd0000000000000),
    ("3.", 0x4008000000000000), ("125e-3", 0x3fc0000000000000),
    ("9007199254740992", 0x4340000000000000), ("0x1p-1074", 1),
    ("0x0.fffffffffffffp-1022", 0x000fffffffffffff), ("0x1p-1022", 0x0010000000000000),
    ("0x1.fffffffffffffp1023", 0x7fefffffffffffff), ("0X18P-4", 0x3ff8000000000000),
    ("0x20000000000002p-1", 0x4330000000000001),
    ("0x1" ++ "".pushn '0' 1000 ++ "p-4000", 0x3ff0000000000000),
    ("1" ++ "".pushn '0' 1000 ++ "e-1000", 0x3ff0000000000000)].all fun (text, bits) =>
  bits64 text == some bits && (bits == 0 || bits64 text true == some (bits + 2^63))
#guard ["0.1", "9007199254740993", "1e-9999", "1e9999", "0x1p-1075", "0x1p1024",
    "0x1.00000000000001p0", "0x3p-1075", "NaN", "inf", "1_000", "1f64", "0x1", "0x.p0", "1e",
    "1e+-2", "0x1p+", "0x1p9223372036854775808", "0x2p9223372036854775807"].all
  (bits64 · |>.isNone)
#guard ["0", "0.0", "0e9999", "0x0p-9999"].all fun text =>
  match binary64.payload false true text with
  | .error e => e.contains "signed zero"
  | .ok _ => false
#guard ["0x1p-150", "0x1p128", "0x1.000001p0", "16777217", "1e-1000"].all fun text =>
  match binary32.payload false false text with
  | .error e => e.contains "binary32" && !e.contains "f64"
  | .ok _ => false
#guard match binary64.payload false false "0.1" with
  | .error e => e.contains "f64(0x1.9999999999999p-4)" && e.contains "f64(0x1.999999999999ap-4)"
  | .ok _ => false

/-- The exact decimal expansion of a number and the one of its negation. -/
private def decimalExpansion (f : Format) (exponent fraction : Nat) : Bool :=
  let significand := if exponent == 0 then fraction else fraction + 2^f.fraction
  let power := max exponent 1
  let scale := f.bias + f.fraction
  let text := if power ≥ scale then s!"{significand * 2^(power - scale)}"
    else s!"{significand * 5^(scale - power)}e-{scale - power}"
  let bits := exponent * 2^f.fraction + fraction
  bits == 0 || ((f.payload false false text).toOption == some bits &&
    (f.payload true true text).toOption == some (bits + f.sign))

#guard (List.range 15).all fun e => [0, 1, 0x123456, 0x7ffffe, 0x7fffff].all
  (decimalExpansion binary32 (e * 18 + 2) ·) && decimalExpansion binary32 e 0x7ffffe
#guard [0, 1, 2, 1022, 1023, 1024, 1075, 1076, 2045, 2046].all fun e =>
  [0, 1, 2^52 - 1, 0x5678_9abc_def0].all (decimalExpansion binary64 e ·)

/-! ## Manifests -/

private def head := "[package]\nname = \"probe\"\nversion = \"0.1.0\"\nedition = \"2026\"\n"

private def shows (rest error : String) (before := head) : Bool :=
  match Manifest.parse (before ++ rest) with
  | .error e => e == error
  | .ok _ => false

#guard match Manifest.parse (head ++ "root = 'a/main.vast'\n[dependencies]\nb.path = '../b'\na = { path = \"../a\" }") with
  | .ok m => m.name == "probe" && m.root == "a/main.vast" && m.label == "probe@0.1.0/" &&
      m.dependencies.toList == [("a", "../a"), ("b", "../b")] && m.geometry.isNone
  | .error _ => false
-- The carets stay below the place that is wrong, whatever the names of the
-- characters before it take, and no message starts a line of its own choice.
#guard shows "root = \"main.vast\" # \x1b[2J\x1b[H\n"
  "TOML parse error at line 5, column 22
  |
5 | root = \"main.vast\" # <U+001B>[2J<U+001B>[H
  |                      ^^^^^^^^
expected newline, `#`
"
#guard shows "\troot = \"a\u202eb\u200b.vast\" x\n"
  "TOML parse error at line 5, column 21
  |
5 | <U+0009>root = \"a<U+202E>b<U+200B>.vast\" x
  |                                          ^
expected newline, `#`
"
#guard shows "root = \"main.vast\"\n\"k\\nE_FORGED: x\" = 1\n"
  "TOML parse error at line 6, column 1
  |
6 | \"k\\nE_FORGED: x\" = 1
  | ^^^^^^^^^^^^^^^^
unknown field `k<U+000A>E_FORGED: x`, expected one of `name`, `version`, `root`, `edition`
"
#guard shows "[package]\r\nname = \r\n" (before := "")
  "TOML parse error at line 2, column 8
  |
2 | name = 
  |        ^
invalid string
expected `\"`, `'`
"

private def versioned (version : String) : Bool :=
  (Manifest.parse s!"[package]\nname = 'p'\nroot = 'main.vast'\nedition = '2026'\nversion = '{version}'").toOption.isSome

#guard ["0.0.0", "1.2.3-rc.1+build.007", "1.0.0--", "18446744073709551615.0.0", "1.0.0+0a.-"].all versioned
#guard ["", "1", "1.2", "1.2.3.4", "01.2.3", "1.2.3-", "1.2.3-01", "1.2.3+", "1.2.3-a..b", "v1.2.3",
  " 1.2.3", "18446744073709551616.0.0", "1.2.x", "1.0.0+a_b"].all (!versioned ·)

end Vastitas.Frontend.Tests
