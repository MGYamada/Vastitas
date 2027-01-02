import tests.common

/-! `String` as a value of the pure language at the public commands: the
literal with its escapes, `==` and `!=`, the three methods, refused programs,
the checker that reads each function, strings that pass between the two
checkers and the libraries, and changed requests. The Lean regression
`VastitasPublicTest.StringRegression` changes the Core terms and the text of
the program. -/
namespace Vastitas.Test.Strings

open Lean (Json toJson)

/-- A loop that changes nothing. A function with it has a form of the ordinary
grammar alone, so the ordinary checker reads the function. -/
private def pad := "let mut pad = 0; while pad < 1 { pad = pad + 1; }"

/-- `source` with the loop `pad` in the place of each `LOOP`. -/
private def looped (source : String) : String := source.replace "LOOP" pad

/-- `f` with the parameters `parameters`, the result type `result` and the
body `body` after a loop, and a `main` that returns 0. -/
private def unit (parameters result body : String) : String :=
  s!"fn f({parameters}) -> {result} \{ {pad} {body} }\nfn main() -> Int \{ 0 }\n"

/-- Builds `source` with the libraries of IO and of text and runs the program
on the input `input`. -/
private def withLibraries (source : String) (input : String) (expected : Run) (filename : String)
    (place : String := by exact here%) : IO Unit := do
  let s ← Scratch.empty "strings"
  let file ← s.write filename source
  let program := s.path / "program"
  let build := ((← cli).arg "build").args #[file.toString, "--dep", s!"monad={(← root) / "monad"}",
    "--dep", s!"std={(← root) / "stdlib"}", "-o", program.toString]
  success (← build.output) place
  let result ← ran (← ((Command.new program).stdin input.toUTF8).output) place
  unless result == expected do Harness.fail place s!"{repr result}, not {repr expected}: {source}"

/-- A string has a literal, `==` and `!=` with another string, the number of
its bytes, the number of its scalars and the test of a byte offset. The
offset is an `Int` or a `Nat` of any size: an offset below zero or beyond the
bytes is no boundary, and the end of the string is one. -/
@[test] def a_string_has_a_literal_comparisons_and_methods : IO Unit := do
  native (looped "
fn count(s: String) -> Int { LOOP int(s.byte_len()) * 100 + int(s.scalar_len()) }
fn same(a: String, b: String) -> Int { LOOP if a == b { 1 } else { 0 } + if a != b { 10 } else { 0 } }
fn main() -> Int {
    LOOP
    let a: String = \"Aあ\";
    let b = \"\";
    let c = \"Aあ\";
    let sizes: Nat = \"abc\".byte_len() + \"あ\".scalar_len();
    if count(a) == 402 && count(b) == 0 && count(\"abc\") == 303 && same(a, c) == 1 && same(a, b) == 10 &&
        same(b, \"\") == 1 && same(\"a\", \"A\") == 10 && sizes == 4 { 42 } else { 0 }
}") #[] (exits 42) "literal.vast"
  -- `Aあb` has five bytes: the offsets 0, 1, 4 and 5 are boundaries.
  native (looped "
fn at(s: String, i: Int) -> Int { LOOP if s.is_boundary(i) { 1 } else { 0 } }
fn main() -> Int {
    LOOP
    let s = \"Aあb\";
    let n: Nat = 4;
    let marks = at(s, 0) + at(s, 1) * 2 + at(s, 2) * 4 + at(s, 3) * 8 + at(s, 4) * 16 + at(s, 5) * 32 + at(s, 6) * 64 +
        at(s, 0 - 1) * 128;
    let far = s.is_boundary(100000000000000000000000000) || s.is_boundary(0 - 100000000000000000000000000);
    let empty = at(\"\", 0) + at(\"\", 1) * 2;
    if marks == 51 && !far && s.is_boundary(n) && empty == 1 { 42 } else { 0 }
}") #[] (exits 42) "boundary.vast"

/-- The escapes of a literal are `\0`, `\n`, `\t`, `\r`, `\"` and `\\`. Both
checkers read one string from one literal. A line feed and a tab inside the
quotes are their bytes for both, and both refuse every other escape and a
literal without a closing quote. -/
@[test] def a_literal_has_six_escapes : IO Unit := do
  let literal := "\"a\\0b\\n\\t\\r\\\"\\\\\""
  native s!"
fn there() -> String \{ {pad} {literal} }
fn here() -> String \{ {literal} }
fn size(s: String) -> Int \{ {pad} int(s.byte_len()) * 10 + int(s.scalar_len()) }
fn main() -> Int \{ if there() == here() && size(there()) == 88 && size(here()) == 88 \{ 42 } else \{ 0 } }"
    #[] (exits 42) "escapes.vast"
  -- The file has line feeds alone: a line feed inside the quotes is one byte.
  for loop in ["", pad] do
    native s!"fn main() -> Int \{ {loop} if \"a\nb\" == \"a\\nb\" && \"a\tb\" == \"a\\tb\" && \"a\\\"b\" != \"a\\\\b\" \{ 42 } else \{ 0 } }"
      #[] (exits 42) "raw.vast"
  for (literal, text) in [
      ("\"a\\qb\"", "unknown string escape"),
      ("\"a\\u{41}\"", "unknown string escape"),
      ("\"a\\x41\"", "unknown string escape"),
      ("\"a\\'b\"", "unknown string escape"),
      ("\"abc", "unterminated string literal")] do
    for loop in ["", pad] do
      let message ← reject s!"fn main() -> Int \{ {loop} int({literal}.byte_len()) }" "E_LEX" "escape.vast"
      expect! message.contains text, s!"{literal} with `{loop}`: {message}"

/-- A string has no order, no sum and no operator with a value of another
type, and a method of a string reads a string. -/
@[test] def a_string_is_no_number_and_no_vector : IO Unit := do
  let only := "a value of type String has `==` and `!=` with a value of type String only"
  for (result, body, code, text) in [
      ("Bool", "s < s", "E_OPERATOR", only),
      ("Bool", "s >= s", "E_OPERATOR", only),
      ("String", "s + s", "E_OPERATOR", only),
      ("Bool", "s == 1", "E_TYPE", "expected String, found Int"),
      ("Bool", "1 != s", "E_TYPE", ""),
      ("Int", "int(s)", "E_TYPE", ""),
      ("Int", "s", "E_TYPE", "expected Int, found String"),
      ("String", "7", "E_TYPE", "expected String, found Int"),
      ("Int", "if s { 1 } else { 0 }", "E_TYPE", "expected Bool, found String"),
      ("Nat", "s.len()", "E_TYPE", "`len` reads a vector; the value has the type `String`"),
      ("Nat", "v.byte_len()", "E_TYPE", "`byte_len` reads a string; the value has the type `Vec<Int>`"),
      ("Nat", "v.scalar_len()", "E_TYPE", "`scalar_len` reads a string; the value has the type `Vec<Int>`"),
      ("Bool", "v.is_boundary(0)", "E_TYPE", "`is_boundary` reads a string; the value has the type `Vec<Int>`"),
      ("Bool", "s.is_boundary()", "E_ARITY", "`is_boundary` of a string expects 1 argument, found 0"),
      ("Bool", "s.is_boundary(1, 2)", "E_ARITY", "`is_boundary` of a string expects 1 argument, found 2"),
      ("Nat", "s.byte_len(1)", "E_ARITY", "`byte_len` of a string expects 0 arguments, found 1"),
      ("Nat", "s.scalar_len(s)", "E_ARITY", "`scalar_len` of a string expects 0 arguments, found 1"),
      ("Bool", "s.is_boundary(true)", "E_TYPE",
        "the byte offset of a string is a `Nat` or an `Int`; the value has the type `Bool`"),
      ("Bool", "s.is_boundary(s)", "E_TYPE",
        "the byte offset of a string is a `Nat` or an `Int`; the value has the type `String`"),
      ("Bool", "let n: I32 = 1; s.is_boundary(n)", "E_TYPE",
        "the byte offset of a string is a `Nat` or an `Int`; the value has the type `I32`"),
      ("Int", "s.byte_len()", "E_TYPE", "expected Int, found Nat"),
      ("Int", "s.is_boundary(0)", "E_TYPE", "expected Int, found Bool"),
      -- A method of a string has no form as a function.
      ("Nat", "byte_len(s)", "E_NAME", "undefined name 'byte_len' in this module"),
      ("Int", "match s { \"a\" => 1, _ => 2 }", "E_PARSE", "expected a pattern, found a string literal"),
      ("Int", "match s { _ => 2 }", "E_TYPE", "`match` reads a `Bool`, an `Option`, a `Result` or an `IOError`")] do
    let message ← reject (unit "s: String, v: Vec<Int>" result body) code "number.vast"
    expect! message.contains text, message
  -- A function of the program with the name of a method is that function.
  native s!"fn byte_len(n: Int) -> Int \{ n + 1 }\nfn main() -> Int \{ {pad} byte_len(int(\"abc\".byte_len())) + 38 }"
    #[] (exits 42) "named.vast"

/-- A string is no item of a vector, no element of a pair, no part of a
function type and no result of the program, and it has no reference in a
function of the ordinary checker. -/
@[test] def a_string_has_its_places : IO Unit := do
  for (parameters, code, text) in #[
      ("xs: Vec<String>", "E_UNSUPPORTED", "type `Vec` is not supported"),
      ("p: Pair<String>", "E_TYPE", "Pair elements must be Nat or Int"),
      ("g: Fn<String, Int>", "E_TYPE", "parameter 1 is `String`"),
      ("g: Fn<Int, String>", "E_TYPE", "the result is `String`"),
      ("s: &String", "E_PARSE", "expected `mut`, found `String`")] do
    let message ← reject (unit parameters "Int" "1") code "place.vast"
    expect! message.contains text, message
  for (body, code, text) in #[
      ("let v = [s]; 0", "E_TYPE", "expected Int, found String"),
      ("let p = pair(s, s); 0", "E_TYPE", "pair operands must independently infer the same Nat or Int type"),
      ("let x: String = 3; 0", "E_TYPE", "expected String, found Int"),
      ("let x: Int = \"a\"; 0", "E_TYPE", "expected Int, found String"),
      ("let g = fn(t: String) -> Int { 1 }; 0", "E_TYPE", "lambda signatures require scalars, finite Hom or Fn"),
      ("let g = fn(n: Int) -> String { \"a\" }; 0", "E_TYPE", "lambda signatures require scalars, finite Hom or Fn")] do
    let message ← reject (unit "s: String" "Int" body) code "built.vast"
    expect! message.contains text, message
  let message ← reject s!"fn main() -> String \{ {pad} \"a\" }" "E_MAIN" "entry.vast"
  expect! message.contains "expected main() -> Int or main() -> StdIO<Int>", message
  -- The string of the other checker that a loop would fill is no form of
  -- the ordinary grammar.
  let message ← reject s!"fn main() -> Int \{ {pad} let s = String::new(); 0 }" "E_UNSUPPORTED" "new.vast"
  expect! message.contains "a function with macros or IO has no `while`", message

/-- A string is the payload of an option and a part of a result. -/
@[test] def a_string_stands_in_an_option_and_in_a_result : IO Unit := do
  native (looped "
fn pick(o: Option<String>) -> String { LOOP match o { Some(s) => s, None => \"none\" } }
fn wrap(s: String) -> Option<String> { LOOP if s == \"\" { None } else { Some(s) } }
fn read(r: Result<String, String>) -> Nat { LOOP match r { Ok(s) => s.byte_len(), Err(e) => e.byte_len() + 10 } }
fn deep(r: Result<Option<String>, String>) -> Int {
    LOOP
    match r { Ok(Some(s)) => int(s.byte_len()), Ok(None) => 20, Err(e) => int(e.byte_len()) + 30 }
}
fn main() -> Int {
    LOOP
    let a = int(pick(None).byte_len()) * 10 + int(pick(Some(\"ab\")).byte_len());
    let b = match wrap(\"\") { Some(s) => 1, None => 2 } + match wrap(\"xyz\") { Some(s) => int(s.byte_len()) * 10, None => 0 };
    let c = int(read(Ok(\"abc\"))) * 100 + int(read(Err(\"z\")));
    let d = deep(Ok(Some(\"abc\"))) + deep(Ok(None)) + deep(Err(\"\"));
    let e = match wrap(\"same\") { Some(s) => s == \"same\", None => false };
    if a == 42 && b == 32 && c == 311 && d == 53 && e { 42 } else { 0 }
}") #[] (exits 42) "nested.vast"
  -- The payload of an option has the type of the option.
  let message ← reject (unit "o: Option<String>" "Int" "match o { Some(s) => s, None => 0 }") "E_TYPE" "payload.vast"
  expect! message.contains "expected Int, found String", message
  let message ← reject (unit "s: String" "Option<Int>" "Some(s)") "E_TYPE" "held.vast"
  expect! message.contains "expected Int, found String", message

/-- A variable holds a string, an assignment changes it, a branch and a block
choose one, and a loop of each form carries one. -/
@[test] def a_variable_and_a_loop_hold_a_string : IO Unit := do
  native "
fn keep(s: String) -> String { let mut t = s; let mut i = 0; while i < 3 { t = if i == 1 { \"bb\" } else { t }; i = i + 1; } t }
fn last(n: Int) -> String { let mut pad = 0; while pad < 1 { pad = pad + 1; } let mut s = \"start\"; for i in 0..n { s = if i == 2 { \"three\" } else { \"x\" }; } s }
fn turns() -> Int {
    let mut s = \"a\";
    let mut n = 0;
    loop { if n >= 9 { break; } n = n + 1; s = if s == \"a\" { \"ab\" } else { \"abc\" }; if s == \"abc\" { break; } }
    n
}
fn main() -> Int {
    let mut pad = 0; while pad < 1 { pad = pad + 1; }
    let mut s = \"first\";
    let old = s;
    s = \"second!\";
    let block = { let t = \"ab\"; t };
    let chosen = if block == \"ab\" { \"xyz\" } else { block };
    if old == \"first\" && s == \"second!\" && keep(\"a\") == \"bb\" && last(3) == \"three\" && last(4) == \"x\" &&
        last(0) == \"start\" && turns() == 2 && chosen == \"xyz\" { 42 } else { 0 }
}" #[] (exits 42) "held.vast"
  let message ← reject s!"fn main() -> Int \{ {pad} let mut s = \"a\"; s = 1; 0 }" "E_TYPE" "assigned.vast"
  expect! message.contains "expected String, found Int", message

/-- A function without a form of the ordinary grammar alone stays with the
checker of macros and IO, and a function with a loop goes to the ordinary
checker. Both read the type, the literal, the comparisons and the three
methods, with one result. -/
@[test] def a_function_without_a_loop_keeps_its_checker : IO Unit := do
  let source := fun (loop : String) => s!"
fn marks(s: String) -> Int \{
    {loop}
    int(s.byte_len()) * 100 + int(s.scalar_len()) * 10 + if s.is_boundary(1) \{ 1 } else \{ 0 }
}
fn same(a: String, b: String) -> Int \{ {loop} if a == b \{ 1 } else \{ 0 } + if a != b \{ 10 } else \{ 0 } }
fn made() -> String \{ {loop} \"Aあ\" }
fn main() -> Int \{
    if marks(made()) == 421 && marks(\"あ\") == 310 && marks(\"\") == 0 && same(made(), \"Aあ\") == 1 &&
        same(made(), \"あ\") == 10 \{ 42 } else \{ 0 }
}"
  native (source "") #[] (exits 42) "kept.vast"
  native (source pad) #[] (exits 42) "moved.vast"
  -- The request gives the ordinary checker the functions with the loop and
  -- no other: `main` has no loop in either program.
  let proposed := fun (source file : String) => do
    let functions ← (← (flatModule (← Place.of (← request source file)))["functions"].get).items
    return functions.map (·["name"])
  expect! (← proposed (source "") "kept.vast") == #[]
  expect! (← proposed (source pad) "moved.vast") == #[json% "marks", json% "same", json% "made"]

/-- A string is one object for both routes of compilation. A function of the
checker of macros and IO reads each string that a function of the ordinary
checker makes, and an ordinary function reads the strings of the libraries: a
literal, a string that `read_token_into` fills and a string from bytes. The
ordinary function returns the string that it took, and a later
`read_token_into` into the first variable leaves that string as it was. The
import of the type from the library of text names the type for both
checkers. -/
@[test] def strings_pass_between_the_two_checkers_and_the_libraries : IO Unit := do
  prepareStdlibPackage
  let source := looped "
use monad::io::println;
use monad::error::exit_status;
use std::utf8::String;
use std::utf8::from_bytes;
fn same(s: String) -> String { LOOP s }
fn pick(n: Int) -> String { LOOP if n == 0 { \"zero\" } else if n == 1 { \"いち\" } else { \"\" } }
fn count(s: String) -> Int { LOOP int(s.byte_len()) * 100 + int(s.scalar_len()) }
fn wrap(s: String) -> Option<String> { LOOP if s == \"\" { None } else { Some(s) } }
fn grow(n: Int) -> String {
    let mut s = \"a\";
    let mut i = 0;
    while i < n { s = if i == 1 { \"bb\" } else { same(s) }; i = i + 1; }
    s
}
fn program(input: &mut StdIn, out: &mut StdOut) -> Result<Int, IOError> !{io.stdin(input), io.stdout(out)} {
    let a = pick(1);
    println!(\"{a}\");
    let b = same(a);
    println!(\"{b} {}\", count(b));
    let mut cell = String::new();
    let first = match read_token_into(input, &mut cell) { Ok(_) => 0, Err(_) => 1 };
    println!(\"{cell} {first}\");
    let kept = same(cell);
    let second = match read_token_into(input, &mut cell) { Ok(_) => 0, Err(_) => 1 };
    println!(\"{kept} {cell} {second} {}\", count(cell));
    let mut literal = \"literal\";
    let held = same(literal);
    let third = match read_token_into(input, &mut literal) { Ok(_) => 0, Err(_) => 1 };
    println!(\"{held} {literal} {third}\");
    let fourth = match read_token_into(input, &mut literal) { Ok(_) => 0, Err(_) => 1 };
    println!(\"{held} {literal} {fourth}\");
    println!(\"{}\", count(\"Aあ\"));
    let made = match from_bytes(&[65, 227, 129, 130]) { Ok(ok) => ok, Err(_) => \"bad\" };
    println!(\"{} {}\", count(made), same(made) == \"Aあ\");
    match wrap(pick(2)) { Some(s) => println!(\"some {s}\"), None => println!(\"none\") };
    match wrap(pick(0)) { Some(s) => println!(\"some {s}\"), None => println!(\"none\") };
    println!(\"{} {} {}\", grow(0), grow(2), grow(5));
    Ok(0)
}
fn main() -> StdIO<Int> { bind(StdIO::from_fn(program), exit_status) }"
  withLibraries source "tok1 トークン three\n"
    { status := 0, stdout := "いち\nいち 602\ntok1 0\ntok1 トークン 0 1204\nliteral three 0\nliteral three 1\n402\n" ++
        "402 true\nnone\nsome zero\na bb bb\n" }
    "libraries.vast"
  -- A reference to a string and a token of the input are no owned string: a
  -- parameter of the type `String` takes neither.
  for (value, found) in [("&cell", "&String"), ("read_token(input)?", "&String"), ("cell.slice(0, 1)", "Option<&String>")] do
    let source := looped s!"
use monad::io::println;
use monad::error::exit_status;
fn count(s: String) -> Int \{ LOOP int(s.byte_len()) }
fn program(input: &mut StdIn, out: &mut StdOut) -> Result<Int, IOError> !\{io.stdin(input), io.stdout(out)} \{
    let mut cell = String::new();
    println!(\"\{}\", count({value}));
    Ok(0)
}
fn main() -> StdIO<Int> \{ bind(StdIO::from_fn(program), exit_status) }"
    let s ← Scratch.empty "string references"
    let file ← s.write "reference.vast" source
    let output ← (((← cli).arg "check").args #[file.toString, "--dep", s!"monad={(← root) / "monad"}",
      "--dep", s!"std={(← root) / "stdlib"}"]).output
    let message ← expectCode output "E_TYPE"
    expect! message.contains s!"expected String, found {found}", message

/-- The text of the program has a constant with the bytes of each literal,
without a final NUL, and calls the runtime for the literal and for each step
on a string. The tag of the literal holds its bytes as the constant does: a
quote, a line break and a NUL are digits. A block names the kind of such a
value. -/
@[test] def the_text_calls_the_runtime_for_a_string : IO Unit := do
  let s ← Scratch.empty "string preview"
  let file ← s.write "preview.vast" (looped "
fn f(s: String) -> Int {
    LOOP
    if s == \"Aあ\" && s != \"q\\\"\\n\\0\" { int(s.byte_len()) * 10 + int(s.scalar_len()) } else { 0 }
}
fn main() -> Int { LOOP if \"ab\".is_boundary(1) { f(\"Aあ\") } else { 1 } }")
  let output ← ((← cli).args #["check", file.toString, "--llvm-preview", "--target-triple", "aarch64-apple-darwin",
    "--data-layout", "e-m:o-i64:64-n32:64-S128"]).output
  success output
  let text ← utf8 output.stdout
  for part in #["declare ptr @vastitas_text_v1(ptr, i64, i64)", "declare ptr @vastitas_text_bytes_v1(ptr)",
      "declare ptr @vastitas_text_scalars_v1(ptr)", "declare i32 @vastitas_text_boundary_v1(ptr, ptr)",
      "declare i32 @vastitas_text_eq_v1(ptr, ptr)", "declare i32 @vastitas_text_ne_v1(ptr, ptr)",
      " = private constant [4 x i8] c\"\\41\\E3\\81\\82\"\n", " = private constant [4 x i8] c\"\\71\\22\\0A\\00\"\n",
      " = private constant [2 x i8] c\"\\61\\62\"\n", ", i64 4, i64 2) ; text x\\41\\E3\\81\\82\n",
      ", i64 4, i64 4) ; text x\\71\\22\\0A\\00\n", ", i64 2, i64 2) ; text x\\61\\62\n",
      " = call ptr @vastitas_text_v1(ptr @t0_", " = call ptr @vastitas_text_v1(ptr @t1_",
      " = call i32 @vastitas_text_eq_v1(ptr %", "; step.text_eq ", " = call i32 @vastitas_text_ne_v1(ptr %",
      "; step.text_ne ", " = call ptr @vastitas_text_bytes_v1(ptr %", "; step.text_bytes ",
      " = call ptr @vastitas_text_scalars_v1(ptr %", "; step.text_scalars ",
      " = call i32 @vastitas_text_boundary_v1(ptr %", "; step.text_boundary ", "; block (String)"] do
    expect! text.contains part, part
  -- A program without a string declares none of the functions.
  let file ← s.write "plain.vast" s!"fn main() -> Int \{ {pad} 7 }"
  let output ← ((← cli).args #["check", file.toString, "--llvm-preview", "--target-triple", "aarch64-apple-darwin",
    "--data-layout", "e-m:o-i64:64-n32:64-S128"]).output
  success output
  expect! !(← utf8 output.stdout).contains "vastitas_text_", "a program without a string"

/-- No stream shows a string of the ordinary checker. -/
@[test] def a_stream_shows_no_string : IO Unit := do
  let s ← Scratch.empty "string stream"
  s.writePackage "library" (looped "pub fn made() -> String { LOOP \"text\" }") ""
  for (call, program) in #[
      ("show_or_exit", "fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let y = log.show_or_exit(library::made()); 0 }"),
      ("write_line_or_exit",
        "fn(out: &mut StdOut) -> Int !{io.stdout(out)} { out.write_line_or_exit(library::made()); 0 }")] do
    s.writePackage "app" s!"fn main() -> StdIO<Int> \{ StdIO::from_fn({program}) }" "library = { path = \"../library\" }"
    let output ← (← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml"] |>.output
    expect! !output.success, call
    let message ← utf8 output.stderr
    expect! message.contains "E_TYPE" &&
      message.contains s!"`{call}` cannot display a value of type String", message

/-- The name is not reserved for the ordinary checker. A module whose
declaration has the name has that declaration under it and no string type of
the name in a function that the ordinary checker reads. So a program that
declares an abstract type `String` keeps its meaning. A literal needs no
name, so such a module has its strings. The checker of macros and IO reserves
the name. -/
@[test] def a_declared_name_is_no_string_type : IO Unit := do
  let hierarchy := "abstract type String;\nsubtype Nat <: String;\nsubtype Int <: String;\n"
  native (hierarchy ++ "fn classify(x: String) -> Int { if x < 1000 { 7 } else { 9 } }\nfn main() -> Int { classify(300) + 35 }")
    #[] (exits 42) "abstract.vast"
  let none := "which has no string type `String`"
  for function in ["fn g() -> Int { let y: Option<String> = None; 7 }",
      s!"fn g() -> Int \{ {pad} let y: Option<String> = None; 7 }",
      "fn g(o: Option<String>) -> Int { 7 }", "fn g(r: Result<Int, String>) -> Int { 7 }",
      s!"fn g(r: Result<Option<String>, Int>) -> Int \{ {pad} 7 }"] do
    let message ← reject (hierarchy ++ function ++ "\nfn main() -> Int { 7 }") "E_TYPE" "taken.vast"
    expect! message.contains none, message
  -- A literal is a string there, and its methods read it.
  native (hierarchy ++ s!"fn main() -> Int \{ {pad} if \"ab\" == \"ab\" \{ int(\"abcdefg\".byte_len()) } else \{ 0 } }")
    #[] (exits 7) "literal.vast"
  -- A function has the name too. The parameter names no abstract type.
  let message ← reject "fn String(x: Int) -> Int { x }\nfn f(a: String) -> Int { 7 }\nfn main() -> Int { f(5) }"
    "E_TYPE" "function.vast"
  expect! message.contains "expected an abstract type declaration", message
  let message ← reject s!"fn String(x: Int) -> Int \{ x }\nfn f(a: String) -> Int \{ {pad} 7 }\nfn main() -> Int \{ 7 }"
    "E_TYPE" "looped.vast"
  expect! message.contains "expected an abstract type declaration", message
  -- A file with a macro has the checker of macros and IO, which reserves
  -- the name.
  let message ← reject s!"macro one() -> expr \{ quote \{ 1 } }\nfn String(n: Int) -> Int \{ n + 1 }
fn f(k: String) -> Int \{ {pad} 1 }\nfn main() -> Int \{ one!() }" "E_RESERVED" "macro.vast"
  expect! message.contains "'String' is reserved in a module with macros or IO", message
  -- A variable of that name inside a function binds no name of the module.
  native s!"fn f(a: String) -> Int \{ {pad} let String = 35; String + int(a.byte_len()) }
fn main() -> Int \{ {pad} f(\"abcdefg\") }" #[] (exits 42) "variable.vast"

/-- In a package, a module with the name `String` keeps its paths, an
imported abstract type of the name stays a selector, a dependency with the
name keeps the name, and strings pass between the modules of a package and
between packages. -/
@[test] def a_path_of_the_package_is_no_string : IO Unit := do
  let s ← Scratch.empty "string packages"
  let package := fun (name root dependencies : String) (modules : Array (String × String)) => do
    s.writePackage name root dependencies
    for (file, source) in modules do discard <| s.write s!"{name}/{file}" source
  let builds := fun (name : String) (status : Nat) => do
    let program := s.path / s!"{name} program"
    success (← ((← s.cli).args #["build", "--manifest-path", s!"{name}/Vastitas.toml", "-o", program.toString]).output)
    let result ← ran (← (Command.new program).output)
    expect! result == exits status, s!"{name}: {repr result}"
  let refuses := fun (name code text : String) => do
    let output ← (← s.cli).args #["check", "--manifest-path", s!"{name}/Vastitas.toml"] |>.output
    expect! !output.success, name
    let message ← utf8 output.stderr
    expect! message.contains code && message.contains text, s!"{name}: {message}"
  let module := #[("String.vast", "pub fn make(n: Int) -> Int { n + 40 }\npub fn new() -> Int { 42 }\n")]
  package "called" "mod String;\nfn main() -> Int { String::make(2) }" "" module
  builds "called" 42
  package "valued" "mod String;\nfn main() -> Int { let f = String::make; f(2) }" "" module
  builds "valued" 42
  -- `String::new()` is the empty string of the checker of macros and IO,
  -- which reserves the name.
  package "made" "mod String;\nfn main() -> Int { String::new() }" "" module
  refuses "made" "E_RESERVED" "'String' is reserved in a module with macros or IO"
  package "shared" (s!"mod texts;\nfn count(s: String) -> Int \{ {pad} int(s.byte_len()) }\n" ++
      s!"pub fn main() -> Int \{ {pad} if texts::pick(0) == \"zero\" && texts::pick(1) != \"zero\" \{ " ++
      "count(texts::pick(0)) * 9 + count(texts::pick(1)) } else { 0 } }")
    "" #[("texts.vast", s!"pub fn pick(n: Int) -> String \{ {pad} if n == 0 \{ \"zero\" } else \{ \"いち\" } }\n")]
  builds "shared" 42
  let other := #[("other.vast", "pub abstract type String;\nsubtype Nat <: String;\nsubtype Int <: String;\n")]
  package "selector" "mod other;\nuse other::String;\nfn g(x: String) -> Int { 7 }\nfn main() -> Int { g(300) + 35 }" "" other
  builds "selector" 42
  package "imported" (s!"mod other;\nuse other::String;\nfn g(o: Option<String>) -> Int \{ {pad} 7 }\n" ++
    "fn main() -> Int { 7 }") "" other
  refuses "imported" "E_TYPE" "which has no string type `String`"
  package "literal" s!"mod other;\nuse other::String;\nfn main() -> Int \{ {pad} int(\"abcdefg\".byte_len()) + 35 }" "" other
  builds "literal" 42
  -- A string passes between packages.
  package "library" s!"pub fn made() -> String \{ {pad} \"text\" }\npub fn size(s: String) -> Int \{ {pad} int(s.byte_len()) }" ""
    #[]
  package "app" s!"fn main() -> Int \{ {pad} library::size(library::made()) + 38 }" "library = { path = \"../library\" }" #[]
  builds "app" 42
  -- A dependency with the name: its paths stay, a literal is a string, and
  -- the module has no string type of the name.
  package "String" "pub fn made() -> Int { 42 }" "" #[]
  package "alias" s!"fn main() -> Int \{ {pad} int(\"ab\".byte_len()) + String::made() - 2 }" "String = { path = \"../String\" }"
    #[]
  builds "alias" 42
  package "typed" s!"fn f(s: String) -> Int \{ {pad} 1 }\nfn main() -> Int \{ {pad} String::made() }"
    "String = { path = \"../String\" }" #[]
  refuses "typed" "E_TYPE" "which has no string type `String`"

/-- The kernel reads the type, the literal, the comparisons and the methods
again from the source text. -/
@[test] def a_changed_request_does_not_match_its_source : IO Unit := do
  let source := s!"fn f(a: String, n: Int) -> Int \{ {pad} let c: String = \"a\\nb\"; " ++
    "if a == c && a.is_boundary(n) { int(a.byte_len()) } else { int(c.scalar_len()) } }\nfn main() -> Int { 0 }"
  let request ← request source "changed.vast"
  expect! (← kernel request "check")["ok"] == true
  let named := fun (name : String) => Json.mkObj [("kind", "named"), ("name", name)]
  let function := fun (raw : Place) => (flatModule raw)["functions"][0]
  let literal := fun (raw : Place) => (function raw)["body"]["statements"][2]["value"]
  let condition := fun (raw : Place) => (function raw)["body"]["result"]["condition"]
  let size := fun (raw : Place) => (function raw)["body"]["result"]["then_branch"]["result"]["args"][0]
  expect! (← (function (← Place.of request))["params"][0]["ty"].get) == named "String"
  expect! (← (literal (← Place.of request))["kind"].get) == json% "text"
  expect! (← (literal (← Place.of request))["spelling"].get) == json% "\"a\\nb\""
  expect! (← (condition (← Place.of request))["left"]["op"].get) == json% "=="
  expect! (← (condition (← Place.of request))["right"]["kind"].get) == json% "method"
  expect! (← (condition (← Place.of request))["right"]["name"].get) == json% "is_boundary"
  expect! (← (size (← Place.of request))["name"].get) == json% "byte_len"
  for (label, code, text, edit) in #[
      -- Another request that the checker accepts by itself: the tokens decide.
      ("another literal", "E_FUNCTION_SOURCE", "function token differs from its source",
        fun (raw : Place) => (literal raw)["spelling"].set (json% "\"a\\tb\"")),
      ("a longer literal", "E_FUNCTION_SOURCE", "function token differs from its source",
        fun (raw : Place) => (literal raw)["spelling"].set (json% "\"a\\nbc\"")),
      -- The same string with another spelling is another text.
      ("a line break for its escape", "E_FUNCTION_SOURCE", "function token differs from its source",
        fun (raw : Place) => (literal raw)["spelling"].set (json% "\"a\nb\"")),
      ("another method", "E_FUNCTION_SOURCE", "function token differs from its source",
        fun (raw : Place) => (size raw)["name"].set (json% "scalar_len")),
      ("another comparison", "E_FUNCTION_SOURCE", "function token differs from its source",
        fun (raw : Place) => (condition raw)["left"]["op"].set (json% "!=")),
      -- A request that the reader or the checker refuses before the tokens.
      ("a spelling without its quotes", "E_FUNCTION_SOURCE", "a string literal begins with a quote",
        fun (raw : Place) => (literal raw)["spelling"].set (json% "a")),
      ("an empty spelling", "E_FUNCTION_SOURCE", "a string literal begins with a quote",
        fun (raw : Place) => (literal raw)["spelling"].set (json% "")),
      ("an unknown escape", "E_LEX", "unknown string escape",
        fun (raw : Place) => (literal raw)["spelling"].set (json% "\"a\\qb\"")),
      ("an escape without its letter", "E_LEX", "unterminated escape",
        fun (raw : Place) => (literal raw)["spelling"].set (json% "\"a\\\"")),
      ("a number for the spelling", "E_PROTOCOL", "",
        fun (raw : Place) => (literal raw)["spelling"].set (json% 7)),
      ("a literal without its spelling", "E_PROTOCOL", "",
        fun (raw : Place) => do
          (literal raw).set (Json.mkObj [("kind", "text"), ("span", ← (literal raw)["span"].get)])),
      ("a number for the literal", "E_TYPE", "expected String, found Int",
        fun (raw : Place) => do
          (literal raw).set (Json.mkObj [("kind", "integer"), ("value", "3"), ("span", ← (literal raw)["span"].get)])),
      ("the method of a vector", "E_TYPE", "`len` reads a vector; the value has the type `String`",
        fun (raw : Place) => (size raw)["name"].set (json% "len")),
      ("a method that is none", "E_PROTOCOL", "unknown method of a vector or a string",
        fun (raw : Place) => (size raw)["name"].set (json% "nope")),
      ("a test of an offset without the offset", "E_PROTOCOL", "unknown method of a vector or a string",
        fun (raw : Place) => (condition raw)["right"]["args"].set (.arr #[])),
      ("a count of one argument", "E_PROTOCOL", "unknown method of a vector or a string",
        fun (raw : Place) => (condition raw)["right"]["name"].set (json% "byte_len")),
      ("an order", "E_OPERATOR", "a value of type String has `==` and `!=` with a value of type String only",
        fun (raw : Place) => (condition raw)["left"]["op"].set (json% "<")),
      ("a sum", "E_OPERATOR", "a value of type String has `==` and `!=` with a value of type String only",
        fun (raw : Place) => (condition raw)["left"]["op"].set (json% "+")),
      ("a number for a string", "E_TYPE", "expected Int, found String",
        fun (raw : Place) => (function raw)["params"][0]["ty"].set (named "Int")),
      ("an IO error for a string", "E_TYPE", "expected IOError, found String",
        fun (raw : Place) => (function raw)["params"][0]["ty"].set (named "IOError")),
      ("another annotation", "E_TYPE", "expected Int, found String",
        fun (raw : Place) => (function raw)["body"]["statements"][2]["annotation"].set (named "Int")),
      ("a string for the offset", "E_TYPE",
        "the byte offset of a string is a `Nat` or an `Int`; the value has the type `String`",
        fun (raw : Place) => (function raw)["params"][1]["ty"].set (named "String")),
      ("an unknown type", "E_PROTOCOL", "",
        fun (raw : Place) => (function raw)["params"][0]["ty"].set (named "Str"))] do
    let raw ← Place.of request
    edit raw
    let response ← kernel (← raw.get) "check"
    expect! response["ok"] == false, s!"{label}: {response.compress}"
    expect! response["diagnostics"][0]["code"] == code, s!"{label}: {response.compress}"
    expect! response.compress.contains text, s!"{label}: {response.compress}"

/-- A function that the ordinary checker reads keeps a declared name. Where
the module declares the abstract type `String`, the kernel refuses the request
that reads the parameter of such a function as the string type. The test has
this direction alone: a request that leaves a function without a form of the
ordinary grammar alone to the checker of macros and IO gets the string type
of that checker, whatever the module declares. -/
@[test] def the_request_does_not_choose_the_reading_of_a_name : IO Unit := do
  let source := "abstract type String;\nsubtype Nat <: String;\nsubtype Int <: String;\n" ++
    "fn classify(x: String) -> Int { 7 }\nfn main() -> Int { classify(200) }"
  let selector ← request source "selector.vast"
  expect! (← kernel selector "check")["ok"] == true
  let raw ← Place.of selector
  let module := flatModule raw
  let method ← module["methods"][0].get
  let function := match method with
    | .obj fields => Json.obj ((fields.erase "requires").insert "public" true)
    | other => other
  let main ← module["functions"][0].get
  module["functions"].set (.arr #[function, main])
  module["methods"].set (.arr #[])
  module["generics"].set (.arr #[])
  let response ← kernel (← raw.get) "check"
  expect! response["ok"] == false, response.compress
  expect! response["diagnostics"][0]["code"] == "E_TYPE", response.compress
  expect! response.compress.contains "which has no string type `String`", response.compress
  -- No abstract type has the name: a selector `String` names nothing.
  let methods ← request "fn f(x: Int) -> Int { 1 }\nfn f(x: Nat) -> Int { 2 }\nfn main() -> Int { f(3) }" "methods.vast"
  expect! (← kernel methods "check")["ok"] == true
  let raw ← Place.of methods
  (flatModule raw)["methods"][0]["params"][0]["ty"].set (Json.mkObj [("kind", "named"), ("name", "String")])
  let response ← kernel (← raw.get) "check"
  expect! response["ok"] == false, response.compress
  expect! response["diagnostics"][0]["code"] == "E_NAME", response.compress

/-- `String::new` is the empty string of the checker of macros and IO,
whatever the module declares, and the driver gives every function with the
path to that checker. The ordinary checker reads the path in no module: the
kernel refuses a request that gives it such a function. So a package with a
dependency under the name `String` and a function `new` has one reading. -/
@[test] def the_ordinary_checker_reads_no_path_of_the_other_checker : IO Unit := do
  let s ← Scratch.empty "string paths"
  s.writePackage "made" s!"pub fn new() -> String \{ {pad} \"not empty\" }" ""
  let main := fun (alias : String) => s!"fn main() -> Int \{ int({alias}::new().byte_len()) }"
  let runs := fun (alias : String) (status : Nat) => do
    s.writePackage "app" (main alias) s!"{alias} = \{ path = \"../made\" }"
    let program := s.path / s!"{alias} program"
    success (← ((← s.cli).args #["build", "--manifest-path", "app/Vastitas.toml", "-o", program.toString]).output)
    let result ← ran (← (Command.new program).output)
    expect! result == exits status, s!"{alias}: {repr result}"
    s.captured "app/Vastitas.toml" currentProtocol
  -- Under the name `String` the path is the empty string, and under another
  -- name of the same size it is the function of the dependency.
  let driver ← runs "String" 0
  let other ← runs "Strinq" 9
  expect! (← kernel driver "check")["ok"] == true
  expect! (← kernel other "check")["ok"] == true
  -- The request of the other name with the name `String`: the source is that
  -- of the first program, and the ordinary checker has its function `main`.
  let changed ← IO.ofExcept (Json.parse (other.compress.replace "Strinq" "String"))
  expect! changed.compress.contains (main "String"), changed.compress
  expect! !driver.compress.contains "Strinq" && changed != driver
  let response ← kernel changed "check"
  expect! response["ok"] == false, response.compress
  expect! response["diagnostics"][0]["code"] == "E_UNSUPPORTED", response.compress
  expect! response.compress.contains "`String::new` makes a string in a function with macros or IO alone",
    response.compress
  -- A function as a value is the same path.
  s.writePackage "counted" "pub fn new() -> Int { 41 }" ""
  s.writePackage "app" "fn main() -> Int { let f = Strinq::new; f() }" "Strinq = { path = \"../counted\" }"
  let value ← s.captured "app/Vastitas.toml" currentProtocol
  expect! (← kernel value "check")["ok"] == true
  let response ← kernel (← IO.ofExcept (Json.parse (value.compress.replace "Strinq" "String"))) "check"
  expect! response["ok"] == false, response.compress
  expect! response["diagnostics"][0]["code"] == "E_UNSUPPORTED", response.compress

/-- A literal has no limit of its own. The limit of a source file bounds it
in `check`, and the limit of the LLVM text bounds the literals of a module in
a build: the text has each byte of a literal twice, with three bytes for
each. Literals of growing sizes, each with its quotes, its escapes and
scalars of more than one byte, build and run under one deadline. So does one
literal of 2,700,000 bytes, and one of 2,800,000 bytes passes `check` and has
no build (`E_LIMIT`) under the same deadline. -/
@[test] def literals_of_growing_sizes_build_under_one_deadline : IO Unit := do
  for repeats in [64, 1024, 16384] do
    -- Fourteen bytes and eight scalars for each repeat.
    let literal := "\"" ++ "ab\\n\\\"あいう\\0".times repeats ++ "\""
    let source := s!"fn size(s: String) -> Int \{ {pad} int(s.byte_len()) * 2 - int(s.scalar_len()) * 3 }
fn main() -> Int \{ {pad} if {literal} == {literal} && size({literal}) == {4 * repeats} \{ 42 } else \{ 0 } }"
    let s ← Scratch.empty "string sizes"
    let program := s.path / "program"
    let build := ((← cli).arg "build").args #[(← s.write "sizes.vast" source).toString, "-o", program.toString]
    success (← build.output (seconds := some 120))
    expect! (← ran (← (Command.new program).output (seconds := some 60))) == exits 42, s!"{repeats} repeats"
  -- Through the limit of the LLVM text, 16,777,216 bytes for a module.
  let one := fun (bytes : Nat) =>
    s!"fn main() -> Int \{ {pad} if int(\"{"a".times bytes}\".byte_len()) == {bytes} \{ 42 } else \{ 0 } }"
  let s ← Scratch.empty "string limit"
  let program := s.path / "program"
  let within ← s.write "within.vast" (one 2700000)
  success (← (((← cli).arg "build").args #[within.toString, "-o", program.toString]).output (seconds := some 120))
  expect! (← ran (← (Command.new program).output (seconds := some 60))) == exits 42
  let beyond ← s.write "beyond.vast" (one 2800000)
  success (← (((← cli).arg "check").arg beyond.toString).output (seconds := some 120))
  let refused ← (((← cli).arg "build").args #[beyond.toString, "-o", (s.path / "none").toString]).output
    (seconds := some 120)
  expect! !refused.success
  let message ← utf8 refused.stderr
  expect! message.contains "E_LIMIT: LLVM build limit exceeded: at most 16777216 bytes of boxed LLVM", message
  expect! !(← (s.path / "none").pathExists)

end Vastitas.Test.Strings
