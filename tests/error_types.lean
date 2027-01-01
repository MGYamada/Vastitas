import tests.common

/-! Error types of one number of the pure language at the public commands:
the kinds of an IO error with their constants and their equality, the type
`UTF8Error`, refused programs, the checker that reads each function, values
that pass between the two checkers and changed requests. The Lean regression
`VastitasPublicTest.ErrorCodeRegression` changes the Core terms. -/
namespace Vastitas.Test.ErrorTypes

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

/-- The kinds of an IO error, in the order of their tags. -/
private def kinds : Array String :=
  #["NotFound", "PermissionDenied", "ConnectionRefused", "ConnectionReset",
    "HostUnreachable", "NetworkUnreachable", "ConnectionAborted", "NotConnected",
    "AddrInUse", "AddrNotAvailable", "NetworkDown", "BrokenPipe",
    "AlreadyExists", "WouldBlock", "NotADirectory", "IsADirectory",
    "DirectoryNotEmpty", "ReadOnlyFilesystem", "StaleNetworkFileHandle", "InvalidInput",
    "InvalidData", "TimedOut", "WriteZero", "StorageFull",
    "NotSeekable", "QuotaExceeded", "FileTooLarge", "ResourceBusy",
    "ExecutableFileBusy", "Deadlock", "CrossesDevices", "TooManyLinks",
    "InvalidFilename", "ArgumentListTooLong", "Interrupted", "Unsupported",
    "UnexpectedEof", "OutOfMemory", "Other"]

/-- Builds `source` with the libraries of IO and of text and runs the program. -/
private def withLibraries (source : String) (expected : Run) (filename : String)
    (place : String := by exact here%) : IO Unit := do
  let s ← Scratch.empty "error types"
  let file ← s.write filename source
  let program := s.path / "program"
  let build := ((← cli).arg "build").args #[file.toString, "--dep", s!"monad={(← root) / "monad"}",
    "--dep", s!"std={(← root) / "stdlib"}", "-o", program.toString]
  success (← build.output) place
  let result ← ran (← (Command.new program).output) place
  unless result == expected do Harness.fail place s!"{repr result}, not {repr expected}: {source}"

@[test] def a_kind_has_constants_and_an_equality : IO Unit := do
  native (looped "
fn same(a: ErrorKind, b: ErrorKind) -> Int { LOOP if a == b { 1 } else { 0 } }
fn pick(n: Int) -> ErrorKind { LOOP if n == 0 { ErrorKind::NotFound } else { ErrorKind::Other } }
fn main() -> Int {
    LOOP
    let k: ErrorKind = ErrorKind::NotFound;
    let a = same(k, ErrorKind::NotFound) * 30;
    let b = same(k, ErrorKind::Other);
    let c = if k != ErrorKind::TimedOut { 5 } else { 0 };
    let d = if pick(0) == k { 4 } else { 0 };
    let e = if pick(1) != k { 3 } else { 0 };
    a + b + c + d + e
}") #[] (exits 42) "kinds.vast"
  -- Each of the 39 names is a constant, equal to itself and to no other.
  expect! kinds.size == 39
  let equal := kinds.map fun name => s!"if ErrorKind::{name} == ErrorKind::{name} \{ n = n + 1; }"
  let other := (kinds.zip (kinds.extract 1 kinds.size)).map fun (a, b) =>
    s!"if ErrorKind::{a} != ErrorKind::{b} \{ n = n + 1; }"
  native s!"fn main() -> Int \{ {pad} let mut n = 0; {" ".intercalate (equal ++ other).toList} n }" #[]
    (exits 77) "names.vast"

/-- An error type of one number has no literal, no conversion, no order and
no arithmetic. A kind has `==` and `!=` with a kind, and a `UTF8Error` has no
operator. -/
@[test] def an_error_type_is_no_number : IO Unit := do
  let operators := "a value of type ErrorKind has `==` and `!=` with a value of type ErrorKind only"
  for (parameters, result, body, code, text) in #[
      ("", "Int", "let k: ErrorKind = 3; 0", "E_TYPE", "expected ErrorKind, found Int"),
      ("", "Int", "let u: UTF8Error = 0; 0", "E_TYPE", "expected UTF8Error, found Int"),
      ("k: ErrorKind", "Int", "let n: Nat = k; 0", "E_TYPE", "expected Nat, found ErrorKind"),
      ("k: ErrorKind", "Int", "int(k)", "E_TYPE", "expected Nat, found ErrorKind"),
      ("u: UTF8Error", "Int", "int(u)", "E_TYPE", "expected Nat, found UTF8Error"),
      ("k: ErrorKind", "Bool", "k == 0", "E_TYPE", "expected ErrorKind, found Int"),
      ("k: ErrorKind", "Bool", "k < ErrorKind::Other", "E_OPERATOR", operators),
      ("k: ErrorKind", "Bool", "k >= ErrorKind::Other", "E_OPERATOR", operators),
      ("k: ErrorKind", "ErrorKind", "k + k", "E_OPERATOR", operators),
      ("k: ErrorKind", "Int", "-k", "E_TYPE", "expected Int, found ErrorKind"),
      ("k: ErrorKind", "Bool", "!k", "E_TYPE", "expected Bool, found ErrorKind"),
      ("k: ErrorKind", "Int", "if k { 1 } else { 0 }", "E_TYPE", "expected Bool, found ErrorKind"),
      ("a: UTF8Error, b: UTF8Error", "Bool", "a == b", "E_OPERATOR", "a value of type UTF8Error has no operator"),
      ("a: ErrorKind, b: UTF8Error", "Bool", "a == b", "E_TYPE", "expected ErrorKind, found UTF8Error"),
      ("", "Int", "let u: UTF8Error = ErrorKind::NotFound; 0", "E_TYPE", "expected UTF8Error, found ErrorKind"),
      -- The names of the kinds are those of the list, in their spelling.
      ("", "Int", "let k = ErrorKind::Nope; 0", "E_NAME", "`ErrorKind::Nope` is no kind of an IO error"),
      ("", "Int", "let k = ErrorKind::notfound; 0", "E_NAME", "`ErrorKind::notfound` is no kind of an IO error"),
      -- A `match` reads no kind.
      ("k: ErrorKind", "Int", "match k { ErrorKind::NotFound => 1, _ => 0 }", "E_UNSUPPORTED",
        "this `match` has no pattern for a kind of an IO error; compare the value with `==`"),
      ("k: Option<ErrorKind>", "Int", "match k { Some(ErrorKind::NotFound) => 1, _ => 0 }", "E_UNSUPPORTED",
        "this `match` has no pattern for a kind of an IO error"),
      -- The checker of macros and IO reads the name of a kind alone as that
      -- kind, so the name binds no kind here.
      ("k: Option<ErrorKind>", "Int", "match k { Some(NotFound) => 1, _ => 0 }", "E_MATCH",
        "`NotFound` would bind every kind of an IO error here, and this `match` has no pattern for a kind; " ++
        "compare the value with `==`, as in `kind == ErrorKind::NotFound`"),
      ("r: Result<Int, ErrorKind>", "Int", "match r { Err(Other) => 1, _ => 0 }", "E_MATCH",
        "`Other` would bind every kind of an IO error here"),
      ("r: Result<ErrorKind, Int>", "Int", "match r { Ok(TimedOut) => 1, _ => 0 }", "E_MATCH",
        "`TimedOut` would bind every kind of an IO error here"),
      ("k: ErrorKind", "Int", "match k { other => 1 }", "E_TYPE",
        "`match` reads a `Bool`, an `Option`, a `Result` or an `IOError`; the value has the type `ErrorKind`")] do
    let message ← reject (unit parameters result body) code "refused.vast"
    expect! message.contains text, s!"{body}: {message}"

/-- An error type of one number is the payload of an option and a part of a
result. It is no item of a vector, no element of a pair and no part of a
function type. -/
@[test] def an_error_type_stands_in_an_option_and_in_a_result : IO Unit := do
  native (looped "
fn keep(k: ErrorKind) -> Option<ErrorKind> { LOOP if k == ErrorKind::Other { None } else { Some(k) } }
fn fail(n: Int) -> Result<Int, ErrorKind> { LOOP if n < 0 { Err(ErrorKind::InvalidInput) } else { Ok(n) } }
fn found(r: Result<ErrorKind, Int>) -> Int { LOOP match r { Ok(k) => if k == ErrorKind::TimedOut { 2 } else { 100 }, Err(e) => e } }
fn deep(r: Result<Option<UTF8Error>, ErrorKind>) -> Int {
    LOOP
    match r { Ok(Some(u)) => 100, Ok(None) => 1, Err(k) => if k == ErrorKind::Interrupted { 4 } else { 100 } }
}
fn main() -> Int {
    LOOP
    let first = match keep(ErrorKind::BrokenPipe) { Some(k) => if k == ErrorKind::BrokenPipe { 20 } else { 100 }, None => 100 };
    let second = match keep(ErrorKind::Other) { Some(k) => 100, None => 3 };
    let third = match fail(0 - 1) { Ok(n) => 100, Err(k) => if k == ErrorKind::InvalidInput { 5 } else { 100 } };
    let fourth = match fail(7) { Ok(n) => n, Err(k) => 100 };
    first + second + third + fourth + found(Ok(ErrorKind::TimedOut)) + deep(Err(ErrorKind::Interrupted)) + deep(Ok(None))
}") #[] (exits 42) "held.vast"
  -- 20 + 3 + 5 + 7 + 2 + 4 + 1.
  for (parameters, code, text) in #[
      ("xs: Vec<ErrorKind>", "E_UNSUPPORTED", "type `Vec` is not supported"),
      ("p: Pair<ErrorKind>", "E_TYPE", "Pair elements must be Nat or Int"),
      ("p: Pair<UTF8Error>", "E_TYPE", "Pair elements must be Nat or Int"),
      ("g: Fn<ErrorKind, Int>", "E_TYPE", "parameter 1 is `ErrorKind`"),
      ("g: Fn<Int, UTF8Error>", "E_TYPE", "Fn signatures support scalars")] do
    let message ← reject (unit parameters "Int" "1") code "place.vast"
    expect! message.contains text, message
  for (body, text) in #[("let v = [k]; 0", "expected Int, found ErrorKind"),
      ("let p = pair(k, k); 0", "pair operands must independently infer the same Nat or Int type")] do
    let message ← reject (unit "k: ErrorKind" "Int" body) "E_TYPE" "built.vast"
    expect! message.contains text, message
  -- A name of a type is no reserved word.
  native s!"fn f(a: Int) -> Int \{ {pad} let ErrorKind = 35; let UTF8Error = 0; ErrorKind + UTF8Error + a }
fn main() -> Int \{ f(7) }" #[] (exits 42) "name.vast"

/-- A function without a form of the ordinary grammar alone stays with the
checker of macros and IO, and a function with a loop goes to the ordinary
checker. Both read the types, the constants and the equality, and a
parameter of the type `IOError`. A `match` with the kinds as patterns belongs
to the checker of macros and IO alone. -/
@[test] def a_function_without_a_loop_keeps_its_checker : IO Unit := do
  let source := fun (loop : String) => s!"
fn missing(k: ErrorKind) -> Bool \{ {loop} k == ErrorKind::NotFound }
fn main() -> Int \{ if missing(ErrorKind::NotFound) && !missing(ErrorKind::Other) \{ 42 } else \{ 0 } }"
  native (source "") #[] (exits 42) "kept.vast"
  native (source pad) #[] (exits 42) "moved.vast"
  let matched := fun (loop : String) => s!"
fn missing(k: ErrorKind) -> Bool \{ {loop} match k \{ ErrorKind::NotFound => true, _ => false } }
fn main() -> Int \{ if missing(ErrorKind::NotFound) && !missing(ErrorKind::Other) \{ 42 } else \{ 0 } }"
  native (matched "") #[] (exits 42) "pattern.vast"
  let message ← reject (matched pad) "E_UNSUPPORTED" "both.vast"
  expect! message.contains "this `match` has no pattern for a kind of an IO error", message
  -- The name of a kind alone is that kind for the checker of macros and IO.
  -- The ordinary checker refuses it, and another name binds the kind in both.
  let named := fun (loop pattern value : String) => s!"
fn missing(k: Option<ErrorKind>) -> Bool \{ {loop} match k \{ Some({pattern}) => {value}, _ => false } }
fn main() -> Int \{
    if missing(Some(ErrorKind::NotFound)) && !missing(Some(ErrorKind::Other)) && !missing(None) \{ 42 } else \{ 0 }
}"
  native (named "" "NotFound" "true") #[] (exits 42) "name.vast"
  let message ← reject (named pad "NotFound" "true") "E_MATCH" "bound.vast"
  expect! message.contains "`NotFound` would bind every kind of an IO error here", message
  native (named "" "kind" "kind == ErrorKind::NotFound") #[] (exits 42) "binding.vast"
  native (named pad "kind" "kind == ErrorKind::NotFound") #[] (exits 42) "bindings.vast"
  let whole := fun (loop : String) => s!"
fn kind(e: IOError) -> ErrorKind \{ {loop} ErrorKind::Other }
fn main() -> Int \{ if kind(IOError::UnexpectedEOF) == ErrorKind::Other \{ 42 } else \{ 0 } }"
  native (whole "") #[] (exits 42) "whole.vast"
  native (whole pad) #[] (exits 42) "sum.vast"
  -- A file with one of the types declares each function once.
  let message ← reject "fn f(x: ErrorKind) -> Int { 1 }\nfn f(x: Int) -> Int { 2 }\nfn main() -> Int { 0 }" "E_DUPLICATE"
    "methods.vast"
  expect! message.contains "duplicate definition 'f'", message

/-- A kind is one object for both routes of compilation, with one tag for
each name: a function of the checker of macros and IO compares each kind that
a function of the ordinary checker makes with its own constant, and the
ordinary function does the same with each kind that it is given. -/
@[test] def kinds_pass_between_the_two_checkers : IO Unit := do
  let made := kinds.zipIdx.map fun (name, i) => s!"if n == {i} \{ ErrorKind::{name} }"
  let read := kinds.zipIdx.map fun (name, i) => s!"if k == ErrorKind::{name} \{ {i} }"
  let there := kinds.zipIdx.map fun (name, i) => s!"if made({i}) == ErrorKind::{name} \{ 1 } else \{ 0 }"
  let back := kinds.zipIdx.map fun (name, i) => s!"if read(ErrorKind::{name}) == {i} \{ 1 } else \{ 0 }"
  let source := s!"
fn made(n: Int) -> ErrorKind \{ {pad} {" else ".intercalate made.toList} else \{ ErrorKind::Other } }
fn read(k: ErrorKind) -> Int \{ {pad} {" else ".intercalate read.toList} else \{ 0 - 1 } }
fn wrap(k: ErrorKind) -> Result<Option<ErrorKind>, ErrorKind> \{ {pad} if k == ErrorKind::Other \{ Err(k) } else \{ Ok(Some(k)) } }
fn main() -> Int \{
    let there = {" + ".intercalate there.toList};
    let back = {" + ".intercalate back.toList};
    let inner = match wrap(ErrorKind::WriteZero) \{ Ok(Some(k)) => if k == ErrorKind::WriteZero \{ 1 } else \{ 0 }, Ok(None) => 0, Err(k) => 0 };
    let outer = match wrap(ErrorKind::Other) \{ Ok(_) => 0, Err(k) => if k == ErrorKind::Other \{ 1 } else \{ 0 } };
    there + back + inner + outer
}"
  -- 39 + 39 + 1 + 1.
  native source #[] (exits 80) "crossing.vast"

/-- The kind that the library of IO reads from an error of the system and a
`UTF8Error` that the library of text makes pass to a function of the ordinary
checker and back. The import of `ErrorKind` from the library takes no name
from the ordinary checker. -/
@[test] def values_of_the_libraries_pass_to_the_ordinary_checker : IO Unit := do
  prepareStdlibPackage
  withLibraries (looped "
use monad::io::ErrorKind;
use monad::io::println;
use monad::error::exit_status;
use std::utf8::from_bytes;
fn missing(k: ErrorKind) -> Bool { LOOP k == ErrorKind::NotFound }
fn pick(n: Int) -> ErrorKind { LOOP if n == 0 { ErrorKind::UnexpectedEof } else { ErrorKind::Other } }
fn keep(u: UTF8Error) -> UTF8Error { LOOP u }
fn held(r: Result<Int, UTF8Error>) -> Option<UTF8Error> { LOOP match r { Ok(v) => None, Err(u) => Some(u) } }
fn run(out: &mut StdOut) -> Result<Int, IOError> !{io.stdout(out)} {
    let io = IOError::from_raw_os_error(2);
    let first = missing(io.kind());
    let second = missing(ErrorKind::Other);
    let eof = IOError::UnexpectedEOF;
    let third = eof.kind() == pick(0);
    let fourth = match pick(1) { ErrorKind::Other => true, _ => false };
    let fifth = match from_bytes(&[97, 98, 255]) { Ok(_) => 100, Err(e) => int(keep(e).offset) };
    let sixth = match from_bytes(&[255]) {
        Ok(_) => 100,
        Err(e) => match held(Err(e)) { Some(u) => int(u.offset), None => 100 }
    };
    println!(\"{first} {second} {third} {fourth} {fifth} {sixth}\");
    Ok(0)
}
fn main() -> StdIO<Int> { bind(StdIO::from_fn(run), exit_status) }")
    { status := 0, stdout := "true false true true 2 0\n" } "libraries.vast"

/-- The runtime gives an error of the system the tag of its kind, and the
ordinary checker gives a constant the tag of its name. An ordinary function
finds the name of the kind of each error with a code that macOS and Linux
share, so the names have the numbers of the runtime and not only one order
for both checkers. An error of the system without a name of the list has a
kind that equals no constant. -/
@[test] def the_constants_have_the_tags_of_the_runtime : IO Unit := do
  prepareStdlibPackage
  let read := kinds.zipIdx.map fun (name, i) => s!"if k == ErrorKind::{name} \{ {i} }"
  -- The code of the system and the tag of its kind, or -1 for a kind without a name.
  let codes : Array (Nat × Int) := #[(2, 0), (1, 1), (13, 1), (32, 11), (17, 12), (20, 14), (21, 15), (30, 17),
    (22, 19), (28, 23), (29, 24), (27, 26), (16, 27), (26, 28), (18, 30), (31, 31), (7, 33), (4, 34), (12, 37),
    (23, -1), (24, -1), (5, -1), (9999, -1)]
  let lines := codes.map fun (code, _) => s!"    println!(\"\{}\", tag(IOError::from_raw_os_error({code}).kind()));"
  withLibraries s!"
use monad::io::println;
use monad::error::exit_status;
fn tag(k: ErrorKind) -> Int \{ {pad} {" else ".intercalate read.toList} else \{ 0 - 1 } }
fn run(out: &mut StdOut) -> Result<Int, IOError> !\{io.stdout(out)} \{
{"\n".intercalate lines.toList}
    let eof = IOError::UnexpectedEOF;
    println!(\"\{}\", tag(eof.kind()));
    Ok(0)
}
fn main() -> StdIO<Int> \{ bind(StdIO::from_fn(run), exit_status) }"
    { status := 0, stdout := "\n".intercalate ((codes.map fun (_, tag) => toString tag).toList ++ ["36"]) ++ "\n" }
    "runtime.vast"

/-- A constant is a `Nat` of the exact runtime and the equality is the
equality of two of them: the steps of the type add no call. -/
@[test] def the_text_has_no_call_for_the_steps_of_an_error_type : IO Unit := do
  let s ← Scratch.empty "error type preview"
  let file ← s.write "preview.vast" (looped "
fn same(a: ErrorKind, b: ErrorKind) -> Bool { LOOP a == b }
fn main() -> Int { LOOP if same(ErrorKind::Other, ErrorKind::PermissionDenied) { 1 } else { 0 } }")
  let output ← ((← cli).args #["check", file.toString, "--llvm-preview", "--target-triple", "aarch64-apple-darwin",
    "--data-layout", "e-m:o-i64:64-n32:64-S128"]).output
  success output
  let text ← utf8 output.stdout
  for part in #["declare ptr @vastitas_nat_decimal_v1(ptr)", "declare i32 @vastitas_nat_eq_v1(ptr, ptr)",
      " = call i32 @vastitas_nat_eq_v1(ptr %", "c\"38\\00\"", "c\"1\\00\""] do
    expect! text.contains part, part
  for part in #["ErrorKind", "encode", "decode", "nat_to_int"] do
    expect! !text.contains part, part

/-- No stream shows a value of an error type of one number. -/
@[test] def a_stream_shows_no_error_type : IO Unit := do
  let s ← Scratch.empty "error type stream"
  s.writePackage "library" (looped "pub fn made() -> ErrorKind { LOOP ErrorKind::Other }") ""
  for (call, program) in #[
      ("show_or_exit", "fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let y = log.show_or_exit(library::made()); 0 }"),
      ("write_line_or_exit",
        "fn(out: &mut StdOut) -> Int !{io.stdout(out)} { out.write_line_or_exit(library::made()); 0 }")] do
    s.writePackage "app" s!"fn main() -> StdIO<Int> \{ StdIO::from_fn({program}) }" "library = { path = \"../library\" }"
    let output ← (← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml"] |>.output
    expect! !output.success, call
    let message ← utf8 output.stderr
    expect! message.contains "E_TYPE" &&
      message.contains s!"`{call}` cannot display a value of type ErrorKind", message

/-- The two names are not reserved for the ordinary checker. A module whose
declaration has one of them has that declaration under the name, no error
type of the name and no constant `ErrorKind::Name` in a function that the
ordinary checker reads. So a program that declares an abstract type
`ErrorKind` keeps its meaning: the parameter `x: ErrorKind` selects the
methods of the abstract type. The checker of macros and IO reads both names
by their text. -/
@[test] def a_declared_name_is_no_error_type : IO Unit := do
  let hierarchy := "abstract type ErrorKind;\nsubtype Nat <: ErrorKind;\nsubtype Int <: ErrorKind;\n"
  native (hierarchy ++ "fn classify(x: ErrorKind) -> Int { if x < 1000 { 7 } else { 9 } }\nfn main() -> Int { classify(300) + 35 }")
    #[] (exits 42) "abstract.vast"
  -- The module has no error type of that name in an annotation, a result, a
  -- payload or a part of a result, with a loop or without one, in a function
  -- or in a method.
  let none := "which has no error type `ErrorKind`"
  for function in ["fn g() -> Int { let y: Option<ErrorKind> = None; 7 }",
      s!"fn g() -> Int \{ {pad} let y: Option<ErrorKind> = None; 7 }",
      "fn g(o: Option<ErrorKind>) -> Int { 7 }", "fn g(r: Result<Int, ErrorKind>) -> Int { 7 }",
      "fn g(r: Result<Option<ErrorKind>, Int>) -> Int { 7 }",
      "fn g(x) domain((Nat));\nfn g(x: Nat) -> Int { let y: Option<ErrorKind> = None; 7 }"] do
    let message ← reject (hierarchy ++ function ++ "\nfn main() -> Int { 7 }") "E_TYPE" "taken.vast"
    expect! message.contains none, message
  let other := "abstract type UTF8Error;\nsubtype Nat <: UTF8Error;\n"
  let message ← reject (other ++ s!"fn g(r: Result<Int, UTF8Error>) -> Int \{ {pad} 7 }\nfn main() -> Int \{ 7 }") "E_TYPE"
    "text.vast"
  expect! message.contains "which has no error type `UTF8Error`", message
  -- The module has no constant of a kind either: the path names nothing.
  for function in ["fn g() -> Int { let k = ErrorKind::NotFound; 7 }",
      s!"fn g() -> Int \{ {pad} let k = ErrorKind::NotFound; 7 }"] do
    discard <| reject (hierarchy ++ function ++ "\nfn main() -> Int { 7 }") "E_NAME" "constant.vast"
  -- A function has the name too. The parameter names no abstract type, and a
  -- constant names no kind.
  let message ← reject "fn ErrorKind(x: Int) -> Int { x }\nfn f(a: ErrorKind) -> Int { 7 }\nfn main() -> Int { f(5) }"
    "E_TYPE" "function.vast"
  expect! message.contains "expected an abstract type declaration", message
  discard <| reject s!"fn ErrorKind(n: Int) -> Int \{ n }\nfn g() -> Int \{ {pad} let k = ErrorKind::NotFound; 7 }
fn main() -> Int \{ {pad} g() }" "E_NAME" "path.vast"
  -- The same in a file with a macro: the function with the loop is in the
  -- proposal, and the error is the one of the name and not one of the loop.
  let message ← reject s!"macro one() -> expr \{ quote \{ 1 } }\nfn ErrorKind(n: Int) -> Int \{ n + 1 }
fn f(k: ErrorKind) -> Int \{ {pad} 1 }\nfn main() -> Int \{ one!() }" "E_TYPE" "macro.vast"
  expect! message.contains "which has no error type `ErrorKind`", message
  -- A variable of that name inside a function binds no name of the module,
  -- and a path from it names nothing.
  native s!"fn f(a: ErrorKind) -> Int \{ {pad} let ErrorKind = 35; if a == a \{ ErrorKind + 7 } else \{ 0 } }
fn main() -> Int \{ {pad} f(ErrorKind::Other) }" #[] (exits 42) "variable.vast"
  discard <| reject s!"fn main() -> Int \{ {pad} let ErrorKind = 3; let k = ErrorKind::NotFound; 0 }" "E_NAME" "bound.vast"

/-- In a package, a module with the name `ErrorKind` keeps its paths, an
imported abstract type of the name stays a selector, and a file with macros
or IO that imports that abstract type has no error type of the name. Kinds
pass between the modules of a package. -/
@[test] def a_path_of_the_package_is_no_kind : IO Unit := do
  let s ← Scratch.empty "error type packages"
  let package := fun (name root : String) (modules : Array (String × String)) => do
    s.writePackage name root ""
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
  let module := #[("ErrorKind.vast", "pub fn NotFound() -> Int { 42 }\n")]
  package "called" "mod ErrorKind;\nfn main() -> Int { ErrorKind::NotFound() }" module
  builds "called" 42
  package "valued" "mod ErrorKind;\nfn main() -> Int { let f = ErrorKind::NotFound; f() }" module
  builds "valued" 42
  package "absent" "mod ErrorKind;\nfn main() -> Int { let k = ErrorKind::Other; 0 }" module
  refuses "absent" "E_NAME" "undefined name 'Other' in this module"
  package "shared" ("mod kinds;\nfn same(a: ErrorKind, b: ErrorKind) -> Bool { a == b }\n" ++
      "pub fn main() -> Int { if same(kinds::pick(0), ErrorKind::NotFound) { 42 } else { 0 } }")
    #[("kinds.vast", "pub fn pick(n: Int) -> ErrorKind { if n == 0 { ErrorKind::NotFound } else { ErrorKind::Other } }\n")]
  builds "shared" 42
  let other := #[("other.vast", "pub abstract type ErrorKind;\nsubtype Nat <: ErrorKind;\nsubtype Int <: ErrorKind;\n")]
  package "selector" "mod other;\nuse other::ErrorKind;\nfn g(x: ErrorKind) -> Int { 7 }\nfn main() -> Int { g(300) + 35 }" other
  builds "selector" 42
  package "imported" (s!"mod other;\nuse other::ErrorKind;\nfn g(o: Option<ErrorKind>) -> Int \{ {pad} 7 }\n" ++
    "fn main() -> Int { 7 }") other
  refuses "imported" "E_TYPE" "which has no error type `ErrorKind`"

/-- The kernel reads the types, the constants and the comparisons again from
the source text. -/
@[test] def a_changed_type_in_the_request_does_not_match_its_source : IO Unit := do
  let source := s!"fn f(a: ErrorKind, b: UTF8Error) -> Bool \{ {pad} let c: ErrorKind = ErrorKind::TimedOut; a == c }
fn main() -> Int \{ 0 }"
  let request ← request source "changed.vast"
  expect! (← kernel request "check")["ok"] == true
  let named := fun (name : String) => Json.mkObj [("kind", "named"), ("name", name)]
  let function := fun (raw : Place) => (flatModule raw)["functions"][0]
  expect! (← (function (← Place.of request))["params"][0]["ty"].get) == named "ErrorKind"
  expect! (← (function (← Place.of request))["body"]["statements"][2]["value"]["name"].get) == json% "ErrorKind::TimedOut"
  for (label, code, edit) in #[
      -- Another request that the checker accepts by itself: the tokens decide.
      ("the other error type", "E_FUNCTION_SOURCE",
        fun (raw : Place) => (function raw)["params"][1]["ty"].set (named "ErrorKind")),
      ("another constant", "E_FUNCTION_SOURCE",
        fun (raw : Place) => (function raw)["body"]["statements"][2]["value"]["name"].set (json% "ErrorKind::Other")),
      ("the other comparison", "E_FUNCTION_SOURCE",
        fun (raw : Place) => (function raw)["body"]["result"]["op"].set (json% "!=")),
      -- A request that the reader or the checker refuses before the tokens.
      ("a constant that is no kind", "E_NAME",
        fun (raw : Place) => (function raw)["body"]["statements"][2]["value"]["name"].set (json% "ErrorKind::Nope")),
      ("a number for a kind", "E_TYPE",
        fun (raw : Place) => (function raw)["params"][0]["ty"].set (named "Nat")),
      ("two error types in a comparison", "E_TYPE",
        fun (raw : Place) => (function raw)["params"][0]["ty"].set (named "UTF8Error")),
      ("another annotation", "E_TYPE",
        fun (raw : Place) => (function raw)["body"]["statements"][2]["annotation"].set (named "UTF8Error")),
      ("an order of kinds", "E_OPERATOR",
        fun (raw : Place) => (function raw)["body"]["result"]["op"].set (json% "<")),
      ("an IO error for a kind", "E_TYPE",
        fun (raw : Place) => (function raw)["params"][0]["ty"].set (named "IOError")),
      ("an unknown error type", "E_PROTOCOL",
        fun (raw : Place) => (function raw)["params"][0]["ty"].set (named "IOFault"))] do
    let raw ← Place.of request
    edit raw
    let response ← kernel (← raw.get) "check"
    expect! response["ok"] == false, s!"{label}: {response.compress}"
    expect! response["diagnostics"][0]["code"] == code, s!"{label}: {response.compress}"

/-- A name has one meaning, whatever the request says. Where the module
declares the abstract type `ErrorKind`, the kernel refuses the request that
reads the parameter as an error type. Where no abstract type has the name, it
refuses the request that reads a selector. -/
@[test] def the_request_does_not_choose_the_reading_of_a_name : IO Unit := do
  let source := "abstract type ErrorKind;\nsubtype Nat <: ErrorKind;\nsubtype Int <: ErrorKind;\n" ++
    "fn classify(x: ErrorKind) -> Int { 7 }\nfn main() -> Int { classify(200) }"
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
  -- The module has the name, so the parameter is no error type. The refusal
  -- is the one of the name and not the one of the argument `200`.
  expect! response["diagnostics"][0]["code"] == "E_TYPE", response.compress
  expect! response.compress.contains "which has no error type `ErrorKind`", response.compress
  -- No abstract type has the name: a selector `ErrorKind` names nothing.
  let methods ← request "fn f(x: Int) -> Int { 1 }\nfn f(x: Nat) -> Int { 2 }\nfn main() -> Int { f(3) }" "methods.vast"
  expect! (← kernel methods "check")["ok"] == true
  let raw ← Place.of methods
  (flatModule raw)["methods"][0]["params"][0]["ty"].set (Json.mkObj [("kind", "named"), ("name", "ErrorKind")])
  let response ← kernel (← raw.get) "check"
  expect! response["ok"] == false, response.compress
  expect! response["diagnostics"][0]["code"] == "E_NAME", response.compress

end Vastitas.Test.ErrorTypes
