import tests.common

/-! `IOError`, the error of an operation of IO, as a value of the pure
language at the public commands: its constructors and its `match`, refused
programs, the checker that reads each function, values that pass between the
two checkers and the libraries, and changed requests. The Lean regression
`VastitasPublicTest.IOErrorRegression` changes the Core terms. -/
namespace Vastitas.Test.IOErrors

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

/-- A function of the ordinary checker that gives each constructor a number
with the value of its part. -/
private def classify := "
fn classify(e: IOError) -> Int {
    LOOP
    match e {
        IOError::UnexpectedEOF => 1,
        IOError::InvalidUTF8(u) => 2,
        IOError::InvalidInteger => 3,
        IOError::OutOfRange => 4,
        IOError::ReadFault(n) => 50 + int(n),
        IOError::WriteFault(n) => 60 + int(n),
        IOError::Os(code) => 70 + int(code),
        IOError::Kind(k) => if k == ErrorKind::NotFound { 8 } else { 9 },
    }
}"

/-- Builds `source` with the libraries of IO and of text and runs the program
on the input `input`. -/
private def withLibraries (source : String) (input : String) (expected : Run) (filename : String)
    (place : String := by exact here%) : IO Unit := do
  let s ← Scratch.empty "io errors"
  let file ← s.write filename source
  let program := s.path / "program"
  let build := ((← cli).arg "build").args #[file.toString, "--dep", s!"monad={(← root) / "monad"}",
    "--dep", s!"std={(← root) / "stdlib"}", "-o", program.toString]
  success (← build.output) place
  let result ← ran (← ((Command.new program).stdin input.toUTF8).output) place
  unless result == expected do Harness.fail place s!"{repr result}, not {repr expected}: {source}"

@[test] def an_io_error_has_constructors_and_a_match : IO Unit := do
  native (looped (classify ++ "
fn main() -> Int {
    LOOP
    let a: IOError = IOError::Os(7);
    let b = IOError::ReadFault(3);
    let c = IOError::UnexpectedEOF;
    let d = IOError::Kind(ErrorKind::NotFound);
    let e = IOError::from_raw_os_error(2);
    let f = IOError::from(ErrorKind::Other);
    let g = IOError::from(IOError::WriteFault(4));
    let h = IOError::InvalidInteger;
    let i = IOError::OutOfRange;
    if classify(a) == 77 && classify(b) == 53 && classify(c) == 1 && classify(d) == 8 && classify(e) == 72 &&
        classify(f) == 9 && classify(g) == 64 && classify(h) == 3 && classify(i) == 4 { 42 } else { 0 }
}")) #[] (exits 42) "constructors.vast"
  -- `_` and a name read every other constructor, and a value read twice is
  -- the same value.
  native (looped "
fn some(e: IOError) -> Int { LOOP match e { IOError::Os(code) => int(code), _ => 30 } }
fn kept(e: IOError) -> IOError { LOOP match e { IOError::OutOfRange => IOError::InvalidInteger, other => other } }
fn main() -> Int {
    LOOP
    let e = IOError::Os(5);
    some(e) + some(kept(e)) + some(kept(IOError::OutOfRange)) + 2
}") #[] (exits 42) "others.vast"

/-- The refusals of the constructors and of the patterns. -/
@[test] def a_wrong_constructor_or_pattern_is_refused : IO Unit := do
  for (body, code, text) in [
      ("let e = IOError::Nope; 0", "E_NAME", "`IOError::Nope` is no constructor of an IO error"),
      ("let e = IOError::Os; 0", "E_ARITY", "IOError::Os expects 1 argument, found 0"),
      ("let e = IOError::Os(1, 2); 0", "E_ARITY", "IOError::Os expects 1 argument, found 2"),
      ("let e = IOError::UnexpectedEOF(1); 0", "E_ARITY",
        "IOError::UnexpectedEOF holds no value; write `IOError::UnexpectedEOF`"),
      ("let e = IOError::Os(true); 0", "E_TYPE", "expected I32, found Bool"),
      ("let e = IOError::Os(2147483648); 0", "E_TYPE", "I32 literal out of range"),
      ("let e = IOError::Kind(1); 0", "E_TYPE", "expected ErrorKind, found Int"),
      ("let e = IOError::from(1); 0", "E_TYPE",
        "`IOError::from` takes an `ErrorKind` or an `IOError`; the value has the type `Int`"),
      ("let e = IOError::from(); 0", "E_ARITY", "IOError::from expects 1 argument, found 0"),
      ("let e = IOError::from; 0", "E_ARITY", "IOError::from expects 1 argument, found 0")] do
    let message ← reject s!"fn main() -> Int \{ {pad} {body} }" code "constructor.vast"
    expect! message.contains text, message
  for (patterns, code, text) in [
      ("IOError::Os(c) => 1", "E_MATCH", "nonexhaustive match"),
      ("IOError::UnexpectedEOF => 1, IOError::InvalidUTF8(_) => 2, IOError::InvalidInteger => 3, " ++
        "IOError::OutOfRange => 4, IOError::ReadFault(_) => 5, IOError::WriteFault(_) => 6, IOError::Os(_) => 7",
        "E_MATCH", "nonexhaustive match"),
      ("IOError::Os(c) => 1, _ => 2, IOError::OutOfRange => 3", "E_MATCH", "unreachable match arm"),
      ("IOError::Os(c) => 1, IOError::Os(d) => 2, _ => 3", "E_MATCH", "unreachable match arm"),
      ("IOError::OutOfRange => 1, IOError::OutOfRange => 2, _ => 3", "E_MATCH", "unreachable match arm"),
      ("IOError::Os => 1, _ => 2", "E_ARITY",
        "`IOError::Os` holds a value; write its pattern, as in `IOError::Os(value)`"),
      ("IOError::OutOfRange(x) => 1, _ => 2", "E_ARITY", "`IOError::OutOfRange` holds no value; write `IOError::OutOfRange`"),
      ("IOError::Bad(c) => 1, _ => 2", "E_NAME", "`IOError::Bad` is no constructor of an IO error"),
      ("IOError::Bad => 1, _ => 2", "E_NAME", "`IOError::Bad` is no constructor of an IO error"),
      ("IOError::Os(7) => 1, _ => 2", "E_PARSE", "expected a pattern"),
      ("IOError::Kind(ErrorKind::NotFound) => 1, _ => 2", "E_UNSUPPORTED",
        "this `match` has no pattern for a kind of an IO error"),
      -- The checker of macros and IO reads such a name as the constructor.
      ("UnexpectedEOF => 1, _ => 2", "E_MATCH",
        "`UnexpectedEOF` would bind the whole IO error here; write `IOError::UnexpectedEOF` for the constructor"),
      ("IOError::UnexpectedEOF => 1, Os => 2", "E_MATCH",
        "`Os` would bind the whole IO error here; write `IOError::Os` for the constructor"),
      -- It reads the name of a kind alone as that kind, and this checker has
      -- no pattern for a kind.
      ("IOError::Kind(Other) => 1, _ => 2", "E_MATCH",
        "`Other` would bind every kind of an IO error here, and this `match` has no pattern for a kind; " ++
        "compare the value with `==`, as in `kind == ErrorKind::Other`"),
      -- A name before parentheses is no constructor of this grammar.
      ("Os(c) => 1, _ => 2", "E_PARSE",
        "`Os(…)` is no pattern; a pattern with parentheses is `Some(…)`, `Ok(…)`, `Err(…)` or `IOError::Name(…)`")] do
    let message ← reject (unit "e: IOError" "Int" s!"match e \{ {patterns} }") code "pattern.vast"
    expect! message.contains text, message
  -- A pattern of an IO error reads an IO error.
  let message ← reject (unit "r: Result<Int, Int>" "Int" "match r { Ok(IOError::OutOfRange) => 1, _ => 2 }") "E_TYPE"
    "subject.vast"
  expect! message.contains "the pattern `IOError::OutOfRange` reads an IO error; the value has the type `Int`", message
  let message ← reject (unit "n: Int" "Int" "match n { IOError::OutOfRange => 1, _ => 2 }") "E_TYPE" "number.vast"
  expect! message.contains "`match` reads a `Bool`, an `Option`, a `Result` or an `IOError`", message
  -- Every constructor covered is a whole `match`.
  native (looped (classify ++ "\nfn main() -> Int { LOOP classify(IOError::Kind(ErrorKind::Other)) + 33 }")) #[]
    (exits 42) "whole.vast"

/-- An IO error has no operator, no method and no reference in a function of
the ordinary checker. -/
@[test] def an_io_error_is_no_number : IO Unit := do
  for (result, body, code, text) in [
      ("Bool", "e == e", "E_OPERATOR", "a value of type IOError has no operator; read it with `match`"),
      ("Bool", "e != e", "E_OPERATOR", "a value of type IOError has no operator; read it with `match`"),
      ("IOError", "e + e", "E_OPERATOR", "a value of type IOError has no operator; read it with `match`"),
      ("Bool", "e < e", "E_OPERATOR", "a value of type IOError has no operator; read it with `match`"),
      ("Int", "int(e)", "E_TYPE", ""),
      ("Int", "e", "E_TYPE", ""),
      ("IOError", "7", "E_TYPE", ""),
      ("ErrorKind", "e.kind()", "E_PARSE", ""),
      ("Int", "match e.raw_os_error() { Some(n) => 1, None => 2 }", "E_PARSE", "")] do
    let message ← reject (unit "e: IOError" result body) code "number.vast"
    expect! message.contains text, message
  discard <| reject s!"fn f(e: &IOError) -> Int \{ {pad} 1 }\nfn main() -> Int \{ 0 }" "E_PARSE" "reference.vast"

/-- An IO error is the payload of an option and a part of a result, and a
pattern of it stands under `Some`, `Ok` and `Err`. -/
@[test] def an_io_error_stands_in_an_option_and_in_a_result : IO Unit := do
  native (looped "
fn wrap(n: Int) -> Result<Int, IOError> {
    LOOP
    if n < 0 { Err(IOError::OutOfRange) } else if n == 0 { Err(IOError::from(ErrorKind::NotFound)) } else { Ok(n) }
}
fn held(n: Int) -> Option<IOError> { LOOP if n == 0 { None } else { Some(IOError::WriteFault(9)) } }
fn turned(n: Int) -> Result<IOError, Int> { LOOP if n == 0 { Err(4) } else { Ok(IOError::Os(6)) } }
fn read(r: Result<Int, IOError>) -> Int {
    LOOP
    match r {
        Ok(v) => v,
        Err(IOError::OutOfRange) => 100,
        Err(IOError::Kind(k)) => if k == ErrorKind::NotFound { 200 } else { 201 },
        Err(_) => 300,
    }
}
fn main() -> Int {
    LOOP
    let a = read(wrap(0 - 1)) + read(wrap(0)) + read(wrap(5));
    let b = match held(1) { Some(IOError::WriteFault(n)) => int(n), Some(_) => 50, None => 60 };
    let c = match held(0) { Some(e) => 1, None => 2 };
    let d = match held(0) { Some(IOError::UnexpectedEOF) => 1, Some(_) => 3, None => 2 };
    let e = match turned(1) { Ok(IOError::Os(code)) => int(code), Ok(_) => 70, Err(n) => n };
    let f = match turned(0) { Ok(_) => 70, Err(n) => n };
    if a == 305 && b == 9 && c == 2 && d == 2 && e == 6 && f == 4 { 42 } else { 0 }
}") #[] (exits 42) "nested.vast"
  -- The patterns under a constructor cover the result like the patterns of
  -- the IO error itself.
  let message ← reject (unit "r: Result<Int, IOError>" "Int" "match r { Ok(v) => v, Err(IOError::Os(c)) => 1 }")
    "E_MATCH" "open.vast"
  expect! message.contains "nonexhaustive match", message
  let message ← reject (unit "r: Result<Int, IOError>" "Int"
    "match r { Ok(v) => v, Err(IOError::Os(c)) => 1, Err(_) => 2, Err(IOError::OutOfRange) => 3 }") "E_MATCH" "late.vast"
  expect! message.contains "unreachable match arm", message

/-- An IO error is no item of a vector, no element of a pair and no part of
a function type, and a part has the type of its constructor: the code of the
system is an `I32`, the count of a fault a `Nat` and the kind an `ErrorKind`. -/
@[test] def an_io_error_has_its_places_and_the_types_of_its_parts : IO Unit := do
  for (parameters, code, text) in #[
      ("xs: Vec<IOError>", "E_UNSUPPORTED", "type `Vec` is not supported"),
      ("p: Pair<IOError>", "E_TYPE", "Pair elements must be Nat or Int"),
      ("g: Fn<IOError, Int>", "E_TYPE", "parameter 1 is `IOError`"),
      ("g: Fn<Int, IOError>", "E_TYPE", "the result is `IOError`")] do
    let message ← reject (unit parameters "Int" "1") code "place.vast"
    expect! message.contains text, message
  for (body, code, text) in #[
      ("let v = [e]; 0", "E_TYPE", "expected Int, found IOError"),
      ("let p = pair(e, e); 0", "E_TYPE", "pair operands must independently infer the same Nat or Int type"),
      ("if e { 1 } else { 0 }", "E_TYPE", "expected Bool, found IOError"),
      ("let x: IOError = 3; 0", "E_TYPE", "expected IOError, found Int"),
      ("let r = Err(IOError::OutOfRange); 0", "E_TYPE", "`Err` takes the type of its value from its context"),
      ("match e { IOError::Os(c) => c, _ => 0 }", "E_TYPE", "expected Int, found I32"),
      ("match e { IOError::ReadFault(n) => n, _ => 0 }", "E_TYPE", "expected Int, found Nat"),
      ("match e { IOError::Kind(k) => int(k), _ => 0 }", "E_TYPE", "expected Nat, found ErrorKind"),
      ("let n = 3; let m = IOError::ReadFault(n); 0", "E_TYPE", "expected Nat, found Int"),
      ("let k = IOError::from_raw_os_error(true); 0", "E_TYPE", "expected I32, found Bool"),
      ("let k = IOError::from_raw_os_error(2147483648); 0", "E_TYPE", "I32 literal out of range"),
      ("let k = IOError::from(e, e); 0", "E_ARITY", "IOError::from expects 1 argument, found 2"),
      ("match e { IOError::from_raw_os_error(c) => 1, _ => 0 }", "E_NAME",
        "`IOError::from_raw_os_error` is no constructor of an IO error")] do
    let message ← reject (unit "e: IOError" "Int" body) code "built.vast"
    expect! message.contains text, message
  -- A variable holds an error, a branch chooses one, and a part passes on with its type.
  native (looped "
fn f(e: IOError) -> Int {
    LOOP
    let mut x = e;
    let first = match x { IOError::Os(c) => match e { IOError::Os(d) => int(c) + int(d), _ => 0 }, _ => 0 };
    x = IOError::OutOfRange;
    let t = if first < 100 { x } else { IOError::InvalidInteger };
    let code: I32 = 5;
    let count: Nat = 3;
    let second = match IOError::from_raw_os_error(code) { IOError::Os(c) => int(c), _ => 0 };
    let third = match IOError::ReadFault(count) { IOError::ReadFault(n) => int(n), _ => 0 };
    first + second + third + match t { IOError::OutOfRange => 4, _ => 0 }
}
fn main() -> Int { LOOP f(IOError::Os(15)) }") #[] (exits 42) "held.vast"

/-- A function without a form of the ordinary grammar alone stays with the
checker of macros and IO, and a function with a loop goes to the ordinary
checker. Both read the type, the constructors and a `match` with the
constructors under `IOError::`. The checker of macros and IO reads the name
of a constructor alone too. -/
@[test] def a_function_without_a_loop_keeps_its_checker : IO Unit := do
  let source := fun (loop : String) => s!"
fn read(e: IOError) -> Int \{ {loop} match e \{ IOError::Os(code) => int(code), IOError::UnexpectedEOF => 30, _ => 0 } }
fn main() -> Int \{ read(IOError::from_raw_os_error(12)) + read(IOError::UnexpectedEOF) + read(IOError::OutOfRange) }"
  native (source "") #[] (exits 42) "kept.vast"
  native (source pad) #[] (exits 42) "moved.vast"
  let bare := fun (loop : String) => s!"
fn read(e: IOError) -> Int \{ {loop} match e \{ UnexpectedEOF => 40, _ => 2 } }
fn main() -> Int \{ read(IOError::UnexpectedEOF) + read(IOError::OutOfRange) }"
  native (bare "") #[] (exits 42) "name.vast"
  let message ← reject (bare pad) "E_MATCH" "both.vast"
  expect! message.contains "`UnexpectedEOF` would bind the whole IO error here", message
  -- The name of a kind alone in the part of `Kind` is that kind for the
  -- checker of macros and IO. The ordinary checker refuses it, so the text
  -- has one meaning, and another name binds the kind in both.
  let kind := fun (loop pattern value : String) => s!"
fn read(e: IOError) -> Int \{ {loop} match e \{ IOError::Kind({pattern}) => {value}, _ => 2 } }
fn main() -> Int \{
    read(IOError::Kind(ErrorKind::Other)) * 20 + read(IOError::Kind(ErrorKind::NotFound)) + read(IOError::OutOfRange) * 10
}"
  native (kind "" "Other" "1") #[] (exits 42) "kind.vast"
  let message ← reject (kind pad "Other" "1") "E_MATCH" "kinds.vast"
  expect! message.contains "`Other` would bind every kind of an IO error here", message
  native (kind "" "k" "if k == ErrorKind::Other { 1 } else { 2 }") #[] (exits 42) "bound.vast"
  native (kind pad "k" "if k == ErrorKind::Other { 1 } else { 2 }") #[] (exits 42) "bounds.vast"

/-- An IO error is one object for both routes of compilation, with one tag
for each constructor and the same part: a function of the checker of macros
and IO reads each error that a function of the ordinary checker makes, and
the ordinary function reads an error of each constructor that a function of
the other checker makes. A code of the system below zero passes as it is. -/
@[test] def io_errors_pass_between_the_two_checkers : IO Unit := do
  native (looped (classify ++ "
fn make(n: Int) -> IOError {
    LOOP
    if n == 0 { IOError::UnexpectedEOF }
    else if n == 2 { IOError::InvalidInteger }
    else if n == 3 { IOError::OutOfRange }
    else if n == 4 { IOError::ReadFault(3) }
    else if n == 5 { IOError::WriteFault(4) }
    else if n == 6 { IOError::Os(5) }
    else if n == 8 { IOError::Os(-5) }
    else { IOError::Kind(ErrorKind::NotFound) }
}
fn wrap(n: Int) -> Result<Option<IOError>, IOError> {
    LOOP
    if n == 0 { Err(make(6)) } else if n == 1 { Ok(None) } else { Ok(Some(make(4))) }
}
fn read(e: IOError) -> Int {
    match e {
        UnexpectedEOF => 1,
        InvalidUTF8(u) => 2,
        InvalidInteger => 3,
        OutOfRange => 4,
        ReadFault(n) => 50 + int(n),
        WriteFault(n) => 60 + int(n),
        Os(code) => 70 + int(code),
        Kind(k) => if k == ErrorKind::NotFound { 8 } else { 9 },
    }
}
fn main() -> Int {
    let there = classify(IOError::UnexpectedEOF) + classify(IOError::from_raw_os_error(2)) * 100 +
        classify(IOError::InvalidInteger) * 10000 + classify(IOError::OutOfRange) * 100000;
    let faults = classify(IOError::ReadFault(3)) + classify(IOError::WriteFault(4)) * 100 +
        classify(IOError::Kind(ErrorKind::NotFound)) * 10000 + classify(IOError::Kind(ErrorKind::Other)) * 100000;
    let below = classify(IOError::from_raw_os_error(-5)) * 100 + read(make(8));
    let back = read(make(0)) + read(make(2)) * 10 + read(make(3)) * 100 + read(make(4)) * 1000 +
        read(make(5)) * 100000 + read(make(6)) * 10000000 + read(make(7)) * 1000000000;
    let outer = match wrap(0) { Ok(_) => 0, Err(e) => read(e) };
    let inner = match wrap(2) { Ok(Some(e)) => read(e), Ok(None) => 0, Err(_) => 0 };
    let empty = match wrap(1) { Ok(Some(_)) => 0, Ok(None) => 1, Err(_) => 0 };
    if there == 437201 && faults == 986453 && below == 6565 && back == 8756453431 && outer == 75 && inner == 53 &&
        empty == 1 { 42 } else { 0 }
}")) #[] (exits 42) "crossing.vast"

/-- The errors of the libraries pass to a function of the ordinary checker
and back: the error of the system for a file that is not there, the errors
that the runtime makes for a token that is no integer, for an integer
outside its type and at the end of the input, a `UTF8Error` as the part of
an error, and the methods of the library on an error that an ordinary
function makes, with the least and the greatest code of the system. The
import of the type from the library of IO names the type for both
checkers. -/
@[test] def errors_of_the_libraries_pass_to_the_ordinary_checker : IO Unit := do
  prepareStdlibPackage
  let source := looped (classify ++ "
use monad::io::ErrorKind;
use monad::io::IOError;
use monad::io::println;
use monad::fs::File;
use monad::error::exit_status;
use std::utf8::from_bytes;
fn made(n: Int) -> IOError {
    LOOP
    if n == 0 { IOError::Os(13) } else if n == 1 { IOError::Kind(ErrorKind::TimedOut) }
    else if n == 2 { IOError::UnexpectedEOF } else if n == 3 { IOError::from(ErrorKind::Other) }
    else if n == 4 { IOError::Os(-2147483648) } else { IOError::Os(2147483647) }
}
fn text(u: UTF8Error) -> IOError { LOOP IOError::InvalidUTF8(u) }
fn raw(e: IOError) -> Int { match e.raw_os_error() { Some(n) => int(n), None => 0 - 1 } }
fn run(input: &mut StdIn, out: &mut StdOut) -> Result<Int, IOError> !{io.stdin(input), io.stdout(out), io.fs} {
    let system = classify(IOError::from_raw_os_error(2));
    let absent = match File::open(\"a-file-that-no-test-writes\") { Ok(_) => 0, Err(e) => classify(e) };
    let word = match read::<Int>(input) { Ok(_) => 0, Err(e) => classify(e) };
    let wide = match read::<I64>(input) { Ok(_) => 0, Err(e) => classify(e) };
    let end = match read_token(input) { Ok(_) => 0, Err(e) => classify(e) };
    let least = raw(made(4));
    let greatest = raw(made(5));
    let denied = made(0).kind() == ErrorKind::PermissionDenied;
    let code = raw(made(0));
    let timed = made(1).kind() == ErrorKind::TimedOut;
    let none = raw(made(1));
    let eof = made(2).kind() == ErrorKind::UnexpectedEof;
    let other = match made(3) { Kind(k) => k == ErrorKind::Other, _ => false };
    let offset = match from_bytes(&[97, 98, 255]) {
        Ok(_) => 100,
        Err(e) => match text(e) { InvalidUTF8(u) => int(u.offset), _ => 100 }
    };
    let kind = match from_bytes(&[255]) { Ok(_) => 100, Err(e) => classify(text(e)) };
    let bytes = match from_bytes(&[255]) { Ok(_) => 100, Err(e) => classify(IOError::InvalidUTF8(e)) };
    println!(\"{system} {end} {denied} {code} {timed} {none} {eof} {other} {offset} {kind}\");
    println!(\"{absent} {word} {wide} {least} {greatest} {bytes}\");
    Ok(0)
}
fn main() -> StdIO<Int> { bind(StdIO::from_fn(run), exit_status) }")
  withLibraries source "word 9223372036854775808\n"
    { status := 0, stdout := "72 1 true 13 true -1 true true 2 2\n72 3 4 -2147483648 2147483647 2\n" }
    "libraries.vast"

/-- The text of the program calls the runtime for each step on an IO error:
one function for each constructor, one for the tag and one for each part. A
block names the kind of such a value. -/
@[test] def the_text_calls_the_runtime_for_an_io_error : IO Unit := do
  let s ← Scratch.empty "io error preview"
  let file ← s.write "preview.vast" (looped "
fn code(e: IOError) -> Int { LOOP match e { IOError::Os(c) => int(c), IOError::ReadFault(n) => int(n), _ => 0 } }
fn main() -> Int { LOOP code(IOError::Os(3)) + code(IOError::UnexpectedEOF) }")
  let output ← ((← cli).args #["check", file.toString, "--llvm-preview", "--target-triple", "aarch64-apple-darwin",
    "--data-layout", "e-m:o-i64:64-n32:64-S128"]).output
  success output
  let text ← utf8 output.stdout
  for part in #["declare ptr @vastitas_fault_os_v1(ptr)", "declare ptr @vastitas_fault_unexpected_eof_v1()",
      "declare ptr @vastitas_fault_tag_v1(ptr)", "declare ptr @vastitas_fault_get_os_v1(ptr)",
      "declare ptr @vastitas_fault_get_read_fault_v1(ptr)", " = call ptr @vastitas_fault_os_v1(ptr %",
      " = call ptr @vastitas_fault_unexpected_eof_v1()", " = call ptr @vastitas_fault_tag_v1(ptr %",
      " = call ptr @vastitas_fault_get_os_v1(ptr %", "; block (IOError)", "; block (Int, IOError)"] do
    expect! text.contains part, part
  -- The text declares the functions that the program calls and no other.
  for part in #["fault_kind", "fault_get_kind", "fault_write_fault", "fault_out_of_range", "fault_invalid"] do
    expect! !text.contains part, part

/-- No stream shows an IO error. -/
@[test] def a_stream_shows_no_io_error : IO Unit := do
  let s ← Scratch.empty "io error stream"
  s.writePackage "library" (looped "pub fn made() -> IOError { LOOP IOError::OutOfRange }") ""
  for (call, program) in #[
      ("show_or_exit", "fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let y = log.show_or_exit(library::made()); 0 }"),
      ("write_line_or_exit",
        "fn(out: &mut StdOut) -> Int !{io.stdout(out)} { out.write_line_or_exit(library::made()); 0 }")] do
    s.writePackage "app" s!"fn main() -> StdIO<Int> \{ StdIO::from_fn({program}) }" "library = { path = \"../library\" }"
    let output ← (← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml"] |>.output
    expect! !output.success, call
    let message ← utf8 output.stderr
    expect! message.contains "E_TYPE" &&
      message.contains s!"`{call}` cannot display a value of type IOError", message

/-- The name is not reserved for the ordinary checker. A module whose
declaration has the name has that declaration under it, no error type of the
name and no constructor `IOError::Name` in a function that the ordinary
checker reads. So a program that declares an abstract type `IOError` keeps
its meaning. The checker of macros and IO reserves the name. -/
@[test] def a_declared_name_is_no_io_error : IO Unit := do
  let hierarchy := "abstract type IOError;\nsubtype Nat <: IOError;\nsubtype Int <: IOError;\n"
  native (hierarchy ++ "fn classify(x: IOError) -> Int { if x < 1000 { 7 } else { 9 } }\nfn main() -> Int { classify(300) + 35 }")
    #[] (exits 42) "abstract.vast"
  let none := "which has no error type `IOError`"
  for function in ["fn g() -> Int { let y: Option<IOError> = None; 7 }",
      s!"fn g() -> Int \{ {pad} let y: Option<IOError> = None; 7 }",
      "fn g(o: Option<IOError>) -> Int { 7 }", "fn g(r: Result<Int, IOError>) -> Int { 7 }",
      s!"fn g(r: Result<Option<IOError>, Int>) -> Int \{ {pad} 7 }"] do
    let message ← reject (hierarchy ++ function ++ "\nfn main() -> Int { 7 }") "E_TYPE" "taken.vast"
    expect! message.contains none, message
  -- The module has no constructor either: the path names nothing.
  for function in ["fn g() -> Int { let k = IOError::OutOfRange; 7 }",
      s!"fn g() -> Int \{ {pad} let k = IOError::OutOfRange; 7 }"] do
    discard <| reject (hierarchy ++ function ++ "\nfn main() -> Int { 7 }") "E_NAME" "constructor.vast"
  -- A function has the name too. The parameter names no abstract type.
  let message ← reject "fn IOError(x: Int) -> Int { x }\nfn f(a: IOError) -> Int { 7 }\nfn main() -> Int { f(5) }"
    "E_TYPE" "function.vast"
  expect! message.contains "expected an abstract type declaration", message
  discard <| reject s!"fn IOError(n: Int) -> Int \{ n }\nfn g() -> Int \{ {pad} let k = IOError::OutOfRange; 7 }
fn main() -> Int \{ {pad} g() }" "E_NAME" "path.vast"
  -- A file with a macro has the checker of macros and IO, which reserves
  -- the name.
  let message ← reject s!"macro one() -> expr \{ quote \{ 1 } }\nfn IOError(n: Int) -> Int \{ n + 1 }
fn f(k: IOError) -> Int \{ {pad} 1 }\nfn main() -> Int \{ one!() }" "E_RESERVED" "macro.vast"
  expect! message.contains "'IOError' is reserved in a module with macros or IO", message
  -- A variable of that name inside a function binds no name of the module,
  -- and a path from it names nothing.
  native s!"fn f(a: IOError) -> Int \{ {pad} let IOError = 35; match a \{ _ => IOError + 7 } }
fn main() -> Int \{ {pad} f(IOError::OutOfRange) }" #[] (exits 42) "variable.vast"
  discard <| reject s!"fn main() -> Int \{ {pad} let IOError = 3; let k = IOError::OutOfRange; 0 }" "E_NAME" "bound.vast"

/-- In a package, a module with the name `IOError` keeps its paths, an
imported abstract type of the name stays a selector, and IO errors pass
between the modules of a package. -/
@[test] def a_path_of_the_package_is_no_constructor : IO Unit := do
  let s ← Scratch.empty "io error packages"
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
  let module := #[("IOError.vast", "pub fn Os(n: Int) -> Int { n + 40 }\npub fn OutOfRange() -> Int { 42 }\n")]
  package "called" "mod IOError;\nfn main() -> Int { IOError::Os(2) }" module
  builds "called" 42
  package "valued" "mod IOError;\nfn main() -> Int { let f = IOError::OutOfRange; f() }" module
  builds "valued" 42
  package "absent" "mod IOError;\nfn main() -> Int { let k = IOError::InvalidInteger; 0 }" module
  refuses "absent" "E_NAME" "undefined name 'InvalidInteger' in this module"
  package "shared" (s!"mod errors;\nfn read(e: IOError) -> Int \{ {pad} match e \{ IOError::Os(c) => int(c), _ => 0 } }\n" ++
      "pub fn main() -> Int { read(errors::pick(0)) + read(errors::pick(1)) }")
    #[("errors.vast",
      s!"pub fn pick(n: Int) -> IOError \{ {pad} if n == 0 \{ IOError::Os(42) } else \{ IOError::OutOfRange } }\n")]
  builds "shared" 42
  let other := #[("other.vast", "pub abstract type IOError;\nsubtype Nat <: IOError;\nsubtype Int <: IOError;\n")]
  package "selector" "mod other;\nuse other::IOError;\nfn g(x: IOError) -> Int { 7 }\nfn main() -> Int { g(300) + 35 }" other
  builds "selector" 42
  package "imported" (s!"mod other;\nuse other::IOError;\nfn g(o: Option<IOError>) -> Int \{ {pad} 7 }\n" ++
    "fn main() -> Int { 7 }") other
  refuses "imported" "E_TYPE" "which has no error type `IOError`"

/-- The kernel reads the type, the constructors and the patterns again from
the source text. -/
@[test] def a_changed_request_does_not_match_its_source : IO Unit := do
  let source := s!"fn f(a: IOError, b: ErrorKind) -> Int \{ {pad} let c: IOError = IOError::Os(3); " ++
    "match a { IOError::Os(n) => 1, IOError::OutOfRange => 2, _ => 3 } }\nfn main() -> Int { 0 }"
  let request ← request source "changed.vast"
  expect! (← kernel request "check")["ok"] == true
  let named := fun (name : String) => Json.mkObj [("kind", "named"), ("name", name)]
  let function := fun (raw : Place) => (flatModule raw)["functions"][0]
  let arm := fun (raw : Place) (i : Nat) => (function raw)["body"]["result"]["arms"][i]["pattern"]
  expect! (← (function (← Place.of request))["params"][0]["ty"].get) == named "IOError"
  expect! (← (function (← Place.of request))["body"]["statements"][2]["value"]["callee"].get) == json% "IOError::Os"
  expect! (← (arm (← Place.of request) 0)["kind"].get) == json% "fault"
  expect! (← (arm (← Place.of request) 0)["name"].get) == json% "Os"
  expect! (← (arm (← Place.of request) 1)["name"].get) == json% "OutOfRange"
  for (label, code, edit) in #[
      -- Another request that the checker accepts by itself: the tokens decide.
      ("another constructor", "E_FUNCTION_SOURCE",
        fun (raw : Place) => (function raw)["body"]["statements"][2]["value"]["callee"].set (json% "IOError::from_raw_os_error")),
      ("another pattern with a part", "E_FUNCTION_SOURCE",
        fun (raw : Place) => (arm raw 0)["name"].set (json% "ReadFault")),
      ("another pattern without a part", "E_FUNCTION_SOURCE",
        fun (raw : Place) => (arm raw 1)["name"].set (json% "InvalidInteger")),
      -- A request that the reader or the checker refuses before the tokens.
      ("a constructor that is none", "E_NAME",
        fun (raw : Place) => (function raw)["body"]["statements"][2]["value"]["callee"].set (json% "IOError::Nope")),
      ("a pattern that is none", "E_NAME",
        fun (raw : Place) => (arm raw 1)["name"].set (json% "Nope")),
      ("a pattern of a part for a constructor without one", "E_ARITY",
        fun (raw : Place) => (arm raw 0)["name"].set (json% "OutOfRange")),
      ("a constructor without its part", "E_ARITY",
        fun (raw : Place) => (arm raw 1)["name"].set (json% "Os")),
      ("a number for an IO error", "E_TYPE",
        fun (raw : Place) => (function raw)["params"][0]["ty"].set (named "Int")),
      ("a kind for an IO error", "E_TYPE",
        fun (raw : Place) => (function raw)["params"][0]["ty"].set (named "ErrorKind")),
      ("another annotation", "E_TYPE",
        fun (raw : Place) => (function raw)["body"]["statements"][2]["annotation"].set (named "ErrorKind")),
      ("an unknown type", "E_PROTOCOL",
        fun (raw : Place) => (function raw)["params"][0]["ty"].set (named "IOFault")),
      ("a pattern without a name", "E_PROTOCOL",
        fun (raw : Place) => (arm raw 1).set (Json.mkObj [("kind", "fault"), ("span", Json.null)]))] do
    let raw ← Place.of request
    edit raw
    let response ← kernel (← raw.get) "check"
    expect! response["ok"] == false, s!"{label}: {response.compress}"
    expect! response["diagnostics"][0]["code"] == code, s!"{label}: {response.compress}"

/-- A name has one meaning, whatever the request says. Where the module
declares the abstract type `IOError`, the kernel refuses the request that
reads the parameter as the error type. -/
@[test] def the_request_does_not_choose_the_reading_of_a_name : IO Unit := do
  let source := "abstract type IOError;\nsubtype Nat <: IOError;\nsubtype Int <: IOError;\n" ++
    "fn classify(x: IOError) -> Int { 7 }\nfn main() -> Int { classify(200) }"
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
  expect! response.compress.contains "which has no error type `IOError`", response.compress
  -- No abstract type has the name: a selector `IOError` names nothing.
  let methods ← request "fn f(x: Int) -> Int { 1 }\nfn f(x: Nat) -> Int { 2 }\nfn main() -> Int { f(3) }" "methods.vast"
  expect! (← kernel methods "check")["ok"] == true
  let raw ← Place.of methods
  (flatModule raw)["methods"][0]["params"][0]["ty"].set (Json.mkObj [("kind", "named"), ("name", "IOError")])
  let response ← kernel (← raw.get) "check"
  expect! response["ok"] == false, response.compress
  expect! response["diagnostics"][0]["code"] == "E_NAME", response.compress

end Vastitas.Test.IOErrors
