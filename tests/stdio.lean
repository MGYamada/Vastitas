import tests.common

/-! Public check, native execution and independent protocol replay for
token-bearing programs. The three entry forms share the same example. -/
namespace Vastitas.Test.StdIO

open System (FilePath)

private def dependency : IO (Array String) := do
  return #["--dep", s!"monad={(← root) / "monad"}"]

private def compile (s : Scratch) (args : Array String) (nativeCheck := false) : IO FilePath := do
  let output := s.path / "native"
  let check := ((← cli).arg "check").args args
  success (← check.output)
  if nativeCheck then success (← (check.arg "--native").output)
  success (← ((((← cli).arg "build").args args).arg "-o" |>.arg output).output)
  return output

private def run (exe : FilePath) (input : ByteArray) (expected : Run)
    (place : String := by exact here%) : IO Unit := do
  let actual ← ran (← ((Command.new exe).stdin input).output) place
  unless actual == expected do
    Harness.fail place s!"expected {repr expected}, got {repr actual}"

private def application (body : String) (helpers := "") : String :=
  "use monad::io::show;\nuse monad::io::println;\nuse monad::error::exit_status;\n" ++ helpers ++
  "\nfn program(input: &mut StdIn, out: &mut StdOut, err: &mut StdErr) -> Result<Int, IOError>\n" ++
  "    !{io.stdin(input), io.stdout(out), io.stderr(err)} {\n" ++ body ++ "\n}\n" ++
  "fn main() -> StdIO<Int> { bind(StdIO::from_fn(program), exit_status) }\n"

private def build (s : Scratch) (source : String) : IO FilePath := do
  let file ← s.write "entry.vast" source
  compile s (#[file.toString] ++ (← dependency))

private def stdioExample : IO FilePath := do return (← root) / "examples/packages/stdio"

@[test] def public_entry_modes_preserve_both_streams_and_status : IO Unit := do
  let s ← Scratch.empty "entry modes"
  let package ← stdioExample
  let entry := package / "src/main.vast"
  let source ← read entry
  let (first, rest) ← (source.splitOnce? "fn finish").must
  let (helper, last) ← (rest.splitOnce? "fn main").must
  let flat ← s.write "flat.vast" (first ++ "fn main" ++ last)
  let lib ← s.write "lib.vast" ("fn finish" ++ helper)
  let dep ← dependency
  for args in #[#[entry.toString] ++ dep, #[flat.toString, "--lib", lib.toString] ++ dep,
      #["--manifest-path", (package / "Vastitas.toml").toString]] do
    let exe ← compile s args true
    for (n, formatted) in #[("5", "00000101"), ("-5", "-0000101"), ("300", "100101100")] do
      run exe n.toUTF8 { status := 0, stdout := formatted ++ "\n", stderr := "x = " ++ n ++ "\n" }
    for bytes in #["bad".toUTF8, ByteArray.empty, ByteArray.mk #[0xff]] do run exe bytes (exits 1)

@[test] def unsupported_proof_modes_do_not_publish_or_name_virtual_files : IO Unit := do
  let s ← Scratch.empty "effect proof boundary"
  let src := (← stdioExample) / "src/main.vast"
  let dst ← s.write "existing" "keep"
  let args := #[src.toString] ++ (← dependency)
  let compiler ← cli
  for mode in #["--mode=fast", "--mode=official"] do
    let failed ← ((compiler.arg "build").args (args ++ #[mode, "-o", dst.toString])).output
    let message ← expectCode failed "E_UNSUPPORTED"
    expect! !message.contains "vastitas_application" && message.contains "proof input", message
    expect! failed.stdout.isEmpty && (← read dst) == "keep"

@[test] def inline_and_named_callbacks_share_hygienic_stream_arguments : IO Unit := do
  let s ← Scratch.empty "stream reborrowing"
  let program := r#"
use monad::io::show;
use monad::io::println;
fn report(log: &mut StdErr, x: Int) -> Result<Int, IOError> !{io.stderr(log)} {
    let value = x + 1;
    let label = 1;
    Ok(show!(x) + value - label)
}
fn main() -> StdIO<Int> {
    bind(StdIO::from_fn(fn(out: &mut StdOut, err: &mut StdErr) -> Result<Int, IOError>
        !{io.stdout(out), io.stderr(err)} {
        let x = report(&mut err, 42)?;
        println!("{x:08b}");
        Ok(7)
    }), fn(r: Result<Int, IOError>) -> StdIO<Int> {
        match r { Ok(code) => pure(code), Err(_) => pure(1) }
    })
}"#
  let exe ← build s program
  run exe .empty { status := 7, stdout := "01010100\n", stderr := "x = 42\n" }
  let capture := (program.replace "    bind(" "    let outer = 42; bind(").replace
      "report(&mut err, 42)" "report(&mut err, outer)"
  let entry ← s.write "bad.vast" capture
  discard <| expectCode (← ((← cli).args (#["check", entry.toString] ++ (← dependency))).output) "E_NAME"

@[test] def macros_choose_by_whole_pattern_and_keep_source_and_hygiene : IO Unit := do
  let s ← Scratch.empty "macro expansion"
  let exe ← build s (application r#"
    let n = 7;
    let tmp = 1;
    let _ = show!(show!(n + 3));
    let y = show!(twice!(n + tmp));
    let z = label!(n  // ignored
       + 2);
    println!("{{{y:08b}}} {} {z}", tmp);
    println!("{}:{}", separate!(left, right), separate!(/, /));
    println!("{} {}", single!(,), trees!(a  + b (3 +  4), [x]));
    println!("{}", stringify!(answer!()));
    println!("{}", stringify!("a  // b"));
    println!("{}", stringify!(a +, [b] {} =>));
    println!("{}", stringify!(f64(0x1.4p-1), .2f32, 4.0e+3, 3..=5));
    println!("{} {} {} {}", which!(1), which!(n + 2), which!(1, 2), which!(1, 2, 3));
    println!("{} {}", add_all!(1, 2, 3), add_all!());
    println!();
    Ok(0)"# r#"
macro separate($a: tt, $b: tt) -> expr { quote { stringify!($a$b) } }
macro single($e: tt) -> expr { quote { stringify!($e) } }
macro trees($($t: tt)*) -> expr { quote { stringify!($($t)*) } }
macro label($e: expr) -> expr { quote { stringify!($e) } }
macro twice($e: expr) -> expr { quote { { let tmp = $e; tmp * 2 } } }
macro which($x: expr) -> expr { quote { "expr" } }
macro which($x: literal) -> expr { quote { "literal" } }
macro which($($x: literal),+) -> expr { quote { "many" } }
macro which($x: literal, $y: literal) -> expr { quote { "exact" } }
macro add_all($($x: expr),*) -> expr { quote { 0 $( + $x )* } }"#)
  run exe .empty {
    status := 0
    stdout := "{00010000} 1 n + 2\nleft right:/ /\n, a + b (3 + 4), [x]\nanswer!()\n\"a  // b\"\na +, [b] {} =>\nf64(0x1.4p-1), .2f32, 4.0e+3, 3..=5\nliteral expr exact many\n6 0\n\n"
    stderr := "n + 3 = 10\nshow!(n + 3) = 10\ntwice!(n + tmp) = 16\n" }

@[test] def imports_and_private_definition_site_helpers_keep_their_owner : IO Unit := do
  let s ← Scratch.empty "macro owners"
  s.writePackage "macros" r#"
fn helper(x: Int) -> Int { x + 1 }
pub macro calculate($x: expr) -> expr { quote { helper($x) } }"# ""
  s.writePackage "app" r#"
use lib::calculate as plus_one;
fn helper(x: Int) -> Int { x + 100 }
fn main() -> Int { plus_one!(helper(3)) }"# "lib = {path='../macros'}"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 104
  discard <| s.write "app/main.vast" "use lib::helper;\nfn main() -> Int { let _ = stringify!(unused); helper(1) }"
  discard <| expectCode (← s.checkManifest "app/Vastitas.toml") "E_VISIBILITY"

@[test] def flat_aliases_share_scope_with_libraries_and_protect_physical_inputs : IO Unit := do
  let s ← Scratch.empty "flat dependencies"
  s.writePackage "tools" r#"
fn help(x: Int) -> Int { x + 1 }
pub macro plus($x: expr) -> expr { quote { help($x) } }"# ""
  let lib ← s.write "lib.vast" "fn help(x: Int) -> Int { x + 10 }"
  let entry ← s.write "entry.vast" r#"
use supplies::plus as add_one;
fn main() -> Int { add_one!(supplies::plus!(help(30))) }"#
  let dep := s!"supplies={s.path / "tools"}"
  let args := #[entry.toString, "--lib", lib.toString, "--dep", dep]
  run (← compile s args) .empty (exits 42)
  let compiler ← cli
  for path in #[lib, entry, s.path / "tools/main.vast", s.path / "tools/Vastitas.toml"] do
    let original ← read path
    let attempt ← ((((compiler.arg "build").args args).arg "-o").arg path).output
    discard <| expectCode attempt "E_OUTPUT"
    expect! (← read path) == original
  for (spec, code) in #[(dep, "E_DUPLICATE"), ("missing", "E_USAGE"), ("=bad", "E_USAGE")] do
    discard <| expectCode (← ((compiler.arg "check").args (args ++ #["--dep", spec])).output) code
  discard <| s.write "lib.vast" "fn main() -> Int { 0 }"
  discard <| expectCode (← ((compiler.arg "check").args args).output) "E_LIBRARY"

@[test] def ordinary_dependency_functions_keep_their_scope_in_macro_programs : IO Unit := do
  let s ← Scratch.empty "ordinary functions"
  let answers := (← root) / "examples/packages/core/dependency/answers"
  let source := application "println!(\"{}\", answer()); Ok(0)" "use library::answer;"
  let entry ← s.write "entry.vast" source
  let args := #[entry.toString, "--dep", s!"library={answers}"] ++ (← dependency)
  run (← compile s args) .empty {status := 0, stdout := "42\n"}
  -- A re-export, a private function, a sibling module and a second
  -- package must keep their defining namespace in the shared grammar.
  s.writePackage "base" "pub mod math; pub use math::inc;" ""
  discard <| s.write "base/math.vast"
    "fn hidden() -> Int { 1 }\npub fn inc(x: Int) -> Int { x + hidden() }"
  s.writePackage "library" "use base::inc; pub fn answer() -> Int { inc(41) }"
    "base={path='../base'}"
  let main := "use library::answer; macro get_answer() -> expr { quote { answer() } }\n" ++
    "fn main() -> Int { get_answer!() }"
  s.writePackage "app" main "library={path='../library'}"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  discard <| s.write "base/math.vast"
    "fn hidden() -> Int { 1 }\nfn inc(x: Int) -> Int { x + hidden() }"
  discard <| expectCode (← s.checkManifest "app/Vastitas.toml") "E_VISIBILITY"

@[test] def ancestor_imports_and_calls_count_each_super : IO Unit := do
  let s ← Scratch.empty "ancestor paths"
  let manifest := "app/Vastitas.toml"
  let leaf := "app/outer/middle/leaf.vast"
  s.writePackage "app" r#"
mod outer;
fn helper() -> Int { 10 }
fn main() -> Int { let _ = stringify!(x); outer::middle::leaf::value() }"# ""
  discard <| s.write "app/outer/mod.vast" "pub mod middle; fn helper() -> Int { 32 }"
  discard <| s.write "app/outer/middle/mod.vast" "pub mod leaf;"
  let source := r#"
use super::super::helper as imported;
pub fn value() -> Int { imported() + super::super::super::helper() }"#
  discard <| s.write leaf source
  expect! (← s.checkBuildAndRun manifest) == exits 42
  discard <| s.write leaf (source.replace "helper()" "super::helper()")
  discard <| expectCode (← s.checkManifest manifest) "E_NAME"

@[test] def scalar_operators_and_pairs_share_typing_across_entry_forms : IO Unit := do
  let s ← Scratch.empty "shared value typing"
  let file := s.path / "main.vast"
  let compiler ← cli
  for prefixText in #["", "let _ = stringify!(force_tokens); "] do
    let write := fun body => s.write "main.vast" ("fn main() -> Int { " ++ prefixText ++ body ++ " }")
    discard <| write "let p = pair(-6, 7); let n: Nat = 3; let q: Pair<Nat> = pair(n, n);
      let one: Nat = n / pair_first(q);
      if pair_first(p) < 0 && 0 < n && () == () && int(one) == 1 {
        -pair_first(p) * pair_second(p) + (-7 / n) + (n / 2) + (7 / n)
      } else { 0 }"
    run (← compile s #[file.toString] true) .empty (exits 42)
    for (body, code) in #[("let _ = pair(true, false); 0", "E_TYPE"),
        ("let p: Pair<Nat> = pair(0, 1); 0", "E_TYPE"),
        ("let n: Nat = 1; let _ = pair(n, 1); 0", "E_TYPE"),
        ("let n: Nat = 1; let q: Nat = n / 2; 0", "E_TYPE"),
        ("let _ = true + false; 0", "E_OPERATOR"),
        ("let _ = pair(1, 2) == pair(1, 2); 0", "E_OPERATOR"),
        ("let n: Nat = 1; let _ = -n; 0", "E_TYPE")] do
      discard <| write body
      for mode in #["check", "build"] do
        let args := if mode == "build" then #["-o", (s.path / "invalid").toString] else #[]
        let out ← (((compiler.arg mode).arg file).args args).output
        discard <| expectCode out code
      expect! !(← (s.path / "invalid").pathExists)

@[test] def streamless_callbacks_work_with_and_without_macros : IO Unit := do
  let s ← Scratch.empty "streamless callbacks"
  let header := r#"
fn value() -> Int { 7 }
fn inc(x: Int) -> Int { x + 1 }
fn main() -> StdIO<Int> { "#
  let source := fun setup args => header ++ setup ++ "StdIO::from_fn(" ++ args ++ ") }"
  let withMacro := "let _ = stringify!(x); "
  for setup in #["", withMacro] do
    for (args, code) in #[("value", 7), ("inc, 41", 42)] do
      let entry ← s.write "main.vast" (source setup args)
      run (← compile s #[entry.toString]) .empty (exits code)
  for (args, code) in #[("inc", "E_ARITY"), ("value, 41", "E_ARITY"),
      ("fn(dst: &mut String) -> Int { 1 }", "E_FUNCTION"),
      ("fn(x: Int, y: Int) -> Int { x + y }, 1, 2", "E_FUNCTION")] do
    let entry ← s.write "main.vast" (source withMacro args)
    discard <| expectCode (← (((← cli).arg "check").arg entry).output) code

@[test] def action_expressions_without_streams_need_no_dependency : IO Unit := do
  let s ← Scratch.empty "pure actions"
  for (body, code) in #[
      ("if true { pure(1) } else { pure(2) }", 1),
      ("bind(pure(1), fn(x: Int) -> StdIO<Int> { pure(x + 1) })", 2),
      ("let m = pure(3); let n = 17; bind(m, pure)", 3),
      ("{ pure(4) }", 4), ("let m: StdIO<Int> = pure(5); m", 5)] do
    let entry ← s.write "main.vast" ("fn main() -> StdIO<Int> { " ++ body ++ " }")
    run (← compile s #[entry.toString]) .empty (exits code)

@[test] def a_manifest_entry_can_forward_to_an_action_in_an_external_module : IO Unit := do
  let s ← Scratch.empty "action forwarded by a plain root"
  let deps := "monad={path='" ++ ((← root) / "monad").toString ++ "'}"
  let helper := r#"
use monad::io::println;
use monad::error::exit_status;
use package::plain::answer;
fn print_value(out: &mut StdOut) -> Result<Int, IOError> !{io.stdout(out)} {
    println!("{}", answer());
    Ok(4)
}
pub fn task() -> StdIO<Int> !{result(io.stdout)} {
    bind(StdIO::from_fn(print_value), exit_status)
}"#
  let rootText := "mod plain; mod report; use report::task;\nfn main() -> StdIO<Int> { task() }"
  s.writePackage "app" rootText deps
  for name in ["app", "library"] do
    discard <| s.write (name ++ "/plain.vast") "pub fn answer() -> Int { 42 }"
    discard <| s.write (name ++ "/report/mod.vast") helper
  let want : Run := { status := 4, stdout := "42\n" }
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == want
  s.writePackage "library" "mod plain; mod report; pub use report::task;" deps
  s.writePackage "app" "use lib::task; fn main() -> StdIO<Int> { task() }"
    "lib={path='../library'}"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == want
  discard <| s.write "library/report/mod.vast" (helper.replace "pub fn task" "fn task")
  discard <| expectCode (← s.checkManifest "app/Vastitas.toml") "E_VISIBILITY"
  let entry ← s.write "pass.vast" r#"
fn pass(m: StdIO<Int>) -> StdIO<Int> { m }
fn main() -> StdIO<Int> { pass(pure(9)) }"#
  run (← compile s #[entry.toString]) .empty (exits 9)

@[test] def output_migration_distinguishes_dependencies_imports_and_format_arguments : IO Unit := do
  let s ← Scratch.empty "output migration help"
  let dep ← dependency
  for (text, flags, code, hint) in #[
      (application "Ok(0)", #[], "E_NAME", "--dep monad=./monad"),
      ((application "let _ = show!(1); Ok(0)").replace "use monad::io::show;" "",
        dep, "E_NAME", "use monad::io::show;"),
      (application "let answer = 42; println!(answer); Ok(0)",
        dep, "E_FORMAT", "println!(\"{answer}\")"),
      (application "println!(gcd(1071, 462)); Ok(0)",
        dep, "E_FORMAT", "println!(\"{}\", gcd(1071, 462))")] do
    let path ← s.write "main.vast" text
    let output ← (((← cli).args (#["check", path.toString] ++ flags))).output
    let message ← expectCode output code
    expect! message.contains hint, message
  let user ← s.write "main.vast" "macro println($x: expr) -> expr { quote { $x } }\nfn main() -> Int { println!(42) }"
  run (← compile s #[user.toString]) .empty (exits 42)

@[test] def explicit_conversions_and_complex_registers_in_result_callbacks : IO Unit := do
  let s ← Scratch.empty "converted"
  let program := application r#"
    let n = read::<Int>(input)?;
    float NativeFast {
        let x = show!(f64_of_int(n));
        let small = f32_of_int(16777217);
        let mut a: F32<CC> = complex(3.0, 4.0);
        let b: F32<CC> = complex(0.0, 2.0);
        let product = a * b;
        a = a / b;
        let projected = floor_int(imag_part(a));
        let ok = -(-a) == a && product != a && real_part(product) == -8.0;
        println!("{x} {small} {projected} {ok} {}", real_part(a));
    }
    Ok(42)"# "use monad::float;"
  run (← build s program) "9007199254740993\n".toUTF8 {
    status := 42
    stdout := "0x4340000000000000 0x4b800000 -2 true 0x40000000\n"
    stderr := "f64_of_int(n) = 0x4340000000000000\n" }

@[test] def native_float_statements_with_explicit_streams : IO Unit := do
  let s ← Scratch.empty "io scalar loop"
  let program := application r#"
    let mut y: F64<RR> = 1.0;
    let mut steps = 0;
    for i in 0..60 {
        float NativeFast {
            y = y * 0.5;
            if y < 1e-3 { println!("{i}"); break; }
        }
        steps = steps + 1;
        continue;
    }
    float NativeFast { y = y * 0.5; }
    let small = float NativeFast { y < 0.0005 };
    let z: F32<RR> = -0.0;
    let same = show!(y);
    println!("{small} {same} {z} {}", float NativeFast { 1.0 / z });
    Ok(steps)"# "use monad::float;"
  run (← build s program) .empty {
    status := 9
    stdout := "9\ntrue 0x3f40000000000000 0x80000000 0x80000000\n"
    stderr := "y = 0x3f40000000000000\n" }
  let early := application r#"
    let mut sum = 0;
    for i in 1..=2 {
        for j in 0..3 {
            let x = read::<Int>(input)?;
            if j == 0 { continue; }
            if x == 0 { break; }
            sum = sum + x;
        }
    }
    Ok(sum)"#
  let exe ← build s early
  run exe "10 2 0 10 3 4".toUTF8 (exits 9)
  run exe "10 2".toUTF8 (exits 1)
  for (body, code) in #[
      ("let x = float NativeFast { 1.0 }; let y = x + x; Ok(0)", "E_OPERATOR"),
      ("let a: F32<RR> = 1.0; let b: F64<RR> = 2.0; let y = float NativeFast { a + b }; Ok(0)", "E_TYPE"),
      ("let x = 0; x = 1; Ok(0)", "E_MUTABILITY"),
      ("let mut x = 0; read_token_into(input, &mut x)?; Ok(0)", "E_BORROW"),
      ("for i in 0..2 { let p = pure(1); break; } Ok(0)", "E_UNUSED"),
      ("let a = read_token(input)?; for i in 0..2 { println!(\"{a}\"); let _ = read_token(input)?; } Ok(0)", "E_BORROW"),
      ("break; Ok(0)", "E_LOOP")] do
    let file ← s.write "bad.vast" (application body "use monad::float;")
    discard <| expectCode (← ((← cli).args (#["check", file.toString] ++ (← dependency))).output) code
  let fake ← s.write "fake.vast" (program.replace "use monad::float;" "use monad::io as float;")
  discard <| expectCode (← ((← cli).args (#["check", fake.toString] ++ (← dependency))).output) "E_TYPE"

@[test] def formatting_evaluates_explicit_values_once_and_in_source_order : IO Unit := do
  let s ← Scratch.empty "format order"
  let exe ← build s (application r#"
    let name = "two";
    println!("{{}} {} {name} {}", show!(read::<Int>(input)?), show!(read::<Int>(input)?));
    println!("{}", read::<Int>(input)?);
    Ok(0)"#)
  run exe "1 2 3".toUTF8 {
    status := 0
    stdout := "{} 1 two 2\n3\n"
    stderr := "read::<Int>(input)? = 1\nread::<Int>(input)? = 2\n" }

@[test] def utf8_image_and_invalid_prefix_are_observable_from_source : IO Unit := do
  prepareStdlibPackage
  let s ← Scratch.empty "utf8 representation"
  let file ← s.write "entry.vast" r#"
use std::utf8::from_bytes;
use std::utf8::is_scalar;
use std::utf8::slice;
use std::utf8::encoded_width;
use monad::io::println;
use monad::error::exit_status;

fn program(out: &mut StdOut) -> Result<Int, IOError> !{io.stdout(out)} {
    let s = match from_bytes(&[65, 227, 129, 130]) { Ok(ok) => ok, Err(_) => "bad" };
    let p = match from_bytes(&[65, 192, 175]) { Ok(_) => 100, Err(e) => int(e.offset) };
    let valid = is_scalar(1114111) && !is_scalar(55296);
    let w = encoded_width(65536);
    let whole = match slice(&s, 0, s.byte_len()) { Some(y) => y, None => &s };
    let right = match whole.slice(1, 4) { Some(y) => y, None => &s };
    let empty = match right.slice(0, 0) { Some(y) => y == "", None => false };
    let invalid = match whole.slice(1, 3) { Some(_) => false, None => true };
    let wrong = match whole.slice(4, 1) { Some(_) => false, None => true };
    let past = match whole.slice(4, 5) { Some(_) => false, None => true };
    let cut = match right.slice(1, 3) { Some(_) => false, None => true };
    let bytes = right.as_bytes();
    let same = match from_bytes(bytes) { Ok(x) => x == right, Err(_) => false };
    println!("{right} {} {} {empty} {invalid} {wrong} {past} {cut} {same}", right.byte_len(), right.scalar_len());
    println!("{s} {} {} {} {} {} {p} {valid} {w}", s.byte_len(), s.scalar_len(), s.is_boundary(0), s.is_boundary(2), s.is_boundary(4));
    Ok(0)
}
fn main() -> StdIO<Int> { bind(StdIO::from_fn(program), exit_status) }"#
  let exe ← compile s (#[file.toString, "--dep", s!"std={(← root) / "stdlib"}"] ++ (← dependency))
  run exe .empty {status := 0, stdout := "あ 3 1 true true true true true true\nAあ 4 2 true false true 1 true 4\n"}

@[test] def packed_bytes_and_subslices_preserve_offsets_and_owners : IO Unit := do
  prepareStdlibPackage
  let s ← Scratch.empty "packed byte slices"
  let file ← s.write "entry.vast" r#"
use std::utf8::from_bytes;
use std::utf8::as_bytes;
use monad::io::println;
use monad::error::exit_status;
fn size(data: &[U8]) -> USize { data.len() }
fn use_buffer(dst: &mut [U8]) -> USize { dst.len() }
fn program(out: &mut StdOut) -> Result<Int, IOError> !{io.stdout(out)} {
    let content = "Aあ!";
    let view: &[U8] = as_bytes(&content);
    let a = match from_bytes(&view[1..4]) { Ok(x) => x, Err(_) => "bad" };
    let p = match from_bytes(&view[..3]) { Ok(_) => 99, Err(e) => int(e.offset) };
    let mut buf: Vec<U8> = [0, 128, 255];
    let n = use_buffer(&mut buf[1..]);
    let tail = &buf[2..];
    let x = match tail.get(0) { Some(b) => int(b), None => -1 };
    let owned = view.to_vec();
    let m = size(&owned);
    let empty = size(&buf[3..]);
    let full: Vec<U8> = [255; 4097];
    let y = match full[4096] { Some(b) => int(b), None => -1 };
    println!("{a} {p} {n} {x} {m} {empty} {y}");
    Ok(0)
}
fn main() -> StdIO<Int> { bind(StdIO::from_fn(program), exit_status) }"#
  let deps := #["--dep", s!"std={(← root) / "stdlib"}"] ++ (← dependency)
  run (← compile s (#[file.toString] ++ deps)) .empty {status := 0, stdout := "あ 1 2 255 5 0 255\n"}
  for (body, code) in #[
      ("let v: Vec<Int> = [65]; let x = from_bytes(v);", "E_TYPE"),
      ("let v: Vec<U8> = [256];", "E_TYPE"),
      ("let v: Vec<U8> = [0]; let x = use_buffer(&mut v);", "E_BORROW"),
      ("let mut v: Vec<U8> = [0]; let a = &v[..0]; let _ = use_buffer(&mut v); let _ = a;", "E_BORROW"),
      ("let mut v: Vec<U8> = [0]; let a = &mut v; let b = &mut v; let _ = a;", "E_BORROW"),
      ("let v: Vec<U8> = []; let w = v; let _ = v.len();", "E_MOVE"),
      ("let v: U64 = 18446744073709551616;", "E_TYPE")] do
    let bad ← s.write "bad.vast" ((← read file).replace "let content =" (body ++ " let content ="))
    discard <| expectCode (← ((← cli).args (#["check", bad.toString] ++ deps)).output) code

@[test] def token_borrow_and_into_have_distinct_eof_and_recovery_rules : IO Unit := do
  let s ← Scratch.empty "token recovery"
  let exe ← build s (application r#"
    let mut dst = "previous";
    let label = match read_token_into(input, &mut dst) {
        Ok(_) => 0,
        Err(IOError::UnexpectedEOF) => 1,
        Err(IOError::InvalidUTF8(e)) => int(e.offset),
        Err(_) => 99,
    };
    println!("{dst}:{label}");
    let last = match next_token(input)? { Some(t) => { println!("{t}"); 8 }, None => 9 };
    let more = match next_token_into(input, &mut dst)? { Some(_) => true, None => false };
    println!("{dst} {more}");
    Ok(last)"#)
  run exe "".toUTF8 { status := 9, stdout := "previous:1\nprevious false\n" }
  run exe "あ　A\nB".toUTF8 { status := 8, stdout := "あ:0\nA\nB true\n" }
  for invalid in #[#[0xc0, 0xaf], #[0xed, 0xa0, 0x80], #[0xf4, 0x90, 0x80, 0x80], #[0xe3, 0x81]] do
    let raw := "あ".toUTF8 ++ ByteArray.mk invalid ++ "　next".toUTF8
    run exe raw { status := 8, stdout := "previous:3\nnext\nprevious false\n" }
  let pad := String.ofList (List.replicate 65535 'x')
  run exe (pad ++ "あ　next").toUTF8 { status := 8, stdout := pad ++ "あ:0\nnext\n" ++ pad ++ "あ false\n" }

@[test] def delayed_callback_can_reborrow_a_tracked_input_across_bind : IO Unit := do
  let s ← Scratch.empty "delayed loan"
  let exe ← build s r#"
use monad::io::println;
use monad::error::exit_status;
pub fn take(input: &mut StdIn) -> Result<&String, IOError> !{io.stdin(input), borrow(input)} {
    read_token(input)
}
fn display(out: &mut StdOut, token: &String) -> Result<Int, IOError> !{io.stdout(out)} {
    println!("{token}");
    Ok(0)
}
fn consume(r: Result<&String, IOError>) -> StdIO<Result<Int, IOError>> {
    match r { Ok(t) => StdIO::from_fn(display, t), Err(e) => pure(Err(e)) }
}
pub fn operation() -> StdIO<Int> !{result(io.stdin, io.stdout)} {
    bind(bind(StdIO::from_fn(take), consume), exit_status)
}
fn main() -> StdIO<Int> { operation() }"#
  run exe "λ rest".toUTF8 { status := 0, stdout := "λ\n" }
  run exe .empty (exits 1)
  let entry ← read (s.path / "entry.vast")
  let direct ← build s (entry.replace "from_fn(take)" "from_fn(read_token)")
  run direct "token".toUTF8 { status := 0, stdout := "token\n" }

@[test] def returned_bounds_substitute_the_actual_computation_across_functions : IO Unit := do
  let s ← Scratch.empty "effect substitution"
  let src := r#"
use monad::io::show;
use monad::io::println;
use monad::error::exit_status;
fn log(err: &mut StdErr, x: Int) -> Result<Int, IOError> !{io.stderr(err)} {
    Ok(show!(x))
}
fn after(x: Int) -> StdIO<Int> {
    bind(StdIO::from_fn(log, x), exit_status)
}
fn relay(m: StdIO<Int>) -> StdIO<Int> { bind(m, pure) }
pub fn with_log(p: Bool, m: StdIO<Int>) -> StdIO<Int> !{result(effects(m), io.stderr)} {
    if p { bind(relay(m), after) } else { m }
}
fn output(out: &mut StdOut) -> Result<Int, IOError> !{io.stdout(out)} {
    println!("first");
    Ok(5)
}
pub fn silent() -> StdIO<Int> !{result()} { relay(pure(2)) }
pub fn run() -> StdIO<Int> !{result(io.stdout, io.stderr)} {
    with_log(true, bind(StdIO::from_fn(output), exit_status))
}
fn main() -> StdIO<Int> { run() }"#
  let exe ← build s src
  run exe .empty { status := 5, stdout := "first\n", stderr := "x = 5\n" }
  let nested := r#"
pub fn relay(m: StdIO<Int>) -> StdIO<Int> !{result(effects(m))} { m }
pub fn pass(m: StdIO<StdIO<Int>>) -> StdIO<Int> !{result(effects(m))} {
    bind(m, relay)
}
pub fn wrap() -> StdIO<Int> !{result()} { pass(pure(pure(11))) }
fn main() -> StdIO<Int> { wrap() }"#
  run (← build s nested) .empty (exits 11)
  for bad in #[
      src.replace "effects(m), io.stderr" "io.stderr",
      src.replace "effects(m), io.stderr" "effects(m)",
      src.replace "effects(m)" "effects(p)",
      src.replace "effects(m)" "effects(m), effects(m)",
      src.replace "effects(m)" "effects(unknown)",
      src.replace "result(io.stdout, io.stderr)" "result(io.stderr)",
      src.replace "result(io.stdout, io.stderr)" "result(io.stdout)",
      nested.replace "result(effects(m))" "result()"] do
    let entry ← s.write "entry.vast" bad
    let args := #[entry.toString] ++ (← dependency)
    discard <| expectCode (← (((← cli).arg "check").args args).output) "E_EFFECT"
    discard <| expectCode (← ((((← cli).arg "build").args args).arg "-o" |>.arg (s.path / "bad")).output)
      "E_EFFECT"

@[test] def continuation_cannot_retain_a_token_across_another_input_borrow : IO Unit := do
  let s ← Scratch.empty "lifetime substitution in bind"
  let src := r#"
use monad::error::exit_status;
fn second(input: &mut StdIn, prev: &String) -> Result<Int, IOError> !{io.stdin(input)} {
    let next = read_token(input)?;
    Ok(if prev == next { 1 } else { 0 })
}
fn relay(t: &String) -> StdIO<Result<Int, IOError>> { StdIO::from_fn(second, t) }
fn next_action(r: Result<&String, IOError>) -> StdIO<Result<Int, IOError>> {
    match r { Ok(t) => relay(t), Err(e) => pure(Err(e)) }
}
fn main() -> StdIO<Int> {
    bind(bind(StdIO::from_fn(read_token), next_action), exit_status)
}"#
  let entry ← s.write "entry.vast" src
  let args := #[entry.toString] ++ (← dependency)
  discard <| expectCode (← (((← cli).arg "check").args args).output) "E_BORROW"
  discard <| expectCode (← ((((← cli).arg "build").args args).arg "-o" |>.arg (s.path / "bad")).output)
    "E_BORROW"

@[test] def control_operands_end_before_their_suffixes_and_infix_operators : IO Unit := do
  let s ← Scratch.empty "match as an operand"
  let exe ← build s (application r#"
    let x = match { true } { true => value(7), false => value(0) }?;
    let y = match x == 7 { true => "α", false => "xyz" }.byte_len();
    let z = if { x == 7 } { 1 } else { 0 } + 2;
    Ok(x + int(y) + z)"# "fn value(n: Int) -> Result<Int, IOError> { Ok(n) }")
  run exe .empty (exits 12)

@[test] def expression_fragments_distinguish_type_lists_from_comparisons : IO Unit := do
  let s ← Scratch.empty "expression fragments"
  let src ← s.write "fragments.vast" r#"
macro accept($x:expr) -> expr { quote { 1 } }
macro both($x:expr, $y:expr) -> expr { quote { if $x && $y { 2 } else { 0 } } }
fn main() -> Int {
    let a = accept!(match true { true => f::<Result<Int, IOError>>(), false => 0 });
    let b = accept!(f(-fn() -> Result<Int, IOError> { Ok(0) }, 2));
    a + b + both!(1 < 2, 4 > 3)
}"#
  run (← compile s #[src.toString]) .empty (exits 4)
  discard <| s.write "fragments.vast" r#"
macro accept($x:expr) -> expr { quote { 1 } }
fn main() -> Int { accept!(fn() -> Bool { 1 < 2 < 3 }) }"#
  discard <| expectCode (← ((← cli).args #["check", src.toString]).output) "E_MACRO"

@[test] def integer_batches_are_exact_stop_at_the_first_failure_and_keep_the_tail : IO Unit := do
  let s ← Scratch.empty "integer batch"
  let exe ← build s (application r#"
    let n = read::<Int>(input)?;
    let first = match read_vec::<I64>(input, n) {
        Ok(xs) => match xs.get(0) { Some(v) => int(v), None => 0 },
        Err(IOError::InvalidInteger) => 1,
        Err(IOError::OutOfRange) => 2,
        Err(_) => 3,
    };
    let rest = read_token(input)?;
    println!("{first}:{rest}");
    Ok(0)"#)
  for (input, expected) in #[
      ("0 END", "0:END"), ("-1 A", "2:A"), ("1 9223372036854775807 END", "9223372036854775807:END"),
      ("2 -9223372036854775808 0 B", "-9223372036854775808:B"),
      ("4 1 xx 4 8 END", "1:4"), ("2 9223372036854775808 LAST", "2:LAST")] do
    run exe input.toUTF8 { status := 0, stdout := expected ++ "\n" }
  run exe "3 1 2".toUTF8 (exits 1)
  let big := "1" ++ String.ofList (List.replicate 200 '0')
  let exact ← build s (application r#"
    let xs = read_vec::<Int>(input, 1)?;
    let value = match xs.get(0) { Some(x) => x + 1, None => 0 };
    println!("{value}");
    Ok(0)"#)
  run exact big.toUTF8 { status := 0, stdout := "1" ++ String.ofList (List.replicate 199 '0') ++ "1\n" }

@[test] def i64_storage_preserves_extremes_and_does_not_skip_invalid_suffixes : IO Unit := do
  let s ← Scratch.empty "packed I64"
  let exe ← build s (application r#"
    let xs: Vec<I64> = [-9223372036854775808, 0, 9223372036854775807];
    let lo = match xs[0] { Some(x) => int(x), None => 0 };
    let hi = match xs[2] { Some(x) => int(x), None => 0 };
    let a = read::<I64>(input)?;
    let b = read::<I64>(input)?;
    let offset = match read_vec::<I64>(input, 2) {
        Err(IOError::InvalidUTF8(e)) => int(e.offset),
        Err(_) => 0,
        Ok(_) => 1,
    };
    let tail = read_token(input)?;
    println!("{lo} {hi} {a} {b} {offset} {tail}");
    Ok(0)"#)
  for size in #[0, 65530, 65533, 65534, 65535, 65536] do
    let before := (String.ofList (List.replicate size ' ') ++ "-5　00001 22 34").toUTF8
    let data := before ++ ByteArray.mk #[0xa0] ++ "X END".toUTF8
    run exe data { status := 0, stdout := s!"-9223372036854775808 9223372036854775807 -5 1 {before.size} END\n" }

private def redirect (exe : FilePath) (redirection : String) (n : String := "") : IO Run := do
  let command := (Command.new "/bin/sh").args #["-c", "exec \"$1\" " ++ redirection, "sh", exe.toString]
  ran (← (command.stdin n.toUTF8).output)

@[test] def host_orders_streams_preserves_failure_and_propagates_at_the_next_write : IO Unit := do
  let s ← Scratch.empty "flush failures"
  let source := application r#"
    let n = read::<Int>(input)?;
    println!("first");
    report(&mut err, 42)?;
    if n == 2 { println!("second"); } else { () };
    if n == 3 { flush(out)?; } else { () };
    Ok(n)"# r#"
fn report(log: &mut StdErr, x: Int) -> Result<Unit, IOError> !{io.stderr(log)} {
    let _ = show!(x);
    Ok(())
}"#
  let exe ← build s ((source.replace "use monad::error::exit_status;" r#"
fn exit_status(r: Result<Int, IOError>) -> StdIO<Int> {
    match r { Ok(code) => pure(code), Err(_) => pure(17) }
}"#))
  expect! (← redirect exe "2>&1" "2") == {status := 2, stdout := "first\nx = 42\nsecond\n"}
  expect! (← redirect exe "2>&-" "0") == {status := 17, stdout := "first\n"}
  for (n, code) in #[("0", 1), ("7", 7), ("2", 17), ("3", 17)] do
    expect! (← redirect exe ">&-" n) == {status := code, stderr := "x = 42\n"}

@[test] def indexed_streams_preserve_a_nonzero_status_on_a_failed_final_flush : IO Unit := do
  let s ← Scratch.empty "indexed flush"
  for (result, status) in #[("0", 1), ("256", 1), ("7", 7), ("-1", 255)] do
    let source := r#"
fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(out: &mut StdOut, log: &mut StdErr) -> Int
        !{io.stdout(out), io.stderr(log)} {
        out.write_line_or_exit(41);
        let x = log.show_or_exit(42);
        STATUS
    })
}"#
    let file ← s.write "indexed.vast" (source.replace "STATUS" result)
    let exe ← compile s #[file.toString]
    expect! (← redirect exe ">&-") == {status, stderr := "42 = 42\n"}
    expect! (← redirect exe "2>&-") == {status := 1, stdout := "41\n"}
  let file ← s.write "final.vast" r#"
fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} {
        out.write_line_or_exit(123);
        9
    })
}"#
  expect! (← redirect (← compile s #[file.toString]) ">&-") == exits 9

@[test] def a_host_input_failure_is_sticky_and_never_mutates_the_destination : IO Unit := do
  let s ← Scratch.empty "sticky input"
  let exe ← build s (application r#"
    let mut dst = "original";
    let first = match read_token_into(input, &mut dst) { Err(IOError::ReadFault(a)) => int(a), Err(_) => -1, Ok(_) => -1 };
    let empty = read_vec::<Int>(input, 0)?;
    let second = match read::<I64>(input) { Err(IOError::ReadFault(b)) => int(b), Err(_) => -2, Ok(_) => -2 };
    let same = first == second && first > 0 && empty.len() == 0;
    println!("{dst} {same}");
    Ok(0)"#)
  expect! (← redirect exe "<&-") == { status := 0, stdout := "original true\n" }

@[test] def interrupted_transfers_and_mid_token_faults_obey_the_host_contract : IO Unit := do
  let s ← Scratch.empty "short transfers"
  let exe := s.path / "faults"
  let repo ← root
  -- Use the production boxed runtime, including its initialization and
  -- status conversion. Interpose only the test's stream primitives.
  let wrapper ← s.write "observe" ("#!/bin/sh\nset -eu\n" ++
    "for arg do case \"$arg\" in */runtime.o) cp \"$(dirname \"$arg\")/runtime.ll\" \"$OBSERVE\" ;; esac; done\n" ++
    "exec cc \"$@\"\n")
  chmod wrapper "700"
  let source := repo / "tests/fixtures/stdio-input/batch.vast"
  let runtime := s.path / "runtime.ll"
  let build := (← cli).args (#["build", source.toString] ++ (← dependency))
  success (← (build.args #["--native-cc", wrapper.toString,
    "-o", (s.path / "probe").toString] |>.env "OBSERVE" runtime).output)
  let mut ir ← IO.FS.readFile runtime
  for name in #["read","write","isatty"] do
    expect! ir.contains s!"@{name}("
    ir := ir.replace s!"@{name}(" s!"@fixture_{name}("
  IO.FS.writeFile runtime ir
  let cc := (Command.new "leanc").within repo
  success (← (cc.args #["-O2", "tests/fixtures/stdio-input/faults.c",
    runtime.toString, "-o", exe.toString]).output)
  for scenario in #["batch", "drain", "token", "split", "write", "failure"] do
    success (← ((Command.new exe).arg scenario).output)

@[test] def invalid_expansions_loans_obligations_and_effects_fail_before_build : IO Unit := do
  let s ← Scratch.empty "negative effects"
  let out ← s.write "previous" "keep me"
  let cases := #[
    ("macro b($(, $t:tt)*) -> expr { quote { 1 } } fn main() -> Int { 0 }", "E_MACRO"),
    ("macro b($a:expr, $(, $t:expr)*) -> expr { quote { 1 } } fn main() -> Int { 0 }", "E_MACRO"),
    ("fn main() -> Int { match true { true => 1 } }", "E_MATCH"),
    (application "let _ = read_vec::<Int>(input, read::<Int>(input)?)?; Ok(0)", "E_BORROW"),
    (application "Ok(0)" r#"
fn take(m: StdIO<Int>, n: Int) -> StdIO<Int> { m }
fn bad(s: &mut StdIn) -> Result<StdIO<Int>, IOError> !{io.stdin(s)} {
    Ok(take(pure(1), read::<Int>(s)?))
}"#, "E_UNUSED"),
    (application r#"
    let a = read_token(input)?;
    let part = a.slice(1, 4);
    let _ = read_token(input)?;
    match part { Some(t) => { println!("{t}"); Ok(0) }, None => Ok(1) }"#, "E_BORROW"),
    (application "Ok(0)" r#"
fn escaping() -> Option<&String> {
    let s = "fixed";
    s.slice(0, 1)
}"#, "E_BORROW"),
    (application "println!(42); Ok(0)", "E_FORMAT"),
    (application "println!(\"{unknown}\"); Ok(0)", "E_NAME"),
    (application "println!(\"{}\", 1, 2); Ok(0)", "E_FORMAT"),
    (application "println!(\"{:08b}\", true); Ok(0)", "E_FORMAT"),
    (application "show!(42); Ok(0)", "E_STATEMENT"),
    (application "let _ = read_token(input); Ok(0)", "E_UNUSED"),
    (application "let _ = pure(1); Ok(0)", "E_UNUSED"),
    (application "let a = pure(1); let _ = read_token(input)?; Ok(0)", "E_UNUSED"),
    (application "let a = read_token(input)?; let _ = read_token(input)?; println!(\"{a}\"); Ok(0)", "E_BORROW"),
    (application "let t = read_token(input)?; let _ = read_vec::<Int>(input, 1)?; let _ = t; Ok(0)", "E_BORROW"),
    (application "Ok(0)" "fn unused() -> Result<Int, IOError> { Ok(show!(42)) }", "E_EFFECT"),
    (application "Ok(0)" "pub fn action() -> StdIO<Int> { pure(0) }", "E_EFFECT"),
    (application "Ok(0)" "fn action() -> StdIO<Int> !{result(io.stdout, io.stdout)} { loop {} pure(0) }", "E_EFFECT"),
    (application "Ok(0)" "fn unused(x: &mut StdErr) -> Int !{io.stderr(x)} { show!(1) }", "E_RESULT"),
    (application "Ok(0)" "fn unused(r: Result<Int, IOError>) -> Int { match r { Ok(x) => x } }", "E_MATCH"),
    (application "Ok(0)" "fn unused() -> StdIO<Int> { let m = pure(1); let n = bind(m, pure); bind(m, pure) }", "E_MOVE"),
    (application "Ok(0)" "fn unused(s: &mut StdIn) -> Int !{io.stdin(t)} { 0 }", "E_EFFECT"),
    (application "Ok(0)" "fn unused() -> Int { let program = 3; program }", "E_DUPLICATE"),
    (application "Ok(0)" "fn unused(show: Int) -> Int { show }", "E_DUPLICATE"),
    (application "Ok(0)" "use right as left; use left as right;", "E_CYCLE"),
    (application "Ok(0)" "use monad::io::println as stringify;", "E_RESERVED"),
    (application "Ok(0)" "macro unused() -> expr { quote { || } }", "E_MACRO"),
    (application "Ok(0)" "macro bad($e: expr) -> expr { quote { $missing } }", "E_MACRO"),
    (application "Ok(ambiguous!(1, 2))" r#"
macro ambiguous($a: expr, $b: expr) -> expr { quote { 0 } }
macro ambiguous($($x: literal),+) -> expr { quote { 1 } }"#, "E_MACRO"),
    (application "Ok(both!(1, 2))" r#"
macro both($a: literal, $b: expr) -> expr { quote { 0 } }
macro both($a: expr, $b: literal) -> expr { quote { 1 } }"#, "E_MACRO")]
  for (source, code) in cases do
    let file ← s.write "entry.vast" source
    let args := #[file.toString] ++ (← dependency)
    let checked ← (((← cli).arg "check").args args).output
    unless !checked.success && checked.err.contains code do
      Harness.fail here% s!"expected {code}, got {checked.err} for {source}"
    discard <| expectCode (← ((((← cli).arg "build").args args).arg "-o" |>.arg out).output) code
    expect! (← read out) == "keep me"

@[test] def vector_literals_after_blocks_and_indices_on_block_results : IO Unit := do
  let s ← Scratch.empty "block and vector"
  let program := application r#"
    let xs = { if true {} else {} [38,] };
    let ys = { float NativeFast {} [] };
    let zs = { float NativeFast {} [1, 2] };
    let mut count = 0;
    for i in float NativeFast { 0 }..float NativeFast { 1 } { count = count + 1; }
    let ws = { for i in 0..1 {} [0] };
    let chosen = { if true { xs } else { ys } [0] };
    let n = match chosen { Some(x) => x, None => 0 };
    Ok(n + count + int(zs.len()) + int(ws.len()))"# "use monad::float;"
  run (← build s program) .empty (exits 42)

@[test] def vector_literals_infer_int_elements_without_a_macro_or_dependency : IO Unit := do
  let s ← Scratch.empty "inferred vectors"
  for (source, code) in #[
      ("fn main() -> Int { let xs = [1, 2]; int(xs.len()) }", 2),
      ("fn main() -> Int { int([].len()) + int(len([3, 4, 5])) }", 3),
      ("fn main() -> StdIO<Int> !{result()} { pure(int([7].len())) }", 1)] do
    let file ← s.write "main.vast" source
    run (← compile s #[file.toString]) .empty (exits code)
  let file ← s.write "main.vast" "fn main() -> Int { let xs = [1, true]; int(xs.len()) }"
  discard <| expectCode (← (((← cli).arg "check").arg file).output) "E_TYPE"

@[test] def plain_source_checks_statements_strings_and_boolean_coverage : IO Unit := do
  let s ← Scratch.empty "value statements"
  let src ← s.write "plain.vast" r#"
fn ping() -> Unit { () }
fn main() -> Int { ping(); (); let _ = 23; let _ = 42; 7 }"#
  run (← compile s #[src.toString]) .empty (exits 7)
  for (source, diagnostic) in #[
      (r#"fn main() -> Int { "abc" }"#, "1:20: E_TYPE: expected Int, found String"),
      (r#"fn main() -> Int { "a\qb" }"#, "1:20: E_LEX: unknown string escape"),
      (r#"fn main() -> Int { "\u001b[2J\u001b]8;;http://example.invalid\u0007click\u001b]8;;\u0007" }"#,
       "1:20: E_LEX: unknown string escape"),
      ("fn main() -> Int { match true { true => 1 } }", "1:20: E_MATCH: nonexhaustive match"),
      ("fn main() -> Int { let x = 1; x; 0 }", "E_STATEMENT")] do
    discard <| s.write "plain.vast" source
    let failed ← ((← cli).args #["check", src.toString]).output
    expect! !failed.success && failed.err.contains diagnostic && !failed.err.contains "\x1b", failed.err

@[test] def token_declaration_and_nesting_limits_include_unselected_syntax : IO Unit := do
  let s ← Scratch.empty "effect limits"
  let compiler ← cli
  let check := fun (src : String) (over : Bool) => do
    let file ← s.write "entry.vast" src
    let output ← ((compiler.arg "check").arg file).output
    if over then discard <| expectCode output "E_LIMIT"
    else success output
  let quoteText := fun (body : String) => "fn main() -> Int { let _ = stringify!(" ++ body ++ "); 0 }"
  -- 17 fixed tokens, including the function and stringify delimiters.
  for n in #[1024, 16384, 65536, 65537] do
    check (quoteText (String.join (List.replicate (n-17) "x "))) (n > 65536)
  let trees := "macro m($($t: tt)*) -> expr { quote { stringify!($($t)*) } }\n"
  check (trees ++ "fn main() -> Int { let _ = m!(" ++
    String.join (List.replicate 256 "x + ") ++ "y); 0 }") false
  for depth in #[8, 32, 62, 63] do
    check (quoteText (String.ofList (List.replicate depth '(') ++ "x" ++
      String.ofList (List.replicate depth ')'))) (depth > 62)
  let declarations := String.join <| (List.range 4095).map fun i => s!"fn f{i}() -> Int \{ 0 }\n"
  check (declarations ++ quoteText "") false
  check (declarations ++ "macro m() -> expr { quote { 1 } }\nmacro m() -> expr { quote { 2 } }\n") true
  check "macro again() -> expr { quote { again!() } }\nfn main() -> Int { again!() }" true

@[test] def effect_revisions_include_original_files_and_expansion_inputs : IO Unit := do
  let s ← Scratch.empty "effect revision"
  let original := application "println!(\"{}\", twice!(21)); Ok(0)"
      "macro twice($x: expr) -> expr { quote { $x * 2 } }"
  let entry ← s.write "entry.vast" original
  let args := #[entry.toString] ++ (← dependency)
  let check := ((← cli).arg "check").args args
  let printed ← (check.arg "--print-function-revision").output
  success printed
  let revision := s.path / "revision.json"
  IO.FS.writeBinFile revision printed.stdout
  let opts := #["--expect-function-revision", revision.toString]
  let build := ((← cli).arg "build").args (args ++ opts ++ #["-o", (s.path / "program").toString])
  success (← (check.args opts).output)
  success (← build.output)
  for src in #[original.replace "* 2" "* 3", original.replace "21" "20", original ++ "// changed\n"] do
    discard <| s.write "entry.vast" src
    discard <| expectCode (← (check.args opts).output) "E_FUNCTION_REVISION"
    discard <| expectCode (← build.output) "E_FUNCTION_REVISION"
  run (s.path / "program") .empty {status := 0, stdout := "42\n"}

@[test] def every_action_checks_the_same_mixed_package : IO Unit := do
  let s ← Scratch.empty "mixed source checking"
  let lib := "pub macro identity($x: expr) -> expr { quote { $x } }\nfn unused() -> Int { identity!(1) }"
  s.writePackage "library" lib ""
  s.writePackage "app" "fn main() -> Int { 42 }" "tools={path='../library'}"
  let cmd ← s.command "check" "app/Vastitas.toml"
  let wire ← capturedWire cmd 10
  let target := #["x86_64-unknown-linux-gnu", "e-m:e-i64:64-n8:16:32:64-S128"]
  let actions := #[#["check"], #["check-entry"], #["function-revision"], #["census"],
    #["midir-dump"] ++ target, #["llvm-check"] ++ target, #["llvm-build"] ++ target]
  let proof := #["llvm-proof-input"] ++ target
  let revision := (← kernel wire "function-revision")["function_revision"]
  expect! revision["input"] == wire
  let replay ← Place.of wire
  replay["expected_function_revision"].set revision
  for args in actions do
    let response ← kernelWithArgs (← replay.get) args
    expect! response["ok"] == true && response["function_revision_matched"] == true, response.compress
  assertWireRejected (← kernelWithArgs (← replay.get) proof) "E_ARGUMENT"
  let generated ← kernelWithArgs wire (#["llvm-build"] ++ target)
  expect! generated["llvm"] == (← kernelWithArgs wire proof)["llvm"]
  discard <| s.write "library/main.vast" (lib.replace "identity!(1)" "identity!(false)")
  let bad ← capturedWire cmd 10
  for args in actions.push proof do
    assertWireRejected (← kernelWithArgs bad args) "E_TYPE"
  discard <| s.write "library/main.vast" lib
  discard <| s.write "app/main.vast" "pub fn answer() -> Int { 42 }"
  let library ← capturedWire cmd 10
  expect! (← kernel library "check")["ok"] == true
  assertWireRejected (← kernel library "check-entry") "E_MAIN"
  expect! (← kernelWithArgs library (#["llvm-check"] ++ target))["llvm"]["kind"] == "library"
  assertWireRejected (← kernelWithArgs library (#["llvm-build"] ++ target)) "E_MAIN"

@[test] def proof_inputs_of_indexed_entries_retain_every_macro_dependency : IO Unit := do
  let s ← Scratch.empty "complete proof revision"
  let original := "pub macro identity($x: expr) -> expr { quote { $x } }\nfn unused() -> Int { identity!(1) }"
  s.writePackage "library" original ""
  s.writePackage "app" "fn main() -> Int { 42 }" "tools={path='../library'}"
  let cmd ← s.command "check" "app/Vastitas.toml"
  let triple := "aarch64-apple-darwin"
  let layout := "e-m:o-i64:64-n32:64-S128"
  let proof := cmd.args #["--llvm-proof-input", "--target-triple", triple, "--data-layout", layout]
  let wire ← capturedWire cmd 10
  let out ← proof.output
  success out
  let published ← parseBytes out.stdout
  expect! published["revision"]["input"] == wire
  expect! wire["root_source"]["files"][2]["text"] == original
  let p ← Place.of wire
  p["effects"]["files"][0]["tokens"][1][0].set (json% "injected")
  let args := #["llvm-proof-input", triple, layout]
  assertWireRejected (← kernelWithArgs (← p.get) args) "E_PROTOCOL"
  let bad ← Place.of wire
  bad["root_source"]["files"][2]["text"].set (Lean.toJson (original.replace "identity!(1)" "identity!(2)"))
  assertWireRejected (← kernelWithArgs (← bad.get) args) "E_PROTOCOL"
  discard <| s.write "library/main.vast" (original.replace "identity!(1)" "identity!(2)")
  let changed ← proof.output
  success changed
  let after ← parseBytes changed.stdout
  expect! after["llvm"] == published["llvm"]
  expect! after["revision"] != published["revision"]
  discard <| s.write "library/main.vast" (original.replace "identity!(1)" "identity!(true)")
  discard <| expectCode (← proof.output) "E_TYPE"

@[test] def the_kernel_replays_the_physical_file_table_and_canonical_token_spans : IO Unit := do
  let s ← Scratch.empty "effect protocol"
  let source ← s.write "entry.vast" (application "println!(\"{}\", 42); Ok(0)")
  let args := #[source.toString] ++ (← dependency)
  let wire ← capturedWire (((← cli).arg "check").args args) 10
  let mutations : Array (Place → IO Unit) := #[
    fun p => p["effects"]["files"][0]["tokens"][0][0].set (json% "fake"),
    fun p => p["effects"]["files"][0]["tokens"][0][1].set (json% 0),
    fun p => p["effects"]["files"][0]["package"].set (json% "other"),
    fun p => p["effects"]["files"][0]["path"].set (json% ["other"]),
    fun p => p["effects"]["files"][0]["offset"].set (json% 0),
    fun p => p["effects"]["flat"].set (json% false),
    fun p => p["effects"]["files"].set (json% [])]
  let triple := "aarch64-apple-darwin"
  let layout := "e-m:o-i64:64-n32:64-S128"
  let preview ← kernelWithArgs wire #["llvm-check", triple, layout]
  expect! preview["ok"] == true && preview["llvm"]["kind"] == "program"
  expect! preview["llvm"]["runtime"] == (json% ["exact", "stdio"])
  expect! preview["llvm"]["official_kernel_checked"] == false
  expect! preview == (← kernelWithArgs wire #["llvm-build", triple, layout])
  for flags in #[#["census"], #["llvm-proof-input", triple, layout], #["midir-dump", triple, layout]] do
    assertWireRejected (← kernelWithArgs wire flags) "E_UNSUPPORTED"
  for flags in #[#["check"], #["check-entry"], #["llvm-check", triple, layout],
      #["llvm-build", triple, layout], #["function-revision"]] do
    expect! (← kernelWithArgs wire flags)["ok"] == true
    for change in mutations do
      let p ← Place.of wire
      change p
      assertWireRejected (← kernelWithArgs (← p.get) flags) "E_PROTOCOL"

end Vastitas.Test.StdIO
