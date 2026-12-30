import tests.common

/-! Standard-library inclusion is source composition, with independent checking. -/
namespace Vastitas.Test.Stdlib

open Lean (Json toJson)
open System (FilePath)

def library (name : String) : IO FilePath := do
  return (← root) / "stdlib/src/arithmetic" / name

def failure (output : Output) (expected : String) : IO String := do
  expect! !output.success, "unexpected successful compilation"
  if expected.startsWith "E_" then
    return (← expectDiagnostic output expected)
  let error := output.err
  expect! error.contains expected, s!"expected {expected.quote}: {error}"
  return error

@[test] def generated_package_preserves_comment_boundaries_in_native_programs : IO Unit := do
  let scratch ← Scratch.empty "stdlib"
  let root ← root
  IO.FS.createDirAll (scratch.path / "scripts")
  copyFile (root / "scripts/build_stdlib_package.py")
      (scratch.path / "scripts/build_stdlib_package.py")
  for name in #["utf8","path","ffi","os","os/unix","os/unix/ffi"] do
    let dir := "stdlib/src/" ++ name
    IO.FS.createDirAll (scratch.path / dir)
    copyFile (root / dir / "mod.vast") (scratch.path / dir / "mod.vast")
  let sources := scratch.path / "stdlib/src/arithmetic"
  IO.FS.createDirAll sources
  for name in #["int", "nat", "generic"] do
    copyFile (← library s!"{name}.vast") (sources / s!"{name}.vast")
  let original ← read (sources / "int.vast")
  -- These separators are line boundaries to Python. The generator must keep
  -- their bytes so that the lexer rejects them instead of exposing code.
  let comments :=
      String.join (#['\r', '\x0b', '\x0c', '\x1c', '\x1d', '\x1e', '\u0085', '\u2028', '\u2029'].map
          (fun separator => s!"    // ignored{separator} + 100\n")).toList
  let changed := original.replaceFirst "left + right" s!"left\n{comments}    + right"
  expect! changed != original
  write (sources / "int.vast") changed
  write (scratch.path / "stdlib/Vastitas.toml")
      s!"[package]\nedition = \"2026\"\nname='stdlib'\nversion='0.1.0'\nroot='target/package/lib.vast'\n[dependencies]\ngeometry_library=\{path='{root / "stdlib/src/geometry"}'}\ndifferential_library=\{path='{root / "stdlib/src/differential"}'}\nlinalg_library=\{path='{root / "stdlib/src/linalg"}'}\ncategory_library=\{path='{root / "stdlib/src/category"}'}\nalgebra_library=\{path='{root / "stdlib/src/algebra"}'}\n"
  discard <| scratch.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname='app'\nversion='0.1.0'\nroot='package.vast'\n[dependencies]\nstd={path='stdlib'}\n"
  discard <| scratch.write "flat.vast" "fn main() -> Int { self::add(2, 3) }"
  discard <| scratch.write "package.vast"
      "use std::arithmetic::generic::add as promoted_add;\nfn main() -> Int { promoted_add(2, 3) }"
  for args in #[#[], #["--check"]] do
    success
        (← (Command.new "python3").arg (scratch.path / "scripts/build_stdlib_package.py")
            |>.args args
            |>.output)
  let generated ← read (scratch.path / "stdlib/target/package/arithmetic/integers.vast")
  expect! generated.contains comments
  for args in #[#["flat.vast", "--lib"], #["--manifest-path", "Vastitas.toml"]] do
    let mut command ← cli
    command := command.within scratch.path |>.arg "check" |>.args args
    if (← args[0]?.must) == "flat.vast" then
      command := command.arg (sources / "int.vast")
    discard <| failure (← command.output) "E_LEX: unsupported line separator"
  -- CRLF and ordinary Unicode comment text remain supported in both forms.
  write (sources / "int.vast")
      (original.replaceFirst "left + right" "left\r\n    // 日本語 + 100\r\n    + right")
  success
      (← (Command.new "python3").arg (scratch.path / "scripts/build_stdlib_package.py") |>.output)
  for package in #[false, true] do
    for mode in #["check", "build"] do
      let mut command ← cli
      command := command.within scratch.path |>.arg mode
      if package then
        command := command.args #["--manifest-path", "Vastitas.toml"]
      else
        command := command.arg "flat.vast"
        for name in #["int", "nat", "generic"] do
          command := command.arg "--lib" |>.arg (sources / s!"{name}.vast")
      if mode == "build" then
        command := command.args #["-o", "program"]
      success (← command.output)
      if mode == "build" then
        let output ← (Command.new (scratch.path / "program")).output
        expect! (← ran output) == exits 5

@[test] def native_standard_arithmetic_handles_integer_and_natural_boundaries : IO Unit := do
  let scratch ← Scratch.empty "stdlib"
  let source ← scratch.write "arithmetic app.vast" r#"
fn main() -> Int {
    let negative: Int = -123456789012345678901234567890;
    let integers_ok =
        int_abs(negative) == 123456789012345678901234567890 &&
        int_neg(negative) == 123456789012345678901234567890 &&
        int_abs(0) == 0 && int_neg(0) == 0 && int_abs(17) == 17 &&
        int_add(negative, 123456789012345678901234567890) == 0 &&
        int_sub(2, 5) == -3 && int_mul(-7, 6) == -42 &&
        int_mul(negative, 0) == 0 &&
        int_min(-4, 9) == -4 && int_min(9, -4) == -4 &&
        int_max(-4, 9) == 9 && int_max(9, -4) == 9 &&
        int_min(-4, -4) == -4 && int_max(0, 0) == 0;
    let naturals_ok =
        nat_add(20, 22) == 42 && nat_add(0, 0) == 0 &&
        nat_sub(2, 5) == 0 && nat_sub(5, 2) == 3 &&
        nat_sub(0, 0) == 0 && nat_sub(5, 5) == 0 &&
        nat_mul(7, 6) == 42 && nat_mul(123456789012345678901234567890, 0) == 0 &&
        nat_min(2, 5) == 2 && nat_min(5, 2) == 2 && nat_min(3, 3) == 3 &&
        nat_max(2, 5) == 5 && nat_max(5, 2) == 5 && nat_max(0, 0) == 0;
    if integers_ok && naturals_ok { int_add(40, 2) } else { -1 }
}
"#
  let result ← (← cli).arg "check"
      |>.arg "--lib"
      |>.arg (← library "nat.vast")
      |>.arg source
      |>.arg "--lib"
      |>.arg (← library "int.vast")
      |>.output
  success result
  let output := scratch.path / "arithmetic program"
  let result ← (← cli).arg "build"
      |>.arg "--lib"
      |>.arg (← library "int.vast")
      |>.arg "-o"
      |>.arg output
      |>.arg source
      |>.arg "--lib"
      |>.arg (← library "nat.vast")
      |>.output
  success result
  let result ← (Command.new output).output
  expect! (← ran result) == exits 42

@[test] def libraries_are_explicit_and_individually_checkable : IO Unit := do
  for filename in #["int.vast", "nat.vast"] do
    success (← (← cli).arg "check" |>.arg (← library filename) |>.output)
  let scratch ← Scratch.empty "stdlib"
  let source ← scratch.write "main.vast" "fn main() -> Int { int_add(20, 22) }"
  let result ← (← cli).arg "check" |>.arg source |>.output
  discard <| failure result "int_add"
  success
      (← (← cli).arg "check" |>.arg source |>.arg "--lib" |>.arg (← library "int.vast") |>.output)

@[test] def repeated_files_and_conflicting_definitions_are_rejected : IO Unit := do
  let scratch ← Scratch.empty "stdlib"
  let source ← scratch.write "main.vast" "fn main() -> Int { 0 }"
  let alias ← library "../arithmetic/int.vast"
  let repeated ← (← cli).arg "check"
      |>.arg source
      |>.arg "--lib"
      |>.arg (← library "int.vast")
      |>.arg "--lib"
      |>.arg alias
      |>.output
  discard <| failure repeated "E_INPUT"
  let first ← scratch.write "first.vast" "fn repeated() -> Int { 1 }"
  let second ← scratch.write "second.vast" "fn repeated() -> Int { 2 }"
  let result ← (← cli).arg "check"
      |>.arg source
      |>.arg "--lib"
      |>.arg first
      |>.arg "--lib"
      |>.arg second
      |>.output
  discard <| failure result "E_DUPLICATE"

@[test] def library_inputs_must_exist_and_have_vast_extension : IO Unit := do
  let scratch ← Scratch.empty "stdlib"
  let source ← scratch.write "main.vast" "fn main() -> Int { 0 }"
  let wrongExtension ← scratch.write "library.txt" "fn helper() -> Int { 0 }"
  for library in #[scratch.path / "missing.vast", wrongExtension] do
    let result ← (← cli).arg "check" |>.arg source |>.arg "--lib" |>.arg library |>.output
    discard <| failure result "E_INPUT"

@[test] def library_syntax_and_type_diagnostics_retain_their_own_file_and_line : IO Unit := do
  let scratch ← Scratch.empty "stdlib"
  let source ← scratch.write "main.vast" "// application\n\n\n\n\nfn main() -> Int { helper() }\n"
  for (name, body) in #[
    ("syntax.vast", "// library\nfn helper() -> Int {\n    @\n}\n"),
    ("types.vast", "// library\nfn helper() -> Int {\n    true\n}\n")] do
    let library ← scratch.write name body
    let result ← (← cli).arg "check" |>.arg source |>.arg "--lib" |>.arg library |>.output
    let error ← failure result s!"{library}:3:"
    expect! !error.startsWith s!"{source}:",
      s!"library error mislabeled as application error: {error}"

@[test] def library_cannot_supply_the_application_entrypoint : IO Unit := do
  let scratch ← Scratch.empty "stdlib"
  let source ← scratch.write "application.vast" "fn helper() -> Int { 0 }"
  let library ← scratch.write "entrypoint.vast" "fn main() -> Int { helper() }"
  let result ← (← cli).arg "check" |>.arg source |>.arg "--lib" |>.arg library |>.output
  discard <| failure result "E_LIBRARY"
  -- When the entry file defines `main` as well, the two functions have one
  -- name. The rule on equal names reports the second one, at the library.
  let entry ← scratch.write "with-main.vast" "fn main() -> Int { 0 }"
  let second ← scratch.write "second.vast" "fn main() -> Int { 1 }"
  let result ← (← cli).arg "check" |>.arg entry |>.arg "--lib" |>.arg second |>.output
  let error ← failure result "E_DUPLICATE"
  expect! error.startsWith s!"{second}:1:1: E_DUPLICATE:", error
  expect! !error.contains "E_LIBRARY", error

@[test] def missing_flag_values_and_duplicate_outputs_are_usage_errors : IO Unit := do
  let scratch ← Scratch.empty "stdlib"
  let source ← scratch.write "main.vast" "fn main() -> Int { 0 }"
  let output := scratch.path / "program"
  for tail in #[#["--lib"], #["--lib", "-o"], #["-o"]] do
    let result ← (← cli).arg "build" |>.arg source |>.args tail |>.output
    discard <| failure result "E_USAGE"
  let result ← (← cli).arg "build"
      |>.arg source
      |>.arg "-o"
      |>.arg output
      |>.arg "-o"
      |>.arg output
      |>.output
  discard <| failure result "E_USAGE"

@[test] def invalid_library_does_not_overwrite_existing_native_artifact : IO Unit := do
  let scratch ← Scratch.empty "stdlib"
  let source ← scratch.write "main.vast" "fn main() -> Int { 42 }"
  let library ← scratch.write "invalid.vast" "fn invalid() -> Int { false }"
  let output ← scratch.write "program" "previous artifact"
  let result ← (← cli).arg "build"
      |>.arg source
      |>.arg "--lib"
      |>.arg library
      |>.arg "-o"
      |>.arg output
      |>.output
  discard <| failure result "E_TYPE"
  expect! (← IO.FS.readBinFile output) == "previous artifact".toUTF8

@[test] def source_files_cannot_complete_each_others_syntax : IO Unit := do
  let scratch ← Scratch.empty "stdlib"
  let source ← scratch.write "main.vast" "fn main() -> Int { partial() }"
  let first ← scratch.write "first.vast" "fn partial() -> Int {"
  let second ← scratch.write "second.vast" "42 }"
  let result ← (← cli).arg "check"
      |>.arg source
      |>.arg "--lib"
      |>.arg first
      |>.arg "--lib"
      |>.arg second
      |>.output
  discard <| failure result s!"{first}:"

-- Check the laws on the public frontend's current output. No saved Core or
-- hand-written wire fixture can outlive the operations it describes.
@[test] def integer_ring_laws_on_checked_core : IO Unit := do
  prepareStdlibPackage
  let manifest := "examples/packages/integer-ring/Vastitas.toml"
  let request ← capturedBytes (← manifestCommand "check" manifest)
  let s ← Scratch.empty "integer ring"
  let path := s.path / "request.json"
  IO.FS.writeBinFile path request
  let proof := (Command.new "lean").args #["-s65536", "-DwarningAsError=true", "scripts/check_integer_ring.lean"]
    |>.env "LEAN_PATH" ((← root) / "lean-kernel/.lake/build/lib/lean")
    |>.env "VASTITAS_ZZ_REQUEST" path
  success (← proof.output)

@[test] def rational_meadow_and_geometry_share_the_coefficient_module : IO Unit := do
  let s ← Scratch.empty "rational meadow"
  s.copyStdlib stdlibPackages #[]
  let source := r#"use std::algebra::field::QQ;
use std::algebra::field::QQ as K;
use std::geometry::scheme as g;
mod Scalars { pub use std::algebra::field::QQ::Coeff; }
fn main() -> Int {
    let X = Affine(QQ, 2);
    let S = Base(QQ);
    let p: Point<X, Base(K)> = origin(X);
    let q: Point<X, Base(std::algebra::field::QQ)> = p;
    let boxed: Pointed<Scheme, std::algebra::field::QQ> = pack { scheme: X, point: p };
    let Y: Object<g::Scheme, K> = Affine(Scalars, 2);
    let r: Point<Y, Base(Scalars)> = origin(Y);
    let Z = Affine(std::algebra::field::QQ, 2);
    let t: Point<Z, Base(QQ::Coeff)> = origin(Z);
    if QQ::eq(QQ::fraction(int(dim(X)), 2), QQ::one()) { 0 } else { 1 }
}"#
  s.writePackage "app" source "std = { path = '../stdlib' }"
  success (← s.checkManifest "app/Vastitas.toml")
  -- No implicit import, and neither the module's spelling nor a matching
  -- member name establishes identity with the declared coefficient marker.
  for (bad, code) in #[
    ("fn main() -> Int { let X = Affine(QQ, 2); 0 }", "E_NAME"),
    ("mod QQ { pub indexed marker Coeff; } fn main() -> Int { let X = Affine(QQ, 2); 0 }", "E_RING"),
    (source.replace "pub use std::algebra::field::QQ::Coeff;" "indexed marker Coeff;", "E_RING"),
    (source.replace "pub use std::algebra::field::QQ::Coeff;" "pub indexed marker Coeff;", "E_RING"),
    (source.replace "Base(K)" "Base(g)", "E_RING"),
    (source.replace "Base(QQ)" "Base(g)", "E_RING")] do
    discard <| s.write "app/main.vast" bad
    discard <| failure (← s.checkManifest "app/Vastitas.toml") code

-- The mathematical parameter is explicit. A std-only client can supply it
-- without loading the optional Reader or replacing the ordinary operators.
@[test] def rational_zero_choice_is_a_typed_argument : IO Unit := do
  let s ← Scratch.empty "rational zero choice"
  s.copyStdlib stdlibPackages #[]
  let source := r#"use std::algebra::field::QQ;
fn main() -> Int {
    let z = QQ::zero();
    let a = QQ::fraction(1, 2);
    let x = QQ::inv_with_zero(-3, z);
    let y = QQ::div_with_zero(-3, a, z);
    if QQ::eq(x, QQ::fraction(-3, 1)) && QQ::eq(y, QQ::fraction(-3, 2))
        && QQ::eq(QQ::div_with_zero(0, a, z), QQ::div(a, z))
        && QQ::eq(QQ::inv(z), z) && QQ::Meadow(z, x, y)
    { 0 } else { 1 }
}"#
  s.writePackage "app" source "std = { path = '../stdlib' }"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 0
  for bad in #[
    source.replace "inv_with_zero(-3, z)" "inv_with_zero(true, z)",
    source.replace "div_with_zero(-3, a, z)" "div_with_zero(-3, a, 0)"] do
    discard <| s.write "app/main.vast" bad
    discard <| failure (← s.checkManifest "app/Vastitas.toml") "E_TYPE"

end Vastitas.Test.Stdlib
