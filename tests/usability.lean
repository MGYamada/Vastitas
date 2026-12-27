import tests.common

namespace Vastitas.Test.Usability

open Lean (Json toJson)
open System (FilePath)

def Scratch.new (source : String) : IO Scratch := do
  let scratch ← Scratch.empty "usability"
  let path := scratch.path
  write (path / "main.vast") source
  return scratch

/-- The compiler in `mode` on `main.vast`, in this directory. -/
def compiler (s : Scratch) (mode : String) : IO Command := do
  let mut command ← s.cli
  command := command.args #[mode, "main.vast"]
  return command

def rejection (source : String) (code : String) : IO String := do
  reject source code "main.vast"

@[test] def block_comments_and_package_field_order_have_specific_diagnostics : IO Unit := do
  let source := "fn main() -> Int {\n    /* comment */\n    0\n}"
  let errors ← flatErrors source "comment.vast"
  expect! (← errors[0]?.must).rest.startsWith "/*"
  expect! (← errors[0]?.must).message.contains "use // line comments"
  for source in #[
    "fn f() -> Pointed<Scheme, RationalBase> { let X = Affine(RationalBase, 1); pack { point: origin(X), scheme: X } }",
    "fn f(p: Pointed<Scheme, RationalBase>) -> Int { unpack p as { point: x, scheme: X }; 0 }"] do
    expect! (← rejection source "E_PARSE").contains "`scheme`, then `point`"

@[test] def byte_order_marks_have_a_specific_diagnostic_and_exact_span : IO Unit := do
  for source in #["\ufefffn main() -> Int { 0 }", "fn main() -> Int { \ufeff0 }"] do
    let errors ← flatErrors source "bom.vast"
    expect! (← errors[0]?.must).code == "E_LEX"
    expect! (← errors[0]?.must).message.contains "UTF-8 without BOM"
    expect! (← errors[0]?.must).rest.startsWith '\ufeff'

@[test] def native_explicit_embedding_and_else_if_preserve_exact_arithmetic : IO Unit := do
  let scratch ← Scratch.new
      "fn main() -> Int { let n: Nat = 123456789012345678901234567890; let result = if false { 0 } else if dim(Base(RationalBase)) == 0 { nat_to_int(n) - int(1) } else { -1 }; if result == 123456789012345678901234567889 { 0 } else { 1 } }"
  let library := (← root) / "stdlib/src/arithmetic/nat.vast"
  success (← (← compiler scratch "check").arg "--lib" |>.arg library |>.output)
  let program := scratch.path / "program"
  let mut build ← compiler scratch "build"
  build := build.arg "--lib" |>.arg library |>.arg "-o" |>.arg program
  success (← build.output)
  let output ← (Command.new program).output
  expect! (← ran output) == exits 0

@[test] def explicit_embedding_has_no_implicit_or_reverse_conversion : IO Unit := do
  discard <| rejection "fn main() -> Int { let n: Int = 1; int(n) }" "E_TYPE"
  discard <| rejection "fn main() -> Int { let n: Nat = int(1); 0 }" "E_TYPE"
  discard <| rejection "fn main() -> Int { int(true) }" "E_TYPE"
  let message ← rejection "fn main() -> Int { int(1, 2) }" "E_ARITY"
  expect! message.contains "1 argument," && !message.contains "1 arguments", message

@[test] def identity_diagnostics_name_objects_and_their_introduction_sites : IO Unit := do
  let message ← rejection
      "fn same(X: Scheme) -> Scheme { X }\nfn main() -> Int {\n let X = Affine(RationalBase, 2);\n let Y = same(X);\n let p: Point<Y, Base(RationalBase)> = origin(X);\n 0\n}"
      "E_TYPE"
  expect! message.contains "Point<Y," && message.contains "Point<X,", message
  expect! message.contains "main.vast:3:" && message.contains "main.vast:4:", message
  expect! message.contains ": note:" && message.contains "same", message

@[test] def library_identity_notes_keep_library_source_locations : IO Unit := do
  let scratch ← Scratch.new "fn main() -> Int { 0 }"
  write (scratch.path / "library.vast")
      "// library\nfn bad(X: Scheme, Y: Scheme) -> Point<X, Base(RationalBase)> { origin(Y) }"
  let output ← (← compiler scratch "check").args #["--lib", "library.vast"] |>.output
  expect! !output.success
  let message ← utf8 output.stderr
  assertFirstCode message "E_TYPE"
  expect! message.contains "library.vast:2:", message
  let notes := message.textLines.filter (·.contains ": note:")
  expect! !notes.isEmpty, message
  expect! notes.all (·.contains "library.vast:2:"), message

@[test] def unsupported_constructs_have_specific_diagnostics : IO Unit := do
  for source in #[
    "fn main() -> Int { let x = 7; x /= 2; x }",
    "fn main() -> Int { 7 % 2 }",
    "fn main() -> Int { 1.5 }",
    "fn main() -> Int { return 1; }",
    "fn main() -> Int { while let x = 1 { } 0 }",
    "fn main() -> Int { for x in 0 { } 0 }",
    "fn main() -> Int { 1 + loop { break 0; } }",
    "fn main() -> Int { let mut x = 1; x += 1; x }"] do
    discard <| rejection source "E_UNSUPPORTED"

/-- #1169: a call of a function of `stdlib/src/arithmetic/` that the program
does not include names the file for `--lib` and the module for a package.
The flat frontend and the kernel each hold the names; both lists are the
functions of the files. -/
@[test] def every_arithmetic_library_function_names_its_file_and_module : IO Unit := do
  let root ← root
  let mut calls := #[]
  for (file, module) in #[("int.vast", "integers"), ("nat.vast", "naturals")] do
    let source ← read (root / "stdlib/src/arithmetic" / file)
    let names := source.textLines.filterMap (fun line => do
              ((← line.after? "fn ").pieces '(')[0]?)
    expect! names.size > 5, s!"{repr names}"
    let list := s!"[\"{names.joined "\", \""}\"].contains name then"
    for lean in #[
      "cli/Frontend/Resolve.lean",
      "lean-kernel/VastitasKernel/IndexedSourceBodies.lean"] do
      let text ← read (root / lean)
      expect! text.contains list, s!"{lean} does not hold {list}"
    calls := calls ++ names.map (fun name => (name, file, module))
  let lets :=
      String.join (calls.map
          (fun (name, _) => s!"    let of_{name} = {name}(1);\n")).toList
  let source := s!"fn main() -> Int \{\n{lets}    0\n}\n"
  let errors ← flatErrors source "main.vast"
  expect! errors.size == calls.size
  for (error, (name, file, module)) in errors.zip calls do
    expect! error.code == "E_NAME"
    let builtin ← match name with
      | "nat_to_int" => pure "; the builtin conversion is int(...)"
      | _ => pure ""
    let help :=
        s!"unknown function `{name}`; calls require a declared function family or supported \
             builtin; help: {name} is defined by the arithmetic standard library (add `--lib \
             stdlib/src/arithmetic/{file}`, or import `std::arithmetic::{module}::{name}` in a \
             package){builtin}"
    expect! error.message == help
  -- The kernel reports the first unknown function of a package.
  for (name, _, module) in #[(← calls[0]?.must), (← calls.back?.must)] do
    let s ← Scratch.new s!"fn main() -> Int \{ {name}(1) }"
    discard <| s.write "Vastitas.toml"
        "[package]\nedition = \"2026\"\nname = 'app'\nversion = '0.1.0'\nroot = 'main.vast'\n"
    let stderr ← expectCode (← s.checkManifest "Vastitas.toml") "E_NAME"
    let help :=
        s!"help: {name} is defined by the arithmetic standard library; add the library as the \
             dependency `std` and import `std::arithmetic::{module}::{name}`"
    expect! stderr.contains help, stderr

end Vastitas.Test.Usability
