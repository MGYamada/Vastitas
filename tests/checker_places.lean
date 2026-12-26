import tests.common

/-! Diagnostics of the checker about a construct of a source file have the
place of that construct (#735). They used to have the place `FILE:1:1` of
the first input: the root manifest in manifest mode, the entry file in
flat mode. -/
namespace Vastitas.Test.CheckerPlaces

open Lean (Json toJson)
open System (FilePath)

def firstLine (output : Output) (file : String) : IO String := do
  let stderr := output.err
  expect! !output.success, s!"accepted:\n{stderr}"
  assertSourceNames stderr
  let first ← stderr.textLines[0]?.must
  let at' ← (first.offset? file).mustOr s!"no place in {file}: {stderr}"
  return first.cut at'

/-- The first diagnostic line of checking `source` as the root module of a
package, from the name of the file on. -/
def packageDiagnostic (source : String) : IO String := do
  let s ← Scratch.empty "checker places"
  discard <| s.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname = \"places\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n"
  discard <| s.write "main.vast" source
  let output ← s.checkManifest "Vastitas.toml"
  firstLine output "main.vast:"

@[test] def an_entry_point_with_another_signature_is_reported_at_main : IO Unit := do
  let source := "fn helper() -> Int { 1 }\n\nfn main(n: Int) -> Int { n }\n"
  expect! (← packageDiagnostic source) ==
      "main.vast:3:1: E_MAIN: entry point must have signature fn main() -> Int"
  -- Flat mode, with a comment on line 1.
  let output ← check s!"// comment\n{source}" "flat.vast"
  expect! (← firstLine output "flat.vast:") ==
      "flat.vast:4:1: E_MAIN: entry point must have signature fn main() -> Int"

@[test] def a_repeated_name_is_reported_at_the_second_declaration_with_the_name : IO Unit := do
  for (source, expected) in #[
    ("indexed marker Kind;\nfn Kind() -> Int { 1 }\nfn main() -> Int { 0 }\n",
     "main.vast:2:1: E_DUPLICATE: `Kind` is declared more than once in this module"),
    ("fn Kind() -> Int { 1 }\nindexed marker Kind;\nfn main() -> Int { 0 }\n",
     "main.vast:2:1: E_DUPLICATE: `Kind` is declared more than once in this module"),
    ("indexed marker Kind;\nindexed marker Kind;\nfn main() -> Int { 0 }\n",
     "main.vast:2:1: E_DUPLICATE: `Kind` is declared more than once in this module"),
    ("fn f() -> Int { 1 }\nfn f() -> Int { 2 }\nfn main() -> Int { 0 }\n",
     "main.vast:2:1: E_DUPLICATE: generic 'places::f': duplicate normalized method signature")] do
    expect! (← packageDiagnostic source) == expected, source

@[test] def errors_of_a_type_in_a_signature_are_reported_at_the_signature : IO Unit := do
  let natural := "indexed marker QQ;
indexed implementation Grid(QQ, affine_descriptor) capabilities();
indexed global Base(Grid);
indexed family Point(object(Grid), object(Grid)) = point constraints(same_base(0, 1));
fn f(p: self::Point<3, Base>) -> Int { 0 }
fn main() -> Int { 0 }
"
  expect! (← packageDiagnostic natural) ==
      "main.vast:5:9: E_TYPE: natural literal used at a non-natural index"
  let legacy := "indexed marker K;\nfn f(X: Scheme) -> Int { 0 }\nfn main() -> Int { 0 }\n"
  expect! (← packageDiagnostic legacy) ==
      "main.vast:2:6: E_TYPE: legacy geometry syntax requires exactly one explicit library compatibility export"
  let result := "indexed marker K;\nfn f() -> Scheme { 0 }\nfn main() -> Int { 0 }\n"
  expect! (← packageDiagnostic result) ==
      "main.vast:2:1: E_TYPE: legacy geometry syntax requires exactly one explicit library compatibility export"

/-- An indexed type `F<…>` that its rules do not admit has the place of the
path of its family, in a parameter and in a result type; an argument that
is a name has its own place. `Object<D, K>` has no place of its own, so it
has the place of its parameter. -/
@[test] def an_invalid_indexed_type_in_a_signature_is_reported_at_its_family : IO Unit := do
  let prelude' := "indexed marker QQ;
indexed implementation Grid(QQ, affine_descriptor) capabilities();
indexed global Base(Grid);
indexed family Same(object(Grid), object(Grid)) = token constraints(same_object(0, 1));
"
  for (signature, expected) in #[
    ("fn f(X: Object<Grid, QQ>, p:   self::Same<X, Base>) -> Int { 0 }",
     "main.vast:5:32: E_TYPE: invalid indexed annotation Same<X, Base>"),
    ("fn f(X: Object<Grid, QQ>) ->   self::Same<X, Base> { 0 }",
     "main.vast:5:32: E_TYPE: invalid indexed annotation Same<X, Base>"),
    ("fn f(n: Int, p: self::Same<n, Base>) -> Int { 0 }",
     "main.vast:5:28: E_TYPE: an object index requires an object value"),
    ("fn f(X:   Object<Base, QQ>) -> Int { 0 }",
     "main.vast:5:6: E_TYPE: invalid indexed annotation Base<QQ>")] do
    expect! (← packageDiagnostic s!"{prelude'}{signature}\nfn main() -> Int \{ 0 }\n") == expected,
      signature

/-- Up to 4096 indexed declarations are accepted. The kernel checks that
their IDs are distinct by sorting them (#1037); comparing every pair
made the check of 4096 carriers nine times as long as that of 1024. -/
@[test] def indexed_declarations_up_to_the_limit_are_accepted : IO Unit := do
  let s ← Scratch.empty "checker places limit"
  discard <| s.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname = \"places\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n"
  for count in #[1024, 4096] do
    let carriers :=
        String.join ((Array.range count).map
            (fun i => s!"indexed carrier C{i} = cauchy_qq;\n")).toList
    discard <| s.write "main.vast" s!"{carriers}fn main() -> Int \{ 0 }\n"
    success (← s.checkManifest "Vastitas.toml")

/-- More than 4096 indexed declarations are reported at the 4097th, whose
place is its keyword `indexed`. -/
@[test] def the_declaration_beyond_the_limit_on_indexed_declarations_has_the_place : IO Unit := do
  let markers := fun (count : Nat) =>
    String.join ((Array.range count).map (fun i => s!"pub indexed marker M{i};\n")).toList ++
        "fn main() -> Int { 0 }\n"
  expect! (← packageDiagnostic (markers 4097)) ==
      "main.vast:4097:5: E_LIMIT: more than 4096 indexed declarations"

end Vastitas.Test.CheckerPlaces
