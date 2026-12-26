import tests.common

/-! The time to read a package grows with its size and not with the square of
it. This is a separate test binary, so no concurrent test perturbs the
timing. Every input ends in an error of the frontend, so no kernel runs. -/
namespace Vastitas.Test.PackageScaling

open Lean (Json toJson)
open System (FilePath)

def MANIFEST : String :=
  "[package]\nedition = \"2026\"\nname = \"app\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n"

def MAIN : String := "fn main() -> Int { 0 }\n"

/-- Checks that `large` takes less than `factor` times as long as `small`. -/
def compare (name : String) (code : String) (factor : Nat) (small : (String × String))
    (large : (String × String)) : IO Unit := do
  let time := fun (manifest, main) => do
    let s ← Scratch.empty "package scaling"
    discard <| s.write "Vastitas.toml" manifest
    discard <| s.write "main.vast" main
    discard <| s.write "dep/Vastitas.toml" (MANIFEST.replace "app" "dep")
    discard <| s.write "dep/main.vast" "fn main() -> Int { println!(1); 0 }"
    let start ← IO.monoMsNow
    let output ← s.checkManifest "Vastitas.toml"
    let elapsed := ((← IO.monoMsNow) - start)
    discard <| expectCode output code
    return elapsed
  -- Alternate the measurements and keep the fastest of each.
  let mut (fastestSmall, fastestLarge) := (← time small, ← time large)
  fastestSmall := min fastestSmall (← time small)
  fastestLarge := min fastestLarge (← time large)
  let found := s!"{name}: {fastestSmall} ms and {fastestLarge} ms"
  IO.eprintln found
  expect! fastestLarge < fastestSmall * factor, found

/-- Four times the size takes four times as long, or sixteen times when each
part costs a copy of the parts before it. -/
def grows (name : String) (code : String) (count : Nat) (package : Nat → IO (String × String))
    : IO Unit := do
  compare name code 8 (← package count) (← package (4 * count))

def repeated (count : Nat) (part : Nat → String) : String :=
  String.join ((Array.range count).map part).toList

@[test] def lists_and_tables_grow_in_place : IO Unit := do
  let manifest := fun (first : String) (part : Nat → String) (count : Nat) =>
    return (s!"{MANIFEST}{first}{repeated count part}", MAIN)
  let list := fun (_ : Nat) => "[[a]]\n"
  let table := fun (i : Nat) => s!"[a.b{i}]\n"
  grows "tables of a list" "E_MANIFEST" 40000 (manifest "" list)
  for (name, first) in #[
    ("tables in a table", "[a]\n"),
    ("tables in the last table of a list", "[[a]]\n")] do
    grows name "E_MANIFEST" 20000 (manifest first table)
  grows "statements" "E_RESOURCE_LIMIT" 32768 (fun count => do
        let statements := "drop(a);".times count
        let main := s!"resource fn g() -> Int \{ {statements} value \{ 0 } }\n{MAIN}"
        return (MANIFEST, main))

/-- The order of the aliases is the worst one for a quicksort that takes the
median of the first, the middle and the last item. -/
@[test] def no_order_of_the_dependencies_is_slow : IO Unit := do
  grows "dependencies" "E_INPUT" 30000 (fun count => do
        let half := count / 2
        let mut order := Array.replicate count 0
        for i in [1:half + 1] do
          if i % 2 == 1 then
            order := (order.set! (i - 1) i).set! i (half + i)
          order := order.set! (half + i - 1) (2 * i)
        let dependencies := String.join (order.toList.map fun i => s!"d{i.padded 7} = \{ path = \"x\" }\n")
        return (s!"{MANIFEST}[dependencies]\n{dependencies}", MAIN))

/-- Each method of the root module looks for its name among the aliases of the
dependencies (#1181). The `println!` of the dependency is an error after
every name is resolved. -/
@[test] def many_methods_and_aliases_of_one_dependency_are_not_compared_in_pairs : IO Unit := do
  grows "methods and aliases" "E_UNSUPPORTED" 8000 (fun count => do
        let aliases := repeated count fun i => s!"a{i.padded 5} = \{ path = \"dep\" }\n"
        let methods := repeated count fun i => s!"fn f{i.padded 5}(x: Number) -> Int \{ 0 }\n"
        return (s!"{MANIFEST}[dependencies]\n{aliases}", methods ++ MAIN))

/-- The kernel names a role of the geometry by its place in the manifest. -/
@[test] def one_pass_places_every_role_of_the_geometry : IO Unit := do
  let mut geometry := "[geometry_compat]\n"
  for key in #["point", "morphism", "pointed", "compose", "apply"] do
    geometry := geometry ++ s!"{key} = \"f\"\n"
  for setting in #["scheme", "smooth"] do
    geometry := geometry ++ s!"[geometry_compat.{setting}]\n"
    for key in #["domain", "marker", "base_object", "affine", "base", "origin", "identity"] do
      geometry := geometry ++ s!"{key} = \"f\"\n"
    geometry := geometry ++ "dimension = \"f\"\n"
  let package := fun (end' : String) =>
    (s!"{MANIFEST}{"\n".times (8 <<< 20)}{end'}", "fn")
  compare "roles" "E_PARSE" 4 (package "") (package geometry)

/-- A `-` before a block starts a search for the end of the block, because the
block can belong to `newmath -1 { … }`. -/
@[test] def nested_blocks_are_not_searched_at_each_level : IO Unit := do
  let nested := fun (open' : String) (close : String) =>
    let ones := "1,".times 100000
    let body := s!"{open'.times 60}f({ones}1){close.times 60}"
    (MANIFEST, s!"fn main() -> Int \{ {body} }\n}")
  let plain := fun () => nested "if a == b { " " } else { 1 }"
  for (name, open', close) in #[
    ("signed operands", "if a == b - 1 { ", " } else { 1 }"),
    ("operands of the name", "if a == newmath - 1 { ", " } else { 1 }"),
    ("signed headers", "newmath -x { ", " }")] do
    compare name "E_PARSE" 4 (plain ()) (nested open' close)

end Vastitas.Test.PackageScaling
