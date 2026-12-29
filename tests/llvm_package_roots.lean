import tests.common

/-! Edited and sealed families retain their writing scope in the audit.
Only a reached family contributes bodies to a program. -/
namespace Vastitas.Test.LlvmPackageRoots

open Lean (Json toJson)
open System (FilePath)

def MANIFEST : String := "app/Vastitas.toml"

def package (base : String) (contribution : String) (applied : Bool) (called := false) : IO Scratch := do
  let project ← Scratch.empty "root contribution to unused dependency"
  project.writePackage "lib" s!"pub fn choose(b: Bool) -> Bool \{ {base} }\n\
             pub grant write : choose to app \{ domain (Bool); }" ""
  let assembly :=
      if applied then "assemble lib::choose { borrow lib::write { apply local; } }" else ""
  let run := if called then "let _ = lib::choose(true); " else ""
  project.writePackage "app" s!"contribution local : lib::choose \{\n\
               fn lib::choose(b: Bool) requires (HasEq) -> Bool \{ {contribution} }\n\
             }\n{assembly}\nfn main() -> Int \{ {run}7 }" "lib={path='../lib'}"
  return project

def preview (project : Scratch) : IO Output := do
  (← project.command "check" MANIFEST).args
          #[
            "--llvm-preview",
            "--target-triple",
            "aarch64-apple-darwin",
            "--data-layout",
            "e-m:o-i64:64-n32:64-S128"]
      |>.output

@[test] def uncalled_root_contribution_and_its_foreign_sibling_are_audited_only : IO Unit := do
  let project ← package "false" "b && b" true
  success (← project.checkManifest MANIFEST)
  let result ← preview project
  success result
  let llvm ← utf8 result.stdout
  expect! llvm.count "; flow -> Bool\n" == 0, llvm
  expect! !llvm.contains "and i32" && !llvm.contains "or i32 0, 0", llvm
  for (base,method) in #[("missing","b && b"),("false","missing")] do
    let bad ← package base method true
    discard <| expectCode (← preview bad) "E_NAME"
  let used ← package "false" "b && b" true true
  let out ← preview used
  success out
  let ir ← utf8 out.stdout
  expect! ir.count "; flow -> Bool\n" == 2, ir
  expect! ir.contains "and i32" && ir.contains "or i32 0, 0", ir

@[test] def uncalled_operator_matches_the_retained_llvm_module : IO Unit := do
  let output ← (← cli).args #["check", "--manifest-path", "llvm/fixtures/uncalled-operator/Vastitas.toml",
      "--llvm-preview", "--target-triple", llvmTriple, "--data-layout", llvmLayout] |>.output
  success output
  expect! output.stdout == (← IO.FS.readBinFile "llvm/src/uncalled-operator.ll")

@[test] def uninvoked_borrowed_integer_family_stays_in_the_revision : IO Unit := do
  let entry ← read "llvm/fixtures/uncalled-operator/main.vast"
  let project ← examplePackage "uncalled boxed methods" "examples/packages/authority/edit-borrow"
      #[("app/main.vast", entry)]
  let output ← preview project
  success output
  let llvm ← utf8 output.stdout
  -- The five operators are still pinned by the revision below.
  expect! llvm.count "define internal ptr @vq_f" == 0
  expect! llvm.count "define internal i32 @vq_f" == 1
  expect! llvm.count "call ptr @vq_f" == 0, llvm
  expect! !llvm.contains "call ptr @vastitas_int_add_v1", llvm
  let revision ← (← project.command "check" MANIFEST).arg "--print-function-revision" |>.output
  success revision
  let saved := project.path / "revision.json"
  IO.FS.writeBinFile saved revision.stdout
  let replay := fun () => do
    (← project.command "check" MANIFEST).args
            #[
              "--llvm-preview",
              "--target-triple",
              "aarch64-apple-darwin",
              "--data-layout",
              "e-m:o-i64:64-n32:64-S128",
              "--expect-function-revision"]
        |>.arg saved
        |>.output
  let matched ← replay ()
  success matched
  expect! matched.stdout == llvm.toUTF8
  let base ← read (project.path / "lib/main.vast")
  discard <| project.write "lib/main.vast" (← checkedReplace base "{ 0 }" "{ 1 }")
  let stale ← replay ()
  discard <| expectCode stale "E_FUNCTION_REVISION"
  expect! stale.stdout.isEmpty
  let revised ← preview project
  success revised
  expect! revised.stdout == llvm.toUTF8

@[test] def unit_slots_in_a_reached_contribution_or_sibling_reach_the_preview : IO Unit := do
  let body := "let empty = (); let p = pair(1, 2); b"
  for (base, implementation) in #[("false", body), (body, "b")] do
    let project ← package base implementation true true
    let output ← preview project
    success output
    let llvm ← utf8 output.stdout
    expect! llvm.count "add i32 0, 0" == 1, llvm
    expect! llvm.count "call ptr @vastitas_int_pair_v1" == 1, llvm
    expect! (← project.checkBuildAndRun MANIFEST) == exits 7

@[test] def a_unit_comparison_beside_a_pair_reaches_the_preview_from_either_side : IO Unit := do
  let body := "let empty = (); let p = pair(1, 2); b && empty == ()"
  for (base, implementation) in #[("false", body), (body, "b")] do
    let project ← package base implementation true true
    success (← preview project)
    expect! (← project.checkBuildAndRun MANIFEST) == exits 7

@[test] def unapplied_root_contribution_is_audited_without_linking_foreign_family : IO Unit := do
  let project ← package "false" "!b" false
  success (← project.checkManifest MANIFEST)
  let output ← preview project
  success output
  expect! !(← utf8 output.stdout).contains "; flow -> Bool"
  let invalid ← package "false" "missing" false
  discard <| expectCode (← preview invalid) "E_NAME"

@[test] def an_empty_explicit_seal_does_not_retain_an_unused_foreign_family : IO Unit := do
  for (body, expected) in #[
    ("!b", "; flow -> Bool\n"),
    ("let p = pair(1, 2); b", "call ptr @vastitas_int_pair_v1")] do
    let project ← package body "b && b" false
    discard <| project.write "app/main.vast" "assemble lib::choose {} fn main() -> Int { 7 }"
    success (← project.checkManifest MANIFEST)
    let output ← preview project
    success output
    let llvm ← utf8 output.stdout
    expect! llvm.count expected == 0, llvm

@[test] def explicit_seal_without_a_concrete_specialization_adds_no_function : IO Unit := do
  let project ← Scratch.empty "seal of an unused higher-order dependency"
  project.writePackage "lib" "pub fn invoke(f: Fn<Int, Int>) -> Int { f(1) }" ""
  project.writePackage "app" "assemble lib::invoke {} fn main() -> Int { 7 }" "lib={path='../lib'}"
  success (← project.checkManifest MANIFEST)
  let result ← preview project
  success result
  let llvm ← utf8 result.stdout
  expect! llvm.count "define internal" == 1, llvm
  expect! (← project.checkBuildAndRun MANIFEST) == exits 7

@[test] def root_borrow_and_apply_keeps_a_reached_wholly_foreign_family : IO Unit := do
  let project ← Scratch.empty "explicit external package seal"
  project.writePackage "lib"
      "pub fn choose(b: Bool) -> Bool { false } pub grant write : choose to addon { domain (Bool); }"
      ""
  project.writePackage "addon"
      "pub contribution other : lib::choose { fn lib::choose(b: Bool) requires (HasEq) -> Bool { b && b } }"
      "lib={path='../lib'}"
  project.writePackage "app"
      "assemble lib::choose { borrow lib::write { apply addon::other; } } fn main() -> Int { if lib::choose(true) { 7 } else { 1 } }"
      "lib={path='../lib'}\naddon={path='../addon'}"
  success (← project.checkManifest MANIFEST)
  let result ← preview project
  success result
  let llvm ← utf8 result.stdout
  expect! llvm.count "; flow -> Bool\n" == 2, llvm
  expect! llvm.contains "and i32", llvm
  expect! llvm.count "call i32 @vq_f" == 2, llvm
  expect! (← project.checkBuildAndRun MANIFEST) == exits 7

@[test] def assembled_predicate_and_nominal_multi_axis_lookup_share_the_checked_module : IO Unit := do
  let SOURCE := (← read "llvm/fixtures/StructuredLookup.vast")
  let project ← Scratch.empty "assembled predicate over a finite table"
  project.writePackage "app" SOURCE ""
  let revision ← (← project.command "check" MANIFEST).arg "--print-function-revision" |>.output
  success revision
  IO.FS.writeBinFile (project.path / "checked.json") revision.stdout
  let probeFifthRow :=
      (SOURCE.replace "Row::hi, Column::middle, Bit::on" "Row::lo, Column::right, Bit::on").replace
          "() => d9" "() => d5"
  let twoJoins ← checkedReplace SOURCE
      "if choose(true, hit) && !choose(true, false) { 42 } else { 7 }"
      "let pick = if hit { choose(true, false) } else { choose(false, true) };\n    if pick { 19 } else { 23 }"
  for (source, expected, linkedMethods) in #[
    (SOURCE, 42, 2),
    (SOURCE.replace "(hi, middle, on) => d9" "(hi, middle, on) => d8", 7, 2),
    (SOURCE.replace "!a || b" "!a && b", 7, 2),
    (SOURCE.replace "choose(true, false)" "choose(false, true)", 7, 2),
    (twoJoins.replace "(hi, middle, on) => d9" "(hi, middle, on) => d8", 19, 2),
    (twoJoins, 23, 2),
    (probeFifthRow.replace "(lo, right, on) => d5" "(lo, right, on) => d6", 7, 2),
    (probeFifthRow, 42, 2),
    (SOURCE.replace "apply selected;" "", 7, 1)] do
    discard <| project.write "app/main.vast" source
    expect! (← project.checkBuildAndRun MANIFEST) == exits expected
    let pin ← (← project.command "check" MANIFEST).args
            #[
              "--llvm-preview",
              "--expect-function-revision",
              "checked.json",
              "--target-triple",
              "aarch64-apple-darwin",
              "--data-layout",
              "e-m:o-i64:64-n32:64-S128"]
        |>.output
    if source == SOURCE then
      success pin
    else
      discard <| expectCode pin "E_FUNCTION_REVISION"
      expect! pin.stdout.isEmpty
    let result ← preview project
    success result
    let ll ← utf8 result.stdout
    expect! ll.count "; flow -> Bool\n" == linkedMethods
    -- The table without an axis has one row, and its read needs no test.
    expect! ll.contains " = getelementptr i32, ptr @vq_t1, i32 0
"
    expect! ll.count "icmp ult i32" == 3
    expect! ll.count "mul i32" == 2
    if expected matches 19 | 23 then
      -- One join takes the predicate, the other the status.
      expect! ll.count "; block (Bool)\n" == 1
      expect! ll.count "; block (Status)\n" == 1
      expect! ll.count " = phi i32 " == 2
    do
      let result ← (← project.command "build" MANIFEST).args #["--llvm-preview", "-o", "result"]
          |>.output
      success result
      let status ← (Command.new (project.path / "result")).output
      expect! status.code == some expected
  discard <| project.write "app/main.vast"
      (SOURCE.replace "Row::hi, Column::middle, Bit::on" "Row::hi, Bit::on, Column::middle")
  discard <| expectCode (← project.checkManifest MANIFEST) "E_TYPE"

@[test] def all_admitted_lookup_arities_reach_llvm_in_declared_axis_order : IO Unit := do
  let mut source := "indexed finite Bit { zero; one; }\n"
  let mut observations := #[]
  for arity in [0:6 + 1] do
    let size := 1 <<< arity
    let digits := ((Array.range size).map (fun i => s!"d{i};")).joined " "
    source := source ++ s!"indexed finite Out{arity} \{ {digits} }\n"
    let axes := (Array.replicate arity "Bit").joined ","
    source := source ++ s!"indexed table t{arity}({axes}) -> Out{arity} \{\n"
    -- Reverse source row order. Each output identifies the entire tuple.
    for value in (Array.range size).reverse do
      let args :=
          (Array.range arity).reverse.map
              (fun b => if value >>> b &&& 1 == 1 then "one" else "zero")
      source := source ++ s!"({args.joined ","}) => d{value};\n"
    source := source ++ "}\n"
    let params := ((Array.range arity).map (fun i => s!"a{i}:Bit<>")).joined ","
    let args := ((Array.range arity).map (fun i => s!"a{i}")).joined ","
    source :=
        source ++
        s!"fn lookup{arity}({params}) -> Out{arity}<> \{ finite::lookup::<t{arity}>({args}) }\n"
    -- Exercise zero and every individual coordinate through real nested calls.
    for value in #[0] ++ (Array.range arity).map (fun b => 1 <<< b) do
      let args := ((Array.range arity).reverse.map (fun b =>
                    if value >>>
                                  b &&& 1 == 1 then "Bit::one" else "Bit::zero")).joined ","
      observations := observations.push s!"lookup{arity}({args}) == Out{arity}::d{value}"
  source :=
      source ++ s!"fn main() -> Int \{ if {observations.joined " && "} \{ 42 } else \{ 7 } }\n"
  let project ← Scratch.empty "finite lookup at every supported arity"
  project.writePackage "app" source ""
  expect! (← project.checkBuildAndRun MANIFEST) == exits 42
  let result ← preview project
  success result
  let ll ← utf8 result.stdout
  expect! ll.count " = private unnamed_addr constant [" == 7
  let sixthAxis := fun (line : String) => line.contains "_5 = icmp ult i32 " && line.endsWith ", 2"
  expect! ll.textLines.any (fun line => sixthAxis line)
  do
    success
        (← (← project.command "build" MANIFEST).args #["--llvm-preview", "-o", "all-arities"]
            |>.output)
    let status ← (Command.new (project.path / "all-arities")).output
    expect! status.code == some 42

end Vastitas.Test.LlvmPackageRoots
