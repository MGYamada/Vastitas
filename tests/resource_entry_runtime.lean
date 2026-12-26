import tests.common

/-! The LLVM modules and the native results of scalar-only, static and dynamic
resource entries. -/
namespace Vastitas.Test.ResourceEntryRuntime

open Lean (Json toJson)
open System (FilePath)

/-- The reproduction of #681. -/
def SCALAR : String := "resource fn main() -> Int { value { 42 } }"

/-- Every scalar statement of a resource function: values, a branch on a
scalar slot, a literal branch and a call of a scalar resource function.
None is an operation on an arena. The entry returns 42. -/
def SCALAR_FLOW : String := "resource fn pick(flag: Bool, base: Int) -> Int {
    let next: Int = value { base + 1 };
    value { if flag { next } else { base } }
}
resource fn main() -> Int {
    let flag: Bool = value { true };
    let base: Int = value { 40 };
    if flag {
        let unused: Int = value { base + 100 };
    } else {
    }
    if true {} else {}
    let picked: Int = call pick(flag, base) -> ();
    value { picked + 1 }
}"

/-- Each value call passes the scalar bindings that its block names (#797). -/
def SCALAR_FLOW_CALLS : Array String :=
  #[
    "%b1v2 = call ptr @vq_f2(ptr %b1v0)",
    "%b6v2 = call ptr @vq_f0(ptr %b6v0)",
    "%b6v3 = call ptr @vq_f1(i32 %b6v1, ptr %b6v0, ptr %b6v2)",
    "%b6v4 = call ptr @vq_f3(ptr %b6v3)"]

/-- Numerical declarations without an allocation. Spaces and bases are
nominal metadata of the checker and lower to no instruction, so the entry
has the module of `SCALAR`. -/
def DECLARATIONS : String := "mod profiles;
resource fn main() -> Int {
    space u = linear(profiles::RealSmooth, 2);
    space v = linear(profiles::RealSmooth, 3);
    basis bu = basis(u);
    basis bv = basis(v);
    value { 42 }
}"

def PROFILES : IO String := read "examples/packages/numerical/numerical/src/profiles/mod.vast"

/-- Operations on a statically sized allocation. -/
def STATIC : String := "    allocate data: F64<RR>[1];
    borrow output = write(data, layout(0, 1, 1, 1, false));
    store(output, 0, 0, f64_bits(4631107791820423168));
    release(output);
    borrow input = read(data, layout(0, 1, 1, 1, false));
    expect(input, 0, 0, f64_bits(4631107791820423168));
    release(input);
    drop(data);
"

def STATIC_CALLS : Array String :=
  #[
    "@vq_storage_allocate(ptr %arena, i64 0, i64 0, i64 1)",
    "@vq_storage_store(ptr %arena, i64 0, i64 0, i64 1, i64 1, i64 1, i64 0, i64 0, i64 0, i64 0, \
     i64 4631107791820423168, i64 0)",
    "@vq_storage_expect(ptr %arena, i64 0, i64 0, i64 1, i64 1, i64 1, i64 0, i64 0, i64 0, i64 0, \
     i64 4631107791820423168, i64 0, ptr @vq_at2)",
    "@vq_storage_drop(ptr %arena, i64 0)"]

/-- Operations on an allocation whose extent is a scalar slot. -/
def SHAPED : String := "    let n: Nat = value { 2 + 1 };
    runtime_allocate dynamic: F64<RR>[n] runtime_layout(n, 1, n, false);
    runtime_borrow target = write(dynamic);
    runtime_fill(target, f64_bits(4607182418800017408));
    runtime_release(target);
    runtime_drop(dynamic);
"

/-- A branch on a scalar slot. It lowers to the markers of a branch alone. -/
def SCALAR_BRANCH : String := "    let flag: Bool = value { true };
    if flag {
        let unused: Int = value { 1 };
    } else {
    }
"

def entry (body : String) : String := s!"resource fn main() -> Int \{\n{body}    value \{ 42 }\n}\n"

def package (source : String) : IO Scratch := do
  let s ← Scratch.empty "resource entry runtime"
  discard <| s.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname = \"entry\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n"
  discard <| s.write "main.vast" source
  -- The module that `DECLARATIONS` declares; no other source names it.
  discard <| s.write "profiles/mod.vast" (← PROFILES)
  return s

def manifest (s : Scratch) : FilePath := s.path / "Vastitas.toml"

/-- The module of the request that the frontend sends for `s`. -/
def lower (s : Scratch) : IO Lowered := do
  lowered (← capturedWire (← manifestCommand "check" (manifest s)) currentProtocol)

/-- The calls of the program with this text in their callee, in order. -/
def calls (program : Lowered) (callee : String) : IO (Array String) := do
  let entry ← (← program.functions).back?.must
  return (entry.textLines.map String.trimmedStart).filter
    fun line => line.contains " call " && line.contains callee

-- The module and the runtime parts of an entry without an operation on an
-- arena. The checker accepts it as before.
@[test] def scalar_only_entry_emits_its_value_flow_and_requires_no_storage_runtime : IO Unit := do
  let checked := fun (source : String) => do
    let s ← package source
    success (← (← cli).args #["check", "--manifest-path"] |>.arg (manifest s) |>.output)
    let program ← lower s
    for absent in #["storage", "arena", "vq_at", "%done"] do
      expect! !program.ir.contains absent, s!"{absent}: {program.ir}"
    return program
  -- The entry is one exit status.
  let scalar ← checked SCALAR
  expect! scalar.runtime.isEmpty, s!"{repr scalar.runtime}"
  expect! (← scalar.functions) ==
      #["i32 @vq_f0() {\n; block ()\nb0:\n  %b0v0 = sub i32 42, 0 ; status 42\n  ret i32 %b0v0"]
  expect! (← checked DECLARATIONS).ir == scalar.ir
  -- The value calls, the two branches and the result, directly in the entry.
  let flow ← checked SCALAR_FLOW
  expect! flow.runtime == #["exact"]
  expect! (← flow.functions).size == 5
  expect! (← calls flow " @vq_f") == SCALAR_FLOW_CALLS
  let entry ← (← flow.functions)[4]?.must
  expect! entry.count " = icmp " == 2, entry
  expect! entry.endsWith "  ret ptr %b6v4", entry

-- An entry with an operation on an arena keeps the storage runtime. Its
-- operations share one arena, which `main` creates and closes.
@[test] def entries_with_storage_operations_keep_their_arenas_and_the_storage_runtime : IO Unit := do
  let nested := s!"{STATIC}{SHAPED}"
  -- The branch adds no operation on the arena.
  let branched := s!"{SCALAR_BRANCH}{SHAPED}"
  let shaped := #["exact", "storage"]
  for (body, runtime, operations) in #[
    (STATIC, #["storage"], 4),
    (SHAPED, shaped, 3),
    (nested, shaped, 7),
    (branched, shaped, 3)] do
    let program ← lower (← package (entry body))
    expect! program.runtime == runtime
    expect! (← calls program " @vq_storage_").size == operations
    -- A false guard on a runtime extent or on its layout calls no operation.
    expect! program.count "vq_storage_refuse" == 2 * (body != STATIC).toNat
    -- The arena is closed once, directly after the entry returns, so also
    -- when the entry fails.
    expect! program.count "vq_storage_new" == 1
    expect! program.count "vstorage_delete" == 1
    let main := (← (program.ir.splitOnce? "\ndefine i32 @main() {\n").must).2
    let (_, run) ← (main.splitOnce? "\nrun:\n").must
    expect! run.textLines[1]? == some "  call void @vstorage_delete(ptr %arena)", main
  let program ← lower (← package (entry STATIC))
  let operations ← calls program " @vq_storage_"
  expect! operations.size == STATIC_CALLS.size
  for (operation, expected) in operations.zip STATIC_CALLS do
    expect! operation.endsWith expected, operation
  expect! (← calls program "").size == STATIC_CALLS.size, program.ir

@[test] def every_resource_entry_builds_and_runs : IO Unit := do
  for source in #[
    SCALAR,
    DECLARATIONS,
    SCALAR_FLOW,
    entry STATIC,
    entry SHAPED,
    entry s!"{STATIC}{SHAPED}",
    entry s!"{SCALAR_BRANCH}{SHAPED}"] do
    expect! (← (← package source).checkBuildAndRun "Vastitas.toml") == exits 42

end Vastitas.Test.ResourceEntryRuntime
