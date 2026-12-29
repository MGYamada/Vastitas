import tests.common

/-! Complete qualification modules through the ordinary source driver. -/
namespace Vastitas.Test.LlvmPreview

open Lean (Json toJson)
open System (FilePath)

def TARGET : Array String :=
  #[
    "--llvm-preview",
    "--target-triple",
    "aarch64-apple-darwin",
    "--data-layout",
    "e-m:o-i64:64-n32:64-S128"]

def preview (s : Scratch) (source : String) : IO Output := do
  s.writePackage "app" source ""
  (← s.command
              "check" "app/Vastitas.toml").args TARGET |>.output

def TABLE : String := "pub indexed finite A { x; y; }
indexed table swap(A) -> A { (y) => x; (x) => y; }
pub fn pick(a: A<>) -> A<> { finite::lookup::<swap>(a) }"

def ASSEMBLED : String := "fn keep(x: Bool) -> Bool { false }
contribution prefer : keep {
    fn keep(x: Bool) requires (HasEq) -> Bool { x }
}
assemble keep { apply prefer; }
fn main() -> Int { if keep(false) { 314 } else { 9 } }"

def ORDERED_CALLS : IO String := read "llvm/fixtures/OrderedCalls.vast"

def LITERAL_COMPARISON : IO String := read "llvm/fixtures/LiteralComparison.vast"

def BOXED_PAIRS : IO String := read "llvm/fixtures/BoxedPairs.vast"

@[test] def stdio_entry_wrappers_leave_the_checked_llvm_unchanged : IO Unit := do
  let s ← Scratch.empty "LLVM StdIO entry"
  for (direct, action) in #[
      ("fn main() -> Int { 42 }", "fn main() -> StdIO<Int> { pure(42) }"),
      ("fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut, err: &mut StdErr) -> Int !{io.stdout(out), io.stderr(err)} { let answer = err.show_or_exit(40 + 2); out.write_line_or_exit(answer); 0 }) }",
       ← read "examples/book/programs/stdio.vast")] do
    let expected ← preview s direct
    let actual ← preview s action
    success expected
    success actual
    expect! actual.stdout == expected.stdout

@[test] def output_count_is_independent_of_block_number : IO Unit := do
  let s ← Scratch.empty "output block index"
  let line := "out.write_line_or_exit(42); "
  let entry := fun body => "fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} { " ++ body ++ " }) }"
  for (count, first) in #[(1364, false), (1365, false), (1365, true)] do
    let branches := "if true {} ".times count
    let body := if first then line ++ branches else branches ++ line
    s.writePackage "app" (entry (body ++ "0")) ""
    success (← (← s.command "check" "app/Vastitas.toml").arg "--native" |>.output)
    expect! (← s.buildAndRun "app/Vastitas.toml") == { exits 0 with stdout := "42\n" }
  -- Split the output sites across arms so no path reaches the separate
  -- checking-depth bound.
  let many := fun n => entry ("if true { " ++ line.times 2048 ++ "0 } else { " ++ line.times n ++ "0 }")
  s.writePackage "app" (many 2048) ""
  expect! (← s.buildAndRun "app/Vastitas.toml") == { exits 0 with stdout := "42\n".times 2048 }
  let rejected ← preview s (many 2049)
  expect! (← expectCode rejected "E_LIMIT").contains "4096 output descriptors", rejected.err

@[test] def object_parameters_can_be_returned_unchanged : IO Unit := do
  let s ← Scratch.empty "Scheme identity"
  let same := "fn same(x: Scheme) -> Scheme { x }"
  for body in #["let x = same(Affine(QQ, 2)); 42", "42"] do
    s.writePackage "app" s!"{same}\nfn main() -> Int \{ {body} }" ""
    success (← (← s.command "check" "app/Vastitas.toml").arg "--native" |>.output)
    expect! (← s.buildAndRun "app/Vastitas.toml") == exits 42
  let library ← preview s ("pub " ++ same)
  success library
  expect! (← utf8 library.stdout).contains "public same"
  success (← (← s.command "check" "app/Vastitas.toml").arg "--native" |>.output)

@[test] def the_entry_owns_only_the_invoked_stdio_output : IO Unit := do
  let s ← Scratch.empty "LLVM StdIO bind"
  let source ← read "examples/book/programs/stdio-bind.vast"
  let output ← preview s source
  success output
  let ir ← utf8 output.stdout
  let calls := ir.textLines.filter (·.contains "call void @vastitas_print_v1")
  expect! calls.size == 2
  expect! (← calls[0]?.must).contains "ptr @show"
  expect! (← calls[1]?.must).contains "ptr null"
  let once := source.replace "bind(StdIO::from_fn(program), finish)" "StdIO::from_fn(program)"
  let identity := source.replace ", finish)" ", pure)"
  let direct ← preview s once
  let bound ← preview s identity
  success direct
  success bound
  expect! bound.stdout == direct.stdout
  let library := "pub fn echo(out: &mut StdOut) -> Int !{io.stdout(out)} { out.write_line_or_exit(42); 0 }
    pub fn later() -> StdIO<Int> !{result(io.stdout)} { StdIO::from_fn(echo) }
    pub fn inc(x: Int) -> Int { x + 1 }"
  let module ← preview s library
  success module
  let text ← utf8 module.stdout
  expect! !text.contains "call void @vastitas_print_v1"
  expect! !text.contains "; public echo\n"
  expect! !text.contains "; public later\n"
  expect! text.contains "; public inc\n"

@[test] def output_calls_borrow_the_once_computed_values_in_statement_order : IO Unit := do
  let s ← Scratch.empty "LLVM output"
  let r ← preview s "fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut, log: &mut StdErr) -> Int !{io.stdout(out), io.stderr(log)} { let x = log.show_or_exit(20 + 22); out.write_line_or_exit(x); x }) }"
  success r
  expect! r.stderr.isEmpty
  let ir ← utf8 r.stdout
  let calls := ir.textLines.filter (·.contains "call void @vastitas_print_v1")
  expect! calls.size == 2
  expect! (← calls[0]?.must).contains "ptr @show1, i64 7, i32 0, ptr %b1v0"
  expect! (← calls[1]?.must).contains "ptr null, i64 0, i32 0, ptr %b2v0"
  expect! ir.count "call ptr @vastitas_int_add_v1" == 1, ir

@[test] def proof_input_pairs_the_complete_revision_with_the_same_llvm_publication : IO Unit := do
  let s ← Scratch.empty "LLVM proof input"
  let source ← read "llvm/fixtures/ComparisonMethod.vast"
  for body in #[source, source.replace "apply ordered;" ""] do
    let assembly ← preview s body
    success assembly
    let check := fun () => s.command "check" "app/Vastitas.toml"
    let receipt ← (← check ()).arg "--print-function-revision" |>.output
    success receipt
    let capture ← (← check ()).arg "--llvm-proof-input" |>.args (TARGET.drop 1) |>.output
    success capture
    let bundle ← parseBytes capture.stdout
    let revision ← parseBytes receipt.stdout
    expect! bundle["revision"] == revision
    expect! (← bundle["llvm"]["ir"].text).toUTF8 == assembly.stdout
    expect! bundle["llvm"]["kind"] == "program"
    expect! bundle["llvm"]["runtime"] == json% ["exact"]
    expect! bundle["llvm"]["loops"] == false
    expect! bundle["llvm"]["official_kernel_checked"] == false
  for conflicting in #[
    #["--llvm-preview"],
    #["--expect-function-revision", "missing.json"],
    #["--print-function-revision"],
    #["--llvm-proof-input"]] do
    let rejected ← (← s.command "check" "app/Vastitas.toml").arg "--llvm-proof-input"
        |>.args (TARGET.drop 1)
        |>.args conflicting
        |>.output
    discard <| expectCode rejected "E_USAGE"
    expect! rejected.stdout.isEmpty

/-- The text of a module whose entry returns the literal `value`. -/
def literalProgram (value : String) (status : UInt8) : String := s!"; flow -> Status
define internal i32 @vq_f0() \{
; block ()
b0:
  %b0v0 = sub i32 {status}, 0 ; status {value}
  ret i32 %b0v0
}
define i32 @main() \{
entry:
  %status = call i32 @vq_f0()
  ret i32 %status
}
"

def assembledSelectors (parent : String) (child : String) : String := s!"abstract type {parent};
abstract type {child} <: {parent};
subtype Bool <: {child};
fn pick(x) domain((Bool));
contribution methods : pick \{
    fn pick(x: Cold) -> Bool \{ false }
    fn pick(x: Warm) -> Bool \{ true }
}
assemble pick \{ apply methods; }
fn main() -> Int \{ if pick(false) \{ 42 } else \{ 7 } }"

@[test] def assembled_selector_hierarchy_binds_the_winner_on_every_kernel_route : IO Unit := do
  let s ← Scratch.empty "physical selector revision"
  let compile := fun parent child => do
    let output ← preview s (assembledSelectors parent child)
    success output
    let raw ← s.captured "app/Vastitas.toml" currentProtocol
    let revision ← kernel raw "function-revision"
    let text ← utf8 output.stdout
    return (raw, revision["function_revision"], text)
  let (warm, revision, warmIr) ← compile "Cold" "Warm"
  let (cold, other, coldIr) ← compile "Warm" "Cold"
  let call := "/pure/dispatch_calls/0"
  let a ← revision.pointer call
  let b ← other.pointer call
  expect! a["id"] == b["id"]
  expect! a["key"] == b["key"]
  expect! a["method"] != b["method"]
  for (ir, value) in #[(warmIr, 1), (coldIr, 0)] do
    expect! ir.contains
        s!"define internal i32 @vq_f0(i32 %b0v0) \{\n; block (Bool)\nb0:\n  %b0v1 = or i32 0, {value}\n  ret i32 %b0v1\n}"
    expect! ir.count "call i32 @vq_f" == 2
    expect! ir.contains "call i32 @vq_f0(i32 %b0v0)"
  let cold ← Place.of cold
  cold["expected_function_revision"].set revision
  assertWireRejected (← kernel (← cold.get) "check") "E_FUNCTION_REVISION"
  discard <| cold.erase "expected_function_revision"
  -- Both decoded hierarchies are lawful. Only the original .vast bytes
  -- determine which of the two contributed definitions is more specific.
  cold["root_source"].set warm["root_source"]
  for args in #[
    #["check"],
    #["check-entry"],
    #["function-revision"],
    #["llvm-check", (← TARGET[2]?.must), (← TARGET[4]?.must)],
    #["llvm-build", (← TARGET[2]?.must), (← TARGET[4]?.must)]] do
    let response ← kernelWithArgs (← cold.get) args
    assertWireRejected response "E_HIERARCHY_SOURCE"
    expect! (response.get? "llvm").isNone

@[test] def assembled_selector_order_drives_both_native_exit_edges : IO Unit := do
  let s ← Scratch.empty "native selector order"
  for (parent, child, status) in #[("Cold", "Warm", 42), ("Warm", "Cold", 7)] do
    s.writePackage "app" (assembledSelectors parent child) ""
    for (name, flags) in #[("lean", #[]), ("llvm", #["--llvm-preview"])] do
      let build ← (← s.command "build" "app/Vastitas.toml").args flags
          |>.args #["-o", name]
          |>.output
      success build
      expect! (← (Command.new (s.path / name)).output).code == some status

@[test] def boolean_comparison_replays_the_selected_truth_table_and_checks_the_other_method : IO Unit := do
  let s ← Scratch.empty "boxed Boolean comparison"
  let source ← read "llvm/fixtures/BoolComparison.vast"
  let selected ← preview s source
  success selected
  let text ← utf8 selected.stdout
  for predicate in #["eq", "ne"] do
    let operation :=
        s!"%cmp0_2 = icmp {predicate} i32 %b0v0, %b0v1\n  %b0v2 = zext i1 %cmp0_2 to i32"
    expect! text.count operation == 1
  let revision ← (← s.command "check" "app/Vastitas.toml").arg "--print-function-revision" |>.output
  success revision
  discard <| s.write "selected.json" (← utf8 revision.stdout)
  let fallback ← preview s (source.replace "apply equality;" "")
  success fallback
  expect! selected.stdout != fallback.stdout
  let stale ← (← s.command "check" "app/Vastitas.toml").args TARGET
      |>.args #["--expect-function-revision", "selected.json"]
      |>.output
  discard <| expectCode stale "E_FUNCTION_REVISION"
  expect! stale.stdout.isEmpty
  for invalid in #[
    source.replace "left != right" "left < right",
    source.replace "left == right" "left >= right"] do
    let rejected ← preview s invalid
    discard <| expectCode rejected "E_OPERATOR"
    expect! rejected.stdout.isEmpty

@[test] def repeated_assembled_calls_retain_both_occurrences_in_the_revision_and_llvm : IO Unit := do
  let s ← Scratch.empty "repeated assembled comparison"
  let original ← read "llvm/fixtures/ComparisonMethod.vast"
  let repeated := original.replace "{ 42 }" "{ if before(right, left) { 9 } else { 42 } }"
  let result ← preview s repeated
  success result
  let text ← utf8 result.stdout
  let bodies :=
      ((text.pieces "define internal ").filterMap
              (fun section' => (section'.splitOnce? "\n}").map (fun (body, _) => body))).filter
          (·.contains "call i32 @vq_f")
  expect! bodies.size == 1
  let calls ← ((← bodies[0]?.must).textLines.filterMap (·.splitOnce? "call i32 @vq_f")).mapM
      (fun (dst, call) => do return (dst.trimmed, (← (call.splitOnce? "(").must).1))
  expect! calls.size == 2
  expect! (← calls[0]?.must).2 == (← calls[1]?.must).2
  expect! (← calls[0]?.must).1 != (← calls[1]?.must).1
  let receipt ← (← s.command "check" "app/Vastitas.toml").arg "--print-function-revision" |>.output
  success receipt
  let revision ← parseBytes receipt.stdout
  let records ← revision["pure"]["dispatch_calls"].items
  expect! records.size == 2
  let family ← ((← revision["families"].items).find?
      (fun (family : Json) => family["id"]["name"] == "before")).must
  let selected := family["dispatch"][0]["selected"]
  expect! selected["origin"]["contribution"]["name"] == "ordered"
  for record in records do
    expect! record["method"] == selected["ordinal"]
    expect! record["id"] == (← records[0]?.must)["id"]
  discard <| s.write "twice.json" (← utf8 receipt.stdout)
  s.writePackage "app" original ""
  let once ← (← s.command "check" "app/Vastitas.toml").args TARGET
      |>.args #["--expect-function-revision", "twice.json"]
      |>.output
  discard <| expectCode once "E_FUNCTION_REVISION"
  expect! once.stdout.isEmpty

@[test] def literal_comparisons_bind_both_assembled_bodies_to_the_revision : IO Unit := do
  let s ← Scratch.empty "exact literal comparison"
  let original ← preview s (← LITERAL_COMPARISON)
  success original
  let receipt ← (← s.command "check" "app/Vastitas.toml").arg "--print-function-revision" |>.output
  success receipt
  IO.FS.writeBinFile (s.path / "receipt.json") receipt.stdout
  let replay := fun () => do
    (← s.command
                "check" "app/Vastitas.toml").args TARGET
        |>.args #["--expect-function-revision", "receipt.json"]
        |>.output
  let matched ← replay ()
  success matched
  expect! matched.stdout == original.stdout
  -- Editing either method preserves its Boolean answer and all LLVM bytes.
  -- Each original integer is still part of the checked program's revision.
  for (old, new) in #[("0 == 256", "0 == 512"), ("!= -1", "!= -257")] do
    let edited ← preview s ((← LITERAL_COMPARISON).replace old new)
    success edited
    expect! edited.stdout == original.stdout
    let stale ← replay ()
    discard <| expectCode stale "E_FUNCTION_REVISION"
    expect! stale.stdout.isEmpty

def checkNativeStatus (source : String) (status : Nat) : IO Unit := do
  let s ← Scratch.empty "assembled native comparison"
  s.writePackage "app" source ""
  for (name, flags) in #[("lean", #[]), ("llvm", #["--llvm-preview"])] do
    let build ← (← s.command "build" "app/Vastitas.toml").args flags |>.args #["-o", name] |>.output
    success build
    expect! (← (Command.new (s.path / name)).output).code == some status

@[test] def literal_comparisons_use_full_integers_in_the_native_selected_method : IO Unit := do
  for (op, status) in #[("!=", 42), ("==", 7)] do
    checkNativeStatus ((← LITERAL_COMPARISON).replace "!=" op) status

@[test] def executable_actions_return_one_artifact_for_the_same_wire_and_target : IO Unit := do
  let project ← Scratch.empty "shared executable artifact"
  for (source, kind) in #[
    ((← read "llvm/fixtures/ExitStatus.vast"), "program"),
    (ASSEMBLED, "program"),
    ("resource fn main() -> Int { value { -1 } }", "program")] do
    project.writePackage "app" source ""
    let wire ← project.captured "app/Vastitas.toml" currentProtocol
    for (triple, layout) in #[
      ((← TARGET[2]?.must), (← TARGET[4]?.must)),
      ("x86_64-unknown-linux-gnu", "e-m:e-i64:64-n8:16:32:64-S128")] do
      let checked ← kernelWithArgs wire #["llvm-check", triple, layout]
      let built ← kernelWithArgs wire #["llvm-build", triple, layout]
      expect! checked["ok"] == true, s!"{checked.compress}"
      expect! checked["llvm"]["kind"] == kind
      expect! checked["llvm"]["triple"] == triple
      expect! checked["llvm"]["layout"] == layout
      expect! checked == built
      let proof ← kernelWithArgs wire #["llvm-proof-input", triple, layout]
      expect! proof["ok"] == true, s!"{proof.compress}"
      expect! proof["llvm"] == checked["llvm"]
      let fields ← proof["function_revision"].fields
      expect! fields.contains "schema" && !fields.contains "input"
    let stale ← Place.of wire
    stale["expected_function_revision"].set (json% {})
    let check ← kernelWithArgs (← stale.get)
        #["llvm-check", (← TARGET[2]?.must), (← TARGET[4]?.must)]
    let build ← kernelWithArgs (← stale.get)
        #["llvm-build", (← TARGET[2]?.must), (← TARGET[4]?.must)]
    assertWireRejected check "E_FUNCTION_REVISION"
    expect! (check.get? "llvm").isNone
    expect! check == build
    let proof ← kernelWithArgs (← stale.get)
        #["llvm-proof-input", (← TARGET[2]?.must), (← TARGET[4]?.must)]
    assertWireRejected proof "E_ARGUMENT"
    expect! (proof.get? "llvm").isNone && (proof.get? "function_revision").isNone

@[test] def only_a_root_main_selects_a_program : IO Unit := do
  let project ← Scratch.empty "library entry scope"
  project.writePackage "lib" "pub fn main() -> Int { 19 }" ""
  for (source, dependencies) in #[
    (TABLE, ""),
    (s!"{TABLE}\nmod inner \{ pub fn main() -> Int \{ 7 } }", ""),
    (TABLE, "lib={path='../lib'}")] do
    project.writePackage "app" source dependencies
    let wire ← project.captured "app/Vastitas.toml" currentProtocol
    let check ← kernelWithArgs wire #["llvm-check", (← TARGET[2]?.must), (← TARGET[4]?.must)]
    -- A library contains every function of the root package and those that
    -- they call. It has no process entry.
    expect! check["llvm"]["kind"] == "library", s!"{check.compress}"
    let text ← check["llvm"]["ir"].text
    expect! !text.contains "@main(", text
    expect! text.count "define " == 1 + (source != TABLE).toNat, text
    expect! text.count "; public pick\ndefine i32 @vq_f" == 1
    let build ← kernelWithArgs wire #["llvm-build", (← TARGET[2]?.must), (← TARGET[4]?.must)]
    assertWireRejected build "E_MAIN"
    expect! (build.get? "llvm").isNone

@[test] def exact_exit_status_and_library_bytes_come_from_checked_public_core : IO Unit := do
  let s ← Scratch.empty "LLVM check"
  for (literal, status) in #[
    ("0", 0),
    ("42", 42),
    ("256", 0),
    ("-257", 255),
    ("340282366920938463463374607431768211498", 42)] do
    let out ← preview s s!"fn main() -> Int \{ {literal} }"
    success out
    let text ← utf8 out.stdout
    expect! text.startsWith "target triple = ", text
    expect! text.endsWith s!"\n\n{literalProgram literal status}", text
    expect! text.count "define " == 2
    expect! !text.contains "declare ", text
  let a ← preview s TABLE
  success a
  let leaf ← utf8 a.stdout
  expect! leaf.contains
      "; table 2\n@vq_t0 = private unnamed_addr constant [3 x i32] [i32 1, i32 0, i32 4294967295]\n"
  let b ← preview s s!"{TABLE}\npub fn forward(a: A<>) -> A<> \{ pick(a) }"
  success b
  let linked ← utf8 b.stdout
  expect! linked.startsWith leaf
  expect! linked.endsWith
      "; public forward\ndefine i32 @vq_f1(i32 %b0v0) {\n; block (Finite)\nb0:\n  \
         %b0v1 = call i32 @vq_f0(i32 %b0v0)\n  ret i32 %b0v1\n}\n"

@[test] def binary_lookup_preserves_nominal_axes_and_composition_order : IO Unit := do
  let s ← Scratch.empty "binary LLVM lookup"
  let group ← read "llvm/fixtures/S3Composition.vast"
  let layout := "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
  let emit := fun (source : String) (layout : String) => do
    s.writePackage "app" source ""
    (← s.command
                "check" "app/Vastitas.toml").args (TARGET.take 4) |>.arg layout |>.output
  let output ← emit group layout
  success output
  let text ← utf8 output.stdout
  expect! text.contains "; public composeArrow\ndefine i32 @vq_f0(i32 %b0v0, i32 %b0v1)"
  -- (1,2) and (2,1) have different products in S3. The last cell is the
  -- ordinal of every pair outside the table.
  let cells :=
      (← ((← (text.splitOnce?
                  "; table 6 6\n@vq_t0 = private unnamed_addr constant [37 x i32] [").must).2.splitOnce?
              "]\n").must).1.pieces ", "
  expect! cells.size == 37
  expect! (← cells[8]?.must) == "i32 4"
  expect! (← cells[13]?.must) == "i32 3"
  expect! (← cells[36]?.must) == "i32 4294967295"
  let row := fun (text : String) =>
    ((text.textLines.filterMap (·.splitOnce? "_2_")).filterMap
            (fun (_, l) => l.splitOnce? "icmp ult i32 ")).map (fun (_, l) => l)
  expect! row text == #["%b0v0, 6", "%b0v1, 6"]
  let swapped := group.replace ">(g, f)" ">(f, g)"
  let reversed ← emit swapped layout
  success reversed
  expect! row (← utf8 reversed.stdout) == #["%b0v1, 6", "%b0v0, 6"]
  let rectangular := "indexed finite A { a; b; }
indexed finite B { x; y; z; }
indexed table t(A,B) -> A {
    (a,x) => b; (b,x) => a; (a,y) => a; (b,y) => b; (a,z) => a; (b,z) => a;
}
pub fn pick(i: A<>, j: B<>) -> A<> { finite::lookup::<t>(i,j) }"
  let output ← emit rectangular layout
  success output
  let text ← utf8 output.stdout
  expect! row text == #["%b0v0, 2", "%b0v1, 3"]
  expect! text.contains " = mul i32 %b0v0, 3\n"
  let empty := "indexed finite A {} indexed finite B { x; }
indexed table t(B,A) -> B {} pub fn pick(i: B<>, j: A<>) -> B<> { finite::lookup::<t>(i,j) }"
  let output ← emit empty layout
  success output
  let text ← utf8 output.stdout
  expect! row text == #["%b0v0, 1", "%b0v1, 0"]
  expect! text.contains
      "; table 1 0\n@vq_t0 = private unnamed_addr constant [1 x i32] [i32 4294967295]\n"
  -- A pointer index of 8 bits cannot address the rows, so this target gets a
  -- module that reads the table without a pointer.
  for (source, rows) in #[(group, 36), (rectangular, 6), (empty, 0)] do
    let output ← emit source "e-p:32:32:32:8"
    success output
    let text ← utf8 output.stdout
    expect! text.contains "  switch i32 %row, label %miss [", text
    expect! !text.contains "getelementptr", text
    expect! text.count ", label %r" == rows, text
    let wide ← emit source "e-p:32:32:32:32"
    success wide
    let wide ← utf8 wide.stdout
    expect! wide.contains "getelementptr" && !wide.contains "switch"

/-- The limit on the blocks of one function holds for a program with storage and
for one without it, and it is above the statements of one function. -/
@[test] def many_branches_and_many_values_stay_within_the_limits : IO Unit := do
  let s ← Scratch.empty "LLVM growth"
  let conditions := fun (n : Nat) =>
    let steps :=
        String.join ((Array.range' 1 n).map
            (fun i => s!"    let x{i} = if b \{ x{i - 1} } else \{ a };\n")).toList
    s!"fn f(a: Int, b: Bool) -> Int \{\n    let x0 = 1;\n{steps}    x{n}\n}\n\
             fn main() -> Int \{ f(3, true) }"
  for n in #[100, 1400] do
    let output ← preview s (conditions n)
    success output
    let text ← utf8 output.stdout
    expect! text.count "  br i1 " >= n
  -- One value and the calls of the storage runtime. The emission takes
  -- time in proportion to the size of the program.
  let values := fun (n : Nat) =>
    let steps :=
        String.join ((Array.range n).map
            (fun i => s!"    let v{i}: Int = value \{ {i} + {i} };\n")).toList
    s!"resource fn main() -> Int \{\n{steps}    allocate x: F64<RR>[1];\n    drop(x);\n    value \{ 0 }\n}"
  -- Work that grows with the square of the values takes half a minute here.
  let start ← IO.monoMsNow
  success (← preview s (values 400))
  let elapsed := (← IO.monoMsNow) - start
  expect! elapsed < 10000, s!"{elapsed} ms"

@[test] def closed_exact_operators_retain_method_keys_and_unbounded_values : IO Unit := do
  let s ← Scratch.empty "LLVM canonical arithmetic"
  let big := "340282366920938463463374607431768211457"
  for (expression, value, status) in #[
    ("int(2 - 9)", "0", 0),
    ("int(4 * 70)", "280", 24),
    ("let n: Nat = 7; let d: Nat = 2; int(n / d)", "3", 3),
    ("let n: Nat = 7; let d: Int = -3; n / d", "-2", 254),
    ("let n: Nat = 3; -7 / n", "-3", 253),
    ("let n: Nat = 0; -7 / n", "0", 0),
    ("-7 / 0", "0", 0),
    ("std::operator::neg(-17)", "17", 17),
    (s!"({big} * {big}) - ({big} + 1)",
     "115792089237316195423570985008687907853610267032561502502920958615344897851391",
     255)] do
    let output ← preview s s!"fn main() -> Int \{ {expression} }"
    success output
    expect! (← utf8 output.stdout).endsWith (literalProgram value status), expression
  let mut results := #[]
  for expression in #["n / d + 12", "std::operator::add(std::operator::div(n, d), 12)"] do
    let output ← preview s s!"fn main() -> Int \{ let n: Nat = 7; let d = -3; {expression} }"
    success output
    let receipt ← (← s.command "check" "app/Vastitas.toml").arg "--print-function-revision"
        |>.output
    success receipt
    let revision ← Place.of (← parseBytes receipt.stdout)
    let sites ← (← revision["pure"]["operator_sites"].get).items
    let divide ← (sites.find? (fun (s : Json) => s["id"]["name"] == "div")).must
    expect! divide["id"]["package"]["source"] == "vastitas:compat:operators"
    expect! divide["key"] == json% ["Nat", "Int"]
    results := results.push (output.stdout, sites)
    revision["pure"]["operator_sites"][0]["key"].set (json% ["Bool"])
    IO.FS.writeBinFile (s.path / "forged.json") (← revision.get).compress.toUTF8
    let forged ← (← s.command "check" "app/Vastitas.toml").args TARGET
        |>.args #["--expect-function-revision", "forged.json"]
        |>.output
    discard <| expectCode forged "E_FUNCTION_REVISION"
    expect! forged.stdout.isEmpty
  expect! (← results[0]?.must) == (← results[1]?.must)

@[test] def boxed_integer_exports_bind_their_argument_order_and_full_revision : IO Unit := do
  let s ← Scratch.empty "boxed integer ABI"
  let source ← read "llvm/fixtures/BoxedArithmetic.vast"
  let out ← preview s source
  success out
  let text ← utf8 out.stdout
  expect! text.contains
      "; flow -> Int\n; public quotient\n@c0_0_2 = private constant [2 x i8] c\"5\\00\"\n\
         define ptr @vq_f0(ptr %b0v0, ptr %b0v1) {\n; block (Nat, Int)\n"
  expect! text.contains "call ptr @vastitas_nat_int_div_v1(ptr %b0v3, ptr %b0v1)"
  expect! text.contains "call ptr @vastitas_int_add_v1(ptr %b0v4, ptr %b0v4)"
  let revision ← (← s.command "check" "app/Vastitas.toml").arg "--print-function-revision" |>.output
  success revision
  IO.FS.writeBinFile (s.path / "revision.json") revision.stdout
  let changed := source.replace "div(remainder, divisor)" "div(divisor, remainder)"
  let other ← preview s changed
  success other
  expect! (← utf8 other.stdout).contains "call ptr @vastitas_int_nat_div_v1(ptr %b0v1, ptr %b0v3)"
  let stale ← (← s.command "check" "app/Vastitas.toml").args TARGET
      |>.arg "--expect-function-revision"
      |>.arg (s.path / "revision.json")
      |>.output
  discard <| expectCode stale "E_FUNCTION_REVISION"
  expect! stale.stdout.isEmpty
  -- A function without `pub` stays in the module under internal linkage.
  for (hidden, function) in #[
    (source.replace "pub fn" "fn", "define internal ptr @vq_f0(ptr %b0v0, ptr %b0v1) {"),
    (s!"{source} fn sibling(x: Int) -> Int \{ x }",
     "; flow -> Int\ndefine internal ptr @vq_f1(ptr %b0v0) {")] do
    let result ← preview s hidden
    success result
    let text ← utf8 result.stdout
    expect! text.contains function, text
    expect! text.count "; public " == hidden.count "pub fn"

@[test] def integer_predicate_binds_operand_order_and_scalar_result_to_its_revision : IO Unit := do
  let s ← Scratch.empty "integer predicate revision"
  let source ← read "llvm/fixtures/IntegerPredicate.vast"
  let original ← preview s source
  success original
  let text ← utf8 original.stdout
  expect! text.contains "define i32 @vq_f0(ptr %b0v0, ptr %b0v1)"
  expect! text.contains "call i32 @vastitas_int_le_v1(ptr %b0v3, ptr %b0v1)"
  expect! text.contains "ret i32 %b0v4"
  let revision ← (← s.command "check" "app/Vastitas.toml").arg "--print-function-revision" |>.output
  success revision
  let saved := s.path / "revision.json"
  IO.FS.writeBinFile saved revision.stdout
  let changed ← preview s (source.replace "offset <= b" "b <= offset")
  success changed
  expect! (← utf8 changed.stdout).contains "call i32 @vastitas_int_le_v1(ptr %b0v1, ptr %b0v3)"
  let stale ← (← s.command "check" "app/Vastitas.toml").args TARGET
      |>.arg "--expect-function-revision"
      |>.arg saved
      |>.output
  discard <| expectCode stale "E_FUNCTION_REVISION"
  expect! stale.stdout.isEmpty

@[test] def boxed_program_preserves_call_targets_and_borrowed_returns : IO Unit := do
  let s ← Scratch.empty "boxed integer module"
  let source ← read "llvm/fixtures/BoxedProgram.vast"
  let out ← preview s source
  success out
  let text ← utf8 out.stdout
  expect! text.count "define internal ptr " == 4
  expect! text.contains "call void @vastitas_retain_v1(ptr %b0v0)\n  ret ptr %b0v0"
  expect! text.contains "%b0v3 = call ptr @vq_f2(ptr %b0v1, ptr %b0v2)"
  expect! text.contains "call i32 @vastitas_exit_status_v1(ptr %result)"
  let revision ← (← s.command "check" "app/Vastitas.toml").arg "--print-function-revision" |>.output
  success revision
  discard <| s.write "saved.json" (← utf8 revision.stdout)
  let changed ← preview s (source.replace "keep(x) + x" "keep(x) - x")
  success changed
  expect! text.toUTF8 != changed.stdout
  let stale ← (← s.command "check" "app/Vastitas.toml").args TARGET
      |>.args #["--expect-function-revision", "saved.json"]
      |>.output
  discard <| expectCode stale "E_FUNCTION_REVISION"
  expect! stale.stdout.isEmpty
  let excessive := "fn sq(x: Int) -> Int { x * x } fn main() -> Int { let x = sq(256);"
  let mut source := excessive
  for i in [1:12 + 1] do
    let prev := if i == 1 then "x" else s!"x{i - 1}"
    source := source ++ s!"let x{i} = sq({prev});"
  source := source ++ "x12 }"
  -- sq(256) has 17 bits, and each call doubles the exponent: the ninth call
  -- after it computes 2^8192. The rejection names the product and its call.
  let message ← expectCode (← preview s source) "E_LIMIT"
  let column := fun (marker : String) => do return (← (source.offset? marker).must) + 1
  for expected in #[
    "4096 bits",
    s!"main.vast:1:{(← column "x * x")}: E_LIMIT",
    "this expression computes an integer of ",
    s!"main.vast:1:{(← column "let x8 ")}: note: called from this statement"] do
    expect! message.contains expected, s!"missing {expected}\n{message}"

/-- `s1` adds one, and each `s2k` applies `sk` twice. -/
def doubled (last : Nat) : String := Id.run do
  let mut source := "fn s1(x: Int) -> Int { x + 1 }\n"
  let mut k := 1
  while k < last do
    source := source ++ s!"fn s{2 * k}(x: Int) -> Int \{ s{k}(s{k}(x)) }\n"
    k :=
        k *
            2
  return source

/-- The two limits on work name the call that uses the budget and the amount
that the program needs (#1191). -/
@[test] def work_limits_name_the_expensive_call_and_the_amount : IO Unit := do
  let s ← Scratch.empty "work limits"
  let rejected := fun (source : String) (marker : String) (message : String) (notes : Array (String × String)) => do
    let place := fun (marker : String) => do
      let before := source.cut 0 (← (source.offset? marker).must)
      let line := before.count "\n" + 1
      let column :=
          before.utf8ByteSize - ((before.lastOffset? "\n").map (fun i => i + 1)).getD 0 + 1
      return s!"main.vast:{line}:{column}: "
    let rendered ← expectCode (← preview s source) "E_LIMIT"
    let first ← rendered.textLines[0]?.must
    expect! first.contains s!"{(← place marker)}E_LIMIT: " && first.endsWith message, rendered
    for (marker, note) in notes do
      let note := s!"{(← place marker)}note: {note}"
      expect! rendered.contains note, s!"missing {note}\n{rendered}"
  -- The statements before `last` stay below the limit.
  let source :=
      s!"{doubled
          4096}fn main() -> StdIO<Int> \{ StdIO::from_fn(fn(log: &mut StdErr) -> Int !\{io.stderr(log)} \{\n    let a = s1024(0);\n    let b = s2048(a);\n    let last = log.show_or_exit(s4096(b));\n    0\n}) }"
  rejected source "s1(s1(x))"
      "; this program needs 57340; the limit is reached in the call of `s1` in this expression"
      #[("s2(s2(x))", "called from this expression"), ("let last", "called from this statement")]
  let source :=
      s!"{doubled
          262144}fn skipped(n: Int) -> Int \{ if n == 0 \{ 0 } else \{ s262144(n) } }\nfn main() -> StdIO<Int> \{ StdIO::from_fn(fn(log: &mut StdErr) -> Int !\{io.stderr(log)} \{\n    let first = log.show_or_exit(1);\n    let last = log.show_or_exit(skipped(0));\n    0\n}) }"
  rejected source "if n == 0" "; the call of `s262144` in this expression needs 14155726"
      #[("let last", "called from this statement")]
  -- No call of `main` needs more than half of the work.
  let source :=
      s!"{doubled
          65536}fn main() -> Int \{\n    let a = s65536(1);\n    let b = s65536(s65536(a));\n    b - b\n}"
  rejected source "let b" "; this statement needs the most, 6291411" #[]
  -- A loop counts once, so it does not lift the limit on expanded work. Each
  -- call pays for the table of functions, which the second program extends.
  for (unused, first, units) in #[
    ("", "for _ in 0..0 { }", 3145684),
    ("fn unused() -> Int { for _ in 0..9 { } 0 }\n", "", 3276754)] do
    let source := s!"{doubled 65536}{unused}fn main() -> Int \{\n    {first}\n    s65536(0)\n}"
    rejected source "s65536(0)" s!"; the call of `s65536` in this expression needs {units}" #[]

/-- A function of a dependency that nothing calls has no place in the module. It
comes before the root package in the checked program (#1222). -/
@[test] def a_work_limit_keeps_its_place_with_an_unused_dependency : IO Unit := do
  let s ← Scratch.empty "work limit dependency"
  let source := s!"{doubled 8192}fn main() -> StdIO<Int> \{ StdIO::from_fn(fn(log: &mut StdErr) -> Int !\{io.stderr(log)} \{\n    let last = log.show_or_exit(s8192(0));\n    0\n}) }"
  s.writePackage "app" source "dep = { path = \"../dep\" }"
  let rejected := fun (dependency : String) => do
    s.writePackage "dep" dependency ""
    let output ← (← s.command "check" "app/Vastitas.toml").args TARGET |>.output
    expectCode output "E_LIMIT"
  let plain ← rejected ""
  expect! plain.contains "this program needs 65538; the limit is reached in the call of `s1`", plain
  expect! (← rejected "pub fn unused(x: Int) -> Int { x }") == plain

@[test] def assembled_calls_keep_the_selected_target_and_ordered_nested_arguments : IO Unit := do
  let s ← Scratch.empty "assembled nested calls"
  let original ← preview s (← ORDERED_CALLS)
  success original
  let llvm ← utf8 original.stdout
  let mut calls := llvm.textLines.filter (·.contains "call ptr @vq_f")
  expect! (← calls[0]?.must).trimmed == "%b0v2 = call ptr @vq_f0(ptr %b0v0, ptr %b0v1)"
  expect! (← calls[1]?.must).trimmed == "%b0v5 = call ptr @vq_f0(ptr %b0v3, ptr %b0v4)"
  expect! (← calls[2]?.must).trimmed == "%b0v6 = call ptr @vq_f1(ptr %b0v2, ptr %b0v5)"
  let revision ← (← s.command "check" "app/Vastitas.toml").arg "--print-function-revision" |>.output
  success revision
  discard <| s.write "original.json" (← utf8 revision.stdout)
  for changed in #[
    (← ORDERED_CALLS).replace "pick(delta(9, 4), delta(3, 1))"
        "let a = delta(9, 4); let b = delta(3, 1); pick(b, a)",
    (← ORDERED_CALLS).replace "apply forward;" ""] do
    let other ← preview s changed
    success other
    expect! other.stdout != original.stdout
    let stale ← (← s.command "check" "app/Vastitas.toml").args TARGET
        |>.args #["--expect-function-revision", "original.json"]
        |>.output
    discard <| expectCode stale "E_FUNCTION_REVISION"
    expect! stale.stdout.isEmpty

@[test] def native_assembled_nested_calls_observe_argument_and_method_changes : IO Unit := do
  checkNativeStatus (← ORDERED_CALLS) 23
  checkNativeStatus
      ((← ORDERED_CALLS).replace "delta(9, 4), delta(3, 1)" "delta(3, 1), delta(9, 4)") 17
  checkNativeStatus ((← ORDERED_CALLS).replace "apply forward;" "") 17

@[test] def typed_forwarding_preserves_the_llvm_module_for_singleton_and_assembled_methods : IO Unit := do
  let project ← Scratch.empty "typed forwarding in a sealed family"
  let direct := "fn relay(x: Int) -> Int { x }
fn keep(x: Int) -> Int { x }
contribution prefer : keep { fn keep(x: Int) requires (HasEq) -> Int { x } }
assemble keep { apply prefer; }
fn main() -> Int { relay(keep(42)) }"
  let original ← preview project direct
  success original
  let revision ← (← project.command "check" "app/Vastitas.toml").arg "--print-function-revision"
      |>.output
  success revision
  discard <| project.write "direct.json" (← utf8 revision.stdout)
  let bound := direct.replace "{ x }" "{ let y: Int = x; y }"
  let forwarded ← preview project bound
  success forwarded
  expect! forwarded.stdout == original.stdout
  let text ← utf8 forwarded.stdout
  expect! text.count "; flow -> Int" == 4
  expect! text.count "; block (Int)" == 3
  expect! text.count "ret ptr %b0v0\n" == 3
  let stale ← (← project.command "check" "app/Vastitas.toml").args TARGET
      |>.args #["--expect-function-revision", "direct.json"]
      |>.output
  discard <| expectCode stale "E_FUNCTION_REVISION"
  expect! stale.stdout.isEmpty

@[test] def boxed_pair_results_bind_both_methods_to_the_revision : IO Unit := do
  let s ← Scratch.empty "pair-valued method revision"
  let original ← preview s (← BOXED_PAIRS)
  success original
  let text ← utf8 original.stdout
  expect! text.count "define internal ptr " == 5
  let signatures ← ((text.pieces "; flow -> ").drop 1).mapM (fun function => do
        let (result, rest) ← (function.splitOnce? "\n").must
        let params := (← (rest.splitOnce? "; block (").must).2
        return s!"({(← (params.splitOnce? "\n").must).1} -> {result}")
  expect! signatures ==
      #[
        "(Nat) -> Pair<Nat>",
        "(Pair<Int>) -> Pair<Int>",
        "(Int) -> Pair<Int>",
        "() -> Int",
        "(Int) -> Pair<Int>"]
  let receipt ← (← s.command "check" "app/Vastitas.toml").arg "--print-function-revision" |>.output
  success receipt
  discard <| s.write "revision.json" (← utf8 receipt.stdout)
  let replay := fun () => do
    (← s.command
                "check" "app/Vastitas.toml").args TARGET
        |>.args #["--expect-function-revision", "revision.json"]
        |>.output
  let matched ← replay ()
  success matched
  expect! matched.stdout == original.stdout
  for edited in #[
    (← BOXED_PAIRS).replace "apply prioritized;" "",
    (← BOXED_PAIRS).replace "pair(0, x)" "pair(1, x)"] do
    let other ← preview s edited
    success other
    expect! other.stdout != original.stdout
    let stale ← replay ()
    discard <| expectCode stale "E_FUNCTION_REVISION"
    expect! stale.stdout.isEmpty
  let invalid ← preview s "pub fn bad(p: Pair<Int>) -> Pair<Nat> { p }"
  discard <| expectCode invalid "E_TYPE"
  expect! invalid.stdout.isEmpty

/-- Both hashes name real inputs. Keeping an old C shim in addition to the
new object would still let many programs pass a run-only test. -/
private def expectRuntime (record : Json) (parts : Json) : IO Unit := do
  let rt := record["runtime"]
  expect! rt["implementation"] == "vastitas.runtime-ir.v1"
  expect! rt["parts"] == parts
  expect! rt["passes"] == json% ["default<O2>"]
  expect! rt["ir"] == "runtime.ll"
  expect! rt["object"] == "runtime.o"
  let inputs := record["link_inputs"]["sha256"]
  for name in #["runtime.ll", "runtime.o"] do
    expect! (← inputs[name].text).utf8ByteSize == 64
  for name in #["exact.c", "extent.c", "primitive.c", "output.c", "libvastitas_llvm_storage.a"] do
    expect! (inputs.get? name).isNone, name
  expect! (← record["link_arguments"].items).contains (json% "runtime.o")

@[test] def native_record_preserves_excluded_roots : IO Unit := do
  let s ← Scratch.empty "unused roots"
  s.writePackage "app" "fn hidden() -> Int { 43 } fn main() -> Int { 42 }" ""
  success (← (← s.command "build" "app/Vastitas.toml").args #["-o", "program"] |>.output)
  let record ← nativeBuildRecord (s.path / "program")
  let names ← record["llvm"]["unreachable"].items
  expect! names.size == 1 && (names[0]?.bind Json.text?).any (·.endsWith "::hidden")
  expect! (← record["llvm"]["originals"].items).size == 1

@[test] def boxed_output_records_the_output_runtime : IO Unit := do
  let s ← Scratch.empty "boxed output"
  s.writePackage "app" "fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} { out.write_line_or_exit(42); 0 }) }" ""
  success (← (← s.command "build" "app/Vastitas.toml").args #["-o", "program"] |>.output)
  let path := s.path / "program"
  let record ← nativeBuildRecord path
  expectRuntime record (json% ["exact", "output"])
  let run ← (Command.new path).output
  success run
  expect! run.stdout == "42\n".toUTF8
  expect! run.stderr.isEmpty

/-- An extent of the run needs storage and boxed integers, so only such a program includes the conversion. -/
@[test] def an_extent_of_the_run_records_the_extent_conversion : IO Unit := do
  let s ← Scratch.empty "runtime extent"
  s.writePackage "app" "resource fn main() -> Int {
    let n: Int = value { 2 + 1 };
    runtime_allocate data: F64<RR>[n] runtime_layout(n, 1, n, false);
    runtime_drop(data);
    value { n }
}"
      ""
  let flags := if System.Platform.isOSX then "" else "-Wl,--gc-sections "
  let wrapper ← s.write "observe" ("#!/bin/sh\nset -eu\n" ++
    "for arg do case \"$arg\" in */runtime.o) cp \"$arg\" \"$OBSERVE/runtime.o\"\n" ++
    "  cp \"$(dirname \"$arg\")/runtime.ll\" \"$OBSERVE/runtime.ll\" ;; esac; done\n" ++
    "exec cc " ++ flags ++ "\"$@\"\n")
  chmod wrapper "700"
  success (← (← s.command "build" "app/Vastitas.toml").args #["--native-cc", "./observe", "-o", "program"]
    |>.env "OBSERVE" s.path |>.output)
  let path := s.path / "program"
  let record ← nativeBuildRecord path
  expectRuntime record (json% ["exact", "extent", "storage"])
  for name in #["runtime.ll", "runtime.o"] do
    let hash ← sha256 (← IO.FS.readBinFile (s.path / name))
    expect! record["link_inputs"]["sha256"][name] == Json.str s!"{hash}"
  let runtime ← IO.FS.readFile (s.path / "runtime.ll")
  expect! runtime.contains "define i64 @vastitas_extent_v1"
  expect! runtime.contains "define i32 @vstorage_allocate"
  expect! !runtime.contains "define void @vastitas_print_v1"
  let run ← (Command.new path).output
  expect! run.code == some 3

/-- The affine example with its `main` replaced by `body`. -/
def affineProgram (prefix' : String) (body : String) : IO Scratch := do
  let source ← read "examples/packages/geometry/affine-geometry/src/main.vast"
  let (declarations, _) ← (source.splitOnce? "fn main() -> StdIO<Int> {").must
  examplePackage prefix' "examples/packages/geometry/affine-geometry"
      #[("src/main.vast", s!"{declarations}fn main() -> StdIO<Int> \{ StdIO::from_fn(fn(out: &mut StdOut) -> Int !\{io.stdout(out)} \{ {body} }) }\n")]

/-- The runtime of the indexed primitives, in the order of the linker, joins the
boxed runtime only for a program that calls one (#1018). -/
@[test] def primitive_calls_link_their_runtime_and_return_the_exact_values : IO Unit := do
  let PARTS := #["libvastitas_llvm_primitive.a", "libInit.a"]
  -- t^2 at -7 is 49, and at the larger point it has more than 64 bits. The
  -- coefficient of t in (t + 1)^2 is 2, and t^2 + 1 is another map.
  let s ← affineProgram "native primitive calls" "out.write_line_or_exit(value(compose(sq(), at(-7))));
         out.write_line_or_exit(value(compose(sq(), at(123456789012345678901234567890))));
         out.write_line_or_exit(slope(compose(sq(), shift())));
         out.write_line_or_exit(same(compose(sq(), shift()), compose(shift(), sq())));
         out.write_line_or_exit(same(compose(toS(), toX()), dsToS()));
         5"
  expect! (← s.checkBuildAndRun "Vastitas.toml") ==
      { status := 5,
        stdout := "(49, 1)\n(15241578753238836750495351562536198787501905199875019052100, 1)\n\
                     (2, 1)\nfalse\ntrue\n" : Run }
  let record ← nativeBuildRecord (s.path / "program")
  let inputs := record["link_inputs"]["sha256"]
  expectRuntime record (json% ["exact", "output", "primitive"])
  let arguments := (← record["link_arguments"].items).filterMap (·.text?)
  let place := fun (name : String) => arguments.findIdx? (fun argument => argument == name)
  let archives ← #["libvastitas_llvm_primitive.a", "libInit.a", "libleanrt.a"].mapM (fun name => do
        expect! (← inputs[name].text).utf8ByteSize == 64, name
        (place name).mustOr s!"{name} is not linked: {repr arguments}")
  expect! archives == archives.sorted, s!"{repr arguments}"
  let ir ← record["llvm"]["ir"].text
  expect! ir.contains "call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1("
  let plain ← affineProgram "native program without primitives" "out.write_line_or_exit(7 / 2); 0"
  discard <| plain.buildAndRun "Vastitas.toml"
  let record ← nativeBuildRecord (plain.path / "program")
  for name in PARTS do
    expect! (record["link_inputs"]["sha256"].get? name).isNone, name
  let ir ← record["llvm"]["ir"].text
  expect! !ir.contains "primitive", ir

/-- The same derivative, directly and through a call of `slope`. The first
programs exceed the execution budget after visiting every primitive site.
In the last ones a site follows the loop, so the refusal still needs a place. -/
@[test] def primitive_loops_keep_their_result_or_a_source_place : IO Unit := do
  let path := "examples/packages/geometry/first-derivative"
  let (declarations, _) ← ((← read (path ++ "/main.vast")).splitOnce? "fn main()").must
  let derivative := "pair_first(dt(differential(square(), line_at(i))))"
  let slope := s!"fn slope(i: Int) -> Int \{ {derivative} }\n"
  let entry := fun body => "fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} {\n" ++
    body ++ "\n0 }) }"
  let manifest := (← read (path ++ "/Vastitas.toml")).replace "../../../../stdlib" "../stdlib"
  let app ← stdlibApp "primitive loop" manifest "" #[]
  for (n, term) in #[(1488, derivative), (1489, derivative), (1024, "slope(i)"), (1100, "slope(i)")] do
    let total := s!"fn total(n: Int) -> Int \{ let mut s = 0;\n    for i in 0..n \{ s = s + {term}; } s }\n"
    let body := s!"    out.write_line_or_exit(total({n}));"
    let code := declarations ++ slope ++ total
    discard <| app.write "app/main.vast" (code ++ entry body)
    expect! (← app.buildAndRun "app/Vastitas.toml") == { exits 0 with stdout := s!"{n * (n-1)}\n" }
  let after := "\n    let later = line_at(1);"
  for (n, twice) in #[(1100, false), (20000, false), (669, true), (1338, true)] do
    let more := if twice then "s = s + slope(i);" else ""
    let loop := s!"    for i in 0..n \{ s = s + slope(i); {more} }"
    let total := s!"fn total(n: Int) -> Int \{ let mut s = 0;\n{loop} s }\n"
    let source := declarations ++ slope ++ total ++ entry (s!"    out.write_line_or_exit(total({n}));" ++ after)
    discard <| app.write "app/main.vast" source
    let msg ← expectCode (← (← app.command "check" "app/Vastitas.toml").args TARGET |>.output) "E_LIMIT"
    expect! msg.contains "main.vast:" && msg.contains "in the call of" && msg.contains "32768", msg

/-- The kernel runs a program once before it emits it, so it stops a call whose
polynomial is too large before it expands it. Each `twice` squares the
degree of the map: the last one has degree 2^4096. -/
@[test] def the_work_of_primitive_calls_is_bounded_before_the_build : IO Unit := do
  let steps :=
      String.join ((Array.range 12).map (fun i => s!"let m{i + 1} = compose(m{i}, m{i});\n")).toList
  let s ← affineProgram "bounded primitive work"
      s!"let m0 = sq();\n{steps}if same(m12, m12) \{ 1 } else \{ 0 }"
  success (← s.checkManifest "Vastitas.toml")
  let message ← refusedBuild (← s.command "build" "Vastitas.toml") (s.path / "program") "E_LIMIT"
  expect! message.contains "the work of primitive calls", message

/-- `main` has no call in the source, so a loop that it runs itself is the place
of the limit. A loop of another function keeps the call as its place (#1216). -/
@[test] def a_work_limit_in_main_points_to_its_loop : IO Unit := do
  let compose := "out.write_line_or_exit(value(compose(sq(), at(-7)))); 0"
  let rejected := fun (body : String) (functions : String) => do
    let s ← affineProgram "work limit in main" body
    let path := s.path / "src/main.vast"
    let source := (← read path) ++ functions
    write path source
    let output ← (← s.command "check" "Vastitas.toml").args TARGET |>.output
    return (source, (← expectCode output "E_LIMIT"))
  let place : String → String → IO String := fun source marker => do
    let before := source.cut 0 (← (source.lastOffset? marker).must)
    let line := before.count "\n" + 1
    let column := before.utf8ByteSize - ((before.lastOffset? "\n").map (fun i => i + 1)).getD 0 + 1
    return s!"main.vast:{line}:{column}: E_LIMIT: "
  let (source, message) ← rejected
      s!"let mut x = 0;\nfor i in 0..3 \{ x = x + i; }\nfor i in 0..150000 \{ x = x + i; }\nout.write_line_or_exit(x);\n{compose}"
      ""
  expect! message.contains (← place source "for i in 0..150000") &&
        message.contains
            "; the limit is reached in `main` itself, in or after the loop of this statement",
    message
  let (source, message) ← rejected s!"out.write_line_or_exit(sum(150000));\n{compose}"
      "fn sum(n: Int) -> Int { let mut x = 0; for i in 0..n { x = x + i; } x }\n"
  expect! message.contains (← place source "out.write_line_or_exit(sum(150000))") &&
        message.contains "; the limit is reached in the call of `sum` in this statement",
    message
  -- The compiler never runs the work past the limit to find its place: the
  -- exponent of this map is 2^61. A loop before it is the last known place.
  let steps :=
      String.join ((Array.range 60).map (fun i => s!"let m{i + 1} = compose(sq(), m{i});\n")).toList
  let power := s!"let m0 = sq();\n{steps}out.write_line_or_exit(value(compose(m60, at(1)))); 0"
  let (_, message) ← rejected power ""
  expect! !message.contains "is reached in", message
  let (source, message) ← rejected
      s!"let mut x = 0;\nfor i in 0..3 \{ x = x + i; }\nout.write_line_or_exit(x);\n{power}" ""
  expect! message.contains (← place source "for i in 0..3"), message

/-- The exponent of the composite map is 2^61. Its value at zero needs no
steps, and the compiler and the program both have to see that: a product
with the zero polynomial has no work that a budget could count. -/
@[test] def a_huge_power_of_zero_ends_in_the_compiler_and_in_the_program : IO Unit := do
  let steps :=
      String.join ((Array.range 60).map (fun i => s!"let m{i + 1} = compose(sq(), m{i});\n")).toList
  let body := fun point => s!"let m0 = sq();\n{steps}out.write_line_or_exit(value(compose(m60, at({point})))); 0"
  let zero ← affineProgram "huge power of zero" (body 0)
  let run ← zero.checkBuildAndRun "Vastitas.toml"
  expect! (run.status, run.stdout) == (0, "(0, 1)\n")
  let one ← affineProgram "huge power of one" (body 1)
  discard <| refusedBuild (← one.command "build" "Vastitas.toml") (one.path / "program") "E_LIMIT"

@[test] def boxed_pair_results_select_both_native_methods : IO Unit := do
  checkNativeStatus (← BOXED_PAIRS) 42
  checkNativeStatus ((← BOXED_PAIRS).replace "apply prioritized;" "") 43

@[test] def boxed_program_links_the_integer_runtime_and_returns_the_checked_status : IO Unit := do
  let s ← Scratch.empty "boxed integer executable"
  let source ← read "llvm/fixtures/BoxedProgram.vast"
  for (divisor, status) in #[(3, 84), (0, 0), (1, 254)] do
    s.writePackage "app" (source.replace ", 3)" s!", {divisor})") ""
    let build := fun () => do
      let mut command ← s.command "build" "app/Vastitas.toml"
      command := command.args #["--llvm-preview", "-o", "program"]
      return command
    success (← (← build ()).output)
    let path := s.path / "program"
    expect! (← (Command.new path).output).code == some status
    let record ← nativeBuildRecord path
    let inputs := record["link_inputs"]
    expect! inputs["lean_toolchain"] == (← read "lean-toolchain").trimmed
    expectRuntime record (json% ["exact"])
    let prefix' ← (Command.new "lean").arg "--print-prefix" |>.output
    success prefix'
    let archive := ((← utf8 prefix'.stdout).trimmed : FilePath) / "lib/lean/libleanrt.a"
    expect! inputs["sha256"]["libleanrt.a"] == s!"{(← sha256 (← IO.FS.readBinFile archive))}"
    expect! (← record["link_arguments"].items).contains (json% "libleanrt.a")
    let saved ← IO.FS.readBinFile path
    let failed ← (← build ()).args #["--native-cc", "false"] |>.output
    discard <| expectCode failed "E_BUILD"
    expect! (← IO.FS.readBinFile path) == saved

@[test] def singleton_uses_boxed_runtime_when_a_closed_fold_exceeds_its_budget : IO Unit := do
  let s ← Scratch.empty "singleton exact runtime"
  let source ← read "llvm/fixtures/SingletonPower.vast"
  let original ← preview s source
  success original
  let receipt ← (← s.command "check" "app/Vastitas.toml").arg "--print-function-revision" |>.output
  success receipt
  let revision ← parseBytes receipt.stdout
  let sites ← revision["pure"]["operator_sites"].items
  expect! sites.size == 9
  for (i, site) in sites.enumerated do
    expect! site["core"] == 0
    expect! site["id"]["name"] == (if i < 8 then "mul" else "div")
    expect! site["key"] == json% ["Int", "Int"]
  IO.FS.writeBinFile (s.path / "revision.json") receipt.stdout
  let named := source.replace "x0 * x0" "std::operator::mul(x0, x0)"
  let changed ← preview s named
  success changed
  expect! changed.stdout == original.stdout
  let stale ← (← s.command "check" "app/Vastitas.toml").args TARGET
      |>.args #["--expect-function-revision", "revision.json"]
      |>.output
  discard <| expectCode stale "E_FUNCTION_REVISION"
  expect! stale.stdout.isEmpty

-- The s4096 tree costs 32767 units including the entry. One more s1
-- exceeds 32768 even though the source and its call depth are still small.
@[test] def build_reports_the_exhausted_budget_and_preserves_the_executable : IO Unit := do
  let s ← Scratch.empty "LLVM execution limits"
  let mut functions := "fn s1(x: Int) -> Int { x + 1 }\n"
  for i in [1:16 + 1] do
    let n := 1 <<< i
    let half := n / 2
    functions := functions ++ s!"fn s{n}(x: Int) -> Int \{ s{half}(s{half}(x)) }\n"
    if i !=
            12 && i != 16 then
      continue
    let build := fun (body : String) => do
      discard <| s.write "steps.vast" s!"{functions}fn main() -> Int \{ {body} }"
      success (← (← s.cli).args #["check", "steps.vast"] |>.output)
      (← s.cli).args #["build", "steps.vast", "-o", "out"] |>.output
    let binary := s.path / "out"
    if i == 12 then
      success (← build "s4096(0)")
      expect! (← ran (← (Command.new binary).output)) == exits 0
    let prior ← IO.FS.readBinFile binary
    let (body, bound) :=
        if i == 12 then ("s4096(s1(0))", "32768 execution") else ("s65536(0)", "1000000 expanded")
    let refused ← build body
    let diagnostic ← expectCode refused "E_LIMIT"
    expect! diagnostic.contains bound, diagnostic
    expect! refused.stdout.isEmpty
    expect! (← IO.FS.readBinFile binary) == prior

@[test] def closed_constant_folding_limits_expansion_through_bindings : IO Unit := do
  let s ← Scratch.empty "LLVM fold budget"
  let mut body := "let x0 = 256;"
  for i in [1:12 + 1] do
    body := body ++ s!"let x{i} = x{i - 1} * x{i - 1};"
  body := body ++ "x12"
  for source in #[
    s!"fn main() -> Int \{ {body} }",
    s!"resource fn main() -> Int \{ value \{ {body} } }"] do
    let rejected ← preview s source
    success (← (← s.command "check" "app/Vastitas.toml").output)
    let why ← expectCode rejected "E_LIMIT"
    expect! why.contains "4096 bits", why
    expect! rejected.stdout.isEmpty

@[test] def repeated_direct_calls_pay_for_each_finite_table_lookup : IO Unit := do
  let s ← Scratch.empty "finite LLVM table budget"
  let tags := (Array.range 128).map (fun i => s!"a{i}")
  let rows := tags.map (fun tag => s!"({tag}) => {tag};")
  let mut definitions :=
      s!"indexed finite A \{ {tags.joined "; "}; } indexed table tableA(A) -> A \{ {rows.joined
          " "} }
         fn f0(x: A<>) -> A<> \{ finite::lookup::<tableA>(x) }"
  for depth in [1:12 + 1] do
    let prev := depth - 1
    definitions := definitions ++ s!"\nfn f{depth}(x: A<>) -> A<> \{ f{prev}(f{prev}(x)) }"
  for depth in #[3, 12] do
    let program :=
        s!"{definitions}\nfn main() -> Int \{ if f{depth}(A::a0) == A::a0 \{ 0 } else \{ 1 } }"
    let llvm ← preview s program
    success (← s.checkManifest "app/Vastitas.toml")
    if depth == 3 then
      success llvm
    else
      expect! (← expectCode llvm "E_LIMIT").contains "1000000"
      expect! llvm.stdout.isEmpty

/-- `head`, a body that squares 2^64 six times, which passes 4096 bits, and `tail`. -/
def oversized (head : String) (tail : String) : String :=
  let squares :=
      String.join ((Array.range' 1 7).map
          (fun i => s!"let x{i} = x{i - 1} * x{i - 1}; ")).toList
  s!"{head} let x0 = 18446744073709551616; {squares}if x7 == 0 \{ 0 } else \{ 1 } {tail}"

@[test] def llvm_preview_rejects_unsupported_bodies_and_stale_revisions_before_printing : IO Unit := do
  let s ← Scratch.empty "LLVM preview rejected"
  for (source, reached) in #[
    ("fn choose(n: Int) -> Int { if n == 0 { 1 } else { n } } fn main() -> Int { choose(4) }", true),
    ("fn f(n: Int) -> Int { if n == 0 { 1 } else { n } } fn main() -> Int { 7 }", false)] do
    let result ← preview s source
    success result
    let llvm ← utf8 result.stdout
    expect! llvm.contains "call i32 @vastitas_int_eq_v1" == reached
    expect! llvm.contains " = phi ptr " == reached
  let object ← preview s "fn main() -> Int { let x = Affine(QQ, 1); int(dim(x)) }"
  success object
  expect! (← utf8 object.stdout).contains "call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1("
  let o ← preview s (oversized "resource fn main() -> Int { value {" "} }")
  success (← (← s.command "check" "app/Vastitas.toml").output)
  discard <| expectCode o "E_LIMIT"
  expect! o.stdout.isEmpty, "partial bytes for an integer over the limit"
  for (result, body) in #[
    ("a", "  ret i32 %b0v0\n}\n"),
    ("!a", "  %b0v1 = xor i32 %b0v0, 1\n  ret i32 %b0v1\n}\n")] do
    let library ← preview s s!"pub fn pick(a: Bool) -> Bool \{ {result} }"
    success library
    let text ← utf8 library.stdout
    expect! text.contains s!"define i32 @vq_f0(i32 %b0v0) \{\n; block (Bool)\nb0:\n{body}"
    expect! !text.contains "vastitas_retain" && !text.contains "vastitas_release"
  let original := "fn main() -> Int { 7 }"
  s.writePackage "app" original ""
  let rev ← (← s.command "check" "app/Vastitas.toml").arg "--print-function-revision" |>.output
  success rev
  IO.FS.writeBinFile (s.path / "revision.json") rev.stdout
  let withRevision := fun () => do
    (← s.command
                "check" "app/Vastitas.toml").args TARGET
        |>.args #["--expect-function-revision", "revision.json"]
        |>.output
  success (← withRevision ())
  -- same exit byte
  discard <| s.write "app/main.vast" "fn main() -> Int { 263 }"
  let stale ← withRevision ()
  discard <| expectCode stale "E_FUNCTION_REVISION"
  expect! stale.stdout.isEmpty

@[test] def linked_closure_program_preserves_kleisli_calls_and_both_exit_edges : IO Unit := do
  let source ← read "examples/packages/finite-kleisli/src/main.vast"
  let p ← Scratch.empty "LLVM closure package"
  p.copyStdlib stdlibPackages #[]
  p.copySources ((← root) / "monad") "monad" #[]
  let manifest := "app/Vastitas.toml"
  for (comparison, status) in #[("==", 0), ("!=", 1)] do
    p.writePackage "app" (source.replace "lifted == C::rightId" s!"lifted {comparison} C::rightId")
        "std={path='../stdlib'}\nmonad={path='../monad'}"
    let rev ← (← p.command "check" manifest).arg "--print-function-revision" |>.output
    success rev
    let revision ← parseBytes rev.stdout
    let file := p.path / "closure.json"
    IO.FS.writeBinFile file rev.stdout
    let check := fun () => do
      (← p.command
                  "check" manifest).args TARGET
          |>.args #["--expect-function-revision", "closure.json"]
          |>.output
    let result ← check ()
    success result
    let text ← utf8 result.stdout
    expect! text.count "define internal i32 @vq_f" == 6
    expect! text.contains "phi i32 ["
    expect! text.contains "@vq_t0 = private unnamed_addr constant ["
    expect! text.contains "and i32"
    expect! text.contains s!"sub i32 {status}, 0 ; status {status}\n"
    let forged ← Place.of revision
    let symbols := forged["pure"]["symbols"]
    let mut operations := #[]
    for symbol in ← symbols.items do
      if (← symbol["id"]["package"]["name"].get) == Json.str "vastitas_monad" &&
          (← symbol["specialization"]["finite_indices"].get).isArray then
        expect! (← symbol["id"]["module"].get) == json% ["kleisli"]
        operations := operations.push (← (← symbol["id"]["name"].get).text)
        let monad := symbol["specialization"]["finite_indices"][0]["monad"]["name"]
        expect! (← monad.get) == Json.str "M"
        monad.set "Other"
    operations := operations.sorted
    expect! operations == #["bind", "compose", "lift", "unit"]
    IO.FS.writeBinFile file (← forged.get).compress.toUTF8
    let rejected ← check ()
    discard <| expectCode rejected "E_FUNCTION_REVISION"
    expect! rejected.stdout.isEmpty
    do
      let out ← (← p.command "build" manifest).args #["--llvm-preview", "-o", "closure"] |>.output
      success out
      let run ← (Command.new (p.path / "closure")).output
      expect! run.code == some status
      expect! run.stdout.isEmpty && run.stderr.isEmpty

/-- The checker accepts the body of a declaration without a concrete instance,
and of a resource function that no entry reaches. Neither adds code, and
the program keeps its value. -/
@[test] def a_declaration_without_an_instance_adds_no_function : IO Unit := do
  let s ← Scratch.empty "LLVM source exports"
  let printing := "fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} { out.write_line_or_exit(3); 7 }) }"
  let plain ← preview s printing
  success plain
  for extra in #[
    "fn extra(f: Fn<Int, Int>) -> Int { f(1) }",
    "fn extra(x, y) domain(); assemble extra {}",
    "resource fn extra() -> Unit { allocate d: F64<RR>[1]; drop(d); value { () } }"] do
    let result ← preview s s!"{printing}\n{extra}"
    success result
    expect! result.stdout == plain.stdout, extra
    checkNativeStatus s!"fn main() -> Int \{ 40 + 2 }\n{extra}" 42

/-- A library contains every pure function and exports the public functions of
the root module. A generic function without an instance has no body to print.
The checker accepts a resource function of a library, which adds no code: no
entry reaches it. -/
@[test] def a_library_contains_every_pure_function_and_no_resource_function : IO Unit := do
  let s ← Scratch.empty "LLVM library exports"
  let caller := "pub fn forward(a: A<>) -> A<> { pick(a) }"
  let template := "pub fn extra(f: Fn<Int, Int>) -> Int { f(1) }"
  let resource := "resource fn extra() -> Unit { allocate d: F64<RR>[1]; drop(d); value { () } }"
  for module in #[TABLE, s!"{TABLE}\n{caller}", "pub fn twice(n: Int) -> Int { n + n }"] do
    let alone ← preview s module
    success alone
    expect! alone.stderr.isEmpty
    let generic ← preview s s!"{module}\n{template}"
    success generic
    expect! generic.stdout == alone.stdout
    -- The command names the public function that has no symbol.
    let notes ← utf8 generic.stderr
    expect! notes ==
        "note: the library has no symbol for the public function `extra`: it takes static \
             arguments, and each call selects an instance\n"
    let withResource ← preview s s!"{module}\n{resource}"
    success withResource
    expect! withResource.stdout == alone.stdout
  let entry := "resource fn main() -> Int { value { 0 } }"
  let alone ← preview s entry
  success alone
  let generic ← preview s s!"{entry}\n{template}"
  success generic
  expect! generic.stdout == alone.stdout

/-- The instances of a public function that takes a function are private: a
public name with several instances does not say which one a symbol is. The
methods of a function are public, and their arguments tell them apart. -/
@[test] def a_library_exports_no_instance_of_a_generic_function : IO Unit := do
  let s ← Scratch.empty "LLVM library instances"
  let output ← preview s "fn inc(x: Int) -> Int { x + 1 }\nfn dec(x: Int) -> Int { x - 1 }\n\
         pub fn twice(f: Fn<Int, Int>, x: Int) -> Int { f(f(x)) }\n\
         pub fn both(x: Int) -> Int { twice(inc, x) * twice(dec, x) }"
  success output
  let text ← utf8 output.stdout
  let public' := text.textLines.filterMap (·.after? "; public ")
  expect! public' == #["both"], text
  expect! text.count "\ndefine ptr @" == 1, text
  let notes ← utf8 output.stderr
  expect! notes.contains "public function `twice`", notes
  let methods ← preview s
      "pub fn size(x: Int) -> Int { x }\npub fn size(b: Bool) -> Int { if b { 1 } else { 0 } }"
  success methods
  expect! methods.stderr.isEmpty
  let text ← utf8 methods.stdout
  for line in #["\n; public size\n", "\ndefine ptr @"] do
    expect! text.count line == 2, text

@[test] def sealed_library_revision_is_checked_on_the_complete_module : IO Unit := do
  let s ← Scratch.empty "LLVM assembly revision"
  let source := s!"{TABLE}\nuse self::pick as selected; assemble selected \{}\n\
         pub fn forward(a: A<>) -> A<> \{ selected(a) }"
  let original ← preview s source
  success original
  let receipt ← (← s.command "check" "app/Vastitas.toml").arg "--print-function-revision" |>.output
  success receipt
  let revision ← Place.of (← parseBytes receipt.stdout)
  let file := s.path / "revision.json"
  IO.FS.writeBinFile file receipt.stdout
  let replay := fun () => do
    (← s.command
                "check" "app/Vastitas.toml").args TARGET
        |>.args #["--expect-function-revision", "revision.json"]
        |>.output
  let matched ← replay ()
  success matched
  expect! matched.stdout == original.stdout
  -- The alias and the defining name seal the same function and produce the
  -- same LLVM bytes. Only the revision of this particular assembly is valid.
  let changed ← preview s (source.replace "assemble selected" "assemble pick")
  success changed
  expect! changed.stdout == original.stdout
  let stale ← replay ()
  discard <| expectCode stale "E_FUNCTION_REVISION"
  expect! stale.stdout.isEmpty
  discard <| s.write "app/main.vast" source
  expect! (← revision["pure"]["calls"][0]["core"].get) == toJson 0
  revision["pure"]["calls"][0]["core"].set 1
  IO.FS.writeBinFile file (← revision.get).compress.toUTF8
  let forged ← replay ()
  discard <| expectCode forged "E_FUNCTION_REVISION"
  expect! forged.stdout.isEmpty

@[test] def assembled_bool_uses_the_checked_contribution_and_keeps_the_other_body : IO Unit := do
  let s ← Scratch.empty "LLVM assembled Bool"
  let original ← preview s ASSEMBLED
  success original
  let text ← utf8 original.stdout
  expect! text.count "define " == 4
  expect! text.contains "  %b0v0 = or i32 0, 0\n  %b0v1 = call i32 @vq_f0(i32 %b0v0)\n"
  expect! text.contains "b1:\n  %b1v0 = sub i32 58, 0 ; status 314\n"
  expect! text.contains "b2:\n  %b2v0 = sub i32 9, 0 ; status 9\n"
  expect! text.contains "phi i32 [ %b1v0, %e1_3 ], [ %b2v0, %e2_3 ]"
  let method := fun index (body : String) =>
    s!"define internal i32 @vq_f{index}(i32 %b0v0) \{\n; block (Bool)\nb0:\n{body}\n}\n"
  expect! text.contains (method 0 "  ret i32 %b0v0")
  expect! text.contains (method 2 "  %b0v1 = or i32 0, 0\n  ret i32 %b0v1")
  let receipt ← (← s.command "check" "app/Vastitas.toml").arg "--print-function-revision" |>.output
  success receipt
  let file ← s.write "revision.json" (← utf8 receipt.stdout)
  let replay := fun () => do
    (← s.command
                "check" "app/Vastitas.toml").args TARGET
        |>.args #["--expect-function-revision", "revision.json"]
        |>.output
  let matched ← replay ()
  success matched
  expect! matched.stdout == original.stdout
  let revision ← parseBytes receipt.stdout
  let (selected, definition, symbol) :=
      (revision["pure"]["dispatch_calls"][0],
       (← ((← revision["families"].items).find?
           (fun (f : Json) => f["id"]["name"] == "keep")).must)["dispatch"][0]["selected"],
       revision["pure"]["symbols"][0])
  expect! selected["id"] == symbol["id"]
  expect! selected["method"] == definition["ordinal"]
  expect! definition["origin"]["contribution"]["name"] == "prefer"
  expect! symbol["specialization"]["definition"] == definition["definition"]
  for pointer in #["/pure/dispatch_calls/0/method", "/pure/calls/0/core"] do
    let forged ← Place.of revision
    let value ← forged.pointer pointer
    value.set (toJson ((← (← value.get).nat) + 1))
    IO.FS.writeBinFile file (← forged.get).compress.toUTF8
    let rejected ← replay ()
    discard <| expectCode rejected "E_FUNCTION_REVISION"
    expect! rejected.stdout.isEmpty
  IO.FS.writeBinFile file receipt.stdout
  let renamed ← preview s (ASSEMBLED.replace "prefer" "alternate")
  success renamed
  expect! renamed.stdout == original.stdout
  discard <| expectCode (← replay ()) "E_FUNCTION_REVISION"
  let changed ← preview s (ASSEMBLED.replace "Bool { false }" "Bool { true }")
  success changed
  expect! (← utf8 changed.stdout).contains (method 2 "  %b0v1 = or i32 0, 1\n  ret i32 %b0v1")

@[test] def target_choice_and_output_form_are_explicit : IO Unit := do
  let s ← Scratch.empty "LLVM options"
  s.writePackage "app" "fn main() -> Int { 1 }" ""
  for options in #[
    #["--llvm-preview"],
    #["--target-triple", "test"],
    #["--llvm-preview", "--data-layout", "e"],
    #["--llvm-proof-input", "--target-triple", "test"],
    #[TARGET, #["--print-function-revision"]].flatten,
    #[TARGET, #["--native"]].flatten,
    #["--native", "--native"],
    #["--native", "--mode=fast"],
    #["--native", "--print-function-revision"],
    #["--native", "--target-triple", "test"]] do
    let o ← (← s.command "check" "app/Vastitas.toml").args options |>.output
    discard <| expectCode o "E_USAGE"
  for option in #["--llvm-proof-input", "--native"] do
    let build ← (← s.command "build" "app/Vastitas.toml").args #[option, "-o", "program"] |>.output
    discard <| expectCode build "E_USAGE"
    expect! build.stdout.isEmpty
  for (triple, layout) in #[("bad\"triple", "e"), ("arm64", "e\n;injected")] do
    let o ← (← s.command "check" "app/Vastitas.toml").args
            #["--llvm-preview", "--target-triple", triple, "--data-layout", layout]
        |>.output
    discard <| expectCode o "E_ARGUMENT"
    expect! o.stdout.isEmpty

/-- `check --native` stops where `build` has its checked module: it refuses the
same programs with the same diagnostics (#1184). -/
@[test] def check_native_refuses_what_build_refuses_and_installs_nothing : IO Unit := do
  let s ← Scratch.empty "LLVM native check"
  let power := fun (last : String) =>
    s!"fn square(x: Int) -> Int \{ x * x }\nfn pow16(x: Int) -> Int \{ square(square(square(square(x)))) }\nfn main() -> StdIO<Int> \{ StdIO::from_fn(fn(out: &mut StdOut) -> Int !\{io.stdout(out)} \{\n    out.write_line_or_exit({last});\n    0\n}) }"
  let small := power "pow16(pow16(2))"
  let large := power "pow16(pow16(pow16(2)))"
  s.writePackage "app" small ""
  s.writePackage "large" large ""
  s.writePackage "library" "pub fn twice(x: Int) -> Int { x + x }" ""
  discard <| s.write "small.vast" small
  discard <| s.write "large.vast" large
  let run := fun (arguments : Array String) => do (← s.cli).args arguments |>.output
  for input in #[
    #["small.vast"],
    #["--manifest-path", "app/Vastitas.toml"],
    #["--manifest-path", "library/Vastitas.toml"]] do
    let checked ← run #[#["check", "--native"], input].flatten
    success checked
    let line ← utf8 checked.stdout
    let start := s!"checked {(← input.back?.must)} for "
    expect! line.startsWith start && line.endsWith '\n' && line.textLines.size == 1, line
    expect! checked.stderr.isEmpty
  for input in #[#["large.vast"], #["--manifest-path", "large/Vastitas.toml"]] do
    success (← run #[#["check"], input].flatten)
    let checked ← run #[#["check", "--native"], input].flatten
    let built ← run #[#["build", "-o", "program"], input].flatten
    let message ← expectCode checked "E_LIMIT"
    expect! message.contains "4097", message
    expect! message.contains "note: called from", message
    expect! message == (← expectCode built "E_LIMIT")
    expect! checked.stdout.isEmpty
  expect! !(← (s.path / "program").pathExists)

@[test] def check_only_driver_preserves_old_output_on_llvm_build : IO Unit := do
  let s ← Scratch.empty "LLVM check-only build"
  s.writePackage "app" "fn main() -> Int { 42 }" ""
  discard <| s.write "program" "old"
  let out ← (← checkOnlyCompiler).within s.path
      |>.args #["build", "--manifest-path", "app/Vastitas.toml", "-o", "program"]
      |>.output
  discard <| expectCode out "E_BUILD"
  expect! (← IO.FS.readBinFile (s.path / "program")) == "old".toUTF8

/-- Only the process status observes the integers of this `main`. The module
holds the status of each literal and links no Lean runtime. The second
program computes an integer and links it. -/
@[test] def a_program_that_returns_literals_links_no_runtime : IO Unit := do
  let s ← Scratch.empty "status program"
  for (no, status, inputs) in #[("-3", 253, 1), ("2 + 3", 5, 4)] do
    let source := s!"fn not(b: Bool) -> Bool \{ !b }\n\
             fn main() -> Int \{ if not(true) \{ 263 } else \{ {no} } }"
    s.writePackage "app" source ""
    let build ← (← s.command "build" "app/Vastitas.toml").args #["--llvm-preview", "-o", "program"]
        |>.output
    success build
    let program := s.path / "program"
    let run ← (Command.new program).output
    expect! run.code == some status
    let record ← nativeBuildRecord program
    expect! record["artifact"] == "program"
    let linked ← record["link_inputs"]["sha256"].fields
    expect! linked.size == inputs, s!"{repr linked}"
    if inputs == 1 then
      expect! record["runtime"] == json% null
    else
      expectRuntime record (json% ["exact"])
    let text ← record["llvm"]["ir"].text
    expect! text.contains " ; status -3\n" == (inputs == 1), text
    expect! text.contains "@vastitas_" == (inputs != 1), text

@[test] def checked_llvm_executable_installs_atomically_and_rejects_unsupported_replacements : IO Unit := do
  let s ← Scratch.empty "LLVM native"
  s.writePackage "app" "fn main() -> Int { -340282366920938463463374607431768211457 }" ""
  let output ← s.write "program" "old"
  let build := fun () => do
    let mut cmd ← s.command "build" "app/Vastitas.toml"
    cmd := cmd.args #["--llvm-preview", "-o", "program"]
    return cmd
  let wrapper ← s.write "linker"
      ("#!/bin/sh\nset -eu\n" ++ "for arg do case \"$arg\" in */program.o) cp \"$arg\" \"$CAPTURED_OBJECT\" ;; esac; done\n" ++ "exec cc \"$@\"\n")
  chmod wrapper "700"
  let captured := s.path / "linked.o"
  success
      (← (← build
                  ()).args #["--native-cc", "./linker"] |>.env "CAPTURED_OBJECT" captured |>.output)
  expect! (← (Command.new output).output).code == some 255
  let record ← nativeBuildRecord output
  expect! record["schema"] == "vastitas.native-build.v1"
  expect! record["artifact"] == "program"
  let llvm := record["llvm"]
  let assembly ← (← s.command "check" "app/Vastitas.toml").args
          #[
            "--llvm-preview",
            "--target-triple",
            (← llvm["triple"].text),
            "--data-layout",
            (← llvm["layout"].text)]
      |>.output
  success assembly
  expect! assembly.stdout == (← llvm["ir"].text).toUTF8
  expect! llvm["cpu"] == "generic"
  expect! llvm["codegen"] == "LLVMCodeGenLevelDefault"
  expect! llvm["features"] == ""
  expect! llvm["passes"] == json% []
  let inputs ← record["link_inputs"]["sha256"].fields
  expect! inputs.size == 1
  expect! (← inputs["program.o"]?.must) == Json.str s!"{(← sha256 (← IO.FS.readBinFile captured))}"
  expect! record["link_arguments"] == json% ["program.o"]
  expect! (← llvm["static_archive_count"].nat) > 0
  expect! (← llvm["static_archives_sha256"].text).utf8ByteSize == 64
  let saved ← IO.FS.readBinFile output
  let failLink ← (← build ()).args #["--native-cc", "false"] |>.output
  discard <| expectCode failLink "E_BUILD"
  expect! (← IO.FS.readBinFile output) == saved
  let overwriteSource ← (← s.command "build" "app/Vastitas.toml").args
          #["--llvm-preview", "-o", "app/main.vast"]
      |>.output
  discard <| expectCode overwriteSource "E_OUTPUT"
  discard <| s.write "app/main.vast" (oversized "fn main() -> Int {" "}")
  let refused ← (← build ()).output
  discard <| expectCode refused "E_LIMIT"
  expect! (← IO.FS.readBinFile output) == saved

@[test] def imported_callees_execute_only_with_their_current_source_revision : IO Unit := do
  let s ← Scratch.empty "LLVM imported function"
  let manifest := "app/Vastitas.toml"
  let build := fun () => do
    (← s.command
                "build" manifest).args
            #["--llvm-preview", "--expect-function-revision", "revision.json", "-o", "llvm-program"]
        |>.output
  discard <| s.write "app/defs.vast" "pub fn left() -> Int { 42 } pub fn next() -> Int { 7 }"
  let installed := s.path / "llvm-program"
  for (name, status) in #[("left", 42), ("next", 7)] do
    let source := s!"mod defs; use defs::{name} as picked; fn main() -> Int \{ picked() }"
    s.writePackage "app" source ""
    if name == "next" then
      let previous ← IO.FS.readBinFile installed
      discard <| expectCode (← build ()) "E_FUNCTION_REVISION"
      expect! (← IO.FS.readBinFile installed) == previous
    let revision ← (← s.command "check" manifest).arg "--print-function-revision" |>.output
    success revision
    IO.FS.writeBinFile (s.path / "revision.json") revision.stdout
    success (← build ())
    expect! (← (Command.new installed).output).code == some status
    expect! (← s.buildAndRun manifest) == exits status

@[test] def changing_grant_delegation_invalidates_replay_even_when_native_code_is_identical : IO Unit := do
  let s ← Scratch.empty "LLVM grant revision"
  let manifest := "observed/Vastitas.toml"
  let source ← read "llvm/fixtures/authority-revision/main.vast"
  discard <| s.write manifest (← read "llvm/fixtures/authority-revision/Vastitas.toml")
  discard <| s.write "observed/main.vast" source
  let receipt := s.path / "revision.json"
  let installed := s.path / "program"
  let capture := fun () => do
    let result ← (← s.command "check" manifest).arg "--print-function-revision" |>.output
    success result
    return result.stdout
  let build := fun () => do
    (← s.command
                "build" manifest).args
            #["--llvm-preview", "--expect-function-revision", "revision.json", "-o", "program"]
        |>.output
  let original ← capture ()
  IO.FS.writeBinFile receipt original
  success (← build ())
  expect! (← (Command.new installed).output).code == some 42
  let saved ← IO.FS.readBinFile installed
  let record ← nativeBuildRecord installed
  let llvm := record["llvm"]
  let preview := fun () => do
    let mut check ← s.command "check" manifest
    check := check.args
        #[
          "--llvm-preview",
          "--target-triple",
          (← llvm["triple"].text),
          "--data-layout",
          (← llvm["layout"].text),
          "--expect-function-revision",
          "revision.json"]
    check.output
  let matched ← preview ()
  success matched
  expect! matched.stdout == (← llvm["ir"].text).toUTF8
  discard <| s.write "observed/main.vast"
      (source.replace "to observed::a {" "to observed::a delegable {")
  let stale ← preview ()
  discard <| expectCode stale "E_FUNCTION_REVISION"
  expect! stale.stdout.isEmpty
  discard <| expectCode (← build ()) "E_FUNCTION_REVISION"
  expect! (← IO.FS.readBinFile installed) == saved
  let updated ← capture ()
  expect! updated != original
  IO.FS.writeBinFile receipt updated
  let fresh ← preview ()
  success fresh
  expect! fresh.stdout == matched.stdout
  success (← build ())
  let rebuilt ← nativeBuildRecord installed
  expect! rebuilt["llvm"]["ir"] == llvm["ir"]
  let objectHash ← record["link_inputs"]["sha256"]["program.o"].text
  expect! rebuilt["link_inputs"]["sha256"]["program.o"] == objectHash
  expect! (← (Command.new installed).output).code == some 42

@[test] def assembled_method_result_selects_the_native_exit_edge : IO Unit := do
  let s ← Scratch.empty "LLVM assembled executable"
  for (argument, status) in #[("false", 9), ("true", 58)] do
    s.writePackage "app" (ASSEMBLED.replace "keep(false)" s!"keep({argument})") ""
    let out ← (← s.command "build" "app/Vastitas.toml").args #["--llvm-preview", "-o", "assembled"]
        |>.output
    success out
    expect! (← (Command.new (s.path / "assembled")).output).code == some status

@[test] def canonical_arithmetic_build_uses_the_same_checked_exit_as_the_reference : IO Unit := do
  let s ← Scratch.empty "LLVM folded executable"
  let source := "fn main() -> Int {
        let n: Nat = 7; let d = -3;
        std::operator::add(std::operator::div(n, d), int(5 - 8)) + 12
    }"
  s.writePackage "app" source ""
  for (output, options) in #[("reference", #[]), ("llvm", #["--llvm-preview"])] do
    let built ← (← s.command "build" "app/Vastitas.toml").args options
        |>.args #["-o", output]
        |>.output
    success built
    let run ← (Command.new (s.path / output)).output
    expect! run.code == some 10
    expect! run.stdout.isEmpty
    expect! run.stderr.isEmpty

@[test] def building_an_llvm_program_installs_it_without_running_it : IO Unit := do
  let s ← Scratch.empty "LLVM build without execution"
  s.writePackage "app" "fn main() -> Int { 0 }" ""
  let marker := s.path / "executed"
  let stub ← s.write "linked-program" "#!/bin/sh\nprintf ran >> \"$VASTITAS_TEST_EXEC_MARKER\"\n"
  let linker ← s.write "linker"
      ("#!/bin/sh\nset -eu\n" ++ "while [ \"$1\" != -o ]; do shift; done\n" ++ "cp \"$VASTITAS_TEST_LINKED_PROGRAM\" \"$2\"\nchmod +x \"$2\"\n")
  chmod linker "700"
  success
      (← (← s.command "build" "app/Vastitas.toml").args
              #["--llvm-preview", "--native-cc", "./linker", "-o", "program"]
          |>.env "VASTITAS_TEST_LINKED_PROGRAM" stub
          |>.env "VASTITAS_TEST_EXEC_MARKER" marker
          |>.output)
  expect! !(← marker.pathExists), "build ran the linked program"
  success (← (Command.new (s.path / "program")).env "VASTITAS_TEST_EXEC_MARKER" marker |>.output)
  expect! (← IO.FS.readBinFile marker) == "ran".toUTF8

@[test] def storage_entry_returns_the_checked_literal_after_its_effects : IO Unit := do
  let s ← Scratch.empty "LLVM storage status"
  let empty ← preview s "resource fn main() -> Int { value { -1 } }"
  success empty
  let text ← utf8 empty.stdout
  expect! text.contains "  %b0v0 = sub i32 255, 0 ; status -1\n  ret i32 %b0v0\n"
  expect! !text.contains "storage_new"
  let source :=
      "resource fn main() -> Int { allocate a: F32<RR>[1]; borrow w = write(a, layout(0,1,1,1,false)); fill(w, f32_bits(17)); release(w); borrow r = read(a, layout(0,1,1,1,false)); expect(r,0,0,f32_bits(18)); release(r); drop(a); value { 42 } }"
  let output ← preview s source
  success output
  let text ← utf8 output.stdout
  expect! text.contains "call i32 @vq_storage_fill("
  expect! text.contains " = sub i32 42, 0 ; status 42\n"
  do
    let host ← (← s.command "build" "app/Vastitas.toml").args
            #["--llvm-preview", "-o", "llvm-program"]
        |>.output
    success host
    let llvm ← (Command.new (s.path / "llvm-program")).output
    let control ← s.buildAndRun "app/Vastitas.toml"
    expect! (← ran llvm) == control
    expect! llvm.err == control.stderr
    expect! llvm.code == some 1
    discard <| expectCode llvm "E_NATIVE_EXPECT"

@[test] def storage_entry_folds_the_resource_value_pass_after_checked_effects : IO Unit := do
  let scratch ← Scratch.empty "LLVM folded storage return"
  let fixture ← read "llvm/fixtures/StorageBranch.vast"
  let source :=
      fixture.replace "value { 42 }"
          "value { let big: Int = 18446744073709551617; big * 3 - 5 + int(3 - 5) }"
  for (expectedBits, status) in #[(42, 254), (18, 1)] do
    let program :=
        source.replace "expect(r,0,0,f32_bits(42))" s!"expect(r,0,0,f32_bits({expectedBits}))"
    let output ← preview scratch program
    success output
    let ir ← utf8 output.stdout
    expect! ir.contains "call i32 @vq_storage_expect("
    expect! ir.contains " = sub i32 254, 0 ; status 55340232221128654846\n"
    let control ← scratch.buildAndRun "app/Vastitas.toml"
    expect! control.status == status, s!"{repr control}"
    do
      let binary := scratch.path / "folded-storage"
      success
          (← (← scratch.command "build" "app/Vastitas.toml").args #["--llvm-preview", "-o"]
              |>.arg binary
              |>.output)
      let actual ← (Command.new binary).output
      expect! (← ran actual) == control
      expect! actual.err == control.stderr
  let revision ← (← scratch.command "check" "app/Vastitas.toml").arg "--print-function-revision"
      |>.output
  success revision
  let receipt ← Place.of (← parseBytes revision.stdout)
  expect! (← receipt["pure"]["operator_sites"].get) == json% []
  let sites := receipt["resource_values"]["operator_sites"]
  let expected := #[("add", "Int"), ("sub", "Int"), ("mul", "Int"), ("sub", "Nat")]
  expect! (← sites.items).size == expected.size
  for (site, (name, ty)) in (← (← sites.get).items).zip expected do
    expect! site["id"]["name"] == name
    expect! site["key"] == json% [$(ty), $(ty)]
  sites.swap 1 3
  let forged := scratch.path / "forged.json"
  IO.FS.writeBinFile forged (← receipt.get).compress.toUTF8
  let replay ← (← scratch.command "check" "app/Vastitas.toml").args TARGET
      |>.arg "--expect-function-revision"
      |>.arg forged
      |>.output
  discard <| expectCode replay "E_FUNCTION_REVISION"
  expect! replay.stdout.isEmpty
  -- A branch is no closed arithmetic: the program computes its value.
  let branching := source.replace "big * 3" "if true { big } else { 0 }"
  let computed ← preview scratch branching
  success computed
  let ir ← utf8 computed.stdout
  expect! ir.contains "call i32 @vastitas_exit_status_v1(", ir
  let run ← scratch.buildAndRun "app/Vastitas.toml"
  -- 2^64 + 1 - 5 + int(3 - 5), whose Nat subtraction is 0.
  expect! run == exits 252

/-- The values of resource functions are pure functions of the same module. A
value that no step needs adds no code, and every other one keeps its value. -/
@[test] def resource_values_and_calls_use_the_same_module_as_pure_functions : IO Unit := do
  let s ← Scratch.empty "LLVM resource unit returns"
  let source := "resource fn touch() -> Unit { value { () } }
resource fn main() -> Int { call touch() -> (); value { 42 } }"
  let output ← preview s source
  success output
  for silent in #[
    source.replace "call touch() -> ();" "",
    source.replace "value { () }" "value { if true { () } else { () } }"] do
    let other ← preview s silent
    success other
    expect! other.stdout == output.stdout, silent
    expect! (← s.buildAndRun "app/Vastitas.toml") == exits 42
  -- Only functions that the schedule reaches enter a resource executable.
  let spare ← preview s s!"fn spare() -> Unit \{ () }\n{source}"
  success spare
  expect! spare.stdout == output.stdout
  expect! (← s.buildAndRun "app/Vastitas.toml") == exits 42
  -- Values computed at run time decide a branch between two storage effects.
  -- Both arms join, and the program returns what the callee computed.
  for (n, status) in #[(3, 13), (4, 24)] do
    let program := s!"fn half(n: Int) -> Int \{ let mut r = 0; for i in 0..n \{ r = r + i; } r }
resource fn pick(n: Int) -> Int \{ let h: Int = value \{ half(n) }; value \{ h + 10 } }
resource fn main() -> Int \{
    let n: Int = value \{ {n} };
    let picked: Int = call pick(n) -> ();
    let odd: Bool = value \{ picked == 13 };
    allocate cell: F64<RR>[1];
    borrow w = write(cell, layout(0, 1, 1, 1, false));
    if odd \{ fill(w, f64(3)); } else \{ fill(w, f64(4)); }
    release(w);
    borrow r = read(cell, layout(0, 1, 1, 1, false));
    if odd \{ expect(r, 0, 0, f64(3)); } else \{ expect(r, 0, 0, f64(4)); }
    release(r);
    drop(cell);
    value \{ if odd \{ picked } else \{ picked + 8 } }
}"
    let checked ← preview s program
    success checked
    let text ← utf8 checked.stdout
    expect! text.count "call i32 @vq_storage_fill(" == 2
    expect! text.count "call i32 @vq_storage_expect(" == 2
    expect! (← s.buildAndRun "app/Vastitas.toml") == exits status

@[test] def storage_branch_preserves_both_arms_and_executes_the_selected_path : IO Unit := do
  let source ← read "llvm/fixtures/StorageBranch.vast"
  let scratch ← Scratch.empty "LLVM nested storage branch"
  for (outer, inner, expected, status) in #[
    (true, false, 42, 42),
    (true, true, 17, 42),
    (false, true, 7, 42),
    (false, false, 42, 1)] do
    let program :=
        ((source.replace "if true {" s!"if {outer} \{").replace "if false { fill"
                s!"if {inner} \{ fill").replace "expect(r,0,0,f32_bits(42))"
            s!"expect(r,0,0,f32_bits({expected}))"
    let output ← preview scratch program
    success output
    let ir ← utf8 output.stdout
    for (block, literal, yes, no) in #[(1, outer, 2, 10), (4, inner, 5, 7)] do
      expect! ir.contains
          s!"  %b{block}v0 = or i32 0, {literal.toNat}\n  %cond{block} = icmp ne i32 %b{block}v0, 0\n  br i1 %cond{block}, label %e{block}_{yes}, label %e{block}_{no}\n"
    expect! ir.count "call i32 @vq_storage_fill(" == 3
    expect! ir.count "call i32 @vq_storage_allocate(" == 3
    -- One release follows the entry's return on every path.
    expect! ir.count "call void @vstorage_delete(" == 1
    let control ← scratch.buildAndRun "app/Vastitas.toml"
    expect! control.status == status
    if status == 1 then
      expect! control.stderr.contains "E_NATIVE_EXPECT", control.stderr
    do
      let binary := scratch.path / "llvm-branch"
      success
          (← (← scratch.command "build" "app/Vastitas.toml").args #["--llvm-preview", "-o"]
              |>.arg binary
              |>.output)
      let actual ← (Command.new binary).output
      expect! (← ran actual) == control
      expect! actual.err == control.stderr

@[test] def storage_branch_checks_the_cold_arm_and_decides_by_the_computed_value : IO Unit := do
  let source ← read "llvm/fixtures/StorageBranch.vast"
  let scratch ← Scratch.empty "LLVM checked branch revision"
  success (← preview scratch source)
  let revision ← (← scratch.command "check" "app/Vastitas.toml").arg "--print-function-revision"
      |>.output
  success revision
  let saved := scratch.path / "branch.json"
  IO.FS.writeBinFile saved revision.stdout
  success (← preview scratch (source.replace "f32_bits(17)" "f32_bits(18)"))
  let stale ← (← scratch.command "check" "app/Vastitas.toml").args TARGET
      |>.arg "--expect-function-revision"
      |>.arg saved
      |>.output
  discard <| expectCode stale "E_FUNCTION_REVISION"
  expect! stale.stdout.isEmpty
  let malformed ← preview scratch (source.replace "drop(second);" "")
  discard <| expectCode malformed "E_RESOURCE_JOIN"
  expect! malformed.stdout.isEmpty
  -- The flag is the result of a value block. The arm that it does not select
  -- stays in the code.
  for (flag, status) in #[("1 < 2", 42), ("2 < 1", 1)] do
    let dynamic := source.replace "if true {" s!"let flag: Bool = value \{ {flag} }; if flag \{"
    let checked ← preview scratch dynamic
    success checked
    let ir ← utf8 checked.stdout
    expect! ir.count "call i32 @vq_storage_fill(" == 3
    expect! (← scratch.buildAndRun "app/Vastitas.toml").status == status

/-- Count runtime calls in the LLVM preview. The separate MidIR dump test
checks storage effects and their nominal meanings in the two phases. -/
@[test] def numerical_previews_retain_the_expected_runtime_calls : IO Unit := do
  for (package, call, count) in #[
    ("numerical/numerical", "gemm", 4),
    ("numerical/gemm-coefficients", "gemm", 2),
    ("numerical/linear-transforms", "gemm", 3),
    ("numerical/vector-evaluation", "gemm", 2),
    ("numerical/tensor-packing", "gemm", 2),
    ("numerical/cached-tensor-packing", "gemm", 4),
    ("numerical/contraction-tree", "gemm", 4),
    ("numerical/finite_network", "gemm", 2),
    ("numerical/diagonal-metrics", "diagonal_adjoint", 2),
    ("numerical/diagonal-metrics", "diagonal_pair", 4)] do
    let manifest := (← root) / s!"examples/packages/{package}/Vastitas.toml"
    let output ← (← manifestCommand "check" manifest).args TARGET |>.output
    success output
    let ir ← utf8 output.stdout
    let calls := ir.count s!"call i32 @vq_storage_{call}("
    expect! calls == count, s!"{package}: {call}"

/-- The fixtures that the MidIR coverage ledger cites for storage constructors
check through the preview with their native calls. A transposed loan and an
owned call emit no call of their own. Each fixture without BLAS runs to
completion and stops at an expectation changed to a wrong value. -/
@[test] def storage_coverage_fixtures_check_and_execute_their_expectations : IO Unit := do
  -- A fixture, the storage call it counts and their number, and an
  -- expectation with a wrong replacement.
  let fixtures :=
      #[
        ((← read "llvm/fixtures/StorageTranspose.vast"),
         "expect",
         2,
         some ("complex32(2, 0.25));\n    release(row)", "complex32(2, 0.5));\n    release(row)")),
        ((← read "llvm/fixtures/OwnedCall.vast"),
         "fill",
         1,
         some ("expect(input, 1, 0, f64(2))", "expect(input, 1, 0, f64(3))")),
        ((← read "llvm/fixtures/SingleIdentity.vast"),
         "copy",
         2,
         some ("expect(result, 1, 0, f32(0.5))", "expect(result, 1, 0, f32(1.5))")),
        ((← read "llvm/fixtures/DiagonalPairing.vast"), "diagonal_pair", 1, none)]
  let scratch ← Scratch.empty "LLVM storage coverage fixtures"
  for (source, call, count, flip) in fixtures do
    let output ← preview scratch source
    success output
    let ir ← utf8 output.stdout
    expect! ir.count s!"call i32 @vq_storage_{call}(" == count, call
    let some (expected, wrong) := flip | continue
    expect! source.count expected == 1, expected
    for (program, status) in #[(source, 0), (source.replace expected wrong, 1)] do
      success (← preview scratch program)
      let control ← scratch.buildAndRun "app/Vastitas.toml"
      expect! control.status == status, s!"{repr control}"
      if status == 1 then
        expect! control.stderr.contains "E_NATIVE_EXPECT", control.stderr
      do
        let binary := scratch.path / "llvm-coverage"
        success
            (← (← scratch.command "build" "app/Vastitas.toml").args #["--llvm-preview", "-o"]
                |>.arg binary
                |>.output)
        let actual ← (Command.new binary).output
        expect! (← ran actual) == control
        expect! actual.err == control.stderr

end Vastitas.Test.LlvmPreview
