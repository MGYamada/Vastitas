import VastitasPublicTest.SingletonFixtures
import VastitasKernel.LLVM.Emission
import VastitasKernel.RegressionRequest
import VastitasKernel.RegressionSupport

set_option autoImplicit false

/-! Official-kernel regressions for lexical components, literal programs and libraries. -/

namespace VastitasKernel.LLVM.Regression

private def ascii (text : String) : List UInt8 := text.toUTF8.data.toList

theorem quote_all_byte_classes :
    Bytes.quote [0, 10, 34, 92, 127, 128, 255] =
      ascii "\"\\00\\0A\\22\\5C\\7F\\80\\FF\"" := by decide

theorem quoted_bytes_roundtrip :
    Bytes.parseQuotedComplete (ascii "\"\\00\\0A\\22\\5C\\7F\\80\\FF\"") =
      some [0, 10, 34, 92, 127, 128, 255] := by decide

theorem reject_raw_text : Bytes.parseQuotedComplete (ascii "\"main\"") = none := by decide
theorem reject_lowercase_escape : Bytes.parseQuotedComplete (ascii "\"\\ff\"") = none := by decide
theorem reject_nonhex_escape : Bytes.parseQuotedComplete (ascii "\"\\G0\"") = none := by decide
theorem reject_short_escape : Bytes.parseQuotedComplete (ascii "\"\\0\"") = none := by decide
theorem reject_unclosed_string : Bytes.parseQuotedComplete (ascii "\"\\41") = none := by decide
theorem reject_trailing_bytes : Bytes.parseQuotedComplete (ascii "\"\\41\"\n") = none := by decide
theorem preserve_suffix : Bytes.parseQuoted (ascii "\"\\41\"tail") =
    some ([65], ascii "tail") := by decide
theorem reject_over_bound : Bytes.parseQuotedBounded 4 (Bytes.quote [65]) = none := by decide
theorem accept_exact_bound : Bytes.parseQuotedBounded 5 (Bytes.quote [65]) = some [65] := by decide

theorem reject_float_type : ValueType.parse (ascii "float") = none := by decide
theorem reject_unadmitted_width : ValueType.parse (ascii "i128") = none := by decide
theorem reject_void_value : ValueType.parse (ascii "void") = none := by decide
theorem reject_type_suffix : ValueType.parse (ascii "i32 ") = none := by decide
theorem reject_type_attribute : ResultType.parse (ascii "ptr noalias") = none := by decide
theorem accept_void_result : ResultType.parse (ascii "void") = some .void := by decide

theorem reject_empty_target : checkTargetText .triple [] = none := by decide
theorem reject_target_newline : checkTargetText .triple (ascii "arm64\n") = none := by decide
theorem reject_target_nul : checkTargetText .triple [65, 0] = none := by decide
theorem reject_target_quote : checkTargetText .triple [65, 34] = none := by decide
theorem reject_target_colon : checkTargetText .triple (ascii "a:b") = none := by decide

def header : TargetHeader :=
  { triple := ⟨ascii "aarch64-unknown-linux-gnu", by decide⟩
    dataLayout := ⟨ascii "e-m:e-i64:64-i128:128-n32:64-S128-Fn32", by decide⟩ }

theorem header_roundtrip : TargetHeader.parseBounded header.print = some header :=
  TargetHeader.parseBounded_print header

theorem reject_header_instruction_suffix :
    TargetHeader.parseBounded (header.print ++ ascii "ret i32 0\n") = none := by
  rw [TargetHeader.parseBounded_print_suffix]
  decide

theorem reject_header_raw_target :
    TargetHeader.parseBounded (ascii "target triple = \"aarch64\"\ntarget datalayout = \"e\"\n") =
      none := by decide

theorem reject_header_empty_fields :
    TargetHeader.parseBounded (ascii "target triple = \"\"\ntarget datalayout = \"\"\n") = none := by decide

theorem exit_status_bounds :
    [0,42,255,256,-1,340282366920938463463374607431768211501,-340282366920938463463374607431768211501].map
      exitStatus = [0,42,255,0,255,45,211] := by decide

open Lean
/-- What the checker builds for a request: the value of the entry, its status
and whether the entry returns a bare status. -/
private def built (wire : Json) (needsEntry : Bool) : Option (Int × UInt8 × Bool) := Id.run do
  let .ok (.program a text parsed) := Emission.check wire header needsEntry | return none
  let .evaluated run := a.run | return none
  let _ := parsed
  unless ExactFlow.parse text.toUTF8.data.toList == some a.model do return none
  return some (run.value, exitStatus run.value, (a.model.entry.bind (a.model.functions[·]?)).any (·.result == .status))

#eval RegressionSupport.check "literal main" "checked entry in check and build modes" (Id.run do
  let big := 340282366920938463463374607431768211501
  for needsEntry in [true,false] do
    for (fixture, expected) in [("positive", (big,45)), ("negative", (-big,211)), ("modulus", (256,0))] do
      unless built (RegressionRequest.physical fixture) needsEntry == some (expected.1, expected.2, true) do return false
    -- The folded sum of literals is one literal, and a function that `main` does not call stays in the module.
    for fixture in ["sum", "extra"] do
      unless (built (RegressionRequest.physical fixture) needsEntry).any (·.2.2) do return false
  return true)

/-! Libraries: exported and internal functions without an entry. -/
section Libraries
open ExactFlow

private def library (functions : Array Func) (tables : Array FiniteTable := #[]) : Code :=
  ⟨header, functions, none, #[], #[], tables, #[]⟩

private def line (result : ExactLibrary.Kind) (params : List ExactLibrary.Kind) (ops : List Op) (slot : Nat)
    (name : Option String) : Func := ⟨result, #[⟨params, ops, .ret slot⟩], name⟩

private def text (c : Code) : String := String.fromUTF8! ⟨c.print.toArray⟩
private def read (s : String) : Option Code := parse s.toUTF8.data.toList

/-- Each edit changes the text, and the reader refuses it. -/
private def refuses (c : Code) (edits : List (String × String)) : Bool :=
  edits.all fun (old,new) => (text c).replace old new != text c && (read ((text c).replace old new)).isNone

private def half (name : Option String) : Func :=
  line .int [.nat,.int] [.exact (.apply .natIntDiv [0,1]), .exact (.apply (.int .add) [2,2])] 3 name

#eval RegressionSupport.check "boxed library" "typed calls, ownership and complete bytes" (Id.run do
  let boxed := library #[half (some "half")]
  unless parse boxed.print == some boxed && boxed.entryValue.isNone && !boxed.exhausted do return false
  for forged in [line .int [.int,.nat] [.exact (.apply .natIntDiv [0,1])] 2 none,
                 line .nat [.nat,.int] [.exact (.apply .natIntDiv [0,1])] 2 none,
                 line .int [.nat,.int] [.exact (.apply .natIntDiv [0,2])] 2 none,
                 line .int [.nat,.int] [.exact (.apply .natIntDiv [0])] 2 none] do
    unless (parse (library #[forged]).print).isNone do return false
  let drop := "  call void @vastitas_release_v1(ptr %b0v2)\n"
  return refuses boxed [(drop, ""), (drop, drop ++ drop), ("ptr %b0v2, ptr %b0v2", "ptr %b0v2, ptr %b0v0"),
    ("declare ptr", "declare noalias ptr"), ("define ptr @vq_f0", "define internal ptr @vq_f0"),
    ("define ptr @vq_f0", "define ptr @half"), ("; public half\n", ""), ("}\n", "}\n\n")])

#eval RegressionSupport.check "scalar predicate ABI" "operand types, return width and exact cleanup" (Id.run do
  let ops : List Op := [.exact (.int 256), .exact (.apply (.int .sub) [0,2]), .exact (.compare .int .le 3 1)]
  let code := library #[line .bool [.int,.int] ops 4 (some "fits")]
  unless parse code.print == some code do return false
  let unused := library #[line .nat [.nat,.nat] [.exact (.compare .nat .eq 0 1)] 0 (some "first")]
  -- The caller keeps its argument, so the function returns a new reference to it.
  unless parse unused.print == some unused && ((text unused).splitOn "call void @vastitas_retain_v1(ptr %b0v0)").length == 2 &&
    ((text unused).splitOn "call void @vastitas_release_v1").length == 1 do return false
  for wrong in [line .int [.int,.int] ops 4 none, line .bool [.nat,.int] ops 4 none,
                line .bool [.int,.int] [.exact (.compare .int .lt 0 2)] 2 none,
                line .nat [.nat,.nat] [.exact (.compare .nat .eq 0 1)] 2 none] do
    unless (parse (library #[wrong]).print).isNone do return false
  return refuses code [("declare i32","declare zeroext i8"), ("ret i32","ret ptr"),
    ("  ret i32","  call void @vastitas_release_v1(ptr %b0v4)\n  ret i32"),
    ("  call void @vastitas_release_v1(ptr %b0v3)\n",""),
    ("call i32 @vastitas_int_le_v1","call i32 @vastitas_nat_le_v1")])

private def swap : FiniteTable := ⟨[3], [1,0,1]⟩
private def finite : Code := library (tables := #[swap, ⟨[0], []⟩]) #[
  line .finite [.finite] [.lookup 0 [0]] 1 (some "swap"), line .finite [.finite] [.lookup 1 [0]] 1 none,
  line .finite [.finite] [.invoke 0 [0], .invoke 0 [1], .invoke 1 [2]] 2 (some "twice")]

private def called (c : Code) (f : Nat) (arg : Nat) : Option Nat := do
  ordinal? (← ((invoke c c.functions.size f [.natural arg]).run' maxWork).toOption)

#eval RegressionSupport.check "finite library" "rows, calls and the word outside a table" (Id.run do
  unless parse finite.print == some finite && !finite.boxed do return false
  unless [0,1,2,3,4095,0xffffffff].map (called finite 0) == [some 1,some 0,some 1].map id ++ List.replicate 3 (some TableLoad.missing) do
    return false
  unless [0,1,2,3].map (called finite 2) == [some 0,some 1,some 0,some TableLoad.missing] do return false
  unless (called finite 1 0) == some TableLoad.missing do return false
  -- A finite library calls no runtime function.
  unless ((text finite).splitOn "@vastitas_").length == 1 && ((text finite).splitOn "define i32 @vq_f").length == 3 do return false
  return refuses finite [("; table 3\n", "; table 4\n"), ("[4 x i32]", "[3 x i32]"),
    (", i32 4294967295]", "]"), ("i32 4294967295]", "i32 4294967294]"), ("icmp ult i32 %b0v0, 3", "icmp ule i32 %b0v0, 3"),
    ("icmp ult i32 %b0v0, 3", "icmp ult i32 %b0v0, 4"), ("i32 %b0v0, i32 3\n", "i32 %b0v0, i32 2\n"),
    ("getelementptr i32,", "getelementptr i8,"), ("; public twice", "; public swap\n"),
    ("@vq_f1", "@vq_f0"), ("; table 3\n", "")])

/-- A target with a pointer index of `bits` bits in address space 0. -/
private def indexed (bits : String) : Code :=
  { finite with header := { header with
      dataLayout := (checkTargetText .dataLayout (ascii s!"e-p:64:64:64:{bits}")).getD header.dataLayout } }

-- An index of less than 32 bits cannot address the rows by the word, so the
-- module reads them without a pointer. The reader takes one form for a target.
#eval RegressionSupport.check "narrow pointer index" "one block for each row and no address" (Id.run do
  let narrow := indexed "8"
  unless parse narrow.print == some narrow && ((text narrow).splitOn "getelementptr").length == 1 &&
    ((text narrow).splitOn "define internal i32 @vq_t0(i32 %row) {").length == 2 do return false
  unless [0,1,2,3,0xffffffff].map (called narrow 0) == [0,1,2,3,0xffffffff].map (called finite 0) do return false
  let body (c : Code) := (((text c).splitOn "\n").drop 2)
  for wide in ["32", "64"] do
    unless parse (indexed wide).print == some (indexed wide) && body (indexed wide) == body finite do return false
  for (own, other) in [(narrow, finite), (finite, narrow)] do
    let head := ((text own).splitOn "\n").take 2
    unless (read ("\n".intercalate (head ++ body other))).isNone do return false
  return refuses narrow [("i32 2, label %r2", "i32 3, label %r2"), ("i32 4294967295\n", "i32 0\n"), ("; table 3\n", "; table 4\n"),
    ("switch i32 %row", "switch i32 0")])

#eval RegressionSupport.check "library frame" "an entry, an export and an output" (Id.run do
  let status := line .status [] [.status 7] 0 none
  let program (functions : Array Func) : Code := ⟨header, functions, some 0, #[], #[], #[], #[]⟩
  unless parse (program #[status]).print == some (program #[status]) do return false
  -- A program exports nothing, and a name is one line.
  unless (parse (program #[{status with exported := some "main"}]).print).isNone do return false
  unless ["half\nret", "half\r"].all fun name => !(library #[half (some name)]).valid do return false
  unless !{library #[half none] with outputs := #[(0, none)]}.valid do return false
  -- A module without functions is a library, and so is one without a public function.
  return parse (library #[]).print == some (library #[]) && parse (library #[half none]).print == some (library #[half none]))

end Libraries

end VastitasKernel.LLVM.Regression
