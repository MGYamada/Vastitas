import VastitasPublicTest.SingletonFixtures
import VastitasKernel.LLVM.ExactLibrary
import VastitasKernel.LLVM.UnaryTable
import VastitasKernel.LLVM.Emission
import VastitasKernel.RegressionRequest
import VastitasKernel.RegressionSupport

set_option autoImplicit false

/-! Official-kernel regressions for lexical components and complete unary switch modules. -/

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

private def image : TableSwitch.Module := ⟨header, [1, 0, 1], by decide⟩

theorem image_roundtrip : TableSwitch.parse (TableSwitch.print image) = some image :=
  (TableSwitch.parse_iff _ _).2 rfl

theorem empty_switch_returns_sentinel (i : UInt32) :
    TableSwitch.evaluate ⟨header, [], by decide⟩ i = 0xFFFFFFFF := by
  simp [TableSwitch.evaluate]

theorem image_results : [0, 1, 2, 3, 4095, 0xFFFFFFFF].map (TableSwitch.evaluate image) =
    [1, 0, 1, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF] := by decide

theorem trailing_byte_breaks_image :
    TableSwitch.parse (TableSwitch.print image ++ [10]) ≠ some image := by
  rw [ne_eq, TableSwitch.parse_iff]
  intro e
  have length := congrArg List.length e
  simp at length

theorem wrong_table_breaks_image :
    TableSwitch.parse (TableSwitch.print ⟨header, [0, 1, 1], by decide⟩) ≠ some image := by
  rw [(TableSwitch.parse_iff _ _).2 rfl]
  decide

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
  return some (run.value, exitStatus run.value, (a.model.functions[a.model.entry]?).any (·.result == .status))

#eval RegressionSupport.check "literal main" "checked entry in check and build modes" (Id.run do
  let big := 340282366920938463463374607431768211501
  for needsEntry in [true,false] do
    for (fixture, expected) in [("positive", (big,45)), ("negative", (-big,211)), ("modulus", (256,0))] do
      unless built (RegressionRequest.physical fixture) needsEntry == some (expected.1, expected.2, true) do return false
    -- The folded sum of literals is one literal, and a function that `main` does not call stays in the module.
    for fixture in ["sum", "extra"] do
      unless (built (RegressionRequest.physical fixture) needsEntry).any (·.2.2) do return false
  return true)

private def boxed : ExactLibrary.Code :=
  ⟨header,[.nat,.int],.int,[.apply .natIntDiv [0,1],.apply (.int .add) [2,2]],3⟩

#eval RegressionSupport.check "boxed library" "typed calls, ownership and complete bytes" (Id.run do
  unless ExactLibrary.parse boxed.print == some boxed do return false
  for forged in [{boxed with params := [.int,.nat]}, {boxed with resultType := .nat},
                 {boxed with steps := [.apply .natIntDiv [0,2]]},
                 {boxed with steps := [.apply .natIntDiv [0]]}] do
    unless (ExactLibrary.parse forged.print).isNone do return false
  let some text := String.fromUTF8? ⟨boxed.print.toArray⟩ | return false
  let drop := "  call void @vastitas_release_v1(ptr %v2)\n"
  for changed in [text.replace drop "",text.replace drop (drop ++ drop),
                  text.replace "ptr %v2, ptr %v2" "ptr %v2, ptr %v0",
                  text.replace "declare ptr" "declare noalias ptr",text ++ "\n"] do
    unless changed != text && (ExactLibrary.parse changed.toUTF8.data.toList).isNone do return false
  return true)

#eval RegressionSupport.check "scalar predicate ABI" "operand types, return width and exact cleanup" (Id.run do
  let code : ExactLibrary.Code := ⟨header,[.int,.int],.bool,
    [.int 256,.apply (.int .sub) [0,2],.compare .int .le 3 1],4⟩
  unless ExactLibrary.parse code.print == some code && code.releases == [3,2] do return false
  let unused : ExactLibrary.Code := ⟨header,[.nat,.nat],.nat,[.compare .nat .eq 0 1],0⟩
  unless ExactLibrary.parse unused.print == some unused && unused.releases.isEmpty do return false
  for wrong in [{code with resultType := .int}, {code with params := [.nat,.int]},
                {code with steps := [.compare .int .lt 0 2]}, {unused with result := 2}] do
    unless (ExactLibrary.parse wrong.print).isNone do return false
  let some text := String.fromUTF8? ⟨code.print.toArray⟩ | return false
  for (a,b) in [("declare i32","declare zeroext i8"),("ret i32","ret ptr"),
                ("  ret i32","  call void @vastitas_release_v1(ptr %v4)\n  ret i32"),
                ("  call void @vastitas_release_v1(ptr %v3)\n",""),
                ("call i32 @vastitas_int_le_v1","call i32 @vastitas_nat_le_v1")] do
    let changed := text.replace a b
    unless changed != text && (ExactLibrary.parse changed.toUTF8.data.toList).isNone do return false
  return true)

end VastitasKernel.LLVM.Regression
