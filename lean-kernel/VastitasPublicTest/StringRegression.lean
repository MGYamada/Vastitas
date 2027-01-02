import VastitasKernel.LLVM.Emission
import VastitasKernel.RegressionSupport

set_option autoImplicit false

/-! Strings written directly in Core. Each program passes the type audit, has
one value in Core, in both MidIR phases and in the model of its LLVM text, and
the reader accepts that text. The rejected variants change one type, one
constant or one call of the printed text (ADR 0003). -/
namespace StringRegression
open VastitasKernel (BinaryOp UnaryOp)
open VastitasKernel.Indexed VastitasKernel.Indexed.Core

private def check := VastitasKernel.RegressionSupport.check "string regression"

private def int : Result := ⟨.pure .int, none⟩
private def nat : Result := ⟨.pure .nat, none⟩
private def bool : Result := ⟨.pure .bool, none⟩
private def string : Result := ⟨.pure .string, none⟩
private def of (type : PureType) : Result := ⟨.pure type, none⟩

/-- A string literal. -/
private def lit (value : String) : Term := .unary (.text value) .unit string
/-- The number of the bytes and of the scalars of a string, as an `Int`. -/
private def bytes (value : Term) : Term := .natToInt (.unary .byteLength value nat)
private def scalars (value : Term) : Term := .natToInt (.unary .scalarLength value nat)
/-- 1 where the condition holds, else 0. -/
private def flag (condition : Term) : Term := .branch condition (.integer 1) (.integer 0) int
private def same (a b : Term) : Term := flag (.binary .eq a b bool)
private def differ (a b : Term) : Term := flag (.binary .ne a b bool)
private def boundary (value : Term) (index : Int) : Term := flag (.binary .boundary value (.integer index) bool)

private def owner (name : String) : DeclId := ⟨⟨⟨"/strings", "strings", "1"⟩, []⟩, name⟩
private def function (id : Nat) (name : String) (parameters : List Core.Parameter) (type : DataType) (body : Term) : Core.Function :=
  ⟨id, owner name, parameters, type, .scope body, {}⟩
private def program (body : Term) (before : List Core.Function := []) : Module :=
  ⟨⟨[], [], []⟩, before ++ [function before.length "main" [] (.pure .int) body], some before.length⟩

private def typed (m : Module) : Bool := (Typing.checkModule m true).toOption.isSome

private def header : VastitasKernel.LLVM.TargetHeader :=
  { triple := ⟨"aarch64-apple-darwin".toUTF8.data.toList, by decide⟩
    dataLayout := ⟨"e-m:o-i64:64-n32:64-S128".toUTF8.data.toList, by decide⟩ }

private def lower (m : Module) : Option (VastitasKernel.MidIR.Module .optimization) := do
  let key (i : Nat) : FunctionSource.Compiler.Key := ⟨i, []⟩
  let targets ← m.functions.zipIdx.mapM fun (f,i) => VastitasKernel.MidIR.CallTarget.ofCore f (key i)
  let functions ← m.functions.zipIdx.mapM fun (f,i) =>
    VastitasKernel.MidIR.lowerFunction m.declarations.indexed (key i) f targets.toArray
  return .mk .null m.declarations.indexed functions.toArray m.main [] m.declarations.packages

private def code (m : Module) : Option VastitasKernel.LLVM.ExactFlow.Code := do
  VastitasKernel.LLVM.ExactFlow.translate (← (← lower m).execute) header

/-- Core, both MidIR phases, the LLVM model and its reread text agree. -/
private def agrees (m : Module) (expected : Int) : Bool := Id.run do
  let answer := some (Semantics.Value.integer expected)
  unless typed m do return false
  let some fuel := VastitasKernel.LLVM.FiniteCost.entryWith true m | return false
  unless VastitasKernel.LLVM.FiniteCost.coreEntry m fuel == answer do return false
  let some opt := lower m | return false
  let some exe := opt.execute | return false
  unless VastitasKernel.MidIR.PackageLink.runEntry opt 8 == answer && VastitasKernel.MidIR.PackageLink.runEntry exe 8 == answer do return false
  let some model := code m | return false
  return model.entryValue == some expected && VastitasKernel.LLVM.ExactFlow.parse model.print == some model

/-- Strings with one, two, three and four bytes in a scalar, a quote, a
backslash, a line break and a NUL. -/
private def samples : List String := ["", "a", "Aあ", "é", "😀!", "a\x00b", "\"\\\n\t\r", "ab\x00", "\x00"]

/-! ## Values -/

#eval check "a literal has its bytes and its scalars" (
  samples.all fun value =>
    agrees (program (bytes (lit value))) value.utf8ByteSize && agrees (program (scalars (lit value))) value.length)
#eval check "the samples have the sizes of their encoding" (
  samples.map (fun value => (value.utf8ByteSize, value.length)) ==
    [(0, 0), (1, 1), (4, 2), (2, 1), (5, 2), (3, 3), (5, 5), (3, 3), (1, 1)])
#eval check "two strings are equal where their bytes are" (
  samples.all fun a => samples.all fun b =>
    agrees (program (same (lit a) (lit b))) (if a == b then 1 else 0) &&
    agrees (program (differ (lit a) (lit b))) (if a == b then 0 else 1))
#eval check "a string that begins another is another string" (
  agrees (program (same (lit "ab") (lit "abc"))) 0 && agrees (program (same (lit "abc") (lit "ab"))) 0 &&
  agrees (program (same (lit "a\x00b") (lit "a\x00c"))) 0 && agrees (program (same (lit "a") (lit "a\x00"))) 0 &&
  agrees (program (differ (lit "a\x00b") (lit "a\x00c"))) 1)
#eval check "a byte offset is a boundary at the start of a scalar and at the end of the string" (
  -- `Aあ` has the bytes 41 E3 81 82.
  [(-1, 0), (0, 1), (1, 1), (2, 0), (3, 0), (4, 1), (5, 0), (6, 0)].all (fun ((index, expected) : Int × Int) =>
    agrees (program (boundary (lit "Aあ") index)) expected) &&
  -- `😀!` has the bytes F0 9F 98 80 21.
  [(0, 1), (1, 0), (2, 0), (3, 0), (4, 1), (5, 1), (6, 0)].all (fun ((index, expected) : Int × Int) =>
    agrees (program (boundary (lit "😀!") index)) expected) &&
  agrees (program (boundary (lit "") 0)) 1 && agrees (program (boundary (lit "") 1)) 0 &&
  agrees (program (boundary (lit "") (-1))) 0)
#eval check "an offset beyond a machine word is no boundary" (
  [2 ^ 31, 2 ^ 32, 2 ^ 63, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 70].all fun (index : Int) =>
    agrees (program (boundary (lit "ab") index)) 0 && agrees (program (boundary (lit "ab") (-index))) 0)
#eval check "a function takes and returns a string" (
  -- `pick(a, b)`: `b` where the two differ, else the string `same`.
  let a := Term.variable 0 string
  let b := Term.variable 1 string
  let pick := function 0 "pick" [⟨0, string⟩, ⟨1, string⟩] (.pure .string)
    (.branch (.binary .eq a b bool) (lit "same") b string)
  agrees (program (bytes (.call 0 [lit "x", lit "あい"] [] string)) [pick]) 6 &&
  agrees (program (scalars (.call 0 [lit "x", lit "あい"] [] string)) [pick]) 2 &&
  agrees (program (bytes (.call 0 [lit "x", lit "x"] [] string)) [pick]) 4 &&
  agrees (program (same (.call 0 [lit "x", lit "y"] [] string) (lit "y")) [pick]) 1)
#eval check "an option holds a string" (
  let option := of (.option .string)
  let payload (value : Term) : Term := .unary (.payload .string) value string
  agrees (program (bytes (payload (.unary .present (lit "abc") option)))) 3 &&
  agrees (program (same (payload (.unary .present (lit "あ") option)) (lit "あ"))) 1 &&
  -- The payload of an option without a value is the string without a byte.
  agrees (program (bytes (payload (.unary (.absent .string) .unit option)))) 0 &&
  agrees (program (same (payload (.unary (.absent .string) .unit option)) (lit ""))) 1)
#eval check "a result holds a string as its value and as its error" (
  let good := Term.unary (.success .int) (lit "good") (of (.result .string .int))
  let bad := Term.unary (.failure .int) (lit "あ") (of (.result .int .string))
  agrees (program (bytes (.unary (.successValue .string .int) good string))) 4 &&
  agrees (program (bytes (.unary (.failureValue .int .string) bad string))) 3 &&
  agrees (program (scalars (.unary (.failureValue .int .string) bad string))) 1 &&
  -- The part that a result does not hold is the string without a byte.
  agrees (program (bytes (.unary (.failureValue .int .string)
    (.unary (.success .string) (.integer 1) (of (.result .int .string))) string))) 0 &&
  agrees (program (same (.unary (.successValue .string .string)
    (.unary (.failure .string) (lit "e") (of (.result .string .string))) string) (lit ""))) 1)

/-! ## Types -/

private def refused (body : Term) : Bool := !typed (program body)

#eval check "a literal has the unit operand and the string type" (
  !refused (bytes (lit "a")) &&
  refused (bytes (.unary (.text "a") (.natural 1) string)) &&
  refused (bytes (.unary (.text "a") (lit "b") string)) &&
  refused (.natToInt (.unary (.text "a") .unit nat)) &&
  refused (.unary (.text "a") .unit int))
#eval check "the sizes are read from a string alone, as a `Nat`" (
  refused (.natToInt (.unary .byteLength (.natural 1) nat)) &&
  refused (.natToInt (.unary .scalarLength (.integer 1) nat)) &&
  refused (.unary .byteLength (lit "a") int) &&
  refused (.unary .scalarLength (lit "a") int) &&
  refused (bytes (.unary .byteLength (lit "a") string)))
#eval check "a boundary takes a string and an `Int` and gives a `Bool`" (
  !refused (boundary (lit "a") 0) &&
  refused (flag (.binary .boundary (lit "a") (.natural 0) bool)) &&
  refused (flag (.binary .boundary (lit "a") (lit "a") bool)) &&
  refused (flag (.binary .boundary (.integer 0) (.integer 0) bool)) &&
  refused (flag (.binary .boundary (.integer 0) (lit "a") bool)) &&
  refused (.binary .boundary (lit "a") (.integer 0) int) &&
  refused (.natToInt (.binary .boundary (lit "a") (.integer 0) nat)))
#eval check "a string has the two comparisons of equality with a string alone" (
  !refused (same (lit "a") (lit "a")) && !refused (differ (lit "a") (lit "a")) &&
  ([BinaryOp.lt, .le, .gt, .ge, .and, .or].all fun op => refused (flag (.binary op (lit "a") (lit "a") bool))) &&
  ([BinaryOp.eq, .ne].all fun op =>
    refused (flag (.binary op (lit "a") (.natural 3) bool)) && refused (flag (.binary op (.integer 3) (lit "a") bool)) &&
    refused (.binary op (lit "a") (lit "a") int)) &&
  ([BinaryOp.add, .sub, .mul, .div].all fun op =>
    refused (bytes (.binary op (lit "a") (lit "a") string)) && refused (.natToInt (.binary op (lit "a") (.natural 2) nat))) &&
  refused (.natToInt (lit "a")) &&
  refused (.unary .neg (lit "a") int))

/-! ## Text -/

#eval check "a step on a string is no total instruction of a straight function" (
  !VastitasKernel.MidIR.StraightLine.total (.text "a") &&
  ([VastitasKernel.MidIR.TextOp.bytes, .scalars, .boundary].all fun op =>
    !VastitasKernel.MidIR.StraightLine.total (.textOp op)) &&
  VastitasKernel.MidIR.StraightLine.total (.exactOp .natToInt) &&
  !VastitasKernel.MidIR.StraightLine.simple (bytes (.variable 0 string)) &&
  !VastitasKernel.MidIR.StraightLine.simple (bytes (lit "a")) &&
  VastitasKernel.MidIR.StraightLine.simple (.natToInt (.variable 0 nat)))

/-- The bytes of one string, the scalars of it, a boundary and the two
comparisons: 4 + 2 + 1 + 0 + 1. -/
private def sample : Module :=
  program (.binary .add (.binary .add (.binary .add (.binary .add (bytes (lit "Aあ")) (scalars (lit "Aあ")) int)
    (boundary (lit "Aあ") 1) int) (same (lit "Aあ") (lit "b")) int) (differ (lit "Aあ") (lit "b")) int)
private def text : Option String := do String.fromUTF8? ⟨(← code sample).print.toArray⟩
private def reread (source : String) : Option VastitasKernel.LLVM.ExactFlow.Code :=
  VastitasKernel.LLVM.ExactFlow.parse source.toUTF8.data.toList
/-- The text with each `old` replaced by its `new`. Every replacement changes
the text. -/
private def changed (source : String) (edits : List (String × String)) : Option String :=
  edits.foldlM (fun text (old, new) =>
    let next := text.replace old new
    if next == text then none else some next) source
/-- The reader has no reading at all of the changed text. -/
private def unread (edits : List (String × String)) : Bool := text.any fun source =>
  (reread source).isSome && (changed source edits).any fun next => (reread next).isNone
/-- The reader reads the changed text, as another program than the checked
one. -/
private def foreign (edits : List (String × String)) : Bool := text.any fun source =>
  (changed source edits).any fun next => (reread next).isSome && reread next != code sample

#eval check "the sample has a value" (agrees sample 8)
#eval check "the text has a constant for each literal and calls one function of the runtime for each step" (
  text.any fun source =>
    ["declare ptr @vastitas_text_v1(ptr, i64, i64)", "declare ptr @vastitas_text_bytes_v1(ptr)",
     "declare ptr @vastitas_text_scalars_v1(ptr)", "declare i32 @vastitas_text_boundary_v1(ptr, ptr)",
     "declare i32 @vastitas_text_eq_v1(ptr, ptr)", "declare i32 @vastitas_text_ne_v1(ptr, ptr)",
     " = private constant [4 x i8] c\"\\41\\E3\\81\\82\"\n", " = private constant [1 x i8] c\"\\62\"\n",
     ", i64 4, i64 2) ; text x\\41\\E3\\81\\82\n", ", i64 1, i64 1) ; text x\\62\n",
     " = call ptr @vastitas_text_bytes_v1(ptr %", " = call ptr @vastitas_text_scalars_v1(ptr %",
     " = call i32 @vastitas_text_boundary_v1(ptr %", " = call i32 @vastitas_text_eq_v1(ptr %",
     " = call i32 @vastitas_text_ne_v1(ptr %"].all fun part => (source.splitOn part).length > 1)
#eval check "every step has its own function" (
  [VastitasKernel.LLVM.ExactFlow.TextStep.bytes, .scalars, .boundary, .equal, .differ].map (·.name) ==
    ["text_bytes", "text_scalars", "text_boundary", "text_eq", "text_ne"] &&
  [VastitasKernel.MidIR.TextOp.bytes, .scalars, .boundary].map (·.name) ==
    ["text_bytes", "text_scalars", "text_boundary"])
#eval check "a literal with other bytes in its constant and in its tag is another program" (
  foreign [(" = private constant [1 x i8] c\"\\62\"\n", " = private constant [1 x i8] c\"\\63\"\n"),
    (", i64 1, i64 1) ; text x\\62\n", ", i64 1, i64 1) ; text x\\63\n")] &&
  foreign [(" = private constant [1 x i8] c\"\\62\"\n", " = private constant [2 x i8] c\"\\C3\\A9\"\n"),
    (", i64 1, i64 1) ; text x\\62\n", ", i64 2, i64 1) ; text x\\C3\\A9\n")])
#eval check "a constant, a size or a tag that differs from the others is refused" (
  unread [(" = private constant [1 x i8] c\"\\62\"\n", " = private constant [1 x i8] c\"\\63\"\n")] &&
  unread [(", i64 1, i64 1) ; text x\\62\n", ", i64 1, i64 1) ; text x\\63\n")] &&
  unread [(" = private constant [1 x i8] c\"\\62\"\n", " = private constant [2 x i8] c\"\\62\"\n")] &&
  unread [(" = private constant [1 x i8] c\"\\62\"\n", " = private constant [1 x i8] c\"\\62\\00\"\n")] &&
  unread [(" = private constant [1 x i8] c\"\\62\"\n", " = private constant [1 x i8] c\"b\"\n")] &&
  unread [(" = private constant [1 x i8] c\"\\62\"\n", " = constant [1 x i8] c\"\\62\"\n")] &&
  unread [(" = private constant [1 x i8] c\"\\62\"\n", "")] &&
  unread [(", i64 1, i64 1) ; text x\\62\n", ", i64 2, i64 1) ; text x\\62\n")] &&
  unread [(", i64 1, i64 1) ; text x\\62\n", ", i64 0, i64 1) ; text x\\62\n")] &&
  unread [(", i64 1, i64 1) ; text x\\62\n", ", i64 1, i64 2) ; text x\\62\n")] &&
  unread [(", i64 4, i64 2) ; text x\\41\\E3\\81\\82\n", ", i64 4, i64 4) ; text x\\41\\E3\\81\\82\n")] &&
  unread [(", i64 1, i64 1) ; text x\\62\n", ", i64 1, i64 1) ; text x\\6\n")] &&
  unread [(", i64 1, i64 1) ; text x\\62\n", ", i64 1, i64 1) ; text \\62\n")] &&
  unread [(", i64 1, i64 1) ; text x\\62\n", ", i64 1, i64 1) ; text x\\6g\n")] &&
  unread [(", i64 1, i64 1) ; text x\\62\n", ", i64 1, i64 1) ; text x62\n")] &&
  unread [(", i64 1, i64 1) ; text x\\62\n", ", i64 1, i64 1) ; text x/62\n")] &&
  unread [(", i64 1, i64 1) ; text x\\62\n", ", i64 1, i64 1)\n")])
#eval check "a literal whose bytes are no UTF-8 is refused" (
  unread [(" = private constant [1 x i8] c\"\\62\"\n", " = private constant [1 x i8] c\"\\FF\"\n"),
    (", i64 1, i64 1) ; text x\\62\n", ", i64 1, i64 1) ; text x\\FF\n")] &&
  unread [(" = private constant [1 x i8] c\"\\62\"\n", " = private constant [1 x i8] c\"\\E3\"\n"),
    (", i64 1, i64 1) ; text x\\62\n", ", i64 1, i64 1) ; text x\\E3\n")] &&
  unread [(" = private constant [4 x i8] c\"\\41\\E3\\81\\82\"\n", " = private constant [4 x i8] c\"\\41\\ED\\A0\\80\"\n"),
    (", i64 4, i64 2) ; text x\\41\\E3\\81\\82\n", ", i64 4, i64 2) ; text x\\41\\ED\\A0\\80\n")])
#eval check "the other comparison with its tag is another program, and without its tag it is refused" (
  foreign [("@vastitas_text_eq_v1(ptr %", "@vastitas_text_ne_v1(ptr %"), (" ; step.text_eq ", " ; step.text_ne ")] &&
  unread [("@vastitas_text_eq_v1(ptr %", "@vastitas_text_ne_v1(ptr %")] &&
  unread [(" ; step.text_eq ", " ; step.text_ne ")])
#eval check "a step that gives another kind of value, or one with other operands, is refused" (
  unread [("@vastitas_text_bytes_v1(ptr %", "@vastitas_text_eq_v1(ptr %")] &&
  unread [("@vastitas_text_bytes_v1(ptr %", "@vastitas_text_scalars_v1(ptr %")] &&
  unread [("@vastitas_text_bytes_v1(ptr %", "@vastitas_text_boundary_v1(ptr %"), (" ; step.text_bytes ", " ; step.text_boundary ")] &&
  unread [("@vastitas_text_eq_v1(ptr %", "@vastitas_text_boundary_v1(ptr %"), (" ; step.text_eq ", " ; step.text_boundary ")] &&
  unread [("@vastitas_text_boundary_v1(ptr %", "@vastitas_text_eq_v1(ptr %"), (" ; step.text_boundary ", " ; step.text_eq ")])
#eval check "a call with a name that the runtime does not have is refused" (
  unread [("@vastitas_text_bytes_v1(ptr %", "@vastitas_text_byte_v1(ptr %")] &&
  unread [("@vastitas_text_eq_v1(ptr %", "@vastitas_text_lt_v1(ptr %"), (" ; step.text_eq ", " ; step.text_lt ")] &&
  unread [("@vastitas_text_v1(ptr @", "@vastitas_texts_v1(ptr @")])
#eval check "a missing or changed declaration is refused" (
  unread [("declare ptr @vastitas_text_v1(ptr, i64, i64)\n", "")] &&
  unread [("declare ptr @vastitas_text_bytes_v1(ptr)\n", "")] &&
  unread [("declare i32 @vastitas_text_ne_v1(ptr, ptr)\n", "")] &&
  unread [("declare ptr @vastitas_text_v1(ptr, i64, i64)", "declare ptr @vastitas_text_v1(ptr, i64)")] &&
  unread [("declare ptr @vastitas_text_bytes_v1(ptr)", "declare i32 @vastitas_text_bytes_v1(ptr)")] &&
  unread [("declare i32 @vastitas_text_boundary_v1(ptr, ptr)", "declare i32 @vastitas_text_boundary_v1(ptr)")] &&
  unread [("declare i32 @vastitas_text_eq_v1(ptr, ptr)", "declare ptr @vastitas_text_eq_v1(ptr, ptr)")])

end StringRegression
