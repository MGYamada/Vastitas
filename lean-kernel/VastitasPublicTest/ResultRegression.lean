import VastitasKernel.LLVM.Emission
import VastitasKernel.RegressionSupport

set_option autoImplicit false

/-! Results written directly in Core. Each program passes the type audit, has
one value in Core, in both MidIR phases and in the model of its LLVM text, and
the reader accepts that text. The rejected variants change one type or one
part of a printed step (ADR 0003). -/
namespace ResultRegression
open VastitasKernel (BinaryOp UnaryOp)
open VastitasKernel.Indexed VastitasKernel.Indexed.Core

private def check := VastitasKernel.RegressionSupport.check "result regression"

private def int : Result := ⟨.pure .int, none⟩
private def bool : Result := ⟨.pure .bool, none⟩
private def result (value error : PureType) : Result := ⟨.pure (.result value error), none⟩

private def ok (value error : PureType) (part : Term) : Term := .unary (.success error) part (result value error)
private def err (value error : PureType) (part : Term) : Term := .unary (.failure value) part (result value error)
private def held (value : Term) : Term := .unary .isSuccess value bool
private def good (value error : PureType) (read : Term) : Term :=
  .unary (.successValue value error) read ⟨.pure value, none⟩
private def bad (value error : PureType) (read : Term) : Term :=
  .unary (.failureValue value error) read ⟨.pure error, none⟩

private def owner (name : String) : DeclId := ⟨⟨⟨"/results", "results", "1"⟩, []⟩, name⟩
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

/-! ## Values -/

/-- `either(r)`: the value of `r`, or its error with the other sign. -/
private def either : Core.Function :=
  let r := Term.variable 0 (result .int .int)
  function 0 "either" [⟨0, result .int .int⟩] (.pure .int)
    (.branch (held r) (good .int .int r) (.unary .neg (bad .int .int r) int) int)
private def chosen (r : Term) : Module := program (.call 0 [r] [] int) [either]

#eval check "a result with a value holds that value" (
  agrees (chosen (ok .int .int (.integer 7))) 7 && agrees (chosen (ok .int .int (.integer (-5)))) (-5))
#eval check "a result with an error holds that error" (
  agrees (chosen (err .int .int (.integer 7))) (-7) && agrees (chosen (err .int .int (.integer (-5)))) 5)
#eval check "the part that a result does not hold is the default of its type" (
  agrees (program (bad .int .int (ok .int .int (.integer 4)))) 0 &&
  agrees (program (good .int .int (err .int .int (.integer 4)))) 0 &&
  agrees (program (.natToInt (good .nat .int (err .nat .int (.integer 4))))) 0 &&
  agrees (program (.project .int false (good (.pair .int) .int (err (.pair .int) .int (.integer 4))))) 0 &&
  agrees (program (.natToInt (.unary .length
    (bad .int (.vec .int) (ok .int (.vec .int) (.integer 4))) ⟨.pure .nat, none⟩))) 0)

/-- `inside(r)`: the payload of the value, 1 for a value without one, and the
second part of the error. -/
private def inside : Core.Function :=
  let type := PureType.option .int
  let r := Term.variable 0 (result type (.pair .int))
  let value := good type (.pair .int) r
  function 0 "inside" [⟨0, result type (.pair .int)⟩] (.pure .int)
    (.branch (held r)
      (.branch (.unary .isPresent value bool) (.unary (.payload .int) value int) (.integer 1) int)
      (.project .int false (bad type (.pair .int) r)) int)
private def within (r : Term) : Module := program (.call 0 [r] [] int) [inside]

#eval check "a result holds an option and a pair" (
  let type := PureType.option .int
  let some (value : Term) := Term.unary .present value ⟨.pure type, none⟩
  agrees (within (ok type (.pair .int) (some (.integer 9)))) 9 &&
  agrees (within (ok type (.pair .int) (.unary (.absent .int) .unit ⟨.pure type, none⟩))) 1 &&
  agrees (within (err type (.pair .int) (.pair .int (.integer 30) (.integer 5)))) 5)

/-! ## Types -/

private def refused (body : Term) : Bool := !typed (program body)
private def unbuilt (body : Term) : Bool := (lower (program body)).isNone || (code (program body)).isNone

#eval check "the parts of a result have an object of the exact runtime" (
  [PureType.bool, .unit, .real .binary64, .complex .binary32, .result .int .int].all fun part =>
    unbuilt (.branch (held (err part .int (.integer 1))) (.integer 1) (.integer 0) int) &&
    unbuilt (.branch (held (ok .int part (.integer 1))) (.integer 1) (.integer 0) int))
#eval check "an option holds no result" (
  unbuilt (.branch (.unary .isPresent (.unary (.absent (.result .int .int)) .unit
    ⟨.pure (.option (.result .int .int)), none⟩) bool) (.integer 1) (.integer 0) int))
#eval check "a step on a result has exactly the types of its parts" (
  refused (good .int .int (ok .nat .int (.natural 1))) &&
  refused (good .int .int (.integer 1)) &&
  refused (.branch (held (.integer 1)) (.integer 1) (.integer 0) int) &&
  refused (good .int .int (.unary (.success .int) (.natural 1) (result .int .int))) &&
  refused (good .int .int (.unary (.success .nat) (.integer 1) (result .int .int))) &&
  refused (bad .int .int (.unary (.failure .nat) (.integer 1) (result .int .int))) &&
  refused (bad .int .int (ok .int .nat (.integer 1))) &&
  refused (.natToInt (bad .int .nat (ok .int .int (.integer 1)))))

/-! ## Text -/

private def sample : Module :=
  within (ok (.option .int) (.pair .int) (.unary .present (.integer 9) ⟨.pure (.option .int), none⟩))
private def text : Option String := do String.fromUTF8? ⟨(← code sample).print.toArray⟩
private def reread (source : String) : Option VastitasKernel.LLVM.ExactFlow.Code :=
  VastitasKernel.LLVM.ExactFlow.parse source.toUTF8.data.toList
/-- The reader has no reading at all of the changed text. -/
private def unread (old new : String) : Bool := text.any fun source =>
  let changed := source.replace old new
  changed != source && (reread source).isSome && (reread changed).isNone
/-- The changed text is not that of the checked program. -/
private def foreign (old new : String) : Bool := text.any fun source =>
  let changed := source.replace old new
  changed != source && reread changed != code sample

#eval check "the sample has a value" (agrees sample 9)
#eval check "the text names each step" (text.any fun source =>
  ["@vastitas_result_ok_v1(ptr ", "@vastitas_result_is_ok_v1(ptr ", "@vastitas_result_get_ok_v1(ptr ",
   "@vastitas_result_get_err_v1(ptr ", " ; step.result_ok:Option:Pair<Int> ", " ; step.result_is_ok:Option:Pair<Int> ",
   " ; step.result_get_ok:Option:Pair<Int> ", " ; step.result_get_err:Option:Pair<Int> ",
   "declare ptr @vastitas_result_get_err_v1(ptr, i32)"].all fun part =>
    (source.splitOn part).length > 1)
#eval check "a tag cannot justify a different call" (
  unread "@vastitas_result_get_ok_v1(ptr %" "@vastitas_result_get_err_v1(ptr %" &&
  unread "@vastitas_result_get_err_v1(ptr %" "@vastitas_result_get_ok_v1(ptr %" &&
  unread "@vastitas_result_is_ok_v1(ptr %" "@vastitas_result_ok_v1(ptr %" &&
  unread "@vastitas_result_ok_v1(ptr %" "@vastitas_result_err_v1(ptr %" &&
  unread " ; step.result_get_ok:" " ; step.result_get_err:" &&
  unread " ; step.result_is_ok:" " ; step.result_get_ok:" &&
  unread " ; step.result_ok:" " ; step.result_err:" &&
  unread " ; step.result_get_ok:" " ; step.result_take:" &&
  unread " ; step.result_get_ok:" " ; result_get_ok:")
#eval check "the default of a read follows the kind of the part" (
  unread ", i32 0) ; step.result_get_ok:" ", i32 1) ; step.result_get_ok:" &&
  unread ", i32 1) ; step.result_get_err:" ", i32 0) ; step.result_get_err:" &&
  unread ", i32 0) ; step.result_get_ok:" ") ; step.result_get_ok:")
#eval check "a kind without an object is refused as a part" (
  unread " ; step.result_ok:Option:Pair<Int> " " ; step.result_ok:Bool:Pair<Int> " &&
  unread " ; step.result_get_ok:Option:Pair<Int> " " ; step.result_get_ok:Option:F64<RR> " &&
  unread " ; step.result_get_err:Option:Pair<Int> " " ; step.result_get_err:Result:Pair<Int> " &&
  unread " ; step.result_get_err:Option:Pair<Int> " " ; step.result_get_err:Option ")
#eval check "another kind of a part is another program" (
  foreign " ; step.result_is_ok:Option:Pair<Int> " " ; step.result_is_ok:Option:Pair<Nat> " &&
  foreign " ; step.result_is_ok:Option:Pair<Int> " " ; step.result_is_ok:Int:Pair<Int> ")
#eval check "a missing declaration is refused" (
  unread "declare ptr @vastitas_result_get_err_v1(ptr, i32)\n" "" &&
  unread "declare ptr @vastitas_result_get_err_v1(ptr, i32)" "declare ptr @vastitas_result_get_err_v1(ptr)")

end ResultRegression
