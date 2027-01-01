import VastitasKernel.LLVM.Emission
import VastitasKernel.RegressionSupport

set_option autoImplicit false

/-! Options written directly in Core. Each program passes the type audit, has
one value in Core, in both MidIR phases and in the model of its LLVM text, and
the reader accepts that text. The rejected variants change one type or one
part of a printed step (ADR 0003). -/
namespace OptionRegression
open VastitasKernel (BinaryOp UnaryOp)
open VastitasKernel.Indexed VastitasKernel.Indexed.Core

private def check := VastitasKernel.RegressionSupport.check "option regression"

private def int : Result := ⟨.pure .int, none⟩
private def nat : Result := ⟨.pure .nat, none⟩
private def bool : Result := ⟨.pure .bool, none⟩
private def option (payload : PureType) : Result := ⟨.pure (.option payload), none⟩

private def absent (payload : PureType) : Term := .unary (.absent payload) .unit (option payload)
private def present (payload : PureType) (value : Term) : Term := .unary .present value (option payload)
private def held (value : Term) : Term := .unary .isPresent value bool
private def read (payload : PureType) (value : Term) : Term := .unary (.payload payload) value ⟨.pure payload, none⟩

private def owner (name : String) : DeclId := ⟨⟨⟨"/options", "options", "1"⟩, []⟩, name⟩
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

/-- `unwrap(o, d)`: the payload of `o`, or `d` for an option without one. -/
private def unwrap : Core.Function :=
  let o := Term.variable 0 (option .int)
  function 0 "unwrap" [⟨0, option .int⟩, ⟨1, int⟩] (.pure .int)
    (.branch (held o) (read .int o) (.variable 1 int) int)
private def unwrapped (o d : Term) : Module := program (.call 0 [o, d] [] int) [unwrap]

#eval check "an option with a value holds that value" (
  agrees (unwrapped (present .int (.integer 7)) (.integer 3)) 7 &&
  agrees (unwrapped (present .int (.integer (-5))) (.integer 3)) (-5))
#eval check "an option without a value holds none" (agrees (unwrapped (absent .int) (.integer 3)) 3)
#eval check "the payload of an option without a value is the default of its type" (
  agrees (program (read .int (absent .int))) 0 &&
  agrees (program (.natToInt (read .nat (absent .nat)))) 0 &&
  agrees (program (.project .int false (read (.pair .int) (absent (.pair .int))))) 0)

/-- `depth(o)`: 0 without a value, 1 with an option without a value, the payload elsewhere. -/
private def depth : Core.Function :=
  let o := Term.variable 0 (option (.option .int))
  let inner := read (.option .int) o
  function 0 "depth" [⟨0, option (.option .int)⟩] (.pure .int)
    (.branch (held o) (.branch (held inner) (read .int inner) (.integer 1) int) (.integer 0) int)
private def deep (o : Term) : Module := program (.call 0 [o] [] int) [depth]

#eval check "an option of an option keeps both levels" (
  agrees (deep (absent (.option .int))) 0 &&
  agrees (deep (present (.option .int) (absent .int))) 1 &&
  agrees (deep (present (.option .int) (present .int (.integer 9)))) 9)
#eval check "an option holds a pair" (
  let p := Term.pair .int (.integer 30) (.integer 5)
  agrees (program (.project .int true (read (.pair .int) (present (.pair .int) p)))) 30 &&
  agrees (program (.project .int false (read (.pair .int) (present (.pair .int) p)))) 5)

/-! ## Types -/

private def refused (body : Term) : Bool := !typed (program body)

#eval check "a payload has an object of the exact runtime" (
  [PureType.bool, .unit, .real .binary64, .complex .binary32].all fun payload =>
    (lower (program (.branch (held (absent payload)) (.integer 1) (.integer 0) int))).isNone ||
    (code (program (.branch (held (absent payload)) (.integer 1) (.integer 0) int))).isNone)
#eval check "a step on an option has exactly its payload type" (
  refused (read .int (present .nat (.natural 1))) &&
  refused (read .int (.integer 1)) &&
  refused (.branch (held (.integer 1)) (.integer 1) (.integer 0) int) &&
  refused (read .int (.unary .present (.natural 1) (option .int))) &&
  refused (read .int (.unary (.absent .nat) .unit (option .int))) &&
  refused (read .int (.unary (.absent .int) (.integer 0) (option .int))))

/-! ## Text -/

private def sample : Module := deep (present (.option .int) (present .int (.integer 9)))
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
  ["@vastitas_option_some_v1(ptr ", "@vastitas_option_is_some_v1(ptr ", "@vastitas_option_get_v1(ptr ",
   " ; step.option_some:Int ", " ; step.option_some:Option ", " ; step.option_get:Option ",
   " ; step.option_get:Int ", "declare ptr @vastitas_option_get_v1(ptr, i32)"].all fun part =>
    (source.splitOn part).length > 1)
#eval check "a tag cannot justify a different call" (
  unread "@vastitas_option_get_v1(ptr %" "@vastitas_option_some_v1(ptr %" &&
  unread "@vastitas_option_is_some_v1(ptr %" "@vastitas_option_get_v1(ptr %" &&
  unread " ; step.option_get:" " ; step.option_some:" &&
  unread " ; step.option_is_some:" " ; step.option_get:" &&
  unread " ; step.option_get:" " ; step.option_take:" &&
  unread " ; step.option_get:" " ; option_get:")
#eval check "the default of a read follows the payload kind" (
  unread ", i32 0) ; step.option_get:" ", i32 1) ; step.option_get:" &&
  unread ", i32 0) ; step.option_get:" ") ; step.option_get:")
#eval check "a payload kind without an object is refused" (
  unread " ; step.option_some:Int " " ; step.option_some:Bool " &&
  unread " ; step.option_get:Int " " ; step.option_get:F64<RR> " &&
  unread " ; step.option_get:Int " " ; step.option_get:Unit ")
#eval check "another payload kind is another program" (
  foreign " ; step.option_get:Int " " ; step.option_get:Nat " &&
  foreign " ; step.option_some:Int " " ; step.option_some:Nat ")
#eval check "a missing declaration is refused" (
  unread "declare ptr @vastitas_option_get_v1(ptr, i32)\n" "" &&
  unread "declare ptr @vastitas_option_get_v1(ptr, i32)" "declare ptr @vastitas_option_get_v1(ptr)")

end OptionRegression
