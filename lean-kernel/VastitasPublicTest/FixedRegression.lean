import VastitasKernel.LLVM.Emission
import VastitasKernel.RegressionSupport

set_option autoImplicit false

/-! Integers of a fixed width written directly in Core. Each program passes
the type audit, has one value in Core, in both MidIR phases and in the model
of its LLVM text, and the reader accepts that text. The rejected variants
change one type or one value (ADR 0003). -/
namespace FixedRegression
open VastitasKernel (BinaryOp UnaryOp FixedInt)
open VastitasKernel.Indexed VastitasKernel.Indexed.Core

private def check := VastitasKernel.RegressionSupport.check "fixed-width regression"

private def int : Result := ⟨.pure .int, none⟩
private def nat : Result := ⟨.pure .nat, none⟩
private def bool : Result := ⟨.pure .bool, none⟩
private def fixed (kind : FixedInt) : Result := ⟨.pure (.fixed kind), none⟩
private def option (payload : PureType) : Result := ⟨.pure (.option payload), none⟩

/-- The literal of a type, on the unit operand. -/
private def literal (kind : FixedInt) (value : Int) : Term := .unary (.literal kind value) .unit (fixed kind)
/-- `int(x)` of a value of a type. -/
private def widen (kind : FixedInt) (value : Term) : Term := .unary (.widen kind) value int
private def compare (op : BinaryOp) (left right : Term) : Term := .binary op left right bool
/-- 1 where the condition holds and 0 where it does not. -/
private def holds (condition : Term) : Term := .branch condition (.integer 1) (.integer 0) int

private def owner (name : String) : DeclId := ⟨⟨⟨"/fixed", "fixed", "1"⟩, []⟩, name⟩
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

#eval check "a literal has its value at both ends of each range" (
  FixedInt.all.all fun kind =>
    agrees (program (widen kind (literal kind kind.least))) kind.least &&
    agrees (program (widen kind (literal kind kind.greatest))) kind.greatest &&
    agrees (program (widen kind (literal kind 7))) 7)
#eval check "the ranges are those of the widths" (
  FixedInt.i64.least == -(2 ^ 63) && FixedInt.i64.greatest == 2 ^ 63 - 1 &&
  FixedInt.i32.least == -(2 ^ 31) && FixedInt.i32.greatest == 2 ^ 31 - 1 &&
  FixedInt.u8.least == 0 && FixedInt.u8.greatest == 2 ^ 8 - 1 &&
  FixedInt.usize.least == 0 && FixedInt.usize.greatest == 2 ^ 64 - 1 &&
  FixedInt.u64.least == 0 && FixedInt.u64.greatest == 2 ^ 64 - 1)
#eval check "two values of one type compare as integers" (
  FixedInt.all.all fun kind =>
    let pairs : List (Int × Int) := [(kind.least, kind.greatest), (kind.greatest, kind.least), (5, 5), (3, 100)]
    pairs.all fun (a, b) =>
      let term (op : BinaryOp) := holds (compare op (literal kind a) (literal kind b))
      let bit (answer : Bool) : Int := if answer then 1 else 0
      agrees (program (term .eq)) (bit (a == b)) && agrees (program (term .ne)) (bit (a != b)) &&
      agrees (program (term .lt)) (bit (a < b)) && agrees (program (term .le)) (bit (a ≤ b)) &&
      agrees (program (term .gt)) (bit (a > b)) && agrees (program (term .ge)) (bit (a ≥ b)))
#eval check "a function takes and returns a value of a type" (
  FixedInt.all.all fun kind =>
    -- `larger(a, b)`: the larger of two values.
    let a := Term.variable 0 (fixed kind)
    let b := Term.variable 1 (fixed kind)
    let larger := function 0 "larger" [⟨0, fixed kind⟩, ⟨1, fixed kind⟩] (.pure (.fixed kind))
      (.branch (compare .lt a b) b a (fixed kind))
    agrees (program (widen kind (.call 0 [literal kind 9, literal kind 40] [] (fixed kind))) [larger]) 40 &&
    agrees (program (widen kind (.call 0 [literal kind kind.greatest, literal kind kind.least] [] (fixed kind)))
      [larger]) kind.greatest)
#eval check "an option holds a value of a type" (
  FixedInt.all.all fun kind =>
    let read (value : Term) : Term := .unary (.payload (.fixed kind)) value (fixed kind)
    agrees (program (widen kind (read (.unary .present (literal kind 90) (option (.fixed kind)))))) 90 &&
    -- The payload of an option without a value is zero.
    agrees (program (widen kind (read (.unary (.absent (.fixed kind)) .unit (option (.fixed kind)))))) 0)

/-! ## Types -/

private def refused (body : Term) : Bool := !typed (program body)

#eval check "a literal stays in the range of its type" (
  FixedInt.all.all fun kind =>
    refused (widen kind (literal kind (kind.least - 1))) &&
    refused (widen kind (literal kind (kind.greatest + 1))) &&
    !refused (widen kind (literal kind kind.least)) && !refused (widen kind (literal kind kind.greatest)))
#eval check "a literal has the unit operand and its own type" (
  refused (widen .i64 (.unary (.literal .i64 1) (.integer 1) (fixed .i64))) &&
  refused (widen .i64 (.unary (.literal .i64 1) (.natural 1) (fixed .i64))) &&
  refused (widen .i32 (.unary (.literal .i64 1) .unit (fixed .i32))) &&
  refused (.unary (.literal .i64 1) .unit int) &&
  refused (.natToInt (.unary (.literal .u8 1) .unit nat)))
#eval check "the conversion reads a value of its type alone" (
  refused (widen .i64 (.integer 1)) &&
  refused (widen .u8 (.natural 1)) &&
  refused (widen .i32 (literal .i64 1)) &&
  refused (widen .u64 (literal .usize 1)) &&
  refused (.natToInt (.unary (.widen .u8) (literal .u8 1) nat)) &&
  refused (.natToInt (literal .u8 1)) &&
  refused (.unary .neg (literal .i64 1) int))
#eval check "a comparison takes two values of one type" (
  refused (holds (compare .eq (literal .i64 1) (.integer 1))) &&
  refused (holds (compare .lt (.natural 1) (literal .u8 1))) &&
  refused (holds (compare .le (literal .i64 1) (literal .i32 1))) &&
  refused (holds (compare .ne (literal .usize 1) (literal .u64 1))) &&
  refused (holds (compare .and (literal .u8 1) (literal .u8 1))))
#eval check "a type of a fixed width has no arithmetic" (
  [BinaryOp.add, .sub, .mul, .div].all fun op =>
    FixedInt.all.all fun kind =>
      refused (widen kind (.binary op (literal kind 6) (literal kind 2) (fixed kind))) &&
      refused (.binary op (literal kind 6) (literal kind 2) int) &&
      refused (.binary op (literal kind 6) (.integer 2) int))

/-! ## Text -/

#eval check "a function with the conversion is not straight: the validator of straight functions has no case for it" (
  let x : Term := .variable 0 (fixed .u8)
  !VastitasKernel.MidIR.StraightLine.simple (widen .u8 x) &&
    !VastitasKernel.MidIR.StraightLine.simple (widen .i64 (.variable 0 (fixed .i64))) &&
    !VastitasKernel.MidIR.StraightLine.simple (literal .u8 7) &&
    VastitasKernel.MidIR.StraightLine.simple (.natToInt (.variable 0 nat)))

private def signed : Module := program (widen .i64 (literal .i64 (-5)))
private def unsigned : Module := program (widen .u8 (literal .u8 200))
private def text (m : Module) : Option String := do String.fromUTF8? ⟨(← code m).print.toArray⟩

#eval check "the samples have a value" (agrees signed (-5) && agrees unsigned 200)
#eval check "a value with a sign is an `Int` and needs no conversion" (
  (text signed).any fun source => (source.splitOn "nat_to_int").length == 1 && (source.splitOn "call ptr").length == 1)
#eval check "a value without a sign is a `Nat` and has the conversion of a `Nat`" (
  (text unsigned).any fun source =>
    ["declare ptr @vastitas_nat_decimal_v1(ptr)", "declare ptr @vastitas_nat_to_int_v1(ptr)",
     " = call ptr @vastitas_nat_decimal_v1(ptr @", " = call ptr @vastitas_nat_to_int_v1(ptr %"].all fun part =>
      (source.splitOn part).length > 1)

end FixedRegression
