import VastitasKernel.LLVM.Emission
import VastitasKernel.RegressionSupport

set_option autoImplicit false

/-! Real and complex scalars of both widths written directly in Core. Each program
passes the type audit, has one value in Core, in both MidIR phases and in the
model of its LLVM text, and the reader accepts that text. The rejected variants
change one type, literal or instruction (ADR 0003). -/
namespace ScalarFloatRegression
open VastitasKernel (BinaryOp UnaryOp)
open VastitasKernel.BinaryFloat (Format)
open VastitasKernel.Indexed VastitasKernel.Indexed.Core

private def check := VastitasKernel.RegressionSupport.check "scalar float regression"

private def int : Result := ⟨.pure .int, none⟩
private def bool : Result := ⟨.pure .bool, none⟩
private def real (f : Format) : Result := ⟨.pure (.real f), none⟩
private def bin (f : Format) (op : BinaryOp) (left right : Term) : Term := .binary op left right (real f)
private def test (op : BinaryOp) (left right : Term) : Term := .binary op left right bool

private def owner (name : String) : DeclId := ⟨⟨⟨"/floats", "floats", "1"⟩, []⟩, name⟩
private def function (id : Nat) (name : String) (parameters : List Core.Parameter) (type : DataType) (body : Term) : Core.Function :=
  ⟨id, owner name, parameters, type, .scope body, {}⟩
private def program (body : Term) (before : List Core.Function := []) : Module :=
  ⟨⟨[], [], []⟩, before ++ [function before.length "main" [] (.pure .int) body], some before.length⟩

/-- `main` returns 1 where `condition` holds and 0 elsewhere. -/
private def decide (condition : Term) : Module := program (.branch condition (.integer 1) (.integer 0) int)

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

/-! ## Values. The expected bits come from the IEEE 754 formats. -/

private def one : Format → Nat | .binary32 => 0x3f800000 | .binary64 => 0x3ff0000000000000
private def two : Format → Nat | .binary32 => 0x40000000 | .binary64 => 0x4000000000000000
private def three : Format → Nat | .binary32 => 0x40400000 | .binary64 => 0x4008000000000000
private def third : Format → Nat | .binary32 => 0x3eaaaaab | .binary64 => 0x3fd5555555555555
private def minus (f : Format) (bits : Nat) : Nat := bits + 2 ^ (f.width - 1)
private def infinity : Format → Nat | .binary32 => 0x7f800000 | .binary64 => 0x7ff0000000000000
private def nan : Format → Nat | .binary32 => 0x7fc00000 | .binary64 => 0x7ff8000000000000
private def smallest : Nat := 1

private def formats : List Format := [.binary32, .binary64]
/-- `left op right == expected`, with the operands as parameters of a function. -/
private def computes (f : Format) (op : BinaryOp) (left right expected : Nat) : Bool :=
  let body := bin f op (.variable 0 (real f)) (.variable 1 (real f))
  let call := Term.call 0 [.real f left, .real f right] [] (real f)
  agrees (program (.branch (test .eq call (.real f expected)) (.integer 1) (.integer 0) int)
    [function 0 "operate" [⟨0, real f⟩, ⟨1, real f⟩] (.pure (.real f)) body]) 1

#eval check "the four operations round once" (formats.all fun f =>
  computes f .add (one f) (two f) (three f) && computes f .sub (three f) (two f) (one f) &&
  computes f .mul (one f) (three f) (three f) && computes f .div (one f) (three f) (third f))
#eval check "a zero divisor of either sign gives the product" (formats.all fun f =>
  computes f .div (one f) 0 0 && computes f .div (one f) (minus f 0) 0 && computes f .div 0 0 0)
#eval check "an infinity divided by zero is a NaN, which no order holds of" (formats.all fun f =>
  let quotient := bin f .div (.real f (infinity f)) (.real f 0)
  agrees (decide (test .ne quotient quotient)) 1 &&
    [BinaryOp.eq, .lt, .le, .gt, .ge].all fun op => agrees (decide (test op quotient (.real f (one f)))) 0)
#eval check "comparisons order the values and join the zeros" (formats.all fun f =>
  let holds (op : BinaryOp) (x y : Nat) (answer : Int) := agrees (decide (test op (.real f x) (.real f y))) answer
  holds .eq 0 (minus f 0) 1 && holds .ne 0 (minus f 0) 0 && holds .lt (minus f 0) 0 0 && holds .le 0 (minus f 0) 1 &&
  holds .lt (minus f (two f)) (minus f (one f)) 1 && holds .gt (one f) (minus f (infinity f)) 1 &&
  holds .ge (one f) (two f) 0 && holds .lt 0 smallest 1 && holds .eq (nan f) (nan f) 0 && holds .ne (nan f) (nan f) 1)
#eval check "negation changes the sign" (formats.all fun f =>
  agrees (decide (test .eq (.unary .neg (.real f (one f)) (real f)) (.real f (minus f (one f))))) 1)
#eval check "a subnormal result is not flushed" (formats.all fun f =>
  computes f .sub (2 * smallest) smallest smallest && computes f .add smallest smallest (2 * smallest))

/-! ## Types -/

private def refused (condition : Term) : Bool := !typed (decide condition)
private def f64 (bits : Nat) : Term := .real .binary64 bits
private def f32 (bits : Nat) : Term := .real .binary32 bits

#eval check "operands have one width" (
  refused (test .eq (f64 0) (f32 0)) && refused (test .eq (bin .binary64 .add (f64 0) (f32 0)) (f64 0)) &&
  refused (test .eq (bin .binary32 .add (f64 0) (f64 0)) (f32 0)) && !refused (test .eq (f64 0) (f64 0)))
#eval check "an integer is no represented scalar" (
  refused (test .eq (f64 0) (.integer 0)) && refused (test .lt (.natural 0) (f64 0)) &&
  refused (test .eq (bin .binary64 .mul (f64 0) (.integer 2)) (f64 0)))
#eval check "a literal fits its width" (
  refused (test .eq (f32 (2 ^ 32)) (f32 0)) && refused (test .eq (f64 (2 ^ 64)) (f64 0)) &&
  !refused (test .eq (f64 (2 ^ 64 - 1)) (f64 0)))
#eval check "represented scalars have no logic" (
  refused (test .and (f64 0) (f64 0)) && refused (test .eq (.unary .not (f64 0) (real .binary64)) (f64 0)))
#eval check "a pair holds no represented scalar" (!typed (program (.letE 0 (.pair .int (f64 0) (f64 0)) (.integer 0))))

/-! ## Changed LLVM text -/

/-- `(x - y) / (x * y) < 1 + x` on two parameters: every admitted instruction. -/
private def every (f : Format) : Module :=
  let x := Term.variable 0 (real f)
  let y := Term.variable 1 (real f)
  let body := test .lt (bin f .div (bin f .sub x y) (bin f .mul x y)) (bin f .add (.real f (one f)) x)
  program (.branch (.call 0 [.real f (two f), .real f (three f)] [] bool) (.integer 1) (.integer 0) int)
    [function 0 "every" [⟨0, real f⟩, ⟨1, real f⟩] (.pure .bool) body]
#eval check "the sample has a value" (formats.all fun f => agrees (every f) 1)

private def text (f : Format) : Option String := do String.fromUTF8? ⟨(← code (every f)).print.toArray⟩
private def reread (source : String) : Option VastitasKernel.LLVM.ExactFlow.Code :=
  VastitasKernel.LLVM.ExactFlow.parse source.toUTF8.data.toList
/-- The reader has no reading at all of the changed text. -/
private def unread (f : Format) (old new : String) : Bool := (text f).any fun source =>
  let changed := source.replace old new
  changed != source && (reread source).isSome && (reread changed).isNone
/-- The changed text is not that of the checked program. -/
private def foreign (f : Format) (old new : String) : Bool := (text f).any fun source =>
  let changed := source.replace old new
  changed != source && reread changed != code (every f)

private def name : Format → String | .binary32 => "float" | .binary64 => "double"

#eval check "no fast-math flag is read" (formats.all fun f =>
  ["fast", "contract", "nnan", "ninf", "nsz", "arcp", "afn", "reassoc"].all fun flag =>
    [s!"fadd {name f}", s!"fsub {name f}", s!"fmul {name f}", s!"fdiv {name f}", s!"fcmp olt {name f}"].all fun form =>
      let words := form.splitOn " "
      unread f form (" ".intercalate (words.head! :: flag :: words.tail!)))
#eval check "no other floating-point instruction is read" (formats.all fun f =>
  unread f s!"fdiv {name f}" s!"frem {name f}" && unread f "fcmp olt" "fcmp ult" && unread f "fcmp oeq" "fcmp ueq" &&
  unread f s!"= fadd {name f} " s!"= call {name f} @llvm.fma.f64({name f} " &&
  unread f s!"= fadd {name f} " s!"= call {name f} @llvm.experimental.constrained.fadd.f64({name f} " &&
  unread f s!"fadd {name f}" "fadd half")
#eval check "a missing zero test is refused" (formats.all fun f =>
  unread f "fcmp oeq" "fcmp olt" && unread f "select i1 %zero" "select i1 %cmp")

/-- Exchange the two operands of the first `instruction`. -/
private def exchange (instruction source : String) : String :=
  match source.splitOn instruction with
  | before :: rest@(_ :: _) =>
    let after := instruction.intercalate rest
    match after.splitOn "\n" with
    | line :: lines => match line.splitOn ", " with
      | [left, right] => before ++ instruction ++ right ++ ", " ++ left ++ "\n" ++ "\n".intercalate lines
      | _ => source
    | [] => source
  | _ => source
#eval check "exchanged operands are refused" (formats.all fun f => ["fsub", "fdiv", "fcmp olt"].all fun op =>
  (text f).any fun source =>
    let changed := exchange s!"{op} {name f} " source
    changed != source && reread changed != code (every f))
#eval check "a changed literal bit is refused" (formats.all fun f =>
  foreign f s!"{one f}" s!"{one f + 1}" && foreign f s!"{three f}" s!"{three f - 1}")
#eval check "one width does not stand for the other" (
  unread .binary64 "fadd double" "fadd float" && unread .binary32 "fadd float" "fadd double")

/-! ## Explicit conversions and complex components -/

private def complex (f : Format) : Result := ⟨.pure (.complex f), none⟩
private def composed (f : Format) : Module :=
  let x := Term.unary (.scalar f .ofInt) (.integer (-3)) (real f)
  let z := Term.binary (.complex f) (.real f (one f)) x (complex f)
  let y := Term.unary (.scalar f (.component true)) z (real f)
  program (.unary (.scalar f .floor) y int)

#eval check "the imaginary component retains its sign through both conversions" (formats.all fun f =>
  agrees (composed f) (-3))
#eval check "complex construction and projection require exactly the component type" (
  let z := Term.binary (.complex .binary32) (f32 0) (f64 0) (complex .binary32)
  let re := UnaryOp.scalar .binary32 (.component false)
  refused (test .eq (f32 0) (.unary re z (real .binary32))) &&
  refused (test .eq (f32 0) (.unary re (f32 0) (real .binary32))) &&
  refused (test .eq (f32 0) (.unary (.scalar .binary32 .ofInt) (.natural 2) (real .binary32))))
#eval check "annotations cannot justify a different call, component or operand" (formats.all fun f =>
  (code (composed f)).any fun model =>
    (String.fromUTF8? ⟨model.print.toArray⟩).any fun source =>
      let changes := [("@vastitas_floor_", "@vastitas_trunc_"), (", 1 ; scalar.", ", 0 ; scalar."),
        ("_imag_part ", "_real_part "), ("_complex ", "_complex 0,")]
      changes.all fun (a,b) =>
        let changed := source.replace a b
        changed != source && (reread changed).isNone)

end ScalarFloatRegression
