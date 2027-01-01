import VastitasKernel.LLVM.Emission
import VastitasKernel.RegressionSupport

set_option autoImplicit false

/-! IO errors written directly in Core. Each program passes the type audit,
has one value in Core, in both MidIR phases and in the model of its LLVM text,
and the reader accepts that text. The rejected variants change one type or one
call of the printed text (ADR 0003). -/
namespace IOErrorRegression
open VastitasKernel (BinaryOp UnaryOp IOFault IOPart)
open VastitasKernel.Indexed VastitasKernel.Indexed.Core

private def check := VastitasKernel.RegressionSupport.check "IO error regression"

private def int : Result := ⟨.pure .int, none⟩
private def nat : Result := ⟨.pure .nat, none⟩
private def bool : Result := ⟨.pure .bool, none⟩
private def error : Result := ⟨.pure .ioError, none⟩
private def of (type : PureType) : Result := ⟨.pure type, none⟩

/-- A value of the type of a part, with the number `n`. -/
private def partTerm : IOPart → Int → Term
  | .invalidUtf8, n => .unary (.encode .utf8Error) (.natural n.toNat) (of (.code .utf8Error))
  | .readFault, n | .writeFault, n => .natural n.toNat
  | .os, n => .unary (.literal .i32 n) .unit (of (.fixed .i32))
  | .kind, n => .unary (.encode .errorKind) (.natural n.toNat) (of (.code .errorKind))
/-- The number of a value of the type of a part, as an `Int`. -/
private def partNumber : IOPart → Term → Term
  | .invalidUtf8, value => .natToInt (.unary (.decode .utf8Error) value nat)
  | .readFault, value | .writeFault, value => .natToInt value
  | .os, value => .unary (.widen .i32) value int
  | .kind, value => .natToInt (.unary (.decode .errorKind) value nat)

/-- The error of a constructor without a part. -/
private def plain (tag : IOFault) : Term := .unary (.fault tag) .unit error
/-- The error of the constructor of a part, with the number `n` as that part. -/
private def withPart (part : IOPart) (n : Int) : Term := .unary (.fault part.fault) (partTerm part n) error
/-- An error of each constructor. -/
private def sampleOf (tag : IOFault) : Term :=
  match tag.part? with
  | some part => withPart part 9
  | none => plain tag
/-- The number of the constructor, as an `Int`. -/
private def tagOf (value : Term) : Term := .natToInt (.unary .faultTag value nat)
/-- The number of a part, as an `Int`. -/
private def read (part : IOPart) (value : Term) : Term :=
  partNumber part (.unary (.faultPart part) value (of part.type))

private def owner (name : String) : DeclId := ⟨⟨⟨"/faults", "faults", "1"⟩, []⟩, name⟩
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

#eval check "the constructors have the names and the tags of the runtime, in its order" (
  -- The list itself: a changed order changes the tag of a name.
  IOFault.all.map (fun tag => (tag.label, tag.key, tag.tag)) ==
    [("UnexpectedEOF", "unexpected_eof", 0), ("InvalidUTF8", "invalid_utf8", 1),
     ("InvalidInteger", "invalid_integer", 2), ("OutOfRange", "out_of_range", 3), ("ReadFault", "read_fault", 4),
     ("WriteFault", "write_fault", 5), ("Os", "os", 6), ("Kind", "kind", 7)] &&
  IOFault.all.map (·.part?.isSome) == [false, true, false, false, true, true, true, true] &&
  IOPart.all.map (·.fault.label) == ["InvalidUTF8", "ReadFault", "WriteFault", "Os", "Kind"] &&
  IOPart.all.map (·.type) == [.code .utf8Error, .nat, .nat, .fixed .i32, .code .errorKind] &&
  (IOFault.all.all fun tag => IOFault.ofLabel? tag.label == some tag) &&
  IOFault.ofLabel? "Nope" == none && IOFault.ofLabel? "" == none && IOFault.ofLabel? "os" == none &&
  IOFault.ofLabel? "UnexpectedEof" == none)
#eval check "an error has the tag of its constructor" (
  IOFault.all.all fun tag => agrees (program (tagOf (sampleOf tag))) tag.tag)
#eval check "an error holds its part" (
  IOPart.all.all fun part => [0, 1, 38, 1000, 2147483647].all fun n =>
    agrees (program (read part (withPart part n))) n)
#eval check "the part of a number is no 32-bit word, and the code of the system has a sign" (
  agrees (program (read .readFault (withPart .readFault (2 ^ 64 + 3)))) (2 ^ 64 + 3) &&
  agrees (program (read .writeFault (withPart .writeFault (2 ^ 64 + 3)))) (2 ^ 64 + 3) &&
  agrees (program (read .os (withPart .os (-2147483648)))) (-2147483648) &&
  agrees (program (read .os (withPart .os (-7)))) (-7))
#eval check "the read of a part of another constructor is the default of its type" (
  IOPart.all.all fun part => IOFault.all.all fun tag =>
    tag == part.fault || agrees (program (read part (sampleOf tag))) 0)
#eval check "a function takes and returns an error" (
  -- `other(a, b)`: `b` where the two have different constructors, else the error of the system with the code 7.
  let a := Term.variable 0 error
  let b := Term.variable 1 error
  let other := function 0 "other" [⟨0, error⟩, ⟨1, error⟩] (.pure .ioError)
    (.branch (.binary .eq (.unary .faultTag a nat) (.unary .faultTag b nat) bool) (withPart .os 7) b error)
  agrees (program (tagOf (.call 0 [plain .outOfRange, withPart .readFault 4] [] error)) [other]) 4 &&
  agrees (program (read .readFault (.call 0 [plain .outOfRange, withPart .readFault 4] [] error)) [other]) 4 &&
  agrees (program (read .os (.call 0 [plain .outOfRange, plain .outOfRange] [] error)) [other]) 7 &&
  agrees (program (tagOf (.call 0 [withPart .kind 2, withPart .kind 3] [] error)) [other]) 6)
#eval check "an option holds an error" (
  let option := of (.option .ioError)
  let payload (value : Term) : Term := .unary (.payload .ioError) value error
  agrees (program (read .writeFault (payload (.unary .present (withPart .writeFault 30) option)))) 30 &&
  agrees (program (tagOf (payload (.unary .present (plain .invalidInteger) option)))) 2 &&
  -- The payload of an option without a value is the first constructor.
  agrees (program (tagOf (payload (.unary (.absent .ioError) .unit option)))) 0)
#eval check "a result holds an error as its value and as its error" (
  let good := Term.unary (.success .int) (withPart .os 12) (of (.result .ioError .int))
  let bad := Term.unary (.failure .int) (withPart .kind 21) (of (.result .int .ioError))
  agrees (program (read .os (.unary (.successValue .ioError .int) good error))) 12 &&
  agrees (program (read .kind (.unary (.failureValue .int .ioError) bad error))) 21 &&
  agrees (program (tagOf (.unary (.failureValue .int .ioError) bad error))) 7 &&
  -- The part that a result does not hold is the first constructor.
  agrees (program (tagOf (.unary (.failureValue .int .ioError)
    (.unary (.success .ioError) (.integer 1) (of (.result .int .ioError))) error))) 0)

/-! ## Types -/

private def refused (body : Term) : Bool := !typed (program body)

#eval check "a constructor has exactly the operand of its part" (
  (IOFault.all.all fun tag => !refused (tagOf (sampleOf tag))) &&
  refused (tagOf (.unary (.fault .os) (.integer 1) error)) &&
  refused (tagOf (.unary (.fault .os) (.natural 1) error)) &&
  refused (tagOf (.unary (.fault .os) .unit error)) &&
  refused (tagOf (.unary (.fault .readFault) (.integer 1) error)) &&
  refused (tagOf (.unary (.fault .writeFault) (partTerm .os 1) error)) &&
  refused (tagOf (.unary (.fault .kind) (.natural 1) error)) &&
  refused (tagOf (.unary (.fault .kind) (partTerm .invalidUtf8 1) error)) &&
  refused (tagOf (.unary (.fault .invalidUtf8) (partTerm .kind 1) error)) &&
  refused (tagOf (.unary (.fault .unexpectedEof) (.natural 1) error)) &&
  refused (tagOf (.unary (.fault .outOfRange) (plain .outOfRange) error)) &&
  refused (.natToInt (.unary (.fault .outOfRange) .unit nat)) &&
  refused (.unary (.fault .outOfRange) .unit int))
#eval check "the tag and a part are read from an error alone, at the type of the part" (
  refused (tagOf (.natural 1)) &&
  refused (tagOf (partTerm .kind 1)) &&
  refused (.unary .faultTag (plain .outOfRange) int) &&
  refused (.natToInt (.unary (.faultPart .readFault) (.natural 1) nat)) &&
  refused (.unary (.faultPart .readFault) (withPart .readFault 1) int) &&
  refused (.natToInt (.unary (.faultPart .os) (withPart .os 1) nat)) &&
  refused (.unary (.faultPart .os) (withPart .os 1) int) &&
  refused (.natToInt (.unary (.faultPart .kind) (withPart .kind 1) nat)) &&
  refused (.natToInt (.unary (.decode .utf8Error) (.unary (.faultPart .kind) (withPart .kind 1) (of (.code .utf8Error))) nat)))
#eval check "an error has no comparison, no arithmetic and no conversion of its own" (
  [BinaryOp.eq, .ne, .lt, .le, .gt, .ge, .and, .or].all (fun op =>
    refused (.branch (.binary op (plain .outOfRange) (plain .outOfRange) bool) (.integer 1) (.integer 0) int) &&
    refused (.branch (.binary op (plain .outOfRange) (.natural 3) bool) (.integer 1) (.integer 0) int)) &&
  ([BinaryOp.add, .sub, .mul, .div].all fun op =>
    refused (tagOf (.binary op (plain .outOfRange) (plain .outOfRange) error)) &&
    refused (.natToInt (.binary op (plain .outOfRange) (.natural 2) nat))) &&
  refused (.natToInt (plain .outOfRange)) &&
  refused (.unary .neg (plain .outOfRange) int) &&
  refused (.unary (.widen .i32) (withPart .os 1) int))

/-! ## Text -/

#eval check "a step on an error is no total instruction of a straight function" (
  (IOFault.all.all fun tag => !VastitasKernel.MidIR.StraightLine.total (.exactOp (.fault tag))) &&
  !VastitasKernel.MidIR.StraightLine.total (.exactOp .faultTag) &&
  (IOPart.all.all fun part => !VastitasKernel.MidIR.StraightLine.total (.exactOp (.faultPart part))) &&
  VastitasKernel.MidIR.StraightLine.total (.exactOp .natToInt) &&
  !VastitasKernel.MidIR.StraightLine.simple (tagOf (.variable 0 error)) &&
  !VastitasKernel.MidIR.StraightLine.simple (tagOf (plain .outOfRange)) &&
  VastitasKernel.MidIR.StraightLine.simple (.natToInt (.variable 0 nat)))

/-- The code of the system of one error and the tag of another: 9 + 3. -/
private def sample : Module :=
  program (.binary .add (read .os (withPart .os 9)) (tagOf (plain .outOfRange)) int)
private def text : Option String := do String.fromUTF8? ⟨(← code sample).print.toArray⟩
private def reread (source : String) : Option VastitasKernel.LLVM.ExactFlow.Code :=
  VastitasKernel.LLVM.ExactFlow.parse source.toUTF8.data.toList
/-- The reader has no reading at all of the changed text. -/
private def unread (old new : String) : Bool := text.any fun source =>
  let changed := source.replace old new
  changed != source && (reread source).isSome && (reread changed).isNone
/-- The reader reads the changed text, as another program than the checked
one. -/
private def foreign (old new : String) : Bool := text.any fun source =>
  let changed := source.replace old new
  changed != source && (reread changed).isSome && reread changed != code sample

#eval check "the sample has a value" (agrees sample 12)
#eval check "the text calls one function of the runtime for each step" (text.any fun source =>
  ["declare ptr @vastitas_fault_os_v1(ptr)", "declare ptr @vastitas_fault_out_of_range_v1()",
   "declare ptr @vastitas_fault_tag_v1(ptr)", "declare ptr @vastitas_fault_get_os_v1(ptr)",
   " = call ptr @vastitas_fault_os_v1(ptr %", " = call ptr @vastitas_fault_out_of_range_v1()",
   " = call ptr @vastitas_fault_tag_v1(ptr %", " = call ptr @vastitas_fault_get_os_v1(ptr %"].all fun part =>
    (source.splitOn part).length > 1)
#eval check "every step has its own function" (
  let names := (IOFault.all.map fun tag => (VastitasKernel.MidIR.ExactOp.fault tag).name) ++
    [VastitasKernel.MidIR.ExactOp.faultTag.name] ++
    IOPart.all.map fun part => (VastitasKernel.MidIR.ExactOp.faultPart part).name
  names == ["fault_unexpected_eof", "fault_invalid_utf8", "fault_invalid_integer", "fault_out_of_range",
    "fault_read_fault", "fault_write_fault", "fault_os", "fault_kind", "fault_tag", "fault_get_invalid_utf8",
    "fault_get_read_fault", "fault_get_write_fault", "fault_get_os", "fault_get_kind"])
#eval check "another constructor without a part is another program" (
  foreign "@vastitas_fault_out_of_range_v1" "@vastitas_fault_invalid_integer_v1" &&
  foreign "@vastitas_fault_out_of_range_v1" "@vastitas_fault_unexpected_eof_v1")
#eval check "a step on another part, or one that gives another kind of value, is refused" (
  unread "@vastitas_fault_get_os_v1(ptr %" "@vastitas_fault_tag_v1(ptr %" &&
  unread "@vastitas_fault_tag_v1(ptr %" "@vastitas_fault_get_os_v1(ptr %" &&
  unread "@vastitas_fault_os_v1" "@vastitas_fault_read_fault_v1" &&
  unread "@vastitas_fault_get_os_v1" "@vastitas_fault_get_kind_v1")
#eval check "a call with a name that the runtime does not have is refused" (
  unread "@vastitas_fault_os_v1" "@vastitas_fault_oz_v1" &&
  unread "@vastitas_fault_get_os_v1" "@vastitas_fault_get_out_of_range_v1" &&
  unread "@vastitas_fault_tag_v1" "@vastitas_fault_tags_v1")
#eval check "a missing or changed declaration is refused" (
  unread "declare ptr @vastitas_fault_get_os_v1(ptr)\n" "" &&
  unread "declare ptr @vastitas_fault_out_of_range_v1()\n" "" &&
  unread "declare ptr @vastitas_fault_out_of_range_v1()" "declare ptr @vastitas_fault_out_of_range_v1(ptr)" &&
  unread "declare ptr @vastitas_fault_os_v1(ptr)" "declare ptr @vastitas_fault_os_v1()" &&
  unread "declare ptr @vastitas_fault_tag_v1(ptr)" "declare i32 @vastitas_fault_tag_v1(ptr)")

end IOErrorRegression
