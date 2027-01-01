import VastitasKernel.LLVM.Emission
import VastitasKernel.RegressionSupport

set_option autoImplicit false

/-! Error types of one number written directly in Core. Each program passes
the type audit, has one value in Core, in both MidIR phases and in the model
of its LLVM text, and the reader accepts that text. The rejected variants
change one type or one value (ADR 0003). -/
namespace ErrorCodeRegression
open VastitasKernel (BinaryOp UnaryOp ErrorCode)
open VastitasKernel.Indexed VastitasKernel.Indexed.Core

private def check := VastitasKernel.RegressionSupport.check "error type regression"

private def int : Result := ⟨.pure .int, none⟩
private def nat : Result := ⟨.pure .nat, none⟩
private def bool : Result := ⟨.pure .bool, none⟩
private def error (kind : ErrorCode) : Result := ⟨.pure (.code kind), none⟩
private def option (payload : PureType) : Result := ⟨.pure (.option payload), none⟩
private def result (value failure : PureType) : Result := ⟨.pure (.result value failure), none⟩

/-- The value of a type with the number `n`. -/
private def encode (kind : ErrorCode) (n : Nat) : Term := .unary (.encode kind) (.natural n) (error kind)
/-- The number of a value of a type, as a `Nat`. -/
private def decode (kind : ErrorCode) (value : Term) : Term := .unary (.decode kind) value nat
/-- The number of a value of a type, as an `Int`. -/
private def number (kind : ErrorCode) (value : Term) : Term := .natToInt (decode kind value)
private def compare (op : BinaryOp) (left right : Term) : Term := .binary op left right bool
/-- 1 where the condition holds and 0 where it does not. -/
private def holds (condition : Term) : Term := .branch condition (.integer 1) (.integer 0) int

private def owner (name : String) : DeclId := ⟨⟨⟨"/errors", "errors", "1"⟩, []⟩, name⟩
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

private def numbers : List Nat := [0, 1, 38, 39, 1000, 2 ^ 64]

#eval check "a value has its number" (
  ErrorCode.all.all fun kind => numbers.all fun n => agrees (program (number kind (encode kind n))) n)
#eval check "the kinds of an IO error have the tags of the runtime, in its order" (
  -- The list itself: a changed order changes the tag of a name.
  ErrorCode.kindNames ==
    ["NotFound", "PermissionDenied", "ConnectionRefused", "ConnectionReset", "HostUnreachable",
     "NetworkUnreachable", "ConnectionAborted", "NotConnected", "AddrInUse", "AddrNotAvailable", "NetworkDown",
     "BrokenPipe", "AlreadyExists", "WouldBlock", "NotADirectory", "IsADirectory", "DirectoryNotEmpty",
     "ReadOnlyFilesystem", "StaleNetworkFileHandle", "InvalidInput", "InvalidData", "TimedOut", "WriteZero",
     "StorageFull", "NotSeekable", "QuotaExceeded", "FileTooLarge", "ResourceBusy", "ExecutableFileBusy",
     "Deadlock", "CrossesDevices", "TooManyLinks", "InvalidFilename", "ArgumentListTooLong", "Interrupted",
     "Unsupported", "UnexpectedEof", "OutOfMemory", "Other"] &&
  ErrorCode.kindNames.length == 39 && ErrorCode.kindNames.eraseDups.length == 39 &&
  ErrorCode.kindTag? "NotFound" == some 0 && ErrorCode.kindTag? "PermissionDenied" == some 1 &&
  ErrorCode.kindTag? "Other" == some 38 &&
  (ErrorCode.kindNames.zipIdx.all fun (name, tag) => ErrorCode.kindTag? name == some tag) &&
  ErrorCode.kindTag? "Nope" == none && ErrorCode.kindTag? "" == none && ErrorCode.kindTag? "notfound" == none)
#eval check "the two types have their names" (
  ErrorCode.all == [.errorKind, .utf8Error] &&
  ErrorCode.ofLabel? "ErrorKind" == some .errorKind && ErrorCode.ofLabel? "UTF8Error" == some .utf8Error &&
  ErrorCode.ofLabel? "IOError" == none && ErrorCode.ofLabel? "Nat" == none)
#eval check "two values of one type are equal where their numbers are" (
  ErrorCode.all.all fun kind =>
    let pairs : List (Nat × Nat) := [(0, 0), (0, 38), (38, 0), (5, 5), (2 ^ 64, 2 ^ 64), (2 ^ 64, 2 ^ 64 + 1)]
    pairs.all fun (a, b) =>
      let term (op : BinaryOp) := holds (compare op (decode kind (encode kind a)) (decode kind (encode kind b)))
      let bit (answer : Bool) : Int := if answer then 1 else 0
      agrees (program (term .eq)) (bit (a == b)) && agrees (program (term .ne)) (bit (a != b)))
#eval check "a function takes and returns a value of a type" (
  ErrorCode.all.all fun kind =>
    -- `other(a, b)`: `b` where the two differ, else the value of 7.
    let a := Term.variable 0 (error kind)
    let b := Term.variable 1 (error kind)
    let other := function 0 "other" [⟨0, error kind⟩, ⟨1, error kind⟩] (.pure (.code kind))
      (.branch (compare .eq (decode kind a) (decode kind b)) (encode kind 7) b (error kind))
    agrees (program (number kind (.call 0 [encode kind 9, encode kind 40] [] (error kind))) [other]) 40 &&
    agrees (program (number kind (.call 0 [encode kind 9, encode kind 9] [] (error kind))) [other]) 7)
#eval check "an option holds a value of a type" (
  ErrorCode.all.all fun kind =>
    let read (value : Term) : Term := .unary (.payload (.code kind)) value (error kind)
    agrees (program (number kind (read (.unary .present (encode kind 30) (option (.code kind)))))) 30 &&
    -- The payload of an option without a value is the value of zero.
    agrees (program (number kind (read (.unary (.absent (.code kind)) .unit (option (.code kind)))))) 0)
#eval check "a result holds a value of a type as its value and as its error" (
  ErrorCode.all.all fun kind =>
    let pure := PureType.code kind
    let good := Term.unary (.success .int) (encode kind 12) (result pure .int)
    let bad := Term.unary (.failure .int) (encode kind 21) (result .int pure)
    agrees (program (number kind (.unary (.successValue pure .int) good (error kind)))) 12 &&
    agrees (program (number kind (.unary (.failureValue .int pure) bad (error kind)))) 21)

/-! ## Types -/

private def refused (body : Term) : Bool := !typed (program body)

#eval check "the value of a type is made from a `Nat` alone and has its own type" (
  ErrorCode.all.all fun kind =>
    !refused (number kind (encode kind 1)) &&
    refused (number kind (.unary (.encode kind) (.integer 1) (error kind))) &&
    refused (number kind (.unary (.encode kind) .unit (error kind))) &&
    refused (number kind (.unary (.encode kind) (.boolean true) (error kind))) &&
    refused (.natToInt (.unary (.encode kind) (.natural 1) nat)) &&
    refused (.unary (.encode kind) (.natural 1) int))
#eval check "a value of one type is no value of the other" (
  refused (number .utf8Error (encode .errorKind 1)) &&
  refused (number .errorKind (encode .utf8Error 1)) &&
  refused (number .errorKind (.unary (.encode .utf8Error) (.natural 1) (error .errorKind))))
#eval check "the number is read from a value of its type alone" (
  ErrorCode.all.all fun kind =>
    refused (number kind (.natural 1)) &&
    refused (number kind (.integer 1)) &&
    refused (.unary (.decode kind) (encode kind 1) int) &&
    refused (.natToInt (encode kind 1)) &&
    refused (.unary .neg (encode kind 1) int))
#eval check "a type has no comparison and no arithmetic of its own" (
  ErrorCode.all.all fun kind =>
    [BinaryOp.eq, .ne, .lt, .le, .gt, .ge, .and, .or].all (fun op =>
      refused (holds (compare op (encode kind 1) (encode kind 1))) &&
      refused (holds (compare op (encode kind 1) (.natural 1))) &&
      refused (holds (compare op (.natural 1) (encode kind 1)))) &&
    [BinaryOp.add, .sub, .mul, .div].all fun op =>
      refused (number kind (.binary op (encode kind 6) (encode kind 2) (error kind))) &&
      refused (.natToInt (.binary op (encode kind 6) (encode kind 2) nat)) &&
      refused (.natToInt (.binary op (encode kind 6) (.natural 2) nat)))

/-! ## Text -/

#eval check "a function with a step of a type is not straight: the validator of straight functions has no case for it" (
  ErrorCode.all.all fun kind =>
    !VastitasKernel.MidIR.StraightLine.simple (decode kind (.variable 0 (error kind))) &&
    !VastitasKernel.MidIR.StraightLine.simple (encode kind 7) &&
    VastitasKernel.MidIR.StraightLine.simple (.natToInt (.variable 0 nat)))

private def sample : Module :=
  program (holds (compare .eq (decode .errorKind (encode .errorKind 5)) (decode .errorKind (encode .errorKind 5))))
private def text (m : Module) : Option String := do String.fromUTF8? ⟨(← code m).print.toArray⟩

#eval check "the sample has a value" (agrees sample 1)
#eval check "a value is a `Nat`, and its steps add no call" (
  (text sample).any fun source =>
    ["declare ptr @vastitas_nat_decimal_v1(ptr)", "declare i32 @vastitas_nat_eq_v1(ptr, ptr)",
     " = call i32 @vastitas_nat_eq_v1(ptr %"].all (fun part => (source.splitOn part).length > 1) &&
    -- Two constants and one comparison are the calls of the runtime.
    (source.splitOn " = call ptr @vastitas_").length == 3 && (source.splitOn " = call i32 @vastitas_").length == 2)

end ErrorCodeRegression
