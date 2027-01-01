import VastitasKernel.LLVM.Emission
import VastitasKernel.RegressionSupport

set_option autoImplicit false

/-! Vectors of integers written directly in Core. Each program passes the type
audit, has one value in Core, in both MidIR phases and in the model of its LLVM
text, and the reader accepts that text. The rejected variants change one type
or one part of a printed step (ADR 0003). -/
namespace VectorRegression
open VastitasKernel (BinaryOp UnaryOp)
open VastitasKernel.Indexed VastitasKernel.Indexed.Core

private def check := VastitasKernel.RegressionSupport.check "vector regression"

private def int : Result := ⟨.pure .int, none⟩
private def nat : Result := ⟨.pure .nat, none⟩
private def bool : Result := ⟨.pure .bool, none⟩
private def vec : Result := ⟨.pure (.vec .int), none⟩
private def option (payload : PureType) : Result := ⟨.pure (.option payload), none⟩

private def empty : Term := .unary (.emptyVec .int) .unit vec
private def push (vector item : Term) : Term := .binary .push vector item vec
/-- The vector without an item, then one step for each item in order. -/
private def items (values : List Int) : Term := values.foldl (fun vector value => push vector (.integer value)) empty
private def length (vector : Term) : Term := .natToInt (.unary .length vector nat)
private def item (vector index : Term) : Term := .binary .item vector index (option .int)
private def held (value : Term) : Term := .unary .isPresent value bool
private def read (payload : PureType) (value : Term) : Term := .unary (.payload payload) value ⟨.pure payload, none⟩

private def owner (name : String) : DeclId := ⟨⟨⟨"/vectors", "vectors", "1"⟩, []⟩, name⟩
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

/-- `pick(xs, i, d)`: the item of `xs` at `i`, or `d` outside the vector. -/
private def pick : Core.Function :=
  let found := item (.variable 0 vec) (.variable 1 int)
  function 0 "pick" [⟨0, vec⟩, ⟨1, int⟩, ⟨2, int⟩] (.pure .int)
    (.branch (held found) (read .int found) (.variable 2 int) int)
private def picked (vector : Term) (index : Int) : Module :=
  program (.call 0 [vector, .integer index, .integer 100] [] int) [pick]

#eval check "a vector holds its items in order" (
  agrees (picked (items [7, -5, 9]) 0) 7 && agrees (picked (items [7, -5, 9]) 1) (-5) &&
  agrees (picked (items [7, -5, 9]) 2) 9)
#eval check "a read outside a vector holds none" (
  agrees (picked (items [7, -5, 9]) 3) 100 && agrees (picked (items [7, -5, 9]) (-1)) 100 &&
  agrees (picked (items []) 0) 100 && agrees (picked (items [7]) (10 ^ 30)) 100 &&
  agrees (picked (items [7]) (-(10 ^ 30))) 100)
#eval check "a vector has the number of its items" (
  agrees (program (length (items []))) 0 && agrees (program (length (items [4, 4, 4]))) 3)
#eval check "a step gives another vector and keeps its operand" (
  -- `total(xs)`: the length of `xs` with one more item, and the length of `xs`.
  let xs := Term.variable 0 vec
  let total := function 0 "total" [⟨0, vec⟩] (.pure .int)
    (.binary .add (.binary .mul (length (push xs (.integer 1))) (.integer 10) int) (length xs) int)
  agrees (program (.call 0 [items [5, 6]] [] int) [total]) 32)
#eval check "an option holds a vector" (
  let kept := read (.vec .int) (.unary .present (items [4, 8]) (option (.vec .int)))
  agrees (program (read .int (item kept (.integer 1)))) 8 &&
  -- The payload of an option without a value is the vector without an item.
  agrees (program (length (read (.vec .int) (.unary (.absent (.vec .int)) .unit (option (.vec .int)))))) 0)

/-! ## Types -/

private def refused (body : Term) : Bool := !typed (program body)

#eval check "a step on a vector has exactly its types" (
  refused (length (push empty (.natural 1))) &&
  refused (length (push (.integer 1) (.integer 1))) &&
  refused (length (.binary .push empty (.integer 1) int)) &&
  refused (read .int (item (items [1]) (.natural 0))) &&
  refused (read .int (item (.integer 1) (.integer 0))) &&
  refused (.natToInt (read .nat (.binary .item (items [1]) (.integer 0) (option .nat)))) &&
  refused (length (.integer 1)) &&
  refused (.unary .length (items [1]) int) &&
  refused (length (.unary (.emptyVec .int) (.integer 0) vec)) &&
  refused (.unary (.emptyVec .int) .unit int))

/-! ## Text -/

private def sample : Module := picked (items [7, -5, 9]) 1
private def counted : Module := program (length (items [4, 4, 4]))
private def text (m : Module) : Option String := do String.fromUTF8? ⟨(← code m).print.toArray⟩
private def reread (source : String) : Option VastitasKernel.LLVM.ExactFlow.Code :=
  VastitasKernel.LLVM.ExactFlow.parse source.toUTF8.data.toList
/-- The reader has no reading at all of the changed text. -/
private def unread (m : Module) (old new : String) : Bool := (text m).any fun source =>
  let changed := source.replace old new
  changed != source && (reread source).isSome && (reread changed).isNone

#eval check "the samples have a value" (agrees sample (-5) && agrees counted 3)
#eval check "the text names each step" (
  ((text sample).any fun source =>
    ["@vastitas_vec_new_v1(i32 ", "@vastitas_vec_push_v1(ptr ", "@vastitas_vec_get_v1(ptr ",
     ") ; step.vec_new ", ") ; step.vec_push ", ") ; step.vec_get ",
     "declare ptr @vastitas_vec_new_v1(i32)", "declare ptr @vastitas_vec_push_v1(ptr, ptr)",
     "declare ptr @vastitas_vec_len_v1(ptr)", "declare ptr @vastitas_vec_get_v1(ptr, ptr)"].all fun part =>
      (source.splitOn part).length > 1) &&
  (text counted).any fun source =>
    ["@vastitas_vec_len_v1(ptr ", ") ; step.vec_len "].all fun part => (source.splitOn part).length > 1)
#eval check "a tag cannot justify a different call" (
  unread sample "@vastitas_vec_get_v1(ptr %" "@vastitas_vec_push_v1(ptr %" &&
  unread sample "@vastitas_vec_push_v1(ptr %" "@vastitas_vec_get_v1(ptr %" &&
  unread counted "@vastitas_vec_len_v1(ptr %" "@vastitas_vec_new_v1(ptr %" &&
  unread sample ") ; step.vec_get " ") ; step.vec_push " &&
  unread counted ") ; step.vec_len " ") ; step.vec_new " &&
  unread counted ") ; step.vec_len " ") ; step.vec_get " &&
  unread sample ") ; step.vec_get " ") ; step.vec_take " &&
  unread sample ") ; step.vec_get " ") ; vec_get " &&
  unread sample ") ; step.vec_get " ") ; step.vec_get:Int ")
#eval check "a missing declaration is refused" (
  unread sample "declare ptr @vastitas_vec_get_v1(ptr, ptr)\n" "" &&
  unread sample "declare ptr @vastitas_vec_get_v1(ptr, ptr)" "declare ptr @vastitas_vec_get_v1(ptr)" &&
  unread sample "declare ptr @vastitas_vec_push_v1(ptr, ptr)" "declare ptr @vastitas_vec_push_v1(ptr, i32)")

end VectorRegression
