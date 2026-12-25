import VastitasKernel.LLVM.ExactFlowParse
import VastitasKernel.LLVM.ExactFlowExecution
import VastitasKernel.MidIR.Lower
import VastitasKernel.RegressionSupport

set_option autoImplicit false

/-! An integer that only the process status observes. The model of such an
entry holds the exit status of each literal, and the module links no integer
runtime. The reader compares the status with the literal in the comment. An
integer that an operation, an output or a caller reads stays boxed. -/
namespace StatusRegression
open VastitasKernel VastitasKernel.Indexed VastitasKernel.Indexed.Core

private def check := VastitasKernel.RegressionSupport.check "status regression"

private def int : Result := ⟨.pure .int, none⟩
private def bool : Result := ⟨.pure .bool, none⟩
private def owner (name : String) : DeclId := ⟨⟨⟨"/status", "status", "1"⟩, []⟩, name⟩
private def function (id : Nat) (name : String) (parameters : List Core.Parameter) (type : DataType) (body : Core.Term) : Core.Function :=
  ⟨id, owner name, parameters, type, .scope body, {}⟩
private def program (body : Core.Term) (before : List Core.Function := []) : Module :=
  ⟨⟨[], [], []⟩, before ++ [function before.length "main" [] (.pure .int) body], some before.length⟩

private def header : LLVM.TargetHeader :=
  { triple := ⟨"aarch64-apple-darwin".toUTF8.data.toList, by decide⟩
    dataLayout := ⟨"e-m:o-i64:64-n32:64-S128".toUTF8.data.toList, by decide⟩ }

private def code (m : Module) (outputs : Array (Nat × Option String) := #[]) : Option LLVM.ExactFlow.Code := do
  guard (Typing.checkModule m true).toOption.isSome
  let key (i : Nat) : FunctionSource.Compiler.Key := ⟨i, []⟩
  let targets ← m.functions.zipIdx.mapM fun (f,i) => MidIR.CallTarget.ofCore f (key i)
  let functions ← m.functions.zipIdx.mapM fun (f,i) =>
    MidIR.lowerFunction m.declarations.indexed (key i) f targets.toArray
  let opt := .mk .null m.declarations.indexed functions.toArray m.main [] m.declarations.packages
  LLVM.ExactFlow.translate (← MidIR.Module.execute opt) header outputs

private def text (c : LLVM.ExactFlow.Code) : String := String.fromUTF8! ⟨c.print.toArray⟩
private def read (s : String) : Option LLVM.ExactFlow.Code := LLVM.ExactFlow.parse s.toUTF8.data.toList
private def result (c : LLVM.ExactFlow.Code) : Option LLVM.ExactLibrary.Kind := (c.entry.bind (c.functions[·]?)).map (·.result)

/-- `fn less(a: Int, b: Int) -> Bool { a < b }` -/
private def less : Core.Function :=
  function 0 "less" [⟨0, int⟩, ⟨1, int⟩] (.pure .bool) (.binary .lt (.variable 0 int) (.variable 1 int) bool)
/-- `fn flag(b: Bool) -> Bool { !b }` -/
private def flag : Core.Function :=
  function 0 "flag" [⟨0, bool⟩] (.pure .bool) (.unary .not (.variable 0 bool) bool)
private def choose (yes no : Core.Term) : Module := program (.branch (.call 0 [.boolean true] [] bool) yes no int) [flag]

private def small := choose (.integer 7) (.integer (-3))
private def wide := choose (.integer 7) (.integer (-(2 ^ 200) - 3))

#eval check "a branch between literals returns a status" ([(small, -3), (wide, -(2 ^ 200) - 3)].all
  fun (m,expected) => (code m).any fun c => result c == some .status && c.entryValue == some expected &&
    read (text c) == some c && ((text c).splitOn "@vastitas_").length == 1 && ((text c).splitOn "ptr").length == 1)
#eval check "the module holds the low eight bits of a literal" ((code wide).any fun c =>
  ((text c).splitOn s!"sub i32 253, 0 ; status {-(2 ^ 200 : Int) - 3}\n").length == 2)
#eval check "the reader refuses another status, literal or spelling" ((code small).any fun c =>
  [("sub i32 7, 0", "sub i32 8, 0"), ("sub i32 7, 0", "sub i32 07, 0"), ("; status 7", "; status 8"),
    ("; status 7", "; status 07"), ("; status -3", "; status 252"), (" ; status 7", ""),
    ("define internal i32 @vq_f1", "define internal ptr @vq_f1"),
    ("ret i32 %status", "ret i32 0")].all fun (old,new) =>
      (text c).replace old new != text c && (read ((text c).replace old new)).isNone)

#eval check "another literal of the same status is another model" ((code small).any fun c =>
  (read ((text c).replace "; status -3" "; status 253")).any fun d => d != c && d.entryValue == some 253)

private def boxed (m : Module) (expected : Int) (outputs : Array (Nat × Option String) := #[]) : Bool :=
  (code m outputs).any fun c => result c == some .int && c.entryValue == some expected && read (text c) == some c
#eval check "an integer that an operation reads stays boxed"
  (boxed (program (.branch (.call 0 [.integer 1, .integer 2] [] bool) (.integer 7) (.integer 8) int) [less]) 7)
#eval check "a computed integer stays boxed"
  (boxed (choose (.integer 7) (.binary .add (.integer 1) (.integer 2) int)) 3)

end StatusRegression
