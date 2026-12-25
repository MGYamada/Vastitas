import VastitasOracle.KernelDecode
import VastitasKernel.LLVM.ExactFlowPrint

set_option autoImplicit false

/-! The printed lines of a control-flow module, checked in parts. Each part
covers consecutive functions and reads the other functions only through their
signatures. The kernel compares the pieces of each line with literals. -/
namespace VastitasOracle.FlowLines
open VastitasKernel.LLVM ExactFlow

/-- The body lines of a module whose functions `fs` print as `body` in other
declarations. -/
theorem bodyLines_of_parts {c : Code} {narrow : Bool} {signatures : Array Signature} {ts : List FiniteTable}
    {fs : List Func} {prelude tables body closing : List Line} (form : c.narrow = narrow)
    (signed : c.signatures = signatures) (data : c.tables.toList = ts)
    (functions : c.functions.toList = fs) (first : c.preludeLines = prelude) (rows : tablesLines narrow ts 0 = tables)
    (printed : functionsLines narrow signatures c.tables c.diagonals c.entry c.outputs fs 0 = body)
    (last : c.mainLines = closing) : c.bodyLines = prelude ++ tables ++ body ++ closing := by
  unfold Code.bodyLines
  rw [first, form, signed, data, rows, functions, printed, last]

/-- Tables printed in two separate declarations print their concatenation. -/
theorem tables_append {narrow : Bool} {xs ys : List FiniteTable} {start next : Nat}
    {firstLines restLines : List Line}
    (first : tablesLines narrow xs start = firstLines) (count : start + xs.length = next)
    (rest : tablesLines narrow ys next = restLines) :
    tablesLines narrow (xs ++ ys) start = firstLines ++ restLines := by
  rw [tablesLines_append, first, count, rest]

/-- Functions printed in two separate declarations print their concatenation. -/
theorem lines_append {narrow : Bool} {signatures : Array Signature} {data : Array FiniteTable}
    {diagonals : Array (List UInt64)} {entry : Option Nat} {sites : Array (Nat × Option String)} {xs ys : List Func}
    {start next : Nat} {firstLines restLines : List Line}
    (first : functionsLines narrow signatures data diagonals entry sites xs start = firstLines)
    (count : start + xs.length = next)
    (rest : functionsLines narrow signatures data diagonals entry sites ys next = restLines) :
    functionsLines narrow signatures data diagonals entry sites (xs ++ ys) start = firstLines ++ restLines := by
  rw [functionsLines_append, first, count, rest]

/-- The checks of a module whose functions `fs` have their checks in other
declarations. -/
theorem valid_of_parts {c : Code} {signatures : Array Signature} {fs : List Func}
    (signed : c.signatures = signatures) (functions : c.functions.toList = fs) (frame : c.validFrame = true)
    (checked : validFunctions signatures c.primitives.size c.tables c.diagonals fs = true) : c.valid = true := by
  unfold Code.valid
  rw [frame, signed, functions, checked, Bool.and_self]

theorem valid_append {signatures : Array Signature} {count : Nat} {tables : Array FiniteTable}
    {diagonals : Array (List UInt64)} {xs ys : List Func}
    (first : validFunctions signatures count tables diagonals xs = true)
    (rest : validFunctions signatures count tables diagonals ys = true) :
    validFunctions signatures count tables diagonals (xs ++ ys) = true := by
  unfold validFunctions at *
  rw [List.all_append, first, rest, Bool.and_self]

open Lean Elab Term Meta

/-- The pieces of the printed lines, when their texts are the given lines. -/
def spell (printed : List Line) (text : List String) : Except String Expr :=
  if printed.map Line.text = text then .ok (toExpr printed)
  else .error "the printed lines differ from the lines of the LLVM module"

/-- `flow_lines% printed ["…", …]` spells the given lines in the pieces of the
printer. Another text than that of `printed` fails the elaboration. The kernel
still compares the pieces with `printed` in a theorem of the certificate. -/
elab "flow_lines% " printed:term:max "[" xs:str,* "]" : term => do
  let printed ← elabTermEnsuringType printed (mkApp (mkConst ``List [.zero]) (mkConst ``Line))
  synthesizeSyntheticMVarsNoPostponing
  KernelDecode.proposed <|
    mkApp2 (mkConst ``spell) (← instantiateMVars printed) (toExpr (xs.getElems.toList.map (·.getString)))

end VastitasOracle.FlowLines
