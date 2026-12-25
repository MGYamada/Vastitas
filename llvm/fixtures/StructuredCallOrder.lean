import VastitasKernel.LLVM.ExactFlowExecution
import VastitasKernel.LLVM.ExactFlowParse

open VastitasKernel.LLVM

private def checkTable (code : ExactFlow.Code) (fifth : Nat) : IO Unit := do
  let lookup := fun table (digits : List Nat) => do
    ExactFlow.ordinal? (← (← code.tables[table]?).lookup (digits.map .natural))
  for row in [:2] do
    for col in [:3] do
      for bit in [:2] do
        let index := (row * 3 + col) * 2 + bit
        let expected := if index = 5 then fifth else index
        unless lookup 0 [row,col,bit] == some expected do
          throw (IO.userError s!"lookup {[row,col,bit]} did not return row {expected}")
  for digits in [[2,0,0], [0,3,0], [0,0,2], [0xffffffff,0,0]] do
    unless lookup 0 digits == some 0xffffffff do
      throw (IO.userError s!"out-of-range lookup {digits} did not take the miss edge")
  unless lookup 1 [] == some 9 do
    throw (IO.userError "the nullary lookup did not return its sole row")

/-- Exercise calls and the typed join of the selected method's caller in the
complete retained files without elaborating the other corpus fixtures. -/
def main (files : List String) : IO Unit := do
  if files.isEmpty then throw (IO.userError "expected the structured lookup LLVM files")
  let parse := fun (text : String) => ExactFlow.parse text.toUTF8.data.toList
  for file in files do
    let bytes ← IO.FS.readBinFile file
    let some model := ExactFlow.parse bytes.data.toList
      | throw (IO.userError s!"{file}: the retained module did not parse")
    unless model.entryValue == some 42 do
      throw (IO.userError s!"{file}: expected the selected method to produce exit 42")
    let text := String.fromUTF8! bytes
    checkTable model 5
    let row := "case5:\n  ret i32 5\n"
    let table := "; table 2 3 2 : 0 1 2 3 4 5 6 7"
    unless (text.splitOn row).length == 2 && (text.splitOn table).length == 2 do
      throw (IO.userError s!"{file}: expected one return for the unused fifth ordinal")
    let otherReturn := text.replace row "case5:\n  ret i32 6\n"
    let otherTable := text.replace table "; table 2 3 2 : 0 1 2 3 4 6 6 7"
    unless (parse otherReturn).isNone && (parse otherTable).isNone do
      throw (IO.userError s!"{file}: the row and the return of a table may differ")
    let some otherRow := parse (otherReturn.replace table "; table 2 3 2 : 0 1 2 3 4 6 6 7")
      | throw (IO.userError s!"{file}: changing one table row produced invalid LLVM")
    unless otherRow.entryValue == some 42 do
      throw (IO.userError s!"{file}: the entry unexpectedly visited the changed row")
    checkTable otherRow 6
    let call := "call i32 @vq_f1(i32 %b0v8, i32 %b0v9)"
    unless (text.splitOn call).length == 2 do
      throw (IO.userError s!"{file}: expected one call with the two live Boolean operands")
    let some changed := parse (text.replace call "call i32 @vq_f1(i32 %b0v9, i32 %b0v8)")
      | throw (IO.userError s!"{file}: exchanging two live Boolean operands produced invalid LLVM")
    unless changed != model && changed.entryValue == some 7 do
      throw (IO.userError s!"{file}: exchanging the operands did not change the exit to 7")
    -- A Boolean and an ordinal have the same width and another kind.
    for wrong in ["call i32 @vq_f1(ptr %b0v8, i32 %b0v9)", "call i32 @vq_f1(i32 %b0v3, i32 %b0v9)"] do
      if ((parse (text.replace call wrong)).any (·.valid)) then
        throw (IO.userError s!"{file}: the call accepted an argument of another kind")
    let arm := "[ %b1v0, %e1_3 ]"
    unless (text.splitOn arm).length == 2 do
      throw (IO.userError s!"{file}: expected one phi arm carrying the selected integer")
    for bad in ["[ %b0v4, %e1_3 ]", "[ %b2v0, %e1_3 ]", "[ %b1v0, %e2_3 ]"] do
      unless (parse (text.replace arm bad)).isNone do
        throw (IO.userError s!"{file}: the phi accepted a register of another block or a duplicate predecessor")
