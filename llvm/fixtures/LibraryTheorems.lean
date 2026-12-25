import VastitasOracle.BinaryTable

/-! The theorems about library functions have a condition on the Core body of a
function. This replay checks the condition on the libraries that the public
frontend sends to the checker, and it calls each model next to the bounds of
its parameters. -/
open VastitasKernel VastitasKernel.Indexed VastitasOracle.TableFunction

deriving instance BEq for Core.Term

/-- The frozen operands in front of the last term of a body. -/
private def frozen : Core.Term → List (Nat × Nat × Core.Result) × Core.Term
  | .letE temp (.variable symbol ann) rest =>
    let (operands, last) := frozen rest
    ((temp, symbol, ann) :: operands, last)
  | last => ([], last)

private def fresh (operands : List (Nat × Nat × Core.Result)) : Bool :=
  operands.map (·.1) == (operands.map (·.1)).eraseDups &&
    operands.all fun o => operands.all fun p => o.1 != p.2.1

/-- The site of `BinaryTable.correspondence` for a function, if it has one. -/
private def binarySite (fn : Core.Function) (site : FiniteLookup) (operands : List (Nat × Nat × Core.Result)) :
    Option VastitasOracle.BinaryTable.Site := do
  let [after, before] := site.inputs | none
  let [(rowTemp, row, _), (colTemp, col, _)] := operands | none
  let [first, _] := fn.parameters | none
  if fresh : [row, col, rowTemp, colTemp].Nodup then
    let s : VastitasOracle.BinaryTable.Site :=
      ⟨site.table, site.category, after, before, site.output, row, col, rowTemp, colTemp, first.symbol == col, fresh⟩
    guard (fn.parameters == s.params && fn.body == s.body && s.lookup == site)
    return s
  else none

/-- Which theorem covers the function: `lookup`, `binary`, `binary-swapped` or `forward`. -/
private def shape (fn : Core.Function) : Option String := do
  let .scope inner := fn.body | none
  let (operands, last) := frozen inner
  guard (fresh operands && operands.all fun o => (position fn.parameters o.2.1).isSome)
  match last with
  | .finiteLookup site _ =>
    guard (fn.body == lookupBody site operands)
    match binarySite fn site operands with
    | some s => return if s.swapped then "binary-swapped" else "binary"
    | none => guard (operands.length != 2); return "lookup"
  | .call callee _ _ result =>
    guard (fn.body == forwardBody callee result operands)
    return "forward"
  | _ => none

private def words (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | arity + 1 => (List.range (n + 1) ++ [0xffffffff]).flatMap fun w => (words n arity).map (w :: ·)

private def target : LLVM.TargetHeader :=
  ⟨⟨"arm64-apple-macosx".toUTF8.data.toList, by decide⟩, ⟨"e-m:o-i64:64-n32:64-S128".toUTF8.data.toList, by decide⟩⟩

/-- Each argument is a file with one case: the input of the checker and the
expected shape of each public function. -/
def main (files : List String) : IO Unit := do
  if files.isEmpty then throw (IO.userError "expected the library cases")
  for file in files do
    let record ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
    let wire ← IO.ofExcept (record.getObjVal? "input")
    let expected ← IO.ofExcept (record.getObjValAs? (List (String × String)) "shapes")
    let .ok req := ResourceSource.Wire.check wire false | throw (IO.userError s!"{file}: rejected input")
    let some a := LLVM.ExactFlow.emit req target | throw (IO.userError s!"{file}: no module")
    let mut found : List (String × String) := []
    for (id, i) in a.linked.originals.toList.zipIdx do
      let some fn := (VastitasKernel.MidIR.PackageLink.functions req)[id]?
        | throw (IO.userError s!"{file}: function {i} has no Core body")
      if LLVM.ExactFlow.observedEntry req == some id then throw (IO.userError s!"{file}: a library has an entry")
      let some s := shape fn | throw (IO.userError s!"{file}: no theorem covers the body of {fn.definition.name}")
      found := (fn.definition.name, s) :: found
      -- The model answers every word: outside each axis, and with the row of the table inside.
      for ws in words 7 fn.parameters.length do
        let answer := VastitasOracle.FlowRefinement.invoke a.model a.model.functions.size i (ws.map .natural)
        let some (.natural _) := answer | throw (IO.userError s!"{file}: {fn.definition.name} has no value at {ws}")
    unless found.mergeSort (fun x y => x.1 ≤ y.1) == expected.mergeSort (fun x y => x.1 ≤ y.1) do
      throw (IO.userError s!"{file}: the functions have the shapes {found}")
  IO.println s!"The Core bodies of {files.length} libraries have the forms of the library theorems"
