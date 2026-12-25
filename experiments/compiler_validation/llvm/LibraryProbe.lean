import VastitasKernel.LLVM.ExactFlowExecution
import VastitasKernel.LLVM.ExactFlowParse

open VastitasKernel VastitasKernel.LLVM

/-! Read complete library modules and evaluate their exported functions.
`table` prints a library with one function that reads one synthetic table. No
source program or admission is inferred from it. -/

private def load (path : String) : IO ExactFlow.Code := do
  let some code := ExactFlow.parse (← IO.FS.readBinFile path).data.toList
    | throw (IO.userError s!"{path}: the reader refused the module")
  unless code.entry.isNone do throw (IO.userError s!"{path}: a program has no foreign functions")
  return code

/-- The rows of a table count down from its last ordinal. -/
private def table (header : TargetHeader) (dims : List Nat) : ExactFlow.Code :=
  let args := List.range dims.length
  { header, entry := none, outputs := #[], tables := #[⟨dims, (List.range dims.prod).reverse⟩]
    functions := #[{ result := .finite, exported := some "read"
                     blocks := #[⟨dims.map fun _ => .finite, [.lookup 0 args], .ret dims.length⟩] }] }

private def numbers (text : String) : IO (List Nat) := do
  let words := (text.splitOn " ").filter fun word => !word.isEmpty
  let some values := words.mapM String.toNat? | throw (IO.userError s!"expected numbers: {text}")
  return values

def main (args : List String) : IO Unit := do
  match args with
  | ["evaluate", path, name] =>
    let code ← load path
    let some f := code.functions.findIdx? fun f => f.exported == some name
      | throw (IO.userError s!"{path}: no exported function {name}")
    for line in ((← (← IO.getStdin).readToEnd).splitOn "\n").filter fun line => !line.isEmpty do
      let words := (← numbers line).map Indexed.Core.Semantics.Value.natural
      match (ExactFlow.invoke code code.functions.size f words).run' ExactFlow.maxWork with
      | .ok (.natural n) => IO.println n
      | _ => throw (IO.userError s!"{path}: {name} has no ordinal at {line}")
  | ["table", triple, layout, dims, output] =>
    let some t := checkTargetText .triple triple.toUTF8.data.toList | throw (IO.userError "invalid triple")
    let some l := checkTargetText .dataLayout layout.toUTF8.data.toList | throw (IO.userError "invalid layout")
    let code := table ⟨t, l⟩ (← numbers dims)
    let bytes := code.print
    unless ExactFlow.parse bytes == some code do throw (IO.userError s!"table {dims}: no byte round trip")
    IO.FS.writeBinFile output ⟨bytes.toArray⟩
  | "reject" :: files =>
    if files.isEmpty then throw (IO.userError "expected altered modules")
    for file in files do
      if (ExactFlow.parse (← IO.FS.readBinFile file).data.toList).isSome then
        throw (IO.userError s!"altered module accepted: {file}")
  | _ => throw (IO.userError "expected evaluate MODULE FUNCTION, table TRIPLE LAYOUT DIMS FILE or reject FILE...")
