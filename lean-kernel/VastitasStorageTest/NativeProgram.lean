import VastitasKernel.LLVM.ExactFlowPrint
import VastitasKernel.MidIR.StorageEffects

set_option autoImplicit false

/-! A test-only LLVM program that runs one checked storage plan. The storage
checker lowers the plan, the resolver of the resource entry gives its calls, and
the module printer of the compiler writes the text. The harness only connects
one block for each instruction. It is not a public input format. -/
namespace VastitasKernel.Storage.NativeProgram
open LLVM LLVM.ExactFlow MidIR.StorageEffects

private def to (block : Nat) : Edge := ⟨block, []⟩

/-- For each branch and each end of a first arm, the marker that follows it at
the same depth. -/
private def markers (plan : List Native.Instruction) : Option (List (Nat × Nat)) := do
  let mut scopes : List Nat := []
  let mut result := []
  for (op, i) in plan.zipIdx do
    match op with
    | .branch _ => scopes := i :: scopes
    | .otherwise | .finish =>
      let start :: outer := scopes | none
      result := (start, i) :: result
      scopes := if op matches .otherwise then i :: outer else outer
    | _ => pure ()
  guard scopes.isEmpty
  return result

/-- The entry has one block for each instruction, in the same order. A failed
call goes to the last block, and the block before it returns the status 0. -/
def code (header : TargetHeader) (plan : List Native.Instruction) : Option Code := do
  let next ← markers plan
  let failed := to (plan.length + 1)
  let mut calls ← resolveArms plan
  let mut blocks : Array Block := #[]
  let mut diagonals : Array (List UInt64) := #[]
  for (op, i) in plan.zipIdx do
    match op with
    | .branch condition =>
      blocks := blocks.push ⟨[], [.boolean condition], .branch 0 (to (i + 1)) (to ((← next.lookup i) + 1))⟩
    | .otherwise => blocks := blocks.push ⟨[], [], .jump (to (← next.lookup i))⟩
    | .finish | .skip => blocks := blocks.push ⟨[], [], .jump (to (i + 1))⟩
    | _ =>
      let call :: rest := calls | none
      calls := rest
      let tables := call.diagonals.zipIdx diagonals.size |>.map fun (d, index) => (index, d.uniform)
      diagonals := diagonals ++ call.diagonals.map (·.entries)
      let site : StorageCall := ⟨call.target, call.arguments.map .constant, tables, []⟩
      blocks := blocks.push ⟨[], [], .invoke site (to (i + 1)) failed⟩
  guard calls.isEmpty
  let code : Code := {
    header, entry := some 0, outputs := #[], diagonals
    functions := #[⟨.status, blocks ++ #[⟨[], [.status 0], .ret 0⟩, ⟨[], [], .fail⟩], none⟩] }
  guard code.valid
  return code

/-- Write the module of an accepted plan. A rejected plan leaves no file. -/
def write (statements : Except Error (List Statement)) (output triple layout : String) : IO UInt32 := do
  let bytes (text : String) := text.toUTF8.data.toList
  let some triple := checkTargetText .triple (bytes triple) | IO.eprintln "invalid target triple"; return 1
  let some layout := checkTargetText .dataLayout (bytes layout) | IO.eprintln "invalid data layout"; return 1
  match statements.bind Native.compile with
  | .error error => IO.eprintln s!"resource component rejected: {error.code}: {error.message}"; return 1
  | .ok plan =>
    let some code := code ⟨triple, layout⟩ plan.instructions | IO.eprintln "no LLVM module for the accepted plan"; return 1
    IO.FS.writeBinFile output ⟨code.print.toArray⟩
    return 0

end VastitasKernel.Storage.NativeProgram
