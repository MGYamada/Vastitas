import VastitasKernel.LLVM.FiniteModule
import VastitasKernel.LLVM.FiniteExecution

/-! The finite-module checker, evaluator and printer, checked by kernel
evaluation. A finite certificate decides them by `decide +kernel`, so each must
reduce in the kernel: name tables are tries on name keys, and the printer
builds its bytes right-nested. -/
set_option autoImplicit false
namespace VastitasKernel.LLVM.FiniteModule.KernelRegression
open FiniteNames

/-! Name tables agree with a list model, keep the first insertion order and
replace rows in place. -/

private def names : List String :=
  ["x", "y", "rowOK", "colOK", "both", "base", "index", "", "é", "x1", "1x", "main"]

private def build (ks : List String) : NameMap Nat :=
  ks.zipIdx.foldl (fun m (k, i) => m.insert k i) {}

example : (names ++ ["xx", "rowok", "ma"]).all
    (fun k => (build names).get? k == names.idxOf? k) = true := by decide +kernel
example : (build names).toList.map Prod.fst = names := by decide +kernel
example : ((build names).insert "rowOK" 0).toList.map Prod.snd =
    [0, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide +kernel
example : (build (names ++ names)).size = names.length := by decide +kernel

private def header : TargetHeader := ⟨⟨[120],by decide⟩,⟨[101],by decide⟩⟩
private def ret (op : Operand) : Exit := .ret ⟨.word, op⟩
private def app (blocks : List Block) : Code := ⟨header,[⟨"main",false,.word,[],blocks⟩]⟩

/-- A diamond whose join selects by predecessor. -/
private def diamond : Code := app [
  ⟨"start",[.compare "c" .ult .word (.literal 2) (.literal 3)],.branch (.reg "c") "a" "b"⟩,
  ⟨"a",[],.jump "out"⟩, ⟨"b",[],.jump "out"⟩,
  ⟨"out",[.phi "v" .word [(.literal 7,"a"),(.literal 9,"b")]],ret (.reg "v")⟩]

example : diamond.valid = true := by decide +kernel
example : diamond.entryStatus = some 7 := by decide +kernel

/-- A register defined twice, and a register read before it is defined. -/
example : (app [⟨"start",[.binary "r" .add .word (.literal 1) (.literal 2),
    .binary "r" .add .word (.literal 1) (.literal 2)],ret (.reg "r")⟩]).valid = false := by
  decide +kernel
example : (app [⟨"start",[.binary "r" .add .word (.reg "s") (.literal 2),
    .binary "s" .add .word (.literal 1) (.literal 2)],ret (.reg "r")⟩]).valid = false := by
  decide +kernel

/-- A chain of registers, each read once by the next. -/
private def chain (n : Nat) : Code :=
  let ops := (List.range n).map fun i =>
    Instr.binary s!"r{i+1}" .add .word (.reg s!"r{i}") (.literal 1)
  app [⟨"start",.binary "r0" .add .word (.literal 0) (.literal 0) :: ops,ret (.reg s!"r{n}")⟩]

example : (chain 64).valid = true := by decide +kernel
example : (chain 64).entryStatus = some 64 := by decide +kernel

/-- A guarded table helper and a call into it. -/
private def withTable : Option Code := do
  let helper ← table "lookupTable" [3, 2] [5, 4, 3, 2, 1, 0]
  some ⟨header, [helper, ⟨"main",false,.word,[],
    [⟨"start",[.call "r" .word "lookupTable" [⟨.word,.literal 2⟩, ⟨.word,.literal 1⟩]],ret (.reg "r")⟩]⟩]⟩

example : (withTable.map Code.valid) = some true := by decide +kernel
example : (withTable.bind Code.entryStatus) = some 0 := by decide +kernel

/-- Symbolic register files: three assignments read the first two registers
again. The kernel checks the rewriting proof in about a second; a trie that
reduced a subtrie once per projection made it check for minutes. -/
example (x y : UInt32) (a b : Nat) :
    let start := (((∅ : NameMap Machine.Word).insert "x" ⟨.word,x⟩).insert "y" ⟨.word,y⟩)
    [Instr.compare "rowOK" .ult .word (.reg "x") (.literal a.toUInt32),
     Instr.compare "colOK" .ult .word (.reg "y") (.literal b.toUInt32),
     Instr.compare "both" .ult .word (.reg "x") (.reg "y")].foldlM Machine.assign start =
      some (((start.insert "rowOK" ⟨.bit, Machine.predicate .ult x a.toUInt32⟩).insert "colOK"
        ⟨.bit, Machine.predicate .ult y b.toUInt32⟩).insert "both" ⟨.bit, Machine.predicate .ult x y⟩) := by
  simp +decide -dsimp [Machine.read, Machine.write, Machine.assign, List.foldlM, guard]

end VastitasKernel.LLVM.FiniteModule.KernelRegression
