import VastitasKernel.LLVM.LookupFunction
import VastitasKernel.LLVM.ExactFlowParse
import VastitasKernel.LLVM.ExactFlowExecution
import VastitasKernel.MidIR.Lower

/-! The function of a finite table and the name tables that run it, checked by
kernel evaluation, so each must reduce in the kernel: the name tables are tries
on name keys. The table of an ExactFlow module gives the same rows, and a join
takes different slots from its two predecessors. -/
set_option autoImplicit false
namespace VastitasKernel.LLVM.LookupFunction.Regression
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

/-- Symbolic register files: three assignments read the first two registers
again. The kernel checks the rewriting proof in about a second; a trie that
reduced a subtrie once per projection made it check for minutes. -/
example (x y : UInt32) (a b : Nat) :
    let start := (((∅ : NameMap Machine.Word).insert "x" ⟨.word,x⟩).insert "y" ⟨.word,y⟩)
    [Instr.below "rowOK" .word (.reg "x") (.literal a.toUInt32),
     Instr.below "colOK" .word (.reg "y") (.literal b.toUInt32),
     Instr.below "both" .word (.reg "x") (.reg "y")].foldlM Machine.assign start =
      some (((start.insert "rowOK" ⟨.bit, if x < a.toUInt32 then 1 else 0⟩).insert "colOK"
        ⟨.bit, if y < b.toUInt32 then 1 else 0⟩).insert "both" ⟨.bit, if x < y then 1 else 0⟩) := by
  simp +decide -dsimp [Machine.read, Machine.write, Machine.assign, List.foldlM, guard]

/-! The function of a table. A register is written once and read with its width. -/

private def rectangular (dims rows : List Nat) (digits : List UInt32) : Option UInt32 := do
  (← table dims rows).run digits

example : rectangular [3, 2] [5, 4, 3, 2, 1, 0] [2, 1] = some 0 := by decide +kernel
example : (Func.run ⟨[], [⟨"start", [.binary "r" .add .word (.literal 1) (.literal 2),
    .binary "r" .add .word (.literal 1) (.literal 2)], .ret ⟨.word, .reg "r"⟩⟩]⟩ []) = none := by decide +kernel
example : (Func.run ⟨[], [⟨"start", [.binary "r" .add .word (.reg "s") (.literal 2)],
    .ret ⟨.word, .reg "r"⟩⟩]⟩ []) = none := by decide +kernel
example : (Func.run ⟨[], [⟨"start", [.below "r" .word (.literal 1) (.literal 2)],
    .ret ⟨.word, .reg "r"⟩⟩]⟩ []) = none := by decide +kernel

#guard rectangular [2,3] [1,4,0,5,3,2] [0,1] == some 4
#guard rectangular [2,3] [1,4,0,5,3,2] [1,0] == some 5
#guard rectangular [2,3] [1,4,0,5,3,2] [1,2] == some 2
#guard rectangular [2,3] [1,4,0,5,3,2] [0,3] == some 0xffffffff
#guard rectangular [2,3] [1,4,0,5,3,2] [0xffffffff,0] == some 0xffffffff
#guard rectangular [0,3] [] [0,0] == some 0xffffffff
#guard rectangular [2,0] [] [0,0] == some 0xffffffff
#guard rectangular [3] [1,0,2] [1] == some 0
#guard rectangular [0] [] [0] == some 0xffffffff

#guard rectangular [] [9] [] == some 9
#guard (rectangular [] [9] [0]).isNone
#guard (table [] []).isNone
#guard (table (List.replicate 7 1) [1]).isNone
#guard (table [1] [4096]).isNone
#guard (table [4097] (List.replicate 4097 0)).isNone
#guard ((List.range 12).all fun i =>
  rectangular [2,3,2] (List.range 12) [(i/6).toUInt32,((i/2)%3).toUInt32,(i%2).toUInt32] == some i.toUInt32)
#guard ([[2,0,0], [0,3,0], [0,0,2], [0xffffffff,0,0], [0,0xffffffff,0], [0,0,0xffffffff]].all fun digits =>
  rectangular [2,3,2] (List.range 12) digits == some 0xffffffff)
#guard rectangular [2,0,3] [] [1,0,2] == some 0xffffffff
#guard rectangular [2,3,0] [] [1,2,0] == some 0xffffffff
#guard rectangular [2,1,1,1,1,2] [8,5,3,2] [1,0,0,0,0,1] == some 2
#guard rectangular [2,1,1,1,1,2] [8,5,3,2] [0,0,0,1,0,0] == some 0xffffffff

/-! The table of a module, on every row and next to its bounds. -/

private def model (dims rows digits : List Nat) : Option Nat := do
  ExactFlow.ordinal? (← (ExactFlow.FiniteTable.mk dims rows).lookup (digits.map fun d => .natural d))

#guard ((List.range 3).all fun i => (List.range 4).all fun j =>
  model [2,3] [1,4,0,5,3,2] [i,j] == (rectangular [2,3] [1,4,0,5,3,2] [i.toUInt32,j.toUInt32]).map UInt32.toNat)
#guard model [] [9] [] == some 9
#guard model [0] [] [0] == some 0xffffffff

/-! ## Joins -/

private def header : TargetHeader := ⟨⟨[120],by decide⟩,⟨[101],by decide⟩⟩

/-- The predecessors send opposite Boolean slots and different finite slots to
the same join of three parameters. All five parameters of the function dominate
both arms. -/
private def joined (flag a b : Bool) : Option Nat := do
  let owner : Indexed.DeclId := ⟨⟨⟨"/join", "test", "1"⟩, []⟩, "Color"⟩
  let tag : Indexed.FiniteSort := .carrier owner
  let env : Indexed.Environment := [⟨owner, .finiteCarrier ["zero","left","right"]⟩]
  let params : Array MidIR.Ty := #[.bool,.bool,.bool,.finite tag,.finite tag]
  let f : MidIR.Function .optimization := ⟨⟨{owner with name := "pick"}⟩, 0, ⟨0,[]⟩, params, .finite tag, #[
    ⟨params, #[], .branch ⟨0,0⟩ ⟨1,⟨0⟩,[]⟩ ⟨2,⟨0⟩,[]⟩⟩,
    ⟨#[], #[], .jump ⟨3,⟨1⟩,[⟨0,1⟩,⟨0,2⟩,⟨0,3⟩]⟩⟩,
    ⟨#[], #[], .jump ⟨3,⟨2⟩,[⟨0,2⟩,⟨0,1⟩,⟨0,4⟩]⟩⟩,
    ⟨#[.bool,.bool,.finite tag], #[⟨.boolNot,[⟨3,1⟩]⟩,⟨.boolAnd,[⟨3,0⟩,⟨3,3⟩]⟩],
      .branch ⟨3,4⟩ ⟨4,⟨3⟩,[]⟩ ⟨5,⟨3⟩,[]⟩⟩,
    ⟨#[], #[], .ret ⟨4⟩ ⟨3,2⟩⟩,
    ⟨#[], #[⟨.finiteTag tag "zero",[]⟩], .ret ⟨5⟩ ⟨5,0⟩⟩]⟩
  let main : MidIR.Function .optimization :=
    ⟨⟨{owner with name := "main"}⟩, 1, ⟨1,[]⟩, #[], .int, #[⟨#[], #[⟨.integer 0,[]⟩], .ret ⟨0⟩ ⟨0,0⟩⟩]⟩
  let exe ← MidIR.Module.execute ⟨.null, env, #[f,main], some 1, [], []⟩
  let printed ← ExactFlow.translate exe header #[]
  let code ← ExactFlow.parse printed.print
  let value ← ((ExactFlow.invoke code 2 0 [.boolean flag,.boolean a,.boolean b,.natural 1,.natural 2]).run'
    ExactFlow.maxWork).toOption
  ExactFlow.ordinal? value

#guard joined true true false == some 1
#guard joined false true false == some 0
#guard joined true false true == some 0
#guard joined false false true == some 2

end VastitasKernel.LLVM.LookupFunction.Regression
