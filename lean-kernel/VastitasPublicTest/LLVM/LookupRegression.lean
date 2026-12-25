import VastitasKernel.LLVM.ExactFlowParse
import VastitasKernel.LLVM.ExactFlowExecution
import VastitasKernel.MidIR.Lower

/-! The instructions that read a finite table, on every row and next to the
bounds of each axis. The table of an ExactFlow module gives the same rows, and
a join takes different slots from its two predecessors. -/
set_option autoImplicit false
namespace VastitasKernel.LLVM.TableLoad.Regression

/-- The read of a table within the limits of a module. -/
private def rectangular (dims rows : List Nat) (digits : List UInt32) : Option UInt32 := do
  guard (ExactFlow.FiniteTable.mk dims rows).valid
  run dims rows digits

/-! The kernel evaluates a read. A register is written once, after its operands. -/

example : rectangular [3, 2] [5, 4, 3, 2, 1, 0] [2, 1] = some 0 := by decide +kernel
example : rectangular [3, 2] [5, 4, 3, 2, 1, 0] [2, 2] = some 0xffffffff := by decide +kernel
example : (steps [1] (fun _ => none)
    [.add (.index 0) (.arg 0) (.word 2), .add (.index 0) (.arg 0) (.word 2)]).isNone := by decide +kernel
example : (steps [1] (fun _ => none) [.add (.index 0) (.reg (.base 0)) (.word 2)]).isNone := by decide +kernel
example : (steps [1] (fun _ => none)
    [.below (.ok 0) (.arg 0) (.word 2), .add (.index 0) (.reg (.ok 0)) (.word 2)]).isNone := by decide +kernel
example : (steps [] (fun _ => none) [.below (.ok 0) (.arg 0) (.word 2)]).isNone := by decide +kernel

#guard rectangular [2,3] [1,4,0,5,3,2] [0,1] == some 4
#guard rectangular [2,3] [1,4,0,5,3,2] [1,0] == some 5
#guard rectangular [2,3] [1,4,0,5,3,2] [1,2] == some 2
#guard rectangular [2,3] [1,4,0,5,3,2] [0,3] == some 0xffffffff
#guard rectangular [2,3] [1,4,0,5,3,2] [0xffffffff,0] == some 0xffffffff
#guard rectangular [0,3] [] [0,0] == some 0xffffffff
#guard rectangular [2,0] [] [0,0] == some 0xffffffff
#guard rectangular [3] [1,0,2] [1] == some 0
#guard rectangular [3] [1,0,2] [3] == some 0xffffffff
#guard rectangular [0] [] [0] == some 0xffffffff

#guard rectangular [] [9] [] == some 9
#guard (rectangular [] [9] [0]).isNone
#guard (rectangular [3] [1,0,2] []).isNone
#guard (rectangular [] [] []).isNone
#guard (rectangular (List.replicate 7 1) [1] (List.replicate 7 0)).isNone
#guard (rectangular [1] [4096] [0]).isNone
#guard (rectangular [4097] (List.replicate 4097 0) [0]).isNone
#guard rectangular [4096] (List.range 4096) [4095] == some 4095
#guard rectangular [4096] (List.range 4096) [4096] == some 0xffffffff
#guard ((List.range 12).all fun i =>
  rectangular [2,3,2] (List.range 12) [(i/6).toUInt32,((i/2)%3).toUInt32,(i%2).toUInt32] == some i.toUInt32)
#guard ([[2,0,0], [0,3,0], [0,0,2], [0xffffffff,0,0], [0,0xffffffff,0], [0,0,0xffffffff]].all fun digits =>
  rectangular [2,3,2] (List.range 12) digits == some 0xffffffff)
#guard rectangular [2,0,3] [] [1,0,2] == some 0xffffffff
#guard rectangular [2,3,0] [] [1,2,0] == some 0xffffffff
#guard rectangular [2,1,1,1,1,2] [8,5,3,2] [1,0,0,0,0,1] == some 2
#guard rectangular [2,1,1,1,1,2] [8,5,3,2] [0,0,0,1,0,0] == some 0xffffffff
-- The index of these words wraps to a valid row. Their bounds still fail.
#guard rectangular [2,2] [1,4,0,5] [0x80000000,1] == some 0xffffffff
#guard rectangular [4096,1] (List.range 4096) [0,0xffffffff] == some 0xffffffff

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

end VastitasKernel.LLVM.TableLoad.Regression
