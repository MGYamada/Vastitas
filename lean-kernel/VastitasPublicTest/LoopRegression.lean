import VastitasKernel.LLVM.Emission
import VastitasKernel.RegressionSupport

set_option autoImplicit false

/-! Loops written directly in Core. Each program passes the type audit, runs in
Core and in both MidIR phases, and prints the LLVM text that the boxed reader
accepts. The rejected variants change one rank, jump, argument or capture. -/
namespace LoopRegression
open VastitasKernel (BinaryOp UnaryOp)
open VastitasKernel.Indexed VastitasKernel.Indexed.Core

private def check := VastitasKernel.RegressionSupport.check "loop regression"

private def nat : Result := ⟨.pure .nat, none⟩
private def int : Result := ⟨.pure .int, none⟩
private def bool : Result := ⟨.pure .bool, none⟩
private def v (symbol : Nat) (result : Result := int) : Term := .variable symbol result
private def bin (op : BinaryOp) (left right : Term) (result : Result := int) : Term := .binary op left right result
private def test (op : BinaryOp) (left right : Term) : Term := bin op left right bool

private def owner (name : String) : DeclId := ⟨⟨⟨"/loops", "loops", "1"⟩, []⟩, name⟩
private def function (id : Nat) (name : String) (parameters : List Core.Parameter) (type : DataType) (body : Term) : Core.Function :=
  ⟨id, owner name, parameters, type, .scope body, {}⟩
private def program (body : Term) (before : List Core.Function := []) : Module :=
  ⟨⟨[], [], []⟩, before ++ [function before.length "main" [] (.pure .int) body], some before.length⟩

/-- `for i in from..=to { sum = sum + i; }` -/
private def sum (first last : Int) (rank : Option Rank := some ⟨3, true, true, .symbol 2⟩)
    (next : Term := bin .add (v 3) (.integer 1)) (guarded : Term := test .le (v 3) (v 2)) : Term :=
  .letE 0 (.integer 0) (.letE 1 (.integer first) (.letE 2 (.integer last)
    (.region 7 [⟨9, int⟩]
      (.loop 8 [⟨3, int⟩, ⟨4, int⟩] [v 1, v 0] rank
        (.branch guarded
          (.letE 5 (bin .add (v 4) (v 3)) (.jump 8 [next, v 5]))
          (.jump 7 [v 4])))
      (v 9))))

/-- `while i < n && i * i < n { i = i + 1; }` -/
private def root : Core.Function := function 0 "ceil_sqrt" [⟨0, nat⟩] (.pure .nat)
  (.letE 1 (.natural 0) (.region 7 [⟨9, nat⟩]
    (.loop 8 [⟨3, nat⟩] [v 1 nat] (some ⟨3, true, false, .symbol 0⟩)
      (.branch (bin .and (test .lt (v 3 nat) (v 0 nat)) (test .lt (bin .mul (v 3 nat) (v 3 nat) nat) (v 0 nat)) bool)
        (.jump 8 [bin .add (v 3 nat) (.natural 1) nat])
        (.jump 7 [v 3 nat])))
    (v 9 nat)))
private def rootOf (n : Nat) : Module := program (.natToInt (.call 0 [.natural n] [] nat)) [root]

/-- An outer count with a `continue` and an inner loop with a `break`:
`for i in 0..rows { if i == 2 { continue; } let j = columns; while j != 0 { if j == i { break; } n = n + 1; j = j - 1; } }` -/
private def nested (rows columns : Nat) : Term :=
  .region 100 [⟨50, nat⟩]
    (.loop 10 [⟨1, nat⟩, ⟨2, nat⟩] [.natural 0, .natural 0] (some ⟨1, true, false, .natural rows⟩)
      (.branch (test .lt (v 1 nat) (.natural rows))
        (.join 11 [⟨3, nat⟩]
          (.jump 10 [bin .add (v 1 nat) (.natural 1) nat, v 3 nat])
          (.branch (test .eq (v 1 nat) (.natural 2))
            (.jump 11 [v 2 nat])
            (.join 12 [⟨4, nat⟩] (.jump 11 [v 4 nat])
              (.loop 13 [⟨5, nat⟩, ⟨6, nat⟩] [.natural columns, v 2 nat] (some ⟨5, false, false, .natural 0⟩)
                (.branch (test .ne (v 5 nat) (.natural 0))
                  (.branch (test .eq (v 5 nat) (v 1 nat))
                    (.jump 12 [v 6 nat])
                    (.letE 7 (bin .add (v 6 nat) (.natural 1) nat)
                      (.jump 13 [bin .sub (v 5 nat) (.natural 1) nat, v 7 nat])))
                  (.jump 12 [v 6 nat]))))))
        (.jump 100 [v 2 nat])))
    (.natToInt (v 50 nat))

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

/-- Core, both MidIR phases, the boxed model and its reread text agree. -/
private def agrees (m : Module) (expected : Int) : Bool := Id.run do
  let answer := some (Semantics.Value.integer expected)
  unless typed m do return false
  let some fuel := VastitasKernel.LLVM.FiniteCost.entryWith true m | return false
  unless VastitasKernel.LLVM.FiniteCost.coreEntry m fuel == answer do return false
  let some opt := lower m | return false
  let some exe := opt.execute | return false
  unless VastitasKernel.MidIR.PackageLink.runEntry opt 8 == answer && VastitasKernel.MidIR.PackageLink.runEntry exe 8 == answer do return false
  let some model := code m | return false
  return model.looping && model.entryValue == some expected && VastitasKernel.LLVM.ExactFlow.parse model.print == some model

#eval check "a count to an inclusive bound" (agrees (program (sum 1 10)) 55)
#eval check "an empty and a one-element range" (agrees (program (sum 3 2)) 0 && agrees (program (sum (-4) (-4))) (-4))
#eval check "a range through zero" (agrees (program (sum (-3) 5)) 9)
#eval check "a guard joined by a conjunction" ([(0,0), (1,1), (2,2), (4,2), (5,3), (99,10), (100,10), (101,11)].all
  fun (n,r) => agrees (rootOf n) r)
#eval check "nested loops with an early exit and a skipped step" (agrees (program (nested 5 4)) 8)

/-- A loop beyond the limits of one compilation has a model without a value. -/
private def unfinished (m : Module) : Bool :=
  typed m && (code m).any fun model => model.looping && model.exhausted && model.entryValue.isNone &&
    VastitasKernel.LLVM.ExactFlow.parse model.print == some model
#eval check "a million iterations stop the model and not the compilation" (unfinished (program (sum 1 1000000)))
#eval check "the size of the code does not depend on the bound" (
  ((code (program (sum 1 10))).map (·.functions.map (·.blocks.size))) ==
    (code (program (sum 1 1000000))).map (·.functions.map (·.blocks.size)))

/-! ## Termination -/

private def refused (body : Term) : Bool := match Typing.checkModule (program body) true with
  | .error _ => true
  | .ok _ => false
private def up (bound : Bound) (inclusive := true) : Option Rank := some ⟨3, true, inclusive, bound⟩

#eval check "a repeat path needs a rank" (refused (sum 1 10 none))
#eval check "the counter must move" (refused (sum 1 10 (next := v 3)))
#eval check "the counter must not be reset" (refused (sum 1 10 (next := .integer 1)))
#eval check "the counter must move by one" (refused (sum 1 10 (next := bin .add (v 3) (.integer 2))))
#eval check "the counter must not move away" (refused (sum 1 10 (next := bin .sub (v 3) (.integer 1))))
#eval check "the guard must name the counter" (refused (sum 1 10 (guarded := test .le (v 4) (v 2))))
#eval check "the guard must name the bound" (refused (sum 1 10 (guarded := test .le (v 3) (v 0))))
#eval check "the guard must have the polarity of the direction" (refused (sum 1 10 (guarded := test .ge (v 3) (v 2))))
#eval check "a disjunction needs both sides" (refused (sum 1 10
  (guarded := bin .or (test .le (v 3) (v 2)) (test .lt (v 4) (v 2)) bool)))
#eval check "an inclusive guard needs an inclusive rank" (refused (sum 1 10 (up (.symbol 2) false)) &&
  !refused (sum 1 10 (guarded := test .lt (v 3) (v 2))))
#eval check "a negated guard and exchanged operands" (
  !refused (sum 1 10 (guarded := .unary .not (test .gt (v 3) (v 2)) bool)) &&
  !refused (sum 1 10 (guarded := test .ge (v 2) (v 3))))
#eval check "a loop variable is no bound" (refused (sum 1 10 (up (.symbol 4)) (guarded := test .le (v 3) (v 4))))
#eval check "a literal bound must be the compared literal" (
  !refused (sum 1 10 (up (.integer 10)) (guarded := test .le (v 3) (.integer 10))) &&
  refused (sum 1 10 (up (.integer 9)) (guarded := test .le (v 3) (.integer 10))))

private def down (type : Result) (zero one start : Term) (rank : Rank) (guarded : Term) : Term :=
  .region 7 [⟨9, type⟩] (.loop 8 [⟨3, type⟩] [start] (some rank)
    (.branch guarded (.jump 8 [bin .sub (v 3 type) one type]) (.jump 7 [zero]))) (.integer 0)
private def downNat (rank : Rank) (guarded : Term) := down nat (.natural 0) (.natural 1) (.natural 5) rank guarded
private def downInt (rank : Rank) (guarded : Term) := down int (.integer 0) (.integer 1) (.integer 5) rank guarded
#eval check "a natural counter saturates at zero" (
  !refused (downNat ⟨3, false, false, .natural 0⟩ (test .gt (v 3 nat) (.natural 0))) &&
  !refused (downNat ⟨3, false, false, .natural 0⟩ (test .ne (v 3 nat) (.natural 0))) &&
  refused (downNat ⟨3, false, true, .natural 0⟩ (test .ge (v 3 nat) (.natural 0))))
#eval check "an integer counter passes zero" (
  !refused (downInt ⟨3, false, true, .integer 0⟩ (test .ge (v 3) (.integer 0))) &&
  !refused (downInt ⟨3, false, false, .integer 0⟩ (test .gt (v 3) (.integer 0))) &&
  refused (downInt ⟨3, false, false, .integer 0⟩ (test .ne (v 3) (.integer 0))))

/-! ## Labels and state -/

private def region (parameters : List Core.Parameter) (flow : Flow) (body : Term := .integer 0) : Term :=
  .region 7 parameters flow body
#eval check "a jump needs a label in scope" (refused (region [] (.jump 6 [])) && !refused (region [] (.jump 7 [])))
#eval check "a jump carries every value with its type" (
  refused (region [⟨9, int⟩] (.jump 7 [])) && refused (region [⟨9, int⟩] (.jump 7 [.natural 1])) &&
  !refused (region [⟨9, int⟩] (.jump 7 [.integer 1])))
#eval check "carried names are fresh and distinct" (
  refused (region [⟨9, int⟩, ⟨9, int⟩] (.jump 7 [.integer 1, .integer 2])) &&
  refused (.letE 9 (.integer 1) (region [⟨9, int⟩] (.jump 7 [.integer 1]))))
#eval check "a value of a loop body does not leave it" (
  refused (region [⟨9, int⟩] (.letE 5 (.integer 1) (.jump 7 [v 5])) (v 5)))

/-! ## Traversals of Core -/

private def shape : Term := sum 1 10
#eval check "every traversal enters a region" (
  Source.Bodies.generatedLets shape == 7 && Reverse.maxSymbol shape == 9 &&
  Reverse.termEq shape shape && !Reverse.termEq shape (sum 1 11) && !Reverse.termEq shape (sum 1 10 none) &&
  !Reverse.termEq shape (sum 1 10 (next := bin .add (v 3) (.integer 2))) &&
  (Term.region 1 [] (.letE 2 (.call 4 [] [] int) (.jump 1 [.call 5 [] [] int])) (.call 6 [] [] int)).callIds == [4,5,6] &&
  (ExactOperators.collect shape).length == 2)
#eval check "a region is one statement of the block" (
  match Observation.statements 4 shape with
  | some ([.letE 0 _, .letE 1 _, .letE 2 _, .region 7 _ _], .variable 9 _) => true
  | _ => false)

/-! ## Changed control flow -/

open VastitasKernel.MidIR in
private def changed (i : Nat) (term : Terminator → Terminator) : Bool := Id.run do
  let some opt := lower (program (nested 5 4)) | return false
  let some main := opt.functions[0]? | return false
  let some block := main.blocks[i]? | return false
  unless term block.term != block.term do return false
  return !validFunction opt.env { main with blocks := main.blocks.set! i { block with term := term block.term } }
private def loops : List (Nat × Nat) := Id.run do
  let some opt := lower (program (nested 5 4)) | return []
  let some main := opt.functions[0]? | return []
  return main.blocks.toList.zipIdx.filterMap fun (b,i) => (b.back? i).map (·, i)
#eval check "each loop has one latch, and the inner loop nests" (match loops with
  | [(inner, innerLatch), (outer, latch)] => outer < inner && inner < innerLatch && innerLatch < latch
  | _ => false)
open VastitasKernel.MidIR in
private def redirect (dest : Nat) : Terminator → Terminator
  | .jump e => .jump { e with dest }
  | term => term
open VastitasKernel.MidIR in
private def forget : Terminator → Terminator
  | .jump e => .jump { e with args := e.args.drop 1 }
  | term => term
#eval check "a latch returns to its own header with every value" (loops.length == 2 && loops.all fun (loopHeader, latch) =>
  changed latch forget && (List.range (latch + 1)).all fun dest =>
    dest == loopHeader || changed latch (redirect dest))

open VastitasKernel.LLVM.ExactFlow in
private def tampered (edit : String → String) : Bool := Id.run do
  let some model := code (program (nested 5 4)) | return false
  let some text := String.fromUTF8? ⟨model.print.toArray⟩ | return false
  let changed := edit text
  return changed != text && (parse text.toUTF8.data.toList).isSome && (parse changed.toUTF8.data.toList) != some model
#eval check "the reader refuses a changed phi, latch or bound" (
  tampered (·.replace ", %e2_" ", %e3_") && tampered (·.replace "br label %b1\n" "br label %b2\n") &&
  tampered (·.replace "c\"5\\00\"" "c\"6\\00\""))

end LoopRegression
