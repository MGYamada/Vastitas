import VastitasKernel.LLVM.ExactFlowParse
import VastitasKernel.LLVM.ExactFlowExecution
import VastitasKernel.MidIR.CellReplay
import VastitasKernel.MidIR.StorageEffects
import VastitasKernel.MidIR.StoragePlaces
import VastitasKernel.RegressionSupport

set_option autoImplicit false

/-! Storage calls of a resource entry: their operands, their text and the
paths of a failed call. -/
namespace VastitasKernel.LLVM.StorageRegression
open Storage MidIR.StorageEffects ExactFlow

/-! ## The operands of a physical call -/

private def alloc : Call := ⟨.allocate, [0, 2, 2], []⟩
private def drop : Call := ⟨.drop, [0], []⟩

#guard alloc.valid && drop.valid
#guard !(Call.mk .allocate [2^32,0,1] []).valid
#guard !(Call.mk .allocate [0,4,1] []).valid
#guard !(Call.mk .fill [0,0,1,1,1,0,2,2^32,0] []).valid
#guard !(Call.mk .fill [0,0,1,1,1,0,0,0,1] []).valid
#guard resolveCalls [.allocate 0 .f32 2, .drop 0] == some [alloc, drop]

private def one : Layout := ⟨0, 1, 1, 1, false⟩
private def matrixOps (element : Scalar) : List Native.Instruction :=
  [.allocate 0 element 1, .allocate 1 element 1, .allocate 2 element 1,
   .gemm 0 one false 1 one false 2 one .overwrite .nativeFast]
private def matrixCall (tag : Nat) : Call :=
  ⟨.gemm, [tag, 0, 0,1,1,1,0, 0, 1, 0,1,1,1,0, 0, 2, 0,1,1,1,0, 0] ++ List.replicate 12 0, []⟩

#guard [(.f64,0),(.complexF64,1),(.f32,2),(.complexF32,3)].all fun (s,tag) =>
  ((resolveCalls (matrixOps s)).bind List.getLast?) == some (matrixCall tag) && (matrixCall tag).valid
#guard !(Call.mk .gemm ((matrixCall 2).arguments.set 20 1) []).valid
#guard !(Call.mk .gemm ((matrixCall 2).arguments.set 22 1) []).valid
#guard !(Call.mk .gemm ((matrixCall 0).arguments.set 28 1) []).valid
#guard (resolveCalls ([.allocate 0 .f32 1, .allocate 1 .f64 1, .allocate 2 .f32 1] ++
  (matrixOps .f32).drop 3)).isNone
#guard (resolveCalls ((matrixOps .complexF32).take 3 ++ [.drop 0] ++ (matrixOps .complexF32).drop 3)).isNone

private def sourceView : Layout := ⟨8, 2, 12, 3, false⟩
private def packedView : Layout := ⟨16, 8, 3, 9, false⟩
private def pack : Call := ⟨.pack3, [4,8,2,12,3,0, 7,16,8,3,9,0, 2,3,4], []⟩
private def regroup : Call := ⟨.regroup3, pack.arguments ++ [21,42], []⟩

#guard resolveInstruction {} (.pack3 4 sourceView 7 packedView 2 3 4) == some pack
#guard resolveInstruction {} (.regroup3 4 sourceView 7 packedView [2,3,4] ⟨[0,1,2],1⟩ ⟨[0,2,1],2⟩) == some regroup
#guard pack.valid && regroup.valid

-- A read of a packed cell follows only older writes to its source. At
-- (5,1) both packings read (1,7) of the original padded matrix.
section
open MidIR.StorageEntry.CellReplay

private def packedOrigin (op : Native.Instruction) : Bool :=
  let history := [Native.Instruction.fill 4 sourceView (.f64 17), op,
    .store 4 sourceView 1 7 (.f64 42), .fill 4 sourceView (.f64 0)]
  lookupCell .f64 7 (packedView.address .f64 5 1) history == some (.stored (.f64 42)) &&
  lookupCell .f64 7 (packedView.address .f64 4 1) history == some (.stored (.f64 0)) &&
  (lookupCell .f64 7 (packedView.address .f64 8 1) history).isNone

#guard packedOrigin (.pack3 4 sourceView 7 packedView 2 3 4)
#guard packedOrigin (.regroup3 4 sourceView 7 packedView [2,3,4] ⟨[0,1,2],1⟩ ⟨[0,2,1],2⟩)
#guard (coordinate sourceView .f64 9).isNone
#guard (lookupCell .f64 0 0 [.allocate 0 .f64 1, .drop 0, .fill 0 one (.f64 1)]).isNone
#guard let target : Layout := ⟨0,12,2,13,true⟩
  lookupCell .f64 3 (target.address .f64 1 7)
    [.copy 4 sourceView 3 target, .store 4 sourceView 1 7 (.f64 42)] == some (.stored (.f64 42))
#guard lookupCell .f64 2 0
    [.gemm 0 one false 1 one false 2 one .overwrite .nativeFast, .fill 2 one (.f64 1)] ==
  some (.numerical ⟨1, 2, 0, .f64⟩)
end

#guard !(Call.mk .pack3 (pack.arguments.set 5 1) []).valid
#guard !(Call.mk .pack3 (pack.arguments.set 11 1) []).valid
#guard !(Call.mk .pack3 (pack.arguments.set 3 6) []).valid
#guard !(Call.mk .pack3 [4,0,0,0,1,0, 7,0,0,0,1,0, 0,0,2^31] []).valid
#guard (Call.mk .pack3 [4,0,0,0,1,0, 7,0,0,0,1,0, 0,0,2^31-1] []).valid
#guard !(Call.mk .regroup3 (regroup.arguments.set 15 0) []).valid
#guard !(Call.mk .regroup3 (regroup.arguments.set 16 54) []).valid
#guard !(Call.mk .regroup3 (regroup.arguments.set 16 21) []).valid
#guard (resolveInstruction {} (.regroup3 4 sourceView 7 packedView [2,3] ⟨[0,1,2],1⟩ ⟨[0,2,1],2⟩)).isNone
#guard (resolveInstruction {} (.regroup3 4 sourceView 7 packedView [2,3,4] ⟨[0,1,2,0],1⟩ ⟨[0,2,1],2⟩)).isNone

/-! ## Coefficient tables -/

private def weights : Diagonal := ⟨false, [0xc000000000000000]⟩
private def targetWeight : Diagonal := ⟨true, [0x4008000000000000]⟩
private def adjoint : Call := ⟨.diagonalAdjoint, [2,0,0,1,1,1,0,1,0,1,1,1,0,1], [weights,targetWeight]⟩
#guard adjoint.valid
#guard !({adjoint with diagonals := [weights]}).valid
#guard !({adjoint with diagonals := [⟨false, []⟩, targetWeight]}).valid
#guard !({drop with diagonals := [weights]}).valid
#guard let tooLarge : Diagonal := ⟨true, [(diagonalBits (2^24+1)).get!]⟩
  !({adjoint with diagonals := [weights, tooLarge]}).valid &&
    ({adjoint with arguments := adjoint.arguments.set 0 0, diagonals := [weights, tooLarge]}).valid
#guard [(.f64,0),(.complexF64,1),(.f32,2),(.complexF32,3)].all fun (scalar,tag) =>
  let op := resolveInstruction (Std.HashMap.ofList [(0, scalar),(1, scalar)])
    (.diagonalScale 0 one 1 one weights true .nativeFast)
  op == some ⟨.diagonalScale, adjoint.arguments.set 0 tag, [weights]⟩ &&
    op.any Call.valid
#guard (resolveInstruction (Std.HashMap.ofList [(0,.f32),(1,.f64)])
  (.diagonalAdjoint 0 one 1 one weights targetWeight true .nativeFast)).isNone
#guard (DiagonalConstant.readLine 0 (DiagonalConstant.line 0 [])) == some []
#guard (DiagonalConstant.readLine 1 (DiagonalConstant.line 0 weights.entries)).isNone
#guard let entries := (List.range 4096).map Nat.toUInt64
  DiagonalConstant.readLine 0 (DiagonalConstant.line 0 entries) == some entries

/-! ## The text of an entry with storage calls -/

private def header : TargetHeader :=
  ⟨⟨"x86_64-unknown-linux-gnu".toUTF8.data.toList, by decide⟩,
   ⟨"e-p:64:64".toUTF8.data.toList, by decide⟩⟩

private def stored (call : Call) (tables : List (Nat × Bool) := []) : StorageCall := ⟨call.target, call.arguments.map .constant, tables, []⟩
private def to (dest : Nat) : Edge := ⟨dest, []⟩

/-- An entry that performs `calls` in order and returns the status `value`. -/
private def linear (calls : List StorageCall) (value : Int) (diagonals : Array (List UInt64) := #[]) : Code :=
  let n := calls.length
  let steps := calls.zipIdx.map fun (call,i) => (⟨[], [], .invoke call (to (i + 1)) (to (n + 1))⟩ : Block)
  let last : List Block := [⟨[], [.status value], .ret 0⟩, ⟨[], [], .fail⟩]
  ⟨header, #[⟨.status, (steps ++ last).toArray, none⟩], some 0, #[], #[], #[],
    diagonals⟩

private def text (c : Code) : String := String.fromUTF8! ⟨c.print.toArray⟩
private def read (s : String) : Option Code := parse s.toUTF8.data.toList

/-- Each edit changes the text, and the reader refuses it. -/
private def refuses (c : Code) (edits : List (String × String)) : Bool :=
  edits.all fun (old,new) => (text c).replace old new != text c && (read ((text c).replace old new)).isNone

private def model : Code := linear [stored alloc, stored drop] 42

#eval RegressionSupport.check "storage call text" "arena, calls, exits and release" (Id.run do
  unless parse model.print == some model && model.entryValue == some 42 do return false
  unless ((text model).splitOn "call void @vstorage_delete(ptr %arena)").length == 2 do return false
  -- Another returned value is another module.
  unless (parse ((text model).replace "status 42" "status 43" |>.replace "i32 42," "i32 43,").toUTF8.data.toList).any (· != model) do
    return false
  return refuses model [("  call void @vstorage_delete(ptr %arena)\n", ""), ("call i32 @vq_storage", "tail call i32 @vq_storage"),
    -- A call with an ignored status, an inverted test, and a failure edge to the next call.
    ("br i1 %done0, label %e0_1, label %e0_3", "br i1 %done0, label %e0_1, label %e0_1"),
    ("%done0 = icmp eq", "%done0 = icmp ne"), ("e0_3:\n  br label %b3", "e0_3:\n  br label %b1"),
    ("ret i32 1\n}\ndefine i32 @main", "ret i32 0\n}\ndefine i32 @main"),
    ("br i1 %created, label %run, label %failed", "br i1 %created, label %run, label %run"),
    ("i64 0, i64 2, i64 2)", "i64 0, i64 2)"), ("i64 0, i64 2, i64 2)", "i64 0, i64 2, i64 02)"),
    ("i64 0, i64 2, i64 2)", "i64 0, i64 4, i64 2)"), ("@vq_storage_drop(ptr, i64)", "@vq_storage_drop(ptr, i32)"),
    ("i32 @vq_f0(ptr %arena)", "i32 @vq_f0()")])

#eval RegressionSupport.check "storage call frame" "one entry owns the arena, and each call stops at the first error" (Id.run do
  let some f := model.functions[0]? | return false
  let withExit (i : Nat) (exit : Exit) : Code :=
    { model with functions := #[{ f with blocks := f.blocks.modify i fun b => { b with exit } }] }
  let call := stored alloc
  -- A failure edge that continues, one block for both results, and a call that no block follows.
  for exit in [Exit.invoke call (to 1) (to 1), .invoke call (to 3) (to 3), .invoke call (to 2) (to 1),
      .invoke call (to 0) (to 3), .invoke ⟨.allocate, [.constant 0, .constant 4, .constant 1], [], []⟩ (to 1) (to 3),
      .invoke ⟨.allocate, [.constant 0, .constant 2], [], []⟩ (to 1) (to 3)] do
    unless !(withExit 0 exit).valid do return false
  -- A library has no arena, and neither has a function that the entry calls.
  unless !{ model with entry := none }.valid do return false
  let caller : Func := ⟨.status, #[⟨[], [.invoke 0 []], .ret 0⟩], none⟩
  return !{ model with functions := #[f, caller], entry := some 1 }.valid)

/-- Only the successful successor may take a cell supplied by a call. The
entry allocates a single private temporary and reuses it for both calls. -/
private def exchanged (readSlot := 7) (tag := 2) (next := 3) : Code :=
  let xfer (mode : Nat) := stored ⟨.exchange, [0,0,1,1,1,0,0,0,tag,mode], []⟩
  let fail := to 5
  ⟨header, #[⟨.status, #[
    ⟨[], [], .invoke (stored alloc) (to 1) fail⟩,
    ⟨[], [.real .binary32 2147483648, .transfer .f32 4 (some 0)], .invoke (xfer 1) (to 2) fail⟩,
    ⟨[], [], .invoke (xfer 2) (to next) fail⟩,
    ⟨[], [.transfer .f32 readSlot none], .invoke (stored drop) (to 4) fail⟩,
    ⟨[], [.status 42], .ret 0⟩,
    ⟨[], [], .fail⟩], none⟩], some 0, #[], #[], #[], #[]⟩

-- The certificate uses kernel reduction, including the duplicate check.
example : (exchanged).validFrame = true := by decide +kernel
example : (exchanged 4).validFrame = false := by decide +kernel

#eval RegressionSupport.check "storage transfer" "one consumer and one representation per slot" (Id.run do
  let c := exchanged
  let cells : MidIR.Evaluation.Cells := fun _ => some (.f32 2147483648)
  unless parse c.print == some c && (c.evaluateCells cells).toOption == some 42 do return false
  unless c.entryValue.isNone && (c.evaluateCells (fun _ => some (.f32 0))).toOption.isNone do return false
  for bad in [exchanged 4, exchanged 100000, exchanged 7 0, exchanged 7 2 4] do
    unless !bad.valid && (parse bad.print).isNone do return false
  return refuses c [("alloca [16 x i8]", "alloca [8 x i8]"),
    ("store float %b1v0", "store float 0.0"), ("align 16 ; transfer.read", "align 4 ; transfer.read"),
    ("transfer.write f32 4 0", "transfer.write f32 4 1"), ("transfer.read f32 7", "transfer.read f64 7"),
    ("load float, ptr %xfer", "load float, ptr %arena")])

private def packing : Code := linear [stored pack, stored regroup] 0
private def adjointCall : StorageCall := stored adjoint [(0, false), (1, true)]
private def adjoints : Code := linear [adjointCall, adjointCall] 0 #[weights.entries, targetWeight.entries]

#eval RegressionSupport.check "storage tables" "packing operands and coefficient tables" (Id.run do
  unless parse packing.print == some packing && parse adjoints.print == some adjoints do return false
  unless (adjointCall.site adjoints.diagonals).bind (·.call fun _ => none) == some adjoint do return false
  unless (parse (linear [stored { regroup with arguments := regroup.arguments.set 16 0 }] 0).print).isNone do return false
  -- Two calls name the same two tables.
  unless ((text adjoints).splitOn " = private constant [").length == 3 do return false
  unless (read ((text adjoints).replace "\\C0" "\\40")).any (· != adjoints) do return false
  return refuses adjoints [("ptr @vq_diag1", "ptr @vq_diag2"), ("ptr @vq_diag1, i64 8", "ptr @vq_diag1, i64 4"),
    ("i64 8, i64 1)", "i64 8, i64 2)"), ("\\C0", "\\c0"), ("private constant", "private global")])

private def expected (places : List SourcePlace) : Code :=
  linear [stored alloc, { stored ⟨.expect, [0,0,1,2,1,0,0,0,0,0,0], []⟩ with places }, stored drop] 0

#eval RegressionSupport.check "storage report" "a failed expect names its source" (Id.run do
  let code := expected [⟨3, 17, ["checks", "inner"]⟩, ⟨7, 5, ["main"]⟩]
  unless parse code.print == some code do return false
  let line := "@vq_at1 = private constant [45 x i8] c\"3:17 in checks::inner, called at 7:5 in main\\00\"\n"
  unless ((text code).splitOn line).length == 2 && ((text code).splitOn "i64 0, ptr @vq_at1)").length == 2 do return false
  -- A call without a report passes a null pointer, and another report is another module.
  unless ((text (expected [])).splitOn "i64 0, ptr null)").length == 2 && parse (expected []).print == some (expected []) do
    return false
  unless (read ((text code).replace "7:5 in" "7:6 in")).any (· != code) do return false
  return refuses code [(line, ""), ("[45 x i8]", "[44 x i8]"), ("ptr @vq_at1)", "ptr @vq_at2)"), ("ptr @vq_at1)", "ptr null)"),
    ("ptr @vq_at1)", "i64 0)"), (", ptr @vq_at1)", ")"), ("@vq_at1 = ", "@vq_at0 = "), ("3:17 in", "03:17 in"),
    ("checks::inner", "checks::"), ("checks::inner", "checks\\22inner"), (", called at", ", called by"),
    ("main\\00\"", "main\"")])

#eval RegressionSupport.check "storage report limits" "names and calls of a bounded length" (Id.run do
  let name (n : Nat) := String.ofList (List.replicate n 'a')
  let valid (places : List SourcePlace) := (expected places).valid
  let place : SourcePlace := ⟨1, 1, ["main"]⟩
  -- Every valid position is read back, up to the last one.
  for n in [0, 99999, 100000, 2 ^ 32 - 1] do
    let code := expected [⟨n, 1, ["main"]⟩, ⟨1, n, ["main"]⟩]
    unless code.valid && parse code.print == some code do return false
  return valid (List.replicate 9 place) && !valid (List.replicate 10 place) && valid [⟨1, 1, [name 128]⟩] &&
    !valid [⟨1, 1, [name 129]⟩] && !valid [⟨1, 1, []⟩] && !valid [⟨1, 1, ["é"]⟩] && !valid [⟨2 ^ 32, 1, ["main"]⟩] &&
    !(linear [{ stored alloc with places := [place] }, stored drop] 0).valid &&
    MidIR.StoragePlaces.cut (name 128) == name 128 &&
    MidIR.StoragePlaces.cut (name 129) == name 125 ++ "...")

/-- Two allocations in the arms of a branch over a computed value. -/
private def branching (bit : Bool) : Code :=
  let fail := to 5
  ⟨header, #[⟨.status, #[
    ⟨[], [.boolean bit], .branch 0 (to 1) (to 2)⟩,
    ⟨[], [], .invoke (stored alloc) (to 3) fail⟩,
    ⟨[], [], .invoke (stored ⟨.allocate, [1, 0, 1], []⟩) (to 3) fail⟩,
    ⟨[], [], .jump (to 4)⟩,
    ⟨[], [.status 42], .ret 0⟩,
    ⟨[], [], .fail⟩], none⟩], some 0, #[], #[], #[], #[]⟩

#eval RegressionSupport.check "storage branch text" "both arms stay in the module" (Id.run do
  for bit in [false, true] do
    let c := branching bit
    unless parse c.print == some c && c.entryValue == some 42 do return false
    unless refuses c [("label %e0_1, label %e0_2", "label %e0_1, label %e0_1"), ("e1_3:\n  br label %b3", "e1_3:\n  br label %b2")] do
      return false
  return (branching true).print != (branching false).print)

/-- An allocation of `size` cells whose extent is a value of the entry, after a
test of its range. -/
private def sized (size : Int) (refusal : MidIR.Refusal := .extent) : Code :=
  ⟨header, #[⟨.status, #[
    ⟨[], [.exact (.int size), .exact (.int 8), .exact (.compare .int .le 0 1)], .branch 2 ⟨1, [0]⟩ (to 2)⟩,
    ⟨[.int], [], .invoke ⟨.allocate, [.constant 0, .constant 2, .extent 0], [], []⟩ (to 3) (to 5)⟩,
    ⟨[], [], .fail (some refusal)⟩,
    ⟨[], [], .invoke (stored drop) (to 4) (to 5)⟩,
    ⟨[], [.status 42], .ret 0⟩,
    ⟨[], [], .fail⟩], none⟩], some 0, #[], #[], #[], #[]⟩

#eval RegressionSupport.check "storage extents" "a call reads its extent, and a refusal names its reason" (Id.run do
  let c := sized 3
  unless parse c.print == some c && c.entryValue == some 42 && (sized 9).entryValue == none do return false
  unless ((text c).splitOn "call i64 @vastitas_extent_v1(ptr ").length == 2 do return false
  unless ((text c).splitOn "call void @vq_storage_refuse(i32 0)").length == 2 do return false
  -- Another reason is another module.
  unless parse (sized 3 .guard).print == some (sized 3 .guard) && (sized 3 .guard).print != c.print do return false
  return refuses c [("  call void @vq_storage_refuse(i32 0)\n", ""), ("@vq_storage_refuse(i32 0)", "@vq_storage_refuse(i32 2)"),
    ("i64 0, i64 2, i64 %extent", "i64 %extent1_2, i64 2, i64 %extent"), ("call i64 @vastitas_extent_v1", "tail call i64 @vastitas_extent_v1")])

#eval RegressionSupport.check "storage extent operands" "an extent is an integer in scope at the place of an extent" (Id.run do
  let c := sized 3
  let some f := c.functions[0]? | return false
  let withCall (call : StorageCall) : Code :=
    { c with functions := #[{ f with blocks := f.blocks.modify 1 fun b => { b with exit := .invoke call (to 3) (to 5) } }] }
  for arguments in [[.constant 0, .constant 2, .extent 1],
      [.extent 0, .constant 2, .constant 3], [.constant 0, .extent 0, .constant 3]] do
    unless !(withCall ⟨.allocate, arguments, [], []⟩).valid do return false
  return (withCall ⟨.allocate, [.constant 0, .constant 2, .constant 3], [], []⟩).valid)

end VastitasKernel.LLVM.StorageRegression
