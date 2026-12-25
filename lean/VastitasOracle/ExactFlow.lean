import VastitasKernel.LLVM.ExactFlowProgram
import VastitasOracle.PackageLink
import VastitasOracle.IndexedProgramSafety

set_option autoImplicit false

namespace VastitasOracle.ExactFlow
open VastitasKernel VastitasKernel.LLVM

/-- For this checked closed program the original Core, both SSA stages and the
parsed control-flow module agree on the entire return value before the hosted ABI
consumes the result and projects it to a process status. -/
theorem correspondence {json main header} {req : ResourceSource.Wire.CheckedInput json main}
    (a : LLVM.ExactFlow.Artifact req header) (bytes : List UInt8)
    (parsed : LLVM.ExactFlow.parse bytes = some a.model) :
    bytes = a.model.print ∧ a.model.valid = true ∧ a.model.header = header ∧
    a.linked.exe.revision = ResourceSource.FunctionRevision.artifact
      (ResourceSource.Wire.revisionInput json) req.checked ∧
    FiniteCost.coreEntry (VastitasKernel.MidIR.PackageLink.core req) a.fuel = some (.integer a.value) ∧
    PackageLink.entry a.linked.opt a.fuel = some (.integer a.value) ∧
    PackageLink.entry a.linked.exe a.fuel = some (.integer a.value) ∧
    a.model.entryValue = some a.value ∧
    a.model.entryValue.map (fun n => (ExitMain.statusOf n).toNat) = some ((a.value % 256).toNat) := by
  have checked := LLVM.ExactFlow.parse_sound parsed
  refine ⟨checked.2, checked.1, a.target,
    (VastitasKernel.MidIR.execute_identity _ _ a.linked.executed).2.trans a.linked.revision,
    a.core, ?_, ?_, a.modeled, ?_⟩
  · simpa only [PackageLink.entry, VastitasKernel.MidIR.PackageLink.runEntry, MidIR.checked_invoke] using a.opt
  · simpa only [PackageLink.entry, VastitasKernel.MidIR.PackageLink.runEntry, MidIR.checked_invoke] using a.exe
  · simp [a.modeled, ExitMain.statusOf_exact]

/-- A checked `main` returns one integer in Core, at every sufficient fuel.
Every loop that it runs terminates (`Termination.no_repeat`). -/
theorem core_entry_total {required : Bool} (checked : Indexed.Core.Typing.CheckedModule required)
    (same : required = true) : ∃ (value : Int) (bound : Nat), ∀ fuel ≥ bound,
      FiniteCost.coreEntry checked.module fuel = some (.integer value) := by
  subst same
  obtain ⟨id, function, value, main, found, bound, evaluated⟩ :=
    IndexedProgramSafety.checked_main_total checked
  have entry := checked.entry
  simp only [Indexed.Core.Typing.MainValid, main, found] at entry
  refine ⟨value, bound, fun fuel enough => ?_⟩
  simp only [FiniteCost.coreEntry, main, found, entry.1, bind, Option.bind_some,
    Indexed.Core.Semantics.bindArguments]
  exact evaluated fuel enough

/-- What holds for a program whose loop runs past the limits of one
compilation. The published bytes are the print of one valid module, translated
from the execution phase of the request's checked Core, and that Core returns an
integer. No theorem states that the module computes the same integer: tests run
the native programs (`tests/loops.rs`). -/
theorem loop_correspondence {json main header} {req : ResourceSource.Wire.CheckedInput json main}
    (a : LLVM.ExactFlow.LoopArtifact req header) (bytes : List UInt8)
    (parsed : LLVM.ExactFlow.parse bytes = some a.model) :
    bytes = a.model.print ∧ a.model.valid = true ∧ a.model.header = header ∧
    a.linked.exe.revision = ResourceSource.FunctionRevision.artifact
      (ResourceSource.Wire.revisionInput json) req.checked ∧
    LLVM.ExactFlow.translate a.linked.exe header a.linked.outputs = some a.model ∧
    ((main && req.input.entry.isNone) = true → ∃ (value : Int) (bound : Nat), ∀ fuel ≥ bound,
      FiniteCost.coreEntry (VastitasKernel.MidIR.PackageLink.core req) fuel = some (.integer value)) := by
  have checked := LLVM.ExactFlow.parse_sound parsed
  exact ⟨checked.2, checked.1, a.target,
    (VastitasKernel.MidIR.execute_identity _ _ a.linked.executed).2.trans a.linked.revision, a.lowered,
    core_entry_total req.checked.pureProgram.compiled.core⟩

/-- The boxed ABI represents a Boolean by zero-extending its one-bit result. -/
def boolWord (b : Bool) : BitVec 32 := (BitVec.ofBool b).zeroExtend 32

open VastitasKernel.MidIR Indexed.Core.Semantics in
/-- On every pair of Boolean operands the execution opcode, the emitted model
and the i32 result of the printed icmp/zext agree, including aliased SSA slots. -/
theorem bool_comparison (different x y : Bool) (vs : Array Value) (a b fuel : Nat)
    (atA : vs[a]? = some (.boolean x)) (atB : vs[b]? = some (.boolean y))
    (call : Nat → List Value → StateT Nat Option Value) (table : Array PrimitiveCall)
    (tables : Array LLVM.ExactFlow.FiniteTable) :
    let k : Comparison := if different then .ne else .eq
    let op : LLVM.ExactFlow.Op := if different then .boolNe a b else .boolEq a b
    let bit := if different then boolWord x != boolWord y else boolWord x == boolWord y
    ∃ result : Bool,
      LLVM.ExactFlow.translateOp (.compare k .bool) [a,b] = some op ∧
      Evaluation.compareValues k .bool (.boolean x) (.boolean y) = some (.boolean result) ∧
      (LLVM.ExactFlow.evalOp call vs op table tables).run fuel = some (.boolean result, fuel) ∧
      (BitVec.ofBool bit).zeroExtend 32 = boolWord result := by
  refine ⟨if different then x != y else x == y, ?_, ?_, ?_, ?_⟩
  · cases different <;> rfl
  · cases different <;> cases x <;> cases y <;> rfl
  · cases different <;> simp [LLVM.ExactFlow.evalOp, LLVM.ExactFlow.boolean2, atA, atB] <;> rfl
  · cases different <;> cases x <;> cases y <;> rfl

open VastitasKernel.MidIR Indexed.Core.Semantics in
/-- A boxed integer comparison selects the edge, including its arguments, given by
the MidIR predicate's i32 nonzero test. Invalid slots or operands yield no edge. -/
theorem integer_comparison_branch (sort : PairElem) (k : Comparison) (vs : Array Value)
    (a b fuel : Nat) (yes no : LLVM.ExactFlow.Edge)
    (call : Nat → List Value → StateT Nat Option Value) (table : Array PrimitiveCall)
    (tables : Array LLVM.ExactFlow.FiniteTable) :
    let op := LLVM.ExactFlow.Op.exact (.compare sort k a b)
    LLVM.ExactFlow.translateOp (.compare k (pairScalar sort)) [a,b] = some op ∧
    (do
      let (value, left) ← (LLVM.ExactFlow.evalOp call vs op table tables).run fuel
      let edge ← LLVM.ExactFlow.branchEdge (vs.push value) vs.size yes no
      return (edge, left)) =
    (do
      let .boolean bit ← Evaluation.compareValues k (pairScalar sort) (← vs[a]?) (← vs[b]?) | none
      return (if boolWord bit != 0 then yes else no, fuel)) := by
  constructor
  · cases sort <;> rfl
  · have nonzero (bit : Bool) : (boolWord bit != 0) = bit := by cases bit <;> rfl
    simp only [LLVM.ExactFlow.evalOp, LLVM.ExactFlow.branchEdge, Array.getElem?_push_size,
      liftM, StateT.run, nonzero]
    cases vs[a]? with
    | none => rfl
    | some x =>
      cases vs[b]? with
      | none => rfl
      | some y =>
        simp only [bind, Option.bind]
        cases Evaluation.compareValues k (pairScalar sort) x y with
        | none => rfl
        | some v => cases v <;> rfl

/-- Compare the texts of printed lines octet by octet. -/
macro "line_texts" "[" rules:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [LLVM.ExactFlow.opLines, LLVM.ExactFlow.Line.text, LLVM.ExactFlow.separated, ← String.toList_inj, $rules,*])

open VastitasKernel.MidIR Indexed.Core.Semantics in
/-- The checked operand types select one boxed arithmetic call. The printer
borrows the two SSA slots in source order, and interpreting them in the
modeled operation gives the Core result, including division by zero. -/
theorem arithmetic_call (op : BinaryOp) (x y : VastitasKernel.MidIR.ExactFold.Scalar)
    (selected : ExactOp) (choice : ExactOp.binary op x.type y.type = some selected)
    (values : Array Value) (a b fuel : Nat)
    (atA : values[a]? = some (VastitasOracle.ExactFold.scalarValue x))
    (atB : values[b]? = some (VastitasOracle.ExactFold.scalarValue y))
    (call : Nat → List Value → StateT Nat Option Value) (table : Array PrimitiveCall)
    (tables : Array LLVM.ExactFlow.FiniteTable)
    (fs : Array LLVM.ExactFlow.Signature) (kinds : Array ExactLibrary.Kind) (fn block dst : Nat) :
    let instr := LLVM.ExactFlow.Op.exact (.apply selected [a,b])
    binaryCode (phase := .execution) op x.type y.type = some (.exactOp selected) ∧
    LLVM.ExactFlow.translateOp (.exactOp selected) [a,b] = some instr ∧
    (LLVM.ExactFlow.opLines fs kinds fn block dst instr).map LLVM.ExactFlow.Line.text =
      ["  " ++ (LLVM.ExactFlow.reg block dst).text ++ " = call ptr " ++ ExactLibrary.symbol selected.name ++
        "(ptr " ++ (LLVM.ExactFlow.reg block a).text ++ ", ptr " ++ (LLVM.ExactFlow.reg block b).text ++ ")"] ∧
    (LLVM.ExactFlow.evalOp call values instr table tables).run fuel =
      (evalBinary op (VastitasOracle.ExactFold.scalarValue x) (VastitasOracle.ExactFold.scalarValue y)).map
        (fun v => (v, fuel)) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · cases x <;> cases y <;> cases op <;> first
      | exact congrArg (Option.map (Opcode.exactOp (p := .execution))) choice
      | cases choice
  · cases selected <;>
      line_texts [LLVM.ExactFlow.stepLine, LLVM.ExactFlow.stepSymbol, LLVM.ExactFlow.stepName, ExactLibrary.symbol,
        ExactLibrary.Step.abi, ExactLibrary.Step.owned, ExactLibrary.Step.callee, ExactOp.name]
  · rw [← VastitasOracle.MidIR.exact_binary_from_core op x y selected choice]
    simp [LLVM.ExactFlow.evalOp, List.mapM_cons, atA, atB, liftM, StateT.run]
    cases Evaluation.exactValue selected
      [VastitasOracle.ExactFold.scalarValue x, VastitasOracle.ExactFold.scalarValue y] <;> rfl

open VastitasKernel.MidIR Indexed.Core.Semantics in
/-- Two operands of one represented scalar type select one operation of that
type. Its instructions read the two SSA slots in source order, carry no
fast-math flag and call nothing. Interpreting them gives the Core result. -/
theorem real_arithmetic (op : BinaryOp) (arithmetic : Arithmetic) (f : BinaryFloat.Format)
    (choice : Arithmetic.ofCore op = some arithmetic) (values : Array Value) (a b fuel x y : Nat)
    (atA : values[a]? = some (.real f x)) (atB : values[b]? = some (.real f y))
    (call : Nat → List Value → StateT Nat Option Value) (table : Array PrimitiveCall)
    (tables : Array LLVM.ExactFlow.FiniteTable)
    (fs : Array LLVM.ExactFlow.Signature) (kinds : Array ExactLibrary.Kind) (fn block dst : Nat) :
    let instr := LLVM.ExactFlow.Op.realOp f (.binary arithmetic) [a,b]
    let assign := "  " ++ (LLVM.ExactFlow.reg block dst).text ++ " = "
    let operands := LLVM.ExactFlow.realType f ++ " " ++ (LLVM.ExactFlow.reg block a).text ++ ", " ++
      (LLVM.ExactFlow.reg block b).text
    binaryCode (phase := .execution) op (.pure (.real f)) (.pure (.real f)) = some (.realOp f (.binary arithmetic)) ∧
    LLVM.ExactFlow.translateOp (.realOp f (.binary arithmetic)) [a,b] = some instr ∧
    (arithmetic ≠ .div → (LLVM.ExactFlow.opLines fs kinds fn block dst instr).map LLVM.ExactFlow.Line.text =
      [assign ++ "f" ++ arithmetic.name ++ " " ++ operands]) ∧
    (arithmetic = .div → (LLVM.ExactFlow.opLines fs kinds fn block dst instr).map LLVM.ExactFlow.Line.text =
      let place := s!"{block}_{dst}"
      ["  %zero" ++ place ++ " = fcmp oeq " ++ LLVM.ExactFlow.realType f ++ " " ++ (LLVM.ExactFlow.reg block b).text ++ ", 0.0",
       "  %product" ++ place ++ " = fmul " ++ operands, "  %quotient" ++ place ++ " = fdiv " ++ operands,
       assign ++ "select i1 %zero" ++ place ++ ", " ++ LLVM.ExactFlow.realType f ++ " %product" ++ place ++ ", " ++
         LLVM.ExactFlow.realType f ++ " %quotient" ++ place]) ∧
    (LLVM.ExactFlow.evalOp call values instr table tables).run fuel =
      (evalBinary op (.real f x) (.real f y)).map (fun v => (v, fuel)) := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · cases op <;> cases choice <;> simp [binaryCode, Arithmetic.ofCore, guard]
  · intro ordinary
    cases arithmetic <;> first
      | exact absurd rfl ordinary
      | line_texts [LLVM.ExactFlow.realLines]
  · rintro rfl
    line_texts [LLVM.ExactFlow.realLines, show toString "_" = "_" from rfl]
  · rw [← VastitasOracle.MidIR.real_binary_from_core op arithmetic f x y choice]
    simp [LLVM.ExactFlow.evalOp, List.mapM_cons, atA, atB, liftM, StateT.run]
    cases VastitasKernel.MidIR.Evaluation.realResult f (.binary arithmetic) [.real f x, .real f y] <;> rfl

open VastitasKernel.MidIR Indexed.Core.Semantics in
/-- A comparison of two represented scalars is one `fcmp`. The predicate and the
Boolean of Core read the same two SSA slots in source order. -/
theorem real_comparison (op : BinaryOp) (k : Comparison) (f : BinaryFloat.Format)
    (choice : (op, k) ∈ [(.eq, .eq), (.ne, .ne), (.lt, .lt), (.le, .le), (.gt, .gt), (.ge, .ge)])
    (values : Array Value) (a b fuel x y : Nat)
    (atA : values[a]? = some (.real f x)) (atB : values[b]? = some (.real f y))
    (call : Nat → List Value → StateT Nat Option Value) (table : Array PrimitiveCall)
    (tables : Array LLVM.ExactFlow.FiniteTable)
    (fs : Array LLVM.ExactFlow.Signature) (kinds : Array ExactLibrary.Kind) (fn block dst : Nat) :
    let instr := LLVM.ExactFlow.Op.realCompare f k a b
    binaryCode (phase := .execution) op (.pure (.real f)) (.pure (.real f)) = some (.compare k (.real f)) ∧
    LLVM.ExactFlow.translateOp (.compare k (.real f)) [a,b] = some instr ∧
    (LLVM.ExactFlow.opLines fs kinds fn block dst instr).map LLVM.ExactFlow.Line.text =
      ["  " ++ (LLVM.ExactFlow.cmpReg block dst).text ++ " = fcmp " ++ LLVM.ExactFlow.realPredicate k ++ " " ++
        LLVM.ExactFlow.realType f ++ " " ++ (LLVM.ExactFlow.reg block a).text ++ ", " ++ (LLVM.ExactFlow.reg block b).text,
       "  " ++ (LLVM.ExactFlow.reg block dst).text ++ " = " ++ "zext i1 " ++ (LLVM.ExactFlow.cmpReg block dst).text ++
         " to i32"] ∧
    (LLVM.ExactFlow.evalOp call values instr table tables).run fuel =
      (evalBinary op (.real f x) (.real f y)).map (fun v => (v, fuel)) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at choice
  rcases choice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    refine ⟨rfl, rfl, by line_texts [], ?_⟩
    simp [LLVM.ExactFlow.evalOp, atA, atB, liftM, StateT.run, VastitasKernel.MidIR.Evaluation.compareValues,
      Comparison.reals, evalBinary, evalRealBinary, guard]
    rfl

private theorem mapM_calls {α β : Type} {step : α → Option β} (left : α → Option Nat)
    (right : β → Option Nat) (agree : ∀ x y, step x = some y → left x = right y)
    {xs : List α} {ys : List β} (h : xs.mapM step = some ys) :
    xs.filterMap left = ys.filterMap right := by
  simpa only [List.filterMap_map, Function.comp_id, Function.id_comp] using
    congrArg (List.filterMap id) (Support.mapM_project left right agree h)

open VastitasKernel.MidIR in
theorem execute_calls {env f g} (h : Function.execute env f = some g) :
    VastitasKernel.MidIR.PackageLink.callIds f = VastitasKernel.MidIR.PackageLink.callIds g := by
  let symbol {p : Phase} := @VastitasKernel.MidIR.PackageLink.callSymbol? p
  have opEq (x : Op .optimization) (y : Op .execution) (step : x.execute env = some y) :
      symbol x = symbol y := by
    obtain ⟨code,args⟩ := x
    simp only [Op.execute, bind, Option.bind_eq_some_iff] at step
    obtain ⟨dest, made, last⟩ := step
    cases Option.some.inj last
    cases code <;> simp only [Opcode.execute, bind, Option.bind_eq_some_iff,
      Option.some.injEq, Option.pure_def] at made <;> try (subst dest; rfl)
    all_goals try (cases made; done)
    obtain ⟨tags, _, step⟩ := made
    split at step <;> cases step
    rfl
  have blockEq (b : MidIR.Block .optimization) (c : MidIR.Block .execution) (step : b.execute env = some c) :
      b.ops.toList.filterMap symbol = c.ops.toList.filterMap symbol := by
    simp only [Block.execute, bind, Option.bind_eq_some_iff] at step
    obtain ⟨ops, mapped, final⟩ := step
    cases Option.some.inj final
    exact mapM_calls _ _ opEq (Support.array_list_mapM mapped)
  simp only [Function.execute, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, blocks, mapped, _, _, final⟩ := h
  cases Option.some.inj final
  exact congrArg List.flatten (Support.mapM_project _ _ blockEq (Support.array_list_mapM mapped))

/-- Direct calls to other published functions in block and instruction order. -/
def callee? : LLVM.ExactFlow.Op → Option Nat
  | .invoke i _ => some i
  | _ => none

def callIds (f : LLVM.ExactFlow.Func) : List Nat :=
  f.blocks.toList.flatMap fun b => b.ops.filterMap callee?

open VastitasKernel.MidIR in
private theorem translate_op_calls (op : Op .execution) {slots table y}
    (h : LLVM.ExactFlow.translateOp op.code slots table = some y) :
    VastitasKernel.MidIR.PackageLink.callSymbol? op = callee? y := by
  unfold LLVM.ExactFlow.translateOp at h
  split at h <;> simp_all [VastitasKernel.MidIR.PackageLink.callSymbol?, callee?, Option.pure_def,
    Option.bind_eq_some_iff]
  all_goals first
    | (subst y; rfl)
    | (subst y; cases table.status <;> rfl)
    | (obtain ⟨_, _, rfl⟩ := h; rfl)
    | (obtain ⟨_, _, _, _, _, _, rfl⟩ := h; rfl)
    | (obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; rfl)

open VastitasKernel.MidIR in
private theorem translate_block_calls {f extra b i table result}
    (h : LLVM.ExactFlow.translateBlock f extra b i table = some result) :
    b.ops.toList.filterMap VastitasKernel.MidIR.PackageLink.callSymbol? = result.ops.filterMap callee? := by
  simp only [LLVM.ExactFlow.translateBlock, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, ops, mapped, _, _, final⟩ := h
  cases Option.some.inj final
  apply mapM_calls _ _ _ mapped
  intro op y step
  obtain ⟨slots, _, lowered⟩ := Option.bind_eq_some_iff.mp step
  exact translate_op_calls op lowered

open VastitasKernel.MidIR in
theorem translate_calls {env f table g} (h : LLVM.ExactFlow.translateFn env f table = some g) :
    VastitasKernel.MidIR.PackageLink.callIds f = callIds g := by
  simp only [LLVM.ExactFlow.translateFn, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, extra, _, _, _, blocks, mapped, _, _, final⟩ := h
  cases Option.some.inj final
  have projected := Support.mapM_project
    (fun (p : MidIR.Block .execution × Nat) => p.1.ops.toList.filterMap VastitasKernel.MidIR.PackageLink.callSymbol?)
    (fun (b : LLVM.ExactFlow.Block) => b.ops.filterMap callee?)
    (fun ⟨_,_⟩ _ h => translate_block_calls h) (Support.array_list_mapM mapped)
  simp only [Array.toList_zipIdx] at projected
  unfold VastitasKernel.MidIR.PackageLink.callIds callIds
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  conv => lhs; rw [← List.zipIdx_map_fst 0 f.blocks.toList, List.map_map]
  exact projected

/-- Each taken edge drops exactly one ownership for each boxed local definition.
The simultaneous phi inputs acquire one reference per boxed argument occurrence,
including repeated aliases. The entry lends its original parameters to the function. -/
theorem edge_ownership (block arity : Nat) (kinds : Array ExactLibrary.Kind) (args : List Nat) :
    (LLVM.ExactFlow.ownedSlots block arity kinds).Nodup ∧
    (∀ i, i ∈ LLVM.ExactFlow.ownedSlots block arity kinds ↔
      i < kinds.size ∧ (block ≠ 0 ∨ arity ≤ i) ∧ kinds[i]?.any (·.abi == "ptr") = true) ∧
    (∀ i, (LLVM.ExactFlow.retainedSlots args kinds).count i =
      if kinds[i]?.any (·.abi == "ptr") then args.count i else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine List.pairwise_reverse.mpr (List.Pairwise.imp Ne.symm (List.Pairwise.sublist
      (List.filter_sublist.map Prod.snd) ?_))
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' 1
  · intro i
    simp only [LLVM.ExactFlow.ownedSlots, List.mem_reverse, List.mem_map, List.mem_filter, Prod.exists,
      List.mk_mem_zipIdx_iff_getElem?, Array.getElem?_toList, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq, exists_eq_right]
    constructor
    · rintro ⟨k, found, place, pointer⟩
      exact ⟨(Array.getElem?_eq_some_iff.mp found).1, place, by simp [found, pointer]⟩
    · rintro ⟨-, place, pointer⟩
      obtain ⟨k, found, pointer⟩ := (Option.any_eq_true ..).mp pointer
      exact ⟨k, found, place, pointer⟩
  · intro i
    by_cases h : kinds[i]?.any (·.abi == "ptr")
    · simp [LLVM.ExactFlow.retainedSlots, h]
    · simp [h, List.count_eq_zero, LLVM.ExactFlow.retainedSlots]

end VastitasOracle.ExactFlow
