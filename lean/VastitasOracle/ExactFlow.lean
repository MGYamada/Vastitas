import VastitasKernel.LLVM.ExactFlowProgram
import VastitasOracle.FiniteEntryEvaluation
import VastitasOracle.PackageLink
import VastitasOracle.IndexedProgramSafety
import VastitasOracle.StorageEntry

set_option autoImplicit false

namespace VastitasOracle.ExactFlow
open VastitasKernel VastitasKernel.LLVM

open VastitasKernel.LLVM.ExactFlow (Assembled) in
/-- The modules of a request have the revision and the declarations of its
checked source. -/
theorem assembled_identity {json main} {req : ResourceSource.Wire.CheckedInput json main}
    {linked : VastitasKernel.MidIR.PackageLink.Linked req} (a : Assembled linked) :
    a.exe.revision = ResourceSource.FunctionRevision.artifact (ResourceSource.Wire.revisionInput json) req.checked ∧
    a.opt.revision = a.exe.revision ∧ a.exe.env = linked.opt.env ∧ a.opt.env = linked.opt.env := by
  have executed := VastitasKernel.MidIR.execute_identity _ _ linked.executed
  cases a with
  | functions => exact ⟨linked.executedRevision, executed.2.symm, executed.1, rfl⟩
  | entry => exact ⟨linked.executedRevision, executed.2.symm, executed.1, rfl⟩

/-- The published bytes are the print of one valid module, translated from the
execution phase of the request's checked Core. -/
theorem published {json main header} {req : ResourceSource.Wire.CheckedInput json main}
    (a : LLVM.ExactFlow.Artifact req header) (bytes : List UInt8)
    (parsed : LLVM.ExactFlow.parse bytes = some a.model) :
    bytes = a.model.print ∧ a.model.valid = true ∧ a.model.header = header ∧
    a.exe.revision = ResourceSource.FunctionRevision.artifact
      (ResourceSource.Wire.revisionInput json) req.checked ∧
    LLVM.ExactFlow.translate a.exe header a.linked.outputs (LLVM.ExactFlow.exportNames req a.exe) =
      some a.model :=
  have checked := LLVM.ExactFlow.parse_sound parsed
  ⟨checked.2, checked.1, a.target, (assembled_identity a.assembled).1, a.lowered⟩

open VastitasKernel.LLVM.ExactFlow (Assembled) in
/-- The value that the source of a program returns. Each Core body has `fuel`
evaluation steps: the function `main`, or each scalar body in the schedule of a
resource entry. -/
def sourceEntry {json main} {req : ResourceSource.Wire.CheckedInput json main}
    {linked : VastitasKernel.MidIR.PackageLink.Linked req} (a : Assembled linked) (fuel : Nat) :
    Option Indexed.Core.Semantics.Value :=
  match a with
  | .functions _ => FiniteCost.coreEntry (VastitasKernel.MidIR.PackageLink.core req) fuel
  | .entry s => (VastitasKernel.MidIR.StorageEntry.source req s.entry s.selected s.result fuel).bind Prod.fst

/-- For a program that runs within the limits of one compilation, the original
source, both SSA stages and the parsed module agree on the entire return value
before the host consumes the result and projects it to a process status. The
source returns that value at every larger fuel. The value of a resource entry is
the one of a run in which every storage call succeeds. -/
theorem correspondence {json main header} {req : ResourceSource.Wire.CheckedInput json main}
    (a : LLVM.ExactFlow.Program req header) (run : LLVM.ExactFlow.Evaluated a.assembled a.model) :
    (∀ n ≥ run.fuel, sourceEntry a.assembled n = some (.integer run.value)) ∧
    PackageLink.entry a.opt run.fuel = some (.integer run.value) ∧
    PackageLink.entry a.exe run.fuel = some (.integer run.value) ∧
    a.model.entryValue = some run.value ∧
    a.model.entryValue.map (fun n => (exitStatus n).toNat) = some ((run.value % 256).toNat) := by
  have entry {p : VastitasKernel.MidIR.Phase} (m : VastitasKernel.MidIR.Module p) (depth : Nat) :
      PackageLink.entry m depth = VastitasKernel.MidIR.PackageLink.runEntry m depth := by
    simp only [PackageLink.entry, VastitasKernel.MidIR.PackageLink.runEntry, MidIR.checked_invoke]
  have stages : (∀ n ≥ run.fuel, sourceEntry a.assembled n = some (.integer run.value)) ∧
      VastitasKernel.MidIR.PackageLink.runEntry a.opt run.fuel = some (.integer run.value) ∧
      VastitasKernel.MidIR.PackageLink.runEntry a.exe run.fuel = some (.integer run.value) := by
    obtain ⟨fuel, _, value, _, stages⟩ := run
    dsimp only
    show _ ∧ VastitasKernel.MidIR.PackageLink.runEntry a.assembled.opt fuel = _ ∧
      VastitasKernel.MidIR.PackageLink.runEntry a.assembled.exe fuel = _
    generalize a.assembled = assembled at stages
    cases assembled with
    | functions =>
      obtain ⟨core, opt, exe⟩ := stages
      exact ⟨fun n enough => FiniteEntryEvaluation.entry_stable _ core n enough, opt, exe⟩
    | entry s =>
      obtain ⟨source, opt, exe⟩ := StorageEntry.entry_values stages
      exact ⟨fun n enough => by simp [sourceEntry, source n enough], opt, exe⟩
  exact ⟨stages.1, (entry _ _).trans stages.2.1, (entry _ _).trans stages.2.2, run.modeled,
    by simp [run.modeled, exitStatus_exact]⟩

/-- A checked `main` returns one integer in Core, at every sufficient fuel.
Every loop that it runs terminates (`Termination.repeat_decreases`). -/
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
    (narrow : Bool) (fs : Array LLVM.ExactFlow.Signature) (kinds : Array ExactLibrary.Kind) (fn block dst : Nat) :
    let instr := LLVM.ExactFlow.Op.exact (.apply selected [a,b])
    binaryCode (phase := .execution) op x.type y.type = some (.exactOp selected) ∧
    LLVM.ExactFlow.translateOp (.exactOp selected) [a,b] = some instr ∧
    (LLVM.ExactFlow.opLines narrow fs tables kinds fn block dst instr).map LLVM.ExactFlow.Line.text =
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
    (narrow : Bool) (fs : Array LLVM.ExactFlow.Signature) (kinds : Array ExactLibrary.Kind) (fn block dst : Nat) :
    let instr := LLVM.ExactFlow.Op.realOp f (.binary arithmetic) [a,b]
    let assign := "  " ++ (LLVM.ExactFlow.reg block dst).text ++ " = "
    let operands := LLVM.ExactFlow.realType f ++ " " ++ (LLVM.ExactFlow.reg block a).text ++ ", " ++
      (LLVM.ExactFlow.reg block b).text
    binaryCode (phase := .execution) op (.pure (.real f)) (.pure (.real f)) = some (.realOp f (.binary arithmetic)) ∧
    LLVM.ExactFlow.translateOp (.realOp f (.binary arithmetic)) [a,b] = some instr ∧
    (arithmetic ≠ .div → (LLVM.ExactFlow.opLines narrow fs tables kinds fn block dst instr).map LLVM.ExactFlow.Line.text =
      [assign ++ "f" ++ arithmetic.name ++ " " ++ operands]) ∧
    (arithmetic = .div → (LLVM.ExactFlow.opLines narrow fs tables kinds fn block dst instr).map LLVM.ExactFlow.Line.text =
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
    (narrow : Bool) (fs : Array LLVM.ExactFlow.Signature) (kinds : Array ExactLibrary.Kind) (fn block dst : Nat) :
    let instr := LLVM.ExactFlow.Op.realCompare f k a b
    binaryCode (phase := .execution) op (.pure (.real f)) (.pure (.real f)) = some (.compare k (.real f)) ∧
    LLVM.ExactFlow.translateOp (.compare k (.real f)) [a,b] = some instr ∧
    (LLVM.ExactFlow.opLines narrow fs tables kinds fn block dst instr).map LLVM.ExactFlow.Line.text =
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

open VastitasKernel.MidIR Indexed.Core.Semantics in
/-- An integer literal that only the process status observes. Its one line holds
the literal modulo 256, which an `i32` represents, and the whole literal in a
comment. The model gives the integer of the source. -/
theorem status_literal (n : Int) (values : Array Value) (fuel : Nat)
    (call : Nat → List Value → StateT Nat Option Value) (table : Array PrimitiveCall)
    (tables : Array LLVM.ExactFlow.FiniteTable) (narrow : Bool) (fs : Array LLVM.ExactFlow.Signature)
    (kinds : Array ExactLibrary.Kind) (fn block dst : Nat) :
    let instr := LLVM.ExactFlow.Op.status n
    LLVM.ExactFlow.translateOp (.integer n) [] {status := true} = some instr ∧
    (LLVM.ExactFlow.opLines narrow fs tables kinds fn block dst instr).map LLVM.ExactFlow.Line.text =
      ["  " ++ (LLVM.ExactFlow.reg block dst).text ++ " = sub i32 " ++ toString (n % 256).toNat ++ ", 0 ; status " ++
        toString n] ∧
    (n % 256).toNat < 256 ∧
    (LLVM.ExactFlow.evalOp call values instr table tables).run fuel = some (.integer n, fuel) := by
  refine ⟨rfl, ?_, by omega, rfl⟩
  line_texts [exitStatus_exact]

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

/-! ### Linked functions and the resource entry

A resource entry stands after the linked functions, and none of them calls it.
Each linked function thus keeps its symbol and its values in the whole module. -/

section Assembled
open VastitasKernel.MidIR VastitasKernel.MidIR.PackageLink
open VastitasKernel.LLVM.ExactFlow (Assembled)

variable {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req}

private theorem opt_closed (linked : Linked req) :
    ∀ f ∈ linked.opt.functions, ∀ i ∈ callIds f, i < linked.opt.functions.size := by
  have executed := linked.executed
  simp only [Module.execute, bind, Option.bind_eq_some_iff, guard] at executed
  obtain ⟨_, checks, -⟩ := executed
  split at checks
  next ok =>
    simp only [validSymbols, Bool.and_eq_true, Module.linked, Array.all_eq_true_iff_forall_mem] at ok
    intro f mem i called
    obtain ⟨b, hb, called⟩ := List.mem_flatMap.mp called
    obtain ⟨op, hop, called⟩ := List.mem_filterMap.mp called
    obtain ⟨target, callee, rfl⟩ := Option.map_eq_some_iff.mp called
    have link := ok.1 f mem b (Array.mem_toList_iff.mp hb) op (Array.mem_toList_iff.mp hop)
    simp only [callee, Option.all_some, Option.any_eq_true] at link
    obtain ⟨_, found, _⟩ := link
    exact (Array.getElem?_eq_some_iff.mp found).1
  next => cases checks

private theorem exe_closed (linked : Linked req) :
    ∀ f ∈ linked.exe.functions, ∀ i ∈ callIds f, i < linked.exe.functions.size := by
  intro f mem i called
  have executed := linked.executed
  simp only [Module.execute, bind, Option.bind_eq_some_iff] at executed
  obtain ⟨_, _, fs, mapped, out⟩ := executed
  obtain ⟨k, at_⟩ := Array.mem_iff_getElem?.mp mem
  have step := (Support.mapM_some_index (Support.array_list_mapM mapped)).2 k
  rw [← Option.some.inj out] at at_
  simp only [Array.getElem?_toList, at_] at step
  obtain ⟨g, found, step⟩ := Option.bind_eq_some_iff.mp step
  rw [← execute_calls step] at called
  rw [StorageEntry.linked_size]
  exact opt_closed linked g (Array.mem_of_getElem? (by simpa using found)) i called

theorem assembled_functions (a : Assembled linked) :
    (∀ (i : Nat) f, linked.opt.functions[i]? = some f → a.opt.functions[i]? = some f) ∧
    ∀ (i : Nat) f, linked.exe.functions[i]? = some f → a.exe.functions[i]? = some f := by
  have pushed {p : Phase} (fs : Array (MidIR.Function p)) (g : MidIR.Function p) (i : Nat) f (at_ : fs[i]? = some f) :
      (fs.push g)[i]? = some f := by
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp at_).1), at_]
  cases a with
  | functions => exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  | entry s => exact ⟨pushed _ _, pushed _ _⟩

/-- A linked function has the same values in the whole module, for all arguments
and at every call depth. -/
theorem assembled_invoke (a : Assembled linked) (depth : Nat) (t : CallTarget)
    (inside : t.symbol < linked.exe.functions.size) :
    Evaluation.invoke a.opt depth t = Evaluation.invoke linked.opt depth t ∧
    Evaluation.invoke a.exe depth t = Evaluation.invoke linked.exe depth t := by
  cases a with
  | functions => exact ⟨rfl, rfl⟩
  | entry s =>
    exact ⟨StorageEntry.invoke_withEntry _ _ (opt_closed linked) depth t (StorageEntry.linked_size linked ▸ inside),
      StorageEntry.invoke_withEntry _ _ (exe_closed linked) depth t inside⟩

end Assembled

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
theorem translate_calls {env f table exported g} (h : LLVM.ExactFlow.translateFn env f table exported = some g) :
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

/-- The positions that a test of the elements selects, in their order. -/
private theorem positions {α : Type} (xs : List α) (test : α × Nat → Bool) : (xs.zipIdx.filter test).map (·.2) =
    (List.range xs.length).filter fun s => (xs.zipIdx.map test)[s]? == some true := by
  have same : xs.zipIdx.filter test =
      xs.zipIdx.filter ((fun s => (xs.zipIdx.map test)[s]? == some true) ∘ Prod.snd) :=
    List.filter_congr fun (x,s) mem => by
      have at_ : xs.zipIdx[s]? = some (x,s) := by
        simpa using List.mk_mem_zipIdx_iff_getElem?.mp mem
      simp only [Function.comp, List.getElem?_map, at_, Option.map_some]
      cases test (x,s) <;> rfl
  rw [same, ← List.filter_map, List.zipIdx_map_snd, List.range_eq_range']

private theorem owned_slots (block arity : Nat) (kinds : Array ExactLibrary.Kind) :
    LLVM.ExactFlow.ownedSlots block arity kinds = ((List.range kinds.size).filter fun s =>
      (LLVM.ExactFlow.heldSlots block arity kinds)[s]? == some true).reverse := by
  simp only [LLVM.ExactFlow.ownedSlots, LLVM.ExactFlow.heldSlots, positions, Array.length_toList, List.getElem?_toArray]

/-- The balance of one pass over the arguments. -/
private theorem pass_balance (kinds : Array ExactLibrary.Kind) (s : Nat) : ∀ (args : List Nat) (held : Array Bool),
    (∀ i : Nat, held[i]? = some true → Option.any (·.abi == "ptr") kinds[i]? = true) →
    let out := LLVM.ExactFlow.passSlots kinds held args
    out.1.count s + (if held[s]? = some true then 1 else 0) =
      (if out.2[s]? = some true then 1 else 0) + if kinds[s]?.any (·.abi == "ptr") then args.count s else 0
  | [], held, _ => by
    by_cases h : held[s]? = some true <;> simp [LLVM.ExactFlow.passSlots, h]
  | a :: rest, held, boxed => by
    simp only [LLVM.ExactFlow.passSlots]
    split
    next holds =>
      have holds : held[a]? = some true := by simpa using holds
      have ih := pass_balance kinds s rest (held.setIfInBounds a false) (fun i h => by
        rw [Array.getElem?_setIfInBounds] at h
        split at h
        · split at h <;> simp at h
        · exact boxed i h)
      have bound : a < held.size := (Array.getElem?_eq_some_iff.mp holds).1
      by_cases same : a = s
      · subst same
        simp only [Array.getElem?_setIfInBounds, bound, ite_true, holds, boxed a holds, List.count_cons_self] at ih ⊢
        simp at ih
        omega
      · simp only [Array.getElem?_setIfInBounds, same, ite_false] at ih
        simpa [List.count_cons, same] using ih
    next free =>
      have ih := pass_balance kinds s rest held boxed
      by_cases same : a = s
      · subst same
        by_cases pointer : kinds[a]?.any (·.abi == "ptr") = true
        · simp only [pointer, ite_true, List.count_cons_self] at ih ⊢
          omega
        · simpa [pointer] using ih
      · split <;> simpa [List.count_cons, same] using ih

private theorem pass_left (kinds : Array ExactLibrary.Kind) (s : Nat) : ∀ (args : List Nat) (held : Array Bool),
    (LLVM.ExactFlow.passSlots kinds held args).2[s]? = some true → held[s]? = some true
  | [], _, h => h
  | a :: rest, held, h => by
    simp only [LLVM.ExactFlow.passSlots] at h
    split at h
    · have := pass_left kinds s rest _ h
      rw [Array.getElem?_setIfInBounds] at this
      split at this
      · split at this <;> simp at this
      · exact this
    · exact pass_left kinds s rest held h

private theorem pass_size (kinds : Array ExactLibrary.Kind) : ∀ (args : List Nat) (held : Array Bool),
    (LLVM.ExactFlow.passSlots kinds held args).2.size = held.size
  | [], _ => rfl
  | a :: rest, held => by
    simp only [LLVM.ExactFlow.passSlots]
    split
    · simpa using pass_size kinds rest (held.setIfInBounds a false)
    · exact pass_size kinds rest held

/-- An exit releases the references of the block that it does not pass on. -/
private theorem exit_slots (block arity : Nat) (kinds : Array ExactLibrary.Kind) (args : List Nat) :
    let left := (LLVM.ExactFlow.passSlots kinds (LLVM.ExactFlow.heldSlots block arity kinds) args).2
    (LLVM.ExactFlow.exitSlots block arity kinds args).2 =
      (LLVM.ExactFlow.ownedSlots block arity kinds).filter fun s => left[s]? == some true := by
  intro left
  have size : left.size = kinds.size := by
    simp [left, pass_size, LLVM.ExactFlow.heldSlots]
  have flags : left.toList.zipIdx.map (·.1) = left.toList := by simp
  have released : (LLVM.ExactFlow.exitSlots block arity kinds args).2 =
      ((left.toList.zipIdx.filter (·.1)).map (·.2)).reverse := rfl
  rw [released, owned_slots, positions, flags, List.filter_reverse, List.filter_filter, Array.length_toList, size]
  congr 1
  refine List.filter_congr fun s _ => ?_
  rw [Array.getElem?_toList, Bool.eq_iff_iff, Bool.and_eq_true]
  exact ⟨fun h => ⟨h, by simpa using pass_left kinds s args _ (by simpa using h)⟩, And.left⟩

/-- Every boxed slot of a block except the borrowed parameters of the entry owns
one reference. An exit turns the references of the block into one for each boxed
argument occurrence, repeated aliases included: what the block owns together
with what the exit retains is what the exit passes together with what it
releases. It releases only references that the block still holds. -/
theorem edge_ownership (block arity : Nat) (kinds : Array ExactLibrary.Kind) (args : List Nat) :
    let owned := LLVM.ExactFlow.ownedSlots block arity kinds
    let exit := LLVM.ExactFlow.exitSlots block arity kinds args
    owned.Nodup ∧
    (∀ i, i ∈ owned ↔ i < kinds.size ∧ (block ≠ 0 ∨ arity ≤ i) ∧ kinds[i]?.any (·.abi == "ptr") = true) ∧
    exit.2.Sublist owned ∧
    ∀ i, owned.count i + exit.1.count i =
      (if kinds[i]?.any (·.abi == "ptr") then args.count i else 0) + exit.2.count i := by
  have nodup : (LLVM.ExactFlow.ownedSlots block arity kinds).Nodup := by
    refine List.pairwise_reverse.mpr (List.Pairwise.imp Ne.symm (List.Pairwise.sublist
      (List.filter_sublist.map Prod.snd) ?_))
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' 1
  have member : ∀ i, i ∈ LLVM.ExactFlow.ownedSlots block arity kinds ↔
      i < kinds.size ∧ (block ≠ 0 ∨ arity ≤ i) ∧ kinds[i]?.any (·.abi == "ptr") = true := by
    intro i
    simp only [LLVM.ExactFlow.ownedSlots, List.mem_reverse, List.mem_map, List.mem_filter, Prod.exists,
      List.mk_mem_zipIdx_iff_getElem?, Array.getElem?_toList, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq, exists_eq_right]
    constructor
    · rintro ⟨k, found, place, pointer⟩
      exact ⟨(Array.getElem?_eq_some_iff.mp found).1, place, by simp [found, pointer]⟩
    · rintro ⟨-, place, pointer⟩
      obtain ⟨k, found, pointer⟩ := (Option.any_eq_true ..).mp pointer
      exact ⟨k, found, place, pointer⟩
  have released := exit_slots block arity kinds args
  refine ⟨nodup, member, by rw [released]; exact List.filter_sublist, fun i => ?_⟩
  have held (j : Nat) : (LLVM.ExactFlow.heldSlots block arity kinds)[j]? = some true ↔
      j ∈ LLVM.ExactFlow.ownedSlots block arity kinds := by
    rw [owned_slots]
    simp only [List.mem_reverse, List.mem_filter, List.mem_range, beq_iff_eq]
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    simpa [LLVM.ExactFlow.heldSlots] using (Array.getElem?_eq_some_iff.mp h).1
  have balance := pass_balance kinds i args (LLVM.ExactFlow.heldSlots block arity kinds)
    (fun j h => ((member j).mp ((held j).mp h)).2.2)
  have kept := pass_left kinds i args (LLVM.ExactFlow.heldSlots block arity kinds)
  simp only [held] at balance kept
  rw [released, show (LLVM.ExactFlow.exitSlots block arity kinds args).1 = (LLVM.ExactFlow.passSlots kinds
    (LLVM.ExactFlow.heldSlots block arity kinds) args).1 from rfl]
  have once : (LLVM.ExactFlow.ownedSlots block arity kinds).count i =
      if i ∈ LLVM.ExactFlow.ownedSlots block arity kinds then 1 else 0 := by
    split
    · exact Nat.le_antisymm (List.nodup_iff_count.mp nodup i) (List.count_pos_iff.mpr ‹_›)
    · exact List.count_eq_zero.mpr ‹_›
  generalize LLVM.ExactFlow.passSlots kinds _ args = out at balance kept ⊢
  by_cases left : out.2[i]? = some true
  · rw [List.count_filter (by simpa using left), once, ite_eq_left (kept left)]
    simp only [left, kept left, ite_true] at balance ⊢
    omega
  · rw [show (List.filter _ _).count i = 0 from List.count_eq_zero.mpr (by simp [left]), once]
    simp only [left, ite_false] at balance ⊢
    omega

end VastitasOracle.ExactFlow
