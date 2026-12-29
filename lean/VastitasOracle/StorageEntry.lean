import VastitasKernel.LLVM.ExactFlowProgram
import VastitasOracle.FiniteEntryEvaluation
import VastitasOracle.PackageLink
import VastitasOracle.StageValidation
import VastitasOracle.StorageLayout

set_option autoImplicit false

/-! The entry of a resource program as a function of its MidIR module.

`MidIR.StorageEntry` adds the entry after the linked functions. The entry calls
them and none calls it, so they keep their values (`invoke_withEntry`). A run in
which every storage call succeeds gives the calls of a run under every storage
runtime (`trace_host`). -/
namespace VastitasOracle.StorageEntry
open VastitasKernel VastitasKernel.MidIR VastitasKernel.MidIR.StorageEntry
open VastitasKernel.Indexed.Core.Semantics
open PackageLink (Request Linked callIds callSymbol?)
open Evaluation (observeBlock graphSteps Resolver)
open StageValidation (Extends)

/-! ## Cell addresses of a static schedule -/

/-- Decoding an address recovers exactly the in-bounds logical cell that
starts there. In particular the padding and interior bytes of a component
cannot supply the coordinates of a load. -/
theorem coordinate_iff {s : Storage.Scalar} {v : Storage.Layout} {capacity byte r c : Nat}
    (valid : Storage.checkLayout s capacity v = true) :
    CellReplay.coordinate v s byte = some (r,c) ↔ v.InDomain r c ∧ v.address s r c = byte := by
  constructor
  · intro found
    simp [CellReplay.coordinate, guard] at found
    split at found
    · simp only [Option.bind_some] at found
      split at found
      · simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at found
        obtain ⟨rfl,rfl⟩ := found
        assumption
      · contradiction
    · contradiction
  · rintro ⟨inside, rfl⟩
    have width : 0 < s.width := by cases s <;> decide
    have leading := (StorageLayout.checked_layout valid).2.2.2.2.2.1
    have pos : 0 < v.leading := by omega
    have row := (StorageLayout.physical_indices inside).1
    have lt : v.physicalRow r c < v.leading := by omega
    have offset : v.offset ≤ v.address s r c := by unfold Storage.Layout.address; omega
    have index : (v.address s r c - v.offset) / s.width =
        v.physicalRow r c + v.leading * v.physicalColumn r c := by
      rw [Storage.Layout.address, Nat.add_assoc v.offset,
        Nat.add_sub_cancel_left, ← Nat.mul_assoc, ← Nat.add_mul,
        Nat.mul_div_cancel _ width, Nat.mul_comm (v.physicalColumn r c)]
    have coords : v.logicalCell (v.physicalRow r c) (v.physicalColumn r c) = (r,c) := by
      cases h : v.transposed <;>
        simp [Storage.Layout.logicalCell, Storage.Layout.physicalRow, Storage.Layout.physicalColumn, h]
    have col : (v.physicalRow r c + v.leading * v.physicalColumn r c) / v.leading =
        v.physicalColumn r c := by
      rw [Nat.add_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt lt, Nat.add_zero]
    simp [CellReplay.coordinate, offset, Nat.ne_of_gt pos, index, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt lt, col, coords, inside, guard]

/-- A fill writes the same scalar to each cell of a checked view. -/
theorem cell_fill {s : Storage.Scalar} {v : Storage.Layout} {capacity r c : Nat}
    (valid : Storage.checkLayout s capacity v = true) (inside : v.InDomain r c)
    (id : Nat) (value : Storage.Literal) (history : List Storage.Native.Instruction) :
    CellReplay.lookupCell s id (v.address s r c) (.fill id v value :: history) =
      some (.stored value) := by
  simp [CellReplay.lookupCell, (coordinate_iff valid).2 ⟨inside, rfl⟩]

/-- A store in a checked view changes the result of a read in that view
only at the written logical indices. -/
theorem cell_store {s : Storage.Scalar} {v : Storage.Layout} {capacity r c x y : Nat}
    (valid : Storage.checkLayout s capacity v = true)
    (inside : v.InDomain r c) (written : v.InDomain x y)
    (id : Nat) (value : Storage.Literal) (history : List Storage.Native.Instruction) :
    CellReplay.lookupCell s id (v.address s r c) (.store id v x y value :: history) =
      if (r,c) = (x,y) then some (.stored value)
      else CellReplay.lookupCell s id (v.address s r c) history := by
  have same : v.address s x y = v.address s r c ↔ (r,c) = (x,y) := by
    constructor
    · intro h
      have read := (coordinate_iff valid).2 ⟨inside, rfl⟩
      have write := (coordinate_iff valid).2 ⟨written, h⟩
      exact Option.some.inj (read.symm.trans write)
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
  simp [CellReplay.lookupCell, same]

/-- A copy reads the source at the same logical indices at the time of
the copy. The layouts can have different offsets, strides or transposes. -/
theorem cell_copy {s : Storage.Scalar} {dst : Storage.Layout} {capacity r c : Nat}
    (valid : Storage.checkLayout s capacity dst = true) (inside : dst.InDomain r c)
    (src : Storage.Layout) (a b : Nat) (history : List Storage.Native.Instruction) :
    CellReplay.lookupCell s b (dst.address s r c) (.copy a src b dst :: history) =
      CellReplay.lookupCell s a (src.address s r c) history := by
  simp [CellReplay.lookupCell, (coordinate_iff valid).2 ⟨inside, rfl⟩]

/-! ## The run of a schedule -/

/-- A schedule keeps its result when its scalar bodies have more values. -/
theorem run_extends {call call' : Nat → List Value → Option Value}
    (more : ∀ i args, Extends (call i args) (call' i args)) (frame : Option Storage.Shapes.Frame)
    (slots : List (Storage.Symbol × Value)) (flow : List Storage.ValueFlow.Statement) :
    Extends (run call frame slots flow) (run call' frame slots flow) := by
  induction frame, slots, flow using run.induct call with
  | case1 | case2 => simp only [run]; exact Extends.refl _
  | case3 frame slots event rest ih =>
    simp only [run]
    refine Extends.bind (Extends.refl _) fun next => ?_
    split
    · exact Extends.bind (ih next.1) fun _ => Extends.refl _
    · exact Extends.refl _
  | case4 frame slots action rest ih =>
    simp only [run]
    exact Extends.bind ih fun _ => Extends.refl _
  | case5 frame slots name fragment arguments rest ih =>
    simp only [run]
    exact Extends.bind (Extends.refl _) fun args => Extends.bind (more fragment args) fun value => ih value
  | case6 frame slots yes no rest bit first after second | case7 frame slots yes no rest name first after second =>
    simp only [run]
    refine Extends.bind (Extends.refl _) fun choice => ?_
    split
    · exact Extends.bind first fun _ => Extends.bind after fun _ => Extends.refl _
    · exact Extends.bind second fun _ => Extends.bind after fun _ => Extends.refl _
    · exact Extends.refl _

theorem scalarValue_extends {json main} (req : Request json main) (fuel fragment : Nat) (args : List Value) :
    Extends (scalarValue req fuel fragment args) (scalarValue req (fuel + 1) fragment args) := by
  simp only [scalarValue]
  exact Extends.bind (Extends.refl _) fun _ => Extends.bind (Extends.refl _) fun _ =>
    Extends.bind (Extends.refl _) fun _ _ => FiniteEntryEvaluation.eval_succ

/-- What a source run leaves stays at every larger fuel. -/
theorem source_stable {json main} {req : Request json main} {entry : Nat} {selected : req.input.entry = some entry}
    {result : Storage.Symbol} {fuel : Nat} {out : Option Value × List Storage.Statement}
    (ran : source req entry selected result fuel = some out) (n : Nat) (enough : fuel ≤ n) :
    source req entry selected result n = some out := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le enough
  clear enough
  induction d with
  | zero => exact ran
  | succ d ih =>
    exact Extends.bind (run_extends (scalarValue_extends req (fuel + d)) _ _ _) (fun _ => Extends.refl _) _ ih

/-- Giving pure fragments more fuel cannot change the log of an earlier run,
including the values read from storage and the arm selected at each branch. -/
theorem cell_extends (host : CellReplay.Host) {call call' : CellReplay.CallValue}
    (more : ∀ budget i args, Extends (call budget i args) (call' budget i args))
    (frame : Option Storage.Shapes.Frame) (slots : CellReplay.Values) (log : CellReplay.Log)
    (flow : List Storage.ValueFlow.Statement) :
    Extends (CellReplay.run host call frame slots log flow) (CellReplay.run host call' frame slots log flow) := by
  induction frame, slots, log, flow using CellReplay.run.induct with
  | case1 | case2 => simp only [CellReplay.run]; exact Extends.refl _
  | case3 frame slots log event rest ih =>
    simp only [CellReplay.run]
    refine Extends.bind (Extends.refl _) fun next => ?_
    split
    · exact Extends.bind (ih next.1) fun _ => Extends.refl _
    · exact Extends.refl _
  | case4 frame slots log action rest ih =>
    simp only [CellReplay.run]
    exact Extends.bind (Extends.refl _) fun next => Extends.bind (ih next.1 next.2) fun _ => Extends.refl _
  | case5 frame slots log name fragment arguments rest ih =>
    simp only [CellReplay.run]
    exact Extends.bind (Extends.refl _) fun args =>
      Extends.bind (more log.remaining fragment args) fun next => ih next.1 next.2
  | case6 frame slots log cond yes no rest first after second cont =>
    cases cond <;> simp only [CellReplay.run]
    all_goals
      refine Extends.bind (Extends.refl _) fun choice => ?_
      split
      · split
        · exact Extends.bind first fun taken => Extends.bind (after taken.2) fun _ => Extends.refl _
        · exact Extends.bind second fun taken => Extends.bind (cont taken.2) fun _ => Extends.refl _
      · exact Extends.refl _

theorem cell_stable {json main} {req : Request json main} {linked : Linked req} {s : Checked linked}
    {host fuel out} (ran : CellReplay.source s fuel host = some out) (n : Nat) (enough : fuel ≤ n) :
    CellReplay.source s n host = some out := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le enough
  clear enough
  induction d with
  | zero => exact ran
  | succ d ih =>
    have more : ∀ (left i : Nat) (args : List Value),
        Extends ((scalarValue req (fuel+d) i args).map (·, left))
          ((scalarValue req (fuel+d+1) i args).map (·, left)) := by
      intro left i args
      simp only [Option.map_eq_bind]
      exact Extends.bind (scalarValue_extends req _ _ _) fun _ => Extends.refl _
    exact Extends.bind (cell_extends host more _ _ _ _) (fun _ => Extends.refl _) _ ih

/-- A plan without the conditions of its branches. -/
def unselected : List Storage.Statement → List Storage.Statement
  | [] => []
  | .action action :: rest => .action action :: unselected rest
  | .branch _ yes no :: rest => .branch true (unselected yes) (unselected no) :: unselected rest

/-- Without run-time extents, a run does not stop, and its plan is the plan that
the storage checker accepted for the entry, with the condition of the run at
each branch that the run reached. -/
theorem run_plan {call : Nat → List Value → Option Value} (frame : Option Storage.Shapes.Frame)
    (slots : List (Storage.Symbol × Value)) (flow : List Storage.ValueFlow.Statement) {out : Outcome}
    (static : Storage.Shapes.Flow.contains flow = false) (ran : run call frame slots flow = some out) :
    out.slots.isSome = true ∧ unselected out.plan = unselected (Storage.ValueFlow.project flow) := by
  induction frame, slots, flow using run.induct call generalizing out with
  | case1 => simp only [run, Option.some.injEq] at ran; simp [← ran, Storage.ValueFlow.project]
  | case2 => simp [run] at ran
  | case3 => simp [Storage.Shapes.Flow.contains] at static
  | case4 frame slots action rest ih =>
    simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
    obtain ⟨after, ran, rfl⟩ := ran
    have := ih (by simpa [Storage.Shapes.Flow.contains] using static) ran
    simp [unselected, Storage.ValueFlow.project, this]
  | case5 frame slots name fragment arguments rest ih =>
    simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
    obtain ⟨_, _, value, _, ran⟩ := ran
    have := ih value (by simpa [Storage.Shapes.Flow.contains] using static) ran
    simp [Storage.ValueFlow.project, this]
  | case6 frame slots yes no rest bit first after second | case7 frame slots yes no rest name first after second =>
    simp only [Storage.Shapes.Flow.contains, Bool.or_eq_false_iff] at static
    simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
    obtain ⟨choice, _, ran⟩ := ran
    split at ran
    all_goals first
      | (simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
         obtain ⟨taken, arm, tail, ran, rfl⟩ := ran)
      | cases ran
    · simp [unselected, Storage.ValueFlow.project, first static.1.1 arm, after static.2 ran]
    · simp [unselected, Storage.ValueFlow.project, second static.1.2 arm, after static.2 ran]

/-- A schedule using only static extents cannot stop at a guard. Selecting
branches changes no part of the original storage plan except the decisions. -/
theorem cell_plan (host : CellReplay.Host) (call : CellReplay.CallValue)
    (frame : Option Storage.Shapes.Frame) (slots : CellReplay.Values) (log : CellReplay.Log)
    (flow : List Storage.ValueFlow.Statement) {out : Outcome × CellReplay.Log}
    (static : Storage.Shapes.Flow.contains flow = false)
    (ran : CellReplay.run host call frame slots log flow = some out) :
    out.1.slots.isSome = true ∧ unselected out.1.plan = unselected (Storage.ValueFlow.project flow) := by
  induction frame, slots, log, flow using CellReplay.run.induct generalizing out with
  | case1 => simp only [CellReplay.run, Option.some.injEq] at ran; simp [← ran, Storage.ValueFlow.project]
  | case2 | case3 => simp [Storage.Shapes.Flow.contains] at static
  | case4 frame slots log action rest ih =>
    simp only [CellReplay.run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
    obtain ⟨⟨slots',log'⟩,_,⟨next,log''⟩,tail,rfl⟩ := ran
    have ok := ih slots' log' (by simpa [Storage.Shapes.Flow.contains] using static) tail
    simpa [Storage.ValueFlow.project,unselected] using ok
  | case5 frame slots log name fragment arguments rest ih =>
    simp only [CellReplay.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
    obtain ⟨_,_,⟨v,b⟩,_,ran⟩ := ran
    simpa [Storage.ValueFlow.project] using ih v b (by simpa [Storage.Shapes.Flow.contains] using static) ran
  | case6 frame slots log cond yes no rest first after second cont =>
    simp only [Storage.Shapes.Flow.contains, Bool.or_eq_false_iff] at static
    cases cond
    all_goals
      simp only [CellReplay.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
      obtain ⟨choice, _, ran⟩ := ran
      split at ran
      · split at ran
        · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
          obtain ⟨⟨arm,tag⟩, taken, ⟨last,_⟩, tail, rfl⟩ := ran
          have a := first static.1.1 taken
          have b := after tag static.2 tail
          simp only at a b
          simp [unselected, Storage.ValueFlow.project, a, b]
        · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
          obtain ⟨⟨arm,tag⟩, taken, ⟨last,_⟩, tail, rfl⟩ := ran
          have a := second static.1.2 taken
          have b := cont tag static.2 tail
          simp only at a b
          simp [unselected, Storage.ValueFlow.project, a, b]
      · cases ran

theorem cell_returns {json main} {req : Request json main} {linked : Linked req} {s : Checked linked}
    {host fuel value} (r : CellReplay.Performed s fuel host value)
    (static : Storage.Shapes.Flow.contains (context req s.entry s.selected).flow.toList = false) :
    value.isSome = true ∧ unselected r.plan =
      unselected (req.checked.execution s.entry s.selected).checked.statements := by
  have ran := r.ran
  simp only [CellReplay.source, CellReplay.execute, Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
  obtain ⟨⟨out,log⟩,run,ends⟩ := ran
  obtain ⟨returns, plan⟩ := cell_plan _ _ _ _ _ _ static run
  obtain ⟨slots, found⟩ := Option.isSome_iff_exists.mp returns
  simp only at found plan
  simp only [found, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ends
  obtain ⟨_, _, _, _, same, kept, _⟩ := ends
  exact ⟨by simpa using congrArg Option.isSome same.symm, kept ▸
    plan.trans (congrArg _ (req.checked.execution s.entry s.selected).checked.projected)⟩

/-! ## The linked functions -/

private theorem denote_congr {p : Phase} (env : Indexed.Environment) (op : Opcode p) (args : List Value)
    {r s : Resolver} (calls : ∀ t, op.callee? = some t → r.call t = s.call t)
    (primitives : r.primitive = s.primitive) : Evaluation.denote env op args r = Evaluation.denote env op args s := by
  cases op <;> first
    | rfl
    | exact congrFun (calls _ rfl) _
    | exact congrFun (congrFun primitives _) _

/-- A function reads a resolver only at the callees of its operations. -/
theorem runWith_congr {p : Phase} (env : Indexed.Environment) (f : MidIR.Function p) (args : List Value)
    {r s : Resolver} (calls : ∀ b ∈ f.blocks, ∀ op ∈ b.ops, ∀ t, op.code.callee? = some t → r.call t = s.call t)
    (primitives : r.primitive = s.primitive) : Evaluation.runWith env f r args = Evaluation.runWith env f s args := by
  have blocks : f.blocks.map (observeBlock r env) = f.blocks.map (observeBlock s env) := by
    refine Array.map_congr_left fun b hb => ?_
    have ops : b.ops.map (Evaluation.observeOp r env) = b.ops.map (Evaluation.observeOp s env) :=
      Array.map_congr_left fun op hop => congrArg (Evaluation.SemanticOp.mk op.args)
        (funext fun vs => denote_congr env op.code vs (calls b hb op hop) primitives)
    simp only [observeBlock, ops]
  simp only [Evaluation.runWith, blocks]

private theorem invoke_step {p : Phase} (m : Module p) (depth : Nat) (t : CallTarget) (args : List Value) :
    Evaluation.invoke m (depth + 1) t args = (m.functions[t.symbol]?).bind fun f =>
      if f.target = t then
        Evaluation.runWith m.env f ⟨Evaluation.invoke m depth, Evaluation.primitiveValue m⟩ args else none := by
  rw [Evaluation.invoke]
  refine congrArg _ (funext fun f => ?_)
  by_cases same : f.target = t <;> simp [same, guard]

/-- A module and the same module with a further entry give each linked function
one value for all arguments, at every call depth. The entry can call the linked
functions, and none of them calls it. -/
theorem invoke_withEntry {p : Phase} (m : Module p) (entry : MidIR.Function p)
    (closed : ∀ f ∈ m.functions, ∀ i ∈ callIds f, i < m.functions.size) (depth : Nat) :
    ∀ t : CallTarget, t.symbol < m.functions.size →
      Evaluation.invoke (withEntry m entry) depth t = Evaluation.invoke m depth t := by
  induction depth with
  | zero => intro _ _; rfl
  | succ depth ih =>
    intro t inside
    have at_ : (withEntry m entry).functions[t.symbol]? = m.functions[t.symbol]? := by
      simp [withEntry, Array.getElem?_push, Nat.ne_of_lt inside]
    have primitives : Evaluation.primitiveValue (withEntry m entry) = Evaluation.primitiveValue m := rfl
    funext args
    rw [invoke_step, invoke_step, at_, primitives]
    cases found : m.functions[t.symbol]? with
    | none => rw [Option.bind_none, Option.bind_none]
    | some f =>
      rw [Option.bind_some, Option.bind_some]
      split
      · refine runWith_congr m.env f args (fun b hb op hop callee called => ?_) rfl
        refine ih callee (closed f (Array.mem_of_getElem? found) _ ?_)
        refine List.mem_flatMap.mpr ⟨b, Array.mem_toList_iff.mpr hb,
          List.mem_filterMap.mpr ⟨op, Array.mem_toList_iff.mpr hop, ?_⟩⟩
        simp [callSymbol?, called]
      · rfl

/-! ## The run of the entry -/

/-- Semantic blocks for the given observations. With no transfers this is
definitionally the original block interpretation. -/
def observed {p : Phase} (cells : Evaluation.Cells) (resolver : Resolver) (env : Indexed.Environment)
    (b : MidIR.Block p) : Evaluation.SemanticBlock :=
  ⟨b.params, b.ops.map fun op => ⟨op.args, fun vs => Evaluation.denote env op.code vs resolver cells⟩,
    b.term, b.ops.toList.flatMap Evaluation.opExtents⟩

/-- In a typed function, a failed storage call leads to an empty block that ends
in `fail`. -/
theorem stops_of_typed (cells : Evaluation.Cells) {p : Phase} {env : Indexed.Environment} {f : MidIR.Function p} (typed : f.typed env = true)
    (resolver : Resolver) : HostRun.Stops (f.blocks.map (observed cells resolver env)) := by
  intro i block site normal failed at_ term
  simp only [Array.getElem?_map, Option.map_eq_some_iff] at at_
  obtain ⟨b, at_, rfl⟩ := at_
  simp only [observed] at term
  simp only [Function.typed, Bool.and_eq_true, List.all_eq_true] at typed
  have here := (typed.2 (b, i) (List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using at_))).2
  simp only [term, Bool.and_eq_true, Function.stops, List.isEmpty_iff, Option.any_eq_true] at here
  obtain ⟨_, noArgs, target, found, ⟨noParams, noOps⟩, stop⟩ := here
  refine ⟨noArgs, ?_⟩
  split at stop
  next token last =>
    refine ⟨token, ?_⟩
    obtain ⟨params, ops, term⟩ := target
    simp only [Array.isEmpty_iff] at noParams noOps last
    subst noParams noOps last
    simp [found, observed]
  next => cases stop

/-- A run of a typed function in which every storage call succeeds gives its
run under every storage runtime: the calls in the same order up to the first
failure, and the same end when no call fails. -/
theorem trace_host (cells : Evaluation.Cells) {env : Indexed.Environment} {f : MidIR.Function .execution} (typed : f.typed env = true)
    {resolver : Resolver} {args : List Value} {t : Evaluation.Trace}
    (trace : Evaluation.traceGraph (f.blocks.map (observed cells resolver env)) args = some t) {σ : Type} (host : HostRun.Host σ) (state : σ) :
    HostRun.go host (f.blocks.map (observed cells resolver env))
      (graphSteps (f.blocks.map (observed cells resolver env))) 0 {} args state =
        some (HostRun.runCalls host t.value state t.calls) := by
  obtain ⟨calls, same, runs⟩ := HostRun.go_trace (stops_of_typed cells typed resolver) _ _ _ _ _ _ trace
  have same : t.calls = calls := same
  subst same
  exact runs host state

private theorem guard_true {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  simp only [guard] at h
  split at h
  · assumption
  · cases h

/-- The execution phase keeps the declaration, the signature and the symbol of
the entry, and both phases pass the checks of a function. -/
theorem perform_identity {env : Indexed.Environment} {f : MidIR.Function .optimization}
    {places : List (StorageEffects.Site Storage.Symbol)} {out : MidIR.Function .execution}
    (h : Function.perform env f places = some out) :
    out.target = f.target ∧ out.params = f.params ∧ out.result = f.result ∧ validFunction env f = true ∧
      validFunction env out = true := by
  simp only [Function.perform, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨_, valid, state, _, _, _, h⟩ := h
  have valid := guard_true valid
  split at h
  all_goals
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, checked, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, valid, guard_true checked⟩

/-- The value of a traced entry is the value of the entry of the module. An
entry that stops has none. -/
theorem entry_of_trace {p : Phase} {m : Module p} {depth : Nat} {t : Evaluation.Trace}
    (own : ∀ i f, m.entry = some i → m.functions[i]? = some f → f.target.symbol = i)
    (trace : traceEntry m depth = some t) : PackageLink.runEntry m depth = t.value := by
  cases depth with
  | zero => cases trace
  | succ depth =>
    simp only [traceEntry, Option.bind_eq_bind, Option.bind_eq_some_iff] at trace
    obtain ⟨i, entry, f, at_, trace⟩ := trace
    simp only [PackageLink.runEntry, entry, at_, Option.bind_eq_bind, Option.bind_some]
    rw [invoke_step, own i f entry at_, at_, Option.bind_some, ite_eq_left rfl]
    exact congrArg (Option.bind · Evaluation.Trace.value) trace

/-- Both phases of a linked module have the same number of functions. -/
theorem linked_size {json main} {req : Request json main} (linked : Linked req) :
    linked.exe.functions.size = linked.opt.functions.size := by
  have executed := linked.executed
  simp only [Module.execute, Option.bind_eq_bind, Option.bind_eq_some_iff] at executed
  obtain ⟨_, _, functions, mapped, out⟩ := executed
  rw [← Option.some.inj out]
  simpa using (Support.mapM_some_index (Support.array_list_mapM mapped)).1

private theorem own_symbol {p : Phase} (m : Module p) (f : MidIR.Function p) (symbol : f.target.symbol = m.functions.size) :
    ∀ i g, (withEntry m f).entry = some i → (withEntry m f).functions[i]? = some g → g.target.symbol = i := by
  intro i g entry at_
  cases Option.some.inj entry
  simp only [withEntry, Array.getElem?_push_size, Option.some.injEq] at at_
  exact at_ ▸ symbol

variable {json : Lean.Json} {main : Bool} {req : Request json main} {linked : Linked req}

theorem performed_symbol (s : Checked linked) : s.performed.target.symbol = linked.exe.functions.size := by
  rw [(perform_identity s.phase).1, linked_size]
  rfl

/-- The source and both phases of a resource entry return one integer, or none of
them has a value because a guard stops the source run. The source keeps its end
and its plan at every larger fuel. -/
theorem entry_values {s : Checked linked} {fuel : Nat} {value : Option Int} (r : Performed s fuel value) :
    (∀ n ≥ fuel, source req s.entry s.selected s.result n = some (value.map .integer, r.plan)) ∧
    PackageLink.runEntry s.opt fuel = value.map .integer ∧ PackageLink.runEntry s.exe fuel = value.map .integer :=
  ⟨source_stable r.ran, (entry_of_trace (own_symbol _ _ rfl) r.optRan).trans r.optValue,
    (entry_of_trace (own_symbol _ _ (performed_symbol s)) r.exeRan).trans r.exeValue⟩

/-- The storage calls of an entry under every storage runtime. The execution
phase performs the calls that the storage checker resolves for the plan of the
source run, in order, up to the first failure. Without a failure it ends as the
source does: with its value, or at a guard. -/
theorem entry_host {s : Checked linked} {fuel : Nat} {value : Option Int} (r : Performed s fuel value) :
    ∃ depth, fuel = depth + 1 ∧ ∀ {σ : Type} (host : HostRun.Host σ) (state : σ),
      let blocks := s.performed.blocks.map
        (observeBlock ⟨Evaluation.invoke s.exe depth, Evaluation.primitiveValue s.exe⟩ s.exe.env)
      HostRun.go host blocks (graphSteps blocks) 0 {} [] state =
        some (HostRun.runCalls host (value.map .integer) state r.calls) := by
  have trace := r.exeRan
  cases fuel with
  | zero => cases trace
  | succ depth =>
    refine ⟨depth, rfl, fun host state => ?_⟩
    have at_ : s.exe.functions[linked.exe.functions.size]? = some s.performed := Array.getElem?_push_size
    simp only [traceEntry, show s.exe.entry = some linked.exe.functions.size from rfl, Option.bind_eq_bind,
      Option.bind_some, at_] at trace
    have valid := (perform_identity s.phase).2.2.2.2
    simp only [validFunction, Bool.and_eq_true] at valid
    have env : s.exe.env = linked.opt.env := (execute_identity _ _ linked.executed).1
    exact (trace_host Evaluation.noCells (env ▸ valid.1.1) trace host state).trans (by rw [r.performed, r.exeValue])

theorem cell_host {host : CellReplay.Host} {s : Checked linked} {fuel : Nat} {value : Option Int} (r : CellReplay.Performed s fuel host value) :
    ∃ depth, fuel = depth + 1 ∧ ∀ {σ : Type} (host : HostRun.Host σ) (state : σ),
      let blocks := s.performed.blocks.map
        (observed r.log.cells ⟨Evaluation.invoke s.exe depth, Evaluation.primitiveValue s.exe⟩ s.exe.env)
      HostRun.go host blocks (graphSteps blocks) 0 {} [] state =
        some (HostRun.runCalls host (value.map .integer) state r.calls) := by
  have trace := r.exeRan
  cases fuel with
  | zero => cases trace
  | succ depth =>
    refine ⟨depth, rfl, fun host state => ?_⟩
    have at_ : s.exe.functions[linked.exe.functions.size]? = some s.performed := Array.getElem?_push_size
    simp only [CellReplay.trace, show s.exe.entry = some linked.exe.functions.size from rfl, Option.bind_eq_bind,
      Option.bind_some, at_] at trace
    have valid := (perform_identity s.phase).2.2.2.2
    simp only [validFunction, Bool.and_eq_true] at valid
    have env : s.exe.env = linked.opt.env := (execute_identity _ _ linked.executed).1
    exact (trace_host r.log.cells (env ▸ valid.1.1) trace host state).trans (by rw [r.performed, r.exeValue])

end VastitasOracle.StorageEntry
