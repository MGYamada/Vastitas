import VastitasOracle.MidIR
import VastitasKernel.LLVM.ExitStatus

set_option autoImplicit false

/-! Runs of a MidIR graph under a storage runtime.

A storage call of the execution phase ends its block. The runtime decides
whether the call succeeds, and the run follows the normal or the failure edge.
`go` interprets the blocks for any runtime. A run in which every call succeeds
determines all others: each runtime performs the same calls in order up to its
first failure (`go_trace`). -/
namespace VastitasOracle.HostRun
open VastitasKernel VastitasKernel.MidIR
open VastitasKernel.Indexed.Core.Semantics
open MidIR.StorageEffects (Call)
open MidIR.Evaluation (SemanticBlock)

/-- A storage runtime: the next state and whether the call succeeded. A state
that counts calls gives any sequence of responses. -/
abbrev Host (σ : Type) := σ → Call → σ × Bool

/-- The runtime in which every call succeeds. -/
def accept : Host Unit := fun _ _ => ((), true)

/-- What a run leaves: the calls in order, and its value unless a failed call
stopped it. -/
abbrev Outcome (α : Type) := List Call × Option α

/-- Perform the calls of an ordered list up to the first failure. The result
exists when all of them succeed. -/
def runCalls {σ α : Type} (host : Host σ) (result : α) : σ → List Call → Outcome α
  | _, [] => ([], some result)
  | state, call :: rest => match host state call with
    | (next, true) => (call :: (runCalls host result next rest).1, (runCalls host result next rest).2)
    | (_, false) => ([call], none)

theorem runCalls_accept {α : Type} (result : α) : ∀ calls, runCalls accept result () calls = (calls, some result)
  | [] => rfl
  | call :: rest => by
    change (call :: (runCalls accept result () rest).1, (runCalls accept result () rest).2) = _
    rw [runCalls_accept result rest]

/-- The performed calls are a prefix of the list. A run without a value stopped
at its last call, which failed. -/
theorem runCalls_prefix {σ α : Type} (host : Host σ) (result : α) : ∀ calls state,
    (runCalls host result state calls).1 <+: calls ∧
      ((runCalls host result state calls).2 = some result ∧ (runCalls host result state calls).1 = calls ∨
        (runCalls host result state calls).2 = none ∧ (runCalls host result state calls).1 ≠ [])
  | [], _ => ⟨List.prefix_refl _, .inl ⟨rfl, rfl⟩⟩
  | call :: rest, state => by
    simp only [runCalls]
    split
    next next _ =>
      obtain ⟨before, out⟩ := runCalls_prefix host result rest next
      refine ⟨List.cons_prefix_cons.mpr ⟨rfl, before⟩, ?_⟩
      rcases out with ⟨value, all⟩ | ⟨stopped, _⟩
      · exact .inl ⟨value, by simp [all]⟩
      · exact .inr ⟨stopped, by simp⟩
    next => exact ⟨List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩, .inr ⟨rfl, by simp⟩⟩

/-! ## Graphs -/

abbrev Frame := Std.HashMap Ref Value

/-- The values after the operations of a block. -/
def blockValues (block : SemanticBlock) (pc : Nat) (frame : Frame) (args : List Value) : Option Frame := do
  guard (args.length == block.params.size)
  let mut values := frame
  for (arg, i) in args.zipIdx do
    values := values.insert ⟨pc, i⟩ arg
  for (op, i) in block.ops.toList.zipIdx do
    let vals ← op.args.mapM (values[·]?)
    let value ← op.eval vals
    values := values.insert ⟨pc, block.params.size + i⟩ value
  return values

/-- Run the blocks from `pc` under a storage runtime, with fuel as the budget. -/
def go {σ : Type} (host : Host σ) (blocks : Array SemanticBlock) :
    Nat → Nat → Frame → List Value → σ → Option (Outcome Value)
  | 0, _, _, _, _ => none
  | fuel + 1, pc, frame, args, state =>
    (blocks[pc]?).bind fun block => (blockValues block pc frame args).bind fun values =>
      let next (edge : Edge) (state : σ) :=
        (edge.args.mapM (values[·]?)).bind fun args => go host blocks fuel edge.dest values args state
      match block.term with
      | .ret _ ref => (values[ref]?).map fun value => ([], some value)
      | .jump edge => next edge state
      | .branch choice yes no => match values[choice]? with
        | some (.boolean b) => next (if b then yes else no) state
        | _ => none
      | .invoke call normal failed =>
        (next (if (host state call).2 then normal else failed) (host state call).1).map fun out =>
          (call :: out.1, out.2)
      | .fail _ => some ([], none)

/-- One step of the evaluator of the compiler. -/
theorem trace_step (blocks : Array SemanticBlock) (fuel pc : Nat) (frame : Frame) (args : List Value)
    (visited : List Nat) :
    Evaluation.traceGraph.go blocks (fuel + 1) pc frame args visited =
      (blocks[pc]?).bind fun block => (blockValues block pc frame args).bind fun values =>
        let next (edge : Edge) := (edge.args.mapM (values[·]?)).bind fun args =>
          Evaluation.traceGraph.go blocks fuel edge.dest values args (pc :: visited)
        match block.term with
        | .ret _ ref => (values[ref]?).map fun value => (value, (pc :: visited).reverse)
        | .jump edge | .invoke _ edge _ => next edge
        | .branch choice yes no => match values[choice]? with
          | some (.boolean b) => next (if b then yes else no)
          | _ => none
        | .fail _ => none := by
  rw [Evaluation.traceGraph.go]
  simp only [blockValues, Option.bind_eq_bind, Option.bind_assoc, Option.pure_def, Option.bind_some]
  refine congrArg _ (funext fun block => congrArg _ (funext fun _ => ?_))
  congr 1
  funext _
  congr 1
  funext values
  cases block.term with
  | ret _ ref => dsimp only; cases values[ref]? <;> rfl
  | branch choice yes no =>
    dsimp only
    cases values[choice]? with
    | none => rfl
    | some v => cases v <;> rfl
  | _ => rfl

/-- The call that ends a block. -/
def callAt (blocks : Array SemanticBlock) (i : Nat) : Option Call :=
  (blocks[i]?).bind fun block => match block.term with
    | .invoke call .. => some call
    | _ => none

/-- Every failure edge leads to an empty block that ends in `fail`. -/
def Stops (blocks : Array SemanticBlock) : Prop :=
  ∀ (i : Nat) (block : SemanticBlock) (call : Call) (normal failed : Edge), blocks[i]? = some block →
    block.term = .invoke call normal failed →
    failed.args = [] ∧ ∃ token, blocks[failed.dest]? = some ⟨#[], #[], .fail token⟩

private theorem go_stop {σ : Type} (host : Host σ) {blocks : Array SemanticBlock} {i : Nat} {token : Token}
    (at_ : blocks[i]? = some ⟨#[], #[], .fail token⟩) (fuel : Nat) (frame : Frame) (state : σ) :
    go host blocks (fuel + 1) i frame [] state = some ([], none) := by
  simp [go, at_, blockValues, guard]

/-- A run of the compiler's evaluator, in which every call succeeds, determines
the run under each runtime: the calls of the entered blocks in order up to the
first failure, then the value when there was none. -/
theorem go_trace {blocks : Array SemanticBlock} (stops : Stops blocks) :
    ∀ (fuel pc : Nat) (frame : Frame) (args : List Value) (visited : List Nat) (v : Value) (path : List Nat),
      Evaluation.traceGraph.go blocks fuel pc frame args visited = some (v, path) →
      ∃ rest, path = visited.reverse ++ rest ∧ ∀ {σ : Type} (host : Host σ) (state : σ),
        go host blocks fuel pc frame args state = some (runCalls host v state (rest.filterMap (callAt blocks)))
  | 0, _, _, _, _, _, _, h => by simp [Evaluation.traceGraph.go] at h
  | fuel + 1, pc, frame, args, visited, v, path, h => by
    rw [trace_step] at h
    obtain ⟨block, at_, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨values, bound, h⟩ := Option.bind_eq_some_iff.mp h
    have follow {edge : Edge} (h : ((edge.args.mapM (values[·]?)).bind fun args =>
        Evaluation.traceGraph.go blocks fuel edge.dest values args (pc :: visited)) = some (v, path)) :
        ∃ rest, path = visited.reverse ++ pc :: rest ∧ ∀ {σ : Type} (host : Host σ) (state : σ),
          ((edge.args.mapM (values[·]?)).bind fun args => go host blocks fuel edge.dest values args state) =
            some (runCalls host v state (rest.filterMap (callAt blocks))) := by
      obtain ⟨xs, read, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rest, rfl, runs⟩ := go_trace stops fuel _ _ _ _ _ _ h
      exact ⟨rest, by simp, fun host state => by rw [read]; exact runs host state⟩
    have here : callAt blocks pc = match block.term with | .invoke call .. => some call | _ => none := by
      simp [callAt, at_]
    dsimp only at h
    cases term : block.term with
    | ret token ref =>
      simp only [term, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨value, read, rfl, rfl⟩ := h
      refine ⟨[pc], by simp, fun host state => ?_⟩
      simp [go, at_, bound, term, read, here, runCalls]
    | jump edge =>
      simp only [term] at h
      obtain ⟨rest, same, runs⟩ := follow h
      refine ⟨pc :: rest, same, fun host state => ?_⟩
      simp only [go, at_, bound, term, Option.bind_some, List.filterMap_cons, here]
      exact runs host state
    | branch choice yes no =>
      simp only [term] at h
      split at h
      next b read =>
        obtain ⟨rest, same, runs⟩ := follow h
        refine ⟨pc :: rest, same, fun host state => ?_⟩
        simp only [go, at_, bound, term, Option.bind_some, read, List.filterMap_cons, here]
        exact runs host state
      next => cases h
    | invoke call normal failed =>
      simp only [term] at h
      obtain ⟨rest, same, runs⟩ := follow h
      refine ⟨pc :: rest, same, fun host state => ?_⟩
      simp only [go, at_, bound, term, Option.bind_some, List.filterMap_cons, here, runCalls]
      cases answer : host state call with
      | mk next ok =>
        cases ok with
        | true => simp only [ite_true, runs host next, Option.map_some]
        | false =>
          obtain ⟨none, token, stop⟩ := stops pc block call normal failed at_ term
          obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := by
            cases fuel with
            | zero =>
              obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
              simp [Evaluation.traceGraph.go] at h
            | succ k => exact ⟨k, rfl⟩
          simp [none, go_stop host stop]
    | fail => simp [term] at h

/-- The value of the compiler's evaluator is that of the run in which every
call succeeds. -/
theorem trace_value (blocks : Array SemanticBlock) : ∀ (fuel pc : Nat) (frame : Frame) (args : List Value)
    (visited : List Nat), (Evaluation.traceGraph.go blocks fuel pc frame args visited).map Prod.fst =
      (go accept blocks fuel pc frame args ()).bind Prod.snd
  | 0, _, _, _, _ => rfl
  | fuel + 1, pc, frame, args, visited => by
    rw [trace_step, go]
    rw [Option.map_bind, Option.bind_assoc]
    refine congrArg _ (funext fun block => ?_)
    dsimp only [Function.comp]
    rw [Option.map_bind, Option.bind_assoc]
    refine congrArg _ (funext fun values => ?_)
    have next (edge : Edge) : (((edge.args.mapM (values[·]?)).bind fun args =>
        Evaluation.traceGraph.go blocks fuel edge.dest values args (pc :: visited)).map Prod.fst) =
        ((edge.args.mapM (values[·]?)).bind fun args => go accept blocks fuel edge.dest values args ()).bind
          Prod.snd := by
      rw [Option.map_bind, Option.bind_assoc]
      exact congrArg _ (funext fun args => trace_value blocks fuel edge.dest values args (pc :: visited))
    dsimp only [Function.comp]
    cases block.term with
    | ret _ ref => dsimp only; cases values[ref]? <;> rfl
    | jump edge => exact next edge
    | branch choice yes no =>
      dsimp only
      split
      · exact next _
      · rfl
    | invoke call normal failed =>
      simp only [accept, ite_true]
      rw [next normal, Option.bind_map]
      rfl
    | fail => rfl

theorem runGraph_accept (blocks : Array SemanticBlock) (args : List Value) :
    Evaluation.runGraph blocks args =
      (go accept blocks (Evaluation.graphSteps blocks) 0 {} args ()).bind Prod.snd :=
  trace_value blocks _ 0 {} args []

end VastitasOracle.HostRun
