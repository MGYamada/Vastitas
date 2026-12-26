import VastitasOracle.FlowWiresLocal
import VastitasOracle.FlowCalls
import VastitasOracle.FlowOriginLookup
import VastitasOracle.FlowGlobals

set_option autoImplicit false
namespace VastitasOracle.FlowWires
open VastitasKernel LLVM ExactFlow Framing ExactLibrary FlowMachine

abbrev ExactSteps : Prop :=
  ∀ (k : Constants) (fn i dst : Nat) (params : List Kind) (w : PhiInputs)
    (ops : Array Op) (_ : dst = params.length + ops.size) (_ : dst < 4096)
    (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable) (slots : Array Kind)
    (s : Step) (_ : OpTyped fs slots (.exact s,dst))
    (_ : ∀ v, s.literal = some v → (k.getD i {})[dst]? = some v),
    Steps (row k fn i params)
      ((opLines narrow fs tables slots fn i dst (.exact s)).map Line.text)
      (running w ops) (running w (ops.push (.exact s)))

private theorem operation (exact_steps : ExactSteps) (k : Constants) (fn i dst : Nat) (params : List Kind)
    (w : PhiInputs) (ops : Array Op) (hd : dst = params.length + ops.size) (bound : dst < 4096)
    (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable) (slots : Array Kind)
    (count : Nat) (op : Op) (valid : Op.validPrimitive count tables op = true)
    (hc : count ≤ 4096) (hf : fs.size ≤ 4096) (ht : tables.size ≤ 4096)
    (typed : OpTyped fs slots (op,dst))
    (lit : ∀ s, op = .exact s → ∀ v, s.literal = some v → (k.getD i {})[dst]? = some v) :
    Steps (row k fn i params) ((opLines narrow fs tables slots fn i dst op).map Line.text)
      (running w ops) (running w (ops.push op)) := by
  cases op
  case exact s => exact exact_steps _ _ _ _ _ _ _ hd bound _ _ _ _ _ typed (lit s rfl)
  case invoke id args => exact FlowCalls.invoke _ _ _ _ _ _ _ hd bound _ _ _ _ _ _ hf typed
  case lookup t args => exact lookup_roundtrip _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd bound valid ht typed
  all_goals exact local_steps _ _ _ _ _ _ _ hd bound _ _ _ _ _ _ valid hc typed (by trivial)

private theorem stream (k : Constants) (fn i : Nat) (params : List Kind) (w : PhiInputs)
    (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable) (slots : Array Kind)
    (xs : List Op) (a : Array Op) (start : Nat) (hs : start = params.length + a.size)
    (ok : ∀ (op : Op) (dst : Nat), (op,dst) ∈ xs.zipIdx start →
      ∀ ops : Array Op, dst = params.length + ops.size →
        Steps (row k fn i params) ((opLines narrow fs tables slots fn i dst op).map Line.text)
          (running w ops) (running w (ops.push op))) :
    Steps (row k fn i params)
      (((xs.zipIdx start).flatMap fun (op,dst) => opLines narrow fs tables slots fn i dst op).map Line.text)
      (running w a) (running w (a ++ xs.toArray)) := by
  induction xs generalizing a start with
  | nil => simpa using (Steps.nil : Steps (row k fn i params) [] (running w a) (running w a))
  | cons x xs ih =>
    rw [List.zipIdx_cons] at ok ⊢
    rw [List.flatMap_cons,List.map_append,List.toArray_cons,← Array.append_assoc,← Array.push_eq_append]
    exact FlowData.steps_append (ok _ _ (.head _) a hs)
      (ih _ _ (by simp [hs,Nat.add_assoc]) (fun _ _ mem => ok _ _ (.tail _ mem)))

theorem allOps (exact_steps : ExactSteps) (c : Code) (fn : Nat) (f : Func)
    (vc : c.validFrame = true) (vf : validFn c.signatures f = true)
    (vd : f.validData c.primitives.size c.tables c.diagonals = true)
    (k : Constants) (lit : FlowGlobals.Literals k f) (i : Nat) (b : Block) (hit : f.blocks[i]? = some b)
    (w : PhiInputs) :
    Steps (row k fn i b.params)
      (((b.ops.zipIdx b.params.length).flatMap fun (op,dst) =>
        opLines c.narrow c.signatures c.tables ((b.slotKinds c.signatures).getD #[]) fn i dst op).map Line.text)
      (initial w) (running w b.ops.toArray) := by
  obtain ⟨max,slots,hslots,typed,_,_⟩ := (typed vf).2.2 i b hit
  simp only [Code.validFrame,Code.validTables,Bool.and_eq_true,decide_eq_true_eq,maxSlots] at vc
  have hc := of_decide_eq_true vc.1.1.2
  have hf : c.signatures.size ≤ 4096 := by simpa [Code.signatures] using of_decide_eq_true vc.1.1.1.1.2
  have ht : c.tables.size ≤ 4096 := of_decide_eq_true vc.1.1.1.1.1.1.1.1
  have mem : b ∈ f.blocks.toList := List.mem_of_getElem? (i := i) (by simpa using hit)
  have data := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp vd b mem)).1
  rw [hslots,Option.getD_some]
  have steps : ∀ op dst, (op,dst) ∈ b.ops.zipIdx b.params.length →
      ∀ ops : Array Op, dst = b.params.length + ops.size →
        Steps (row k fn i b.params) ((opLines c.narrow c.signatures c.tables slots fn i dst op).map Line.text)
          (running w ops) (running w (ops.push op)) := by
    intro op dst h ops hd
    have mo : op ∈ b.ops := by
      rw [← List.zipIdx_map_fst b.params.length b.ops]
      exact List.mem_map_of_mem h
    have lt : dst < 4096 := by
      have md := List.mem_map_of_mem (f := Prod.snd) h
      rw [List.zipIdx_map_snd] at md
      obtain ⟨j,lt,eq⟩ := List.mem_range'.mp md
      unfold maxSlots at max
      omega
    refine operation exact_steps _ _ _ _ _ _ _ hd lt _ _ _ _ _ _ (List.all_eq_true.mp data _ mo)
      hc hf ht (typed _ h) ?_
    intro s eq
    subst op
    exact lit i b hit s dst h
  simpa [initial,running] using stream k fn i b.params w c.narrow c.signatures c.tables slots
    b.ops #[] b.params.length (by simp) steps
end VastitasOracle.FlowWires
