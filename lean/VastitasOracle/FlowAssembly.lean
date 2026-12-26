import VastitasOracle.FlowChunks
import VastitasOracle.FlowControl

set_option autoImplicit false

namespace VastitasOracle.FlowAssembly
open VastitasKernel LLVM ExactFlow Framing FlowShape FlowMachine FlowPieces FlowControl FlowGlobals FlowChunks

def writes (i : Nat) (b : Block) (output : Option (Option String)) : List Line :=
  match output, b.params with
  | some label, k :: _ => [outputCall i k label]
  | _, _ => []

def operations (c : Code) (fn i : Nat) (b : Block) : List Line :=
  (b.ops.zipIdx b.params.length).flatMap fun (op,dst) =>
    opLines c.narrow c.signatures c.tables ((b.slotKinds c.signatures).getD #[]) fn i dst op

def stubs (i : Nat) (b : Block) (kinds : Array ExactLibrary.Kind) : List Line :=
  b.exit.edges.flatMap fun e =>
    [edgeLabel i e.dest ++ [":"]] ++ transfer i b.params.length kinds e.args ++ [["  br label %b",toString e.dest]]

theorem following_eq (c : Code) (fn : Nat) (f : Func) (b : Block) (i : Nat) :
    following c fn f (b,i) =
      FlowWires.phis i b ((predecessors f)[i]?.getD []) ++
      writes i b ((sites c fn f)[i]?.join) ++ operations c fn i b ++
      control c.diagonals i f.result b ((b.slotKinds c.signatures).getD #[]) ++
      stubs i b ((b.slotKinds c.signatures).getD #[]) := by rfl

theorem writes_steps (k : Scanned) (fn i : Nat) (b : Block) (output : Option (Option String))
    (w : PhiInputs) :
    Steps (row k fn i b.params) ((writes i b output).map Line.text) (initial w) (initial w) := by
  unfold writes
  split
  · exact .cons (output_skip _ _ _ _ _ _ _) .nil
  · exact .nil

theorem block_read (c : Code) (fn : Nat) (f : Func) (k : Scanned) (i : Nat) (b : Block) (w : PhiInputs)
    (vf : validFn c.signatures f = true) (vd : f.validData c.primitives.size c.tables c.diagonals = true)
    (hd : c.diagonals.size < 100000000) (hit : f.blocks[i]? = some b)
    (reported : Reported k.2 f)
    (ops : ∀ w, Steps (row k fn i b.params) ((operations c fn i b).map Line.text)
      (initial w) (running w b.ops.toArray)) :
    readBlock k.1 k.2 fn i (part c fn f (b,i)) w = some (FlowWires.loose b,FlowWires.collect f w (b,i)) := by
  apply (block_iff k fn i w b.params _ _ (part_split c fn f (b,i) (block_single _ _ _ _)) _).mpr
  rw [following_eq]
  simp only [List.map_append,List.append_assoc]
  refine prefix_lines (FlowWires.phis_valid k fn vf hit w) ?_
  refine prefix_lines (writes_steps _ _ _ _ _ _) ?_
  refine prefix_lines (ops _) ?_
  exact control_lines k fn i _ _ f b c.signatures c.diagonals vf vd hit hd (reported i b hit)

/-- Assemble a complete function read. The operation stream is the only
remaining parameter. The global table and every incoming leg are recovered
from the function's own printed heading and blocks. -/
theorem section_read (c : Code) (fn : Nat) (f : Func) (vf : validFn c.signatures f = true)
    (vd : f.validData c.primitives.size c.tables c.diagonals = true)
    (hd : c.diagonals.size < 100000000)
    (named : ∀ s, f.exported = some s → FlowOriginMarks.Spelling s)
    (allOps : ∀ (k : Scanned), Literals k.1 f → ∀ i b, f.blocks[i]? = some b →
      ∀ w, Steps (row k fn i b.params)
        (((b.ops.zipIdx b.params.length).flatMap fun (op,dst) =>
          opLines c.narrow c.signatures c.tables ((b.slotKinds c.signatures).getD #[]) fn i dst op).map Line.text)
        (initial w) (running w b.ops.toArray)) :
    Section fn (sectionText c fn f) f := by
  obtain ⟨pos,bound,_⟩ := FlowWires.typed vf
  have placed := FlowReports.placed vd
  obtain ⟨k,scanned,lit,reported⟩ := globals_read fn f vf placed
  have read (v : Item) (mem : v ∈ f.blocks.toList.zipIdx) (w : PhiInputs) :
      readBlock k.1 k.2 fn v.2 (part c fn f v) w = some (FlowWires.loose v.1,FlowWires.collect f w v) := by
    have hit : f.blocks[v.2]? = some v.1 := by simpa using List.mem_zipIdx_iff_getElem?.mp mem
    exact block_read _ _ _ _ _ _ _ vf vd hd hit reported (allOps k lit _ _ hit)
  obtain ⟨st,runs,attach⟩ := FlowWires.blocks f (FlowWires.wired vf) k fn (part c fn f) read
  exact ⟨first fn f,f.blocks.toList.zipIdx.map (part c fn f),f.result.name,
    (heading fn f).map Line.text ++ [""],k,st,section_split c fn f pos (chunk_clear c fn f placed named),
    by simpa using And.intro pos bound,first_split fn f (heading_single fn f placed named),readKind_name _,
    public_name fn f,scanned,runs,attach⟩

end VastitasOracle.FlowAssembly
