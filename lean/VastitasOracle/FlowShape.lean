import VastitasOracle.FlowTrace
set_option autoImplicit false
namespace VastitasOracle.FlowShape
open VastitasKernel LLVM ExactFlow ExactLibrary Framing FlowMachine FlowPieces

def global (fn i : Nat) (t : ExactFlow.Op × Nat) : Option Line := do
  if let .string value := t.1 then return textGlobal fn i t.2 value
  let .exact step := t.1 | none
  let value ← step.literal
  return constantName fn i t.2 ++ [" = private constant [", toString (value.length + 1),
    " x i8] c\"", value, "\\00\""]

def globals (fn : Nat) (f : Func) :=
  f.blocks.toList.zipIdx.flatMap fun (b,i) => (b.ops.zipIdx b.params.length).filterMap (global fn i)

def reports (f : Func) : List Line :=
  f.blocks.toList.zipIdx.filterMap fun (b,i) => b.exit.call?.bind (reportLine i)

def note (f : Func) : List Line := f.exported.toList.map fun s => ["; public ",s]

def defineLine (fn : Nat) (f : Func) : Line :=
  let arena : List Line :=
    if f.exchanges then [["ptr %arena"], ["ptr %xfer"]] else if f.effects then [["ptr %arena"]] else []
  let params := arena ++ (f.params.getD []).zipIdx.map fun (k,j) => k.abi :: " " :: reg 0 j
  [if f.exported.isSome then "define " else "define internal ", f.result.abi, " "] ++
    fnName fn ++ "(" :: separated ", " params ++ [") {"]

def heading (fn : Nat) (f : Func) := note f ++ globals fn f ++ reports f ++ [defineLine fn f]

def sites (c : Code) (fn : Nat) (f : Func) : Array (Option (Option String)) := Id.run do
  let src := if c.entry == some fn then c.outputs else #[]
  let mut outputs : Array (Option (Option String)) :=
    if src.isEmpty then #[] else Array.replicate f.blocks.size none
  for (i,label) in src do outputs := outputs.modify i fun _ => some label
  return outputs

abbrev Item := ExactFlow.Block × Nat
def block (c : Code) (fn : Nat) (f : Func) (v : Item) : List Line :=
  blockLines c.narrow c.signatures c.tables c.diagonals fn v.2 f.result v.1
    ((predecessors f)[v.2]?.getD []) ((sites c fn f)[v.2]?.join)

def blocks (c : Code) (fn : Nat) (f : Func) := f.blocks.toList.zipIdx.flatMap (block c fn f)

theorem shape (c : Code) (fn : Nat) (f : Func) :
    (prints c [f] fn).tail = heading fn f ++ blocks c fn f ++ [["}"]] := by
  simp only [prints, functionsLines,List.append_nil, functionLines,Id.run]
  unfold heading note defineLine globals reports blocks block sites
  simp only [Id.run]
  cases f.exported <;> rfl

def label (i : Nat) : Line := ["b",toString i,":"]
def sig (b : ExactFlow.Block) := names b.params ++ [")"]
def following (c : Code) (fn : Nat) (f : Func) (v : Item) := (block c fn f v).drop 2
def footer (f : Func) (v : Item) : List Line := if v.2 + 1 = f.blocks.size then [["}"]] else []
def part (c : Code) (fn : Nat) (f : Func) (v : Item) :=
  (sig v.1).text ++ "\n" ++ render (label v.2 :: following c fn f v ++ footer f v)

theorem block_eq (c : Code) (fn : Nat) (f : Func) (v : Item) :
    block c fn f v = ("; block (" :: sig v.1) :: label v.2 :: following c fn f v := by rfl

def first (fn : Nat) (f : Func) := f.result.name ++ "\n" ++ render (heading fn f)

def chunks (c : Code) (fn : Nat) (f : Func) :=
  first fn f :: f.blocks.toList.zipIdx.map (part c fn f)

private theorem parts (c : Code) (fn : Nat) (f : Func) (bs : List ExactFlow.Block) (i : Nat)
    (pos : 0 < bs.length) (endAt : i + bs.length = f.blocks.size) (head : String) :
    head ++ render ((bs.zipIdx i).flatMap (block c fn f) ++ [["}"]]) =
      String.intercalate "; block (" (head :: (bs.zipIdx i).map (part c fn f)) := by
  induction bs generalizing i head with
  | nil => contradiction
  | cons b bs ih =>
    rw [List.zipIdx_cons,List.map_cons,List.flatMap_cons,String.intercalate_cons_cons]
    rw [render_append,render_append,block_eq]
    have cons (l : Line) (ls : List Line) : render (l :: ls) = l.text ++ "\n" ++ render ls := by
      simp [render]
    have mark (l : Line) : Line.text ("; block (" :: l) = "; block (" ++ l.text := String.join_cons ..
    rw [cons,mark]
    cases bs with
    | nil =>
      have eq : i + 1 = f.blocks.size := endAt
      simp [part,footer,eq,String.append_assoc,render]
    | cons b' bs =>
      have ne : i + 1 ≠ f.blocks.size := by simp at endAt; omega
      rw [← ih (i+1) (by simp) (by simp at endAt ⊢; omega),render_append]
      simp only [part,footer,ne,↓reduceIte,List.append_nil,String.append_assoc]

theorem section_eq (c : Code) (fn : Nat) (f : Func) (pos : 0 < f.blocks.size) :
    sectionText c fn f = String.intercalate "; block (" (chunks c fn f) := by
  unfold sectionText
  rw [shape,List.append_assoc,render_append,← String.append_assoc]
  exact parts c fn f _ 0 (by simpa) (by simp) (first fn f)

theorem section_split (c : Code) (fn : Nat) (f : Func) (pos : 0 < f.blocks.size)
    (hc : ∀ x ∈ chunks c fn f, ¬ "; block (".toList <:+: x.toList) :
    (sectionText c fn f).splitOn "; block (" = chunks c fn f := by
  rw [section_eq c fn f pos]
  exact FlowSplit.splitOn_intercalate _ _ (by simp [chunks]) ⟨';'," block (".toList,rfl,by decide⟩ hc

theorem first_split (fn : Nat) (f : Func) (hs : Single (heading fn f)) :
    (first fn f).splitOn "\n" = f.result.name :: ((heading fn f).map Line.text ++ [""]) := by
  apply rendered _ _ hs
  cases f.result with
  | pair k => cases k <;> decide
  | real fmt | complex fmt => cases fmt <;> decide
  | _ => decide

theorem part_split (c : Code) (fn : Nat) (f : Func) (v : Item)
    (hs : Single (block c fn f v)) :
    (part c fn f v).splitOn "\n" = (sig v.1).text :: s!"b{v.2}:" ::
      (((following c fn f v ++ footer f v).map Line.text) ++ [""]) := by
  rw [block_eq] at hs
  unfold part
  rw [rendered]
  · simp [label,Line.text,String.append_assoc]; rfl
  · intro l h
    rcases List.mem_append.mp h with h | h
    · exact hs l (.tail _ h)
    · unfold footer at h
      split at h
      · simp at h; subst l; decide
      · contradiction
  · have h := hs _ (.head ..)
    simp [Line.text] at h ⊢
    exact h

end VastitasOracle.FlowShape
