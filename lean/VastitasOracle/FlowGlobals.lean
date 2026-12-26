import VastitasOracle.FlowShape

set_option autoImplicit false

namespace VastitasOracle.FlowGlobals
open VastitasKernel LLVM ExactFlow Framing FlowData FlowShape
open VastitasKernel.LLVM.ExactLibrary (Step)

/-- Every literal is stored at the block and destination used by readCall. -/
def Literals (c : Constants) (f : Func) :=
  ∀ (i : Nat) (b : Block), f.blocks[i]? = some b → ∀ (s : Step) (dst : Nat),
    (Op.exact s,dst) ∈ b.ops.zipIdx b.params.length →
      ∀ (v : String), s.literal = some v → (c.getD i {})[dst]? = some v

def literalLine (fn i dst : Nat) (value : String) :=
  constantName fn i dst ++ [" = private constant [",toString (value.length + 1)," x i8] c\"",value,"\\00\""]

theorem literal_safe {s : Step} {v : String} (e : s.literal = some v) : 'x' ∉ v.toList := by
  cases s <;> simp [Step.literal] at e
  · rw [← e]; exact decimal_safe rfl _
  · rw [← e]; exact int_safe rfl (by decide) _

theorem global_text (fn i dst : Nat) (v : String) :
    (literalLine fn i dst v).text =
      ("@c" ++ (constantScope fn i).text ++ toString dst ++ " = private constant [" ++ toString (v.length + 1))
        ++ " x i8] c\"" ++ (v ++ "\\00\"") := by
  simp [literalLine,constantName,Line.text,String.append_assoc]

theorem read_global (fn i dst : Nat) {s : Step} {v : String}
    (e : s.literal = some v) (hd : dst < 100000) :
    ExactLibrary.readGlobal (literalLine fn i dst v).text (constantScope fn i).text = some (dst,v) := by
  let tag := "@c" ++ (constantScope fn i).text ++ toString dst
  let size := toString (v.length + 1)
  have safe {x : Char} (d : x = 'x' ∨ x = ' ') : x ∉ tag.toList := by
    have n := decimal_safe (c := x) (by rcases d with rfl | rfl <;> decide)
    simp only [tag,Line.text,constantScope,String.join_cons,String.join_nil,String.toList_append,
      List.mem_append,n,false_or,or_false]
    rcases d with rfl | rfl <;> decide
  have split := split_second (tag ++ " = private constant [" ++ size) " x i8] c\"" (v ++ "\\00\"")
    ' ' 'x' " i8] c\"".toList rfl (by decide) (by
      simp only [size,String.toList_append,List.mem_append,safe (.inl rfl),decimal_safe (c := 'x') rfl,
        false_or,or_false]
      decide) (by
      simp only [String.toList_append,List.mem_append,literal_safe e,false_or]
      decide)
  have head := FlowSplit.splitOn_simple tag " = private constant [" size ' ' "= private constant [".toList
    rfl (safe (.inr rfl)) (decimal_safe rfl _)
  have back := strip "" v "\\00\""
  rw [String.empty_append] at back
  have name : ExactLibrary.indexOf tag ("@c" ++ (constantScope fn i).text) = some dst :=
    indexOf _ _ hd
  rw [global_text]
  unfold tag size at *
  simp only [ExactLibrary.readGlobal,split,head,name,back,bind,Option.bind_some,pure]

def put (c : Constants) (i dst : Nat) (v : String) : Constants :=
  c.insert i ((c.getD i {}).insert dst v)

theorem global_step (fn i dst : Nat) {s : Step} {v : String}
    (e : s.literal = some v) (hi : i < 100000) (hd : dst < 100000) (c : Constants) :
    globalStep fn (literalLine fn i dst v).text c = some (.yield (put c i dst v)) := by
  let suffix := toString dst ++ " = private constant [" ++ toString (v.length + 1) ++ " x i8] c\"" ++
    (v ++ "\\00\"")
  have start : (literalLine fn i dst v).text.startsWith "@c" := by rw [global_text]; simp
  have back : ExactLibrary.strip (literalLine fn i dst v).text (s!"@c{fn}_") "" =
      some (toString i ++ "_" ++ suffix) := by
    have h := strip (s!"@c{fn}_") (toString i ++ "_" ++ suffix) ""
    rw [String.append_empty] at h
    rw [← h,global_text]
    simp only [constantScope,Line.text,String.join_cons,String.join_nil,String.append_empty,suffix,
      String.append_assoc]
    rfl
  obtain ⟨_,split⟩ := FlowSplit.splitOn_first (toString i) "_" suffix ⟨'_',[],rfl,by simp⟩
    (fun h => decimal_safe (c := '_') rfl _ (h.subset (by decide)))
  have idx := indexOf "" i hi
  rw [String.empty_append] at idx
  simp only [globalStep,start,↓reduceIte,back,bind,Option.bind_some,split,idx,read_global _ _ _ e hd,pure,put]

private theorem one (fn i dst : Nat) (op : Op) (c : Constants)
    (hi : i < 100000) (hd : dst < 100000) :
    ∃ c', Steps (globalStep fn) ((global fn i (op,dst)).toList.map Line.text) c c' ∧
      (∀ s : Step, op = .exact s → ∀ v, s.literal = some v → (c'.getD i {})[dst]? = some v) ∧
      (∀ j d : Nat, j ≠ i ∨ d < dst → (c'.getD j {})[d]? = (c.getD j {})[d]?) := by
  cases op with
  | exact s =>
    cases e : s.literal with
    | none =>
      refine ⟨c,?_,?_,by simp⟩
      · simp only [global,e,bind,Option.bind_none,Option.toList_none,List.map_nil]; exact .nil
      · simp [e]
    | some v =>
      refine ⟨put c i dst v,?_,?_,?_⟩
      · simp only [global,e,bind,Option.bind_some,pure,Option.toList_some,List.map_cons,List.map_nil]
        exact .cons (global_step fn i dst e hi hd c) .nil
      · simp [e,put]
      · intro j d h
        by_cases hj : j = i
        · subst j
          have ne := Nat.ne_of_lt (h.resolve_left (by simp))
          simp [put,Std.HashMap.getElem?_insert,Ne.symm ne]
        · simp [put,Std.HashMap.getD_insert,Ne.symm hj]
  | _ => exact ⟨c,.nil,by simp,by simp⟩

/-- Reading one block preserves all other blocks and the destinations
before start. This rules out overwriting an earlier literal. -/
private theorem op_steps (fn i start : Nat) (ops : List Op) (c : Constants)
    (hi : i < 100000) (hd : start + ops.length ≤ 100000) :
    ∃ c', Steps (globalStep fn)
        (((ops.zipIdx start).filterMap (global fn i)).map Line.text) c c' ∧
      (∀ (s : Step) (dst : Nat), (Op.exact s,dst) ∈ ops.zipIdx start →
        ∀ v, s.literal = some v → (c'.getD i {})[dst]? = some v) ∧
      (∀ j d : Nat, j ≠ i ∨ d < start → (c'.getD j {})[d]? = (c.getD j {})[d]?) := by
  induction ops generalizing start c with
  | nil => exact ⟨c,.nil,by simp,by simp⟩
  | cons op ops ih =>
    rw [List.length_cons] at hd
    obtain ⟨mid,first,hf,pf⟩ := one fn i start op c hi (by omega)
    obtain ⟨out,last,hl,pl⟩ := ih (start+1) mid (by omega)
    refine ⟨out,?_,?_,?_⟩
    · have all := steps_append first last
      rw [List.zipIdx_cons,List.filterMap_cons]
      cases e : global fn i (op,start) <;> rw [e] at all <;> exact all
    · intro s dst mem v eq
      rw [List.zipIdx_cons] at mem
      rcases List.mem_cons.mp mem with same | other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        rw [pl i _ (.inr (Nat.lt_succ_self _))]
        exact hf _ rfl _ eq
      · exact hl _ _ other _ eq
    · intro j d h
      rw [pl _ _ (h.imp_right (fun lt => Nat.lt_succ_of_lt lt)),pf _ _ h]

private theorem block_steps (fn start : Nat) (bs : List Block) (c : Constants)
    (hi : start + bs.length ≤ 100000)
    (hd : ∀ b ∈ bs, b.params.length + b.ops.length ≤ 100000) :
    ∃ c', Steps (globalStep fn) (((bs.zipIdx start).flatMap
      (fun (b,i) => (b.ops.zipIdx b.params.length).filterMap (global fn i))).map Line.text) c c' ∧
      (∀ i b, (b,i) ∈ bs.zipIdx start → ∀ (s : Step) (dst : Nat), (Op.exact s,dst) ∈ b.ops.zipIdx b.params.length →
        ∀ v, s.literal = some v → (c'.getD i {})[dst]? = some v) ∧
      (∀ j d : Nat, j < start → (c'.getD j {})[d]? = (c.getD j {})[d]?) := by
  induction bs generalizing start c with
  | nil => exact ⟨c,.nil,by simp,by simp⟩
  | cons b bs ih =>
    rw [List.length_cons] at hi
    obtain ⟨mid,first,hf,pf⟩ := op_steps fn start _ _ c (by omega) (hd b (.head _))
    obtain ⟨out,last,hl,pl⟩ := ih (start+1) mid (by omega) (fun a ha => hd a (.tail _ ha))
    refine ⟨out,?_,?_,?_⟩
    · rw [List.zipIdx_cons,List.flatMap_cons,List.map_append]
      exact steps_append first last
    · intro j a mem s dst at_ v eq
      rw [List.zipIdx_cons] at mem
      rcases List.mem_cons.mp mem with same | other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        rw [pl _ _ (Nat.lt_succ_self _)]
        exact hf _ _ at_ _ eq
      · exact hl _ _ other _ _ at_ _ eq
    · intro j d h
      rw [pl _ _ (Nat.lt_succ_of_lt h),pf _ _ (.inl (Nat.ne_of_lt h))]

theorem globals_present (fn : Nat) (f : Func) (l : Line) (h : l ∈ globals fn f) :
    l.text.startsWith "@c" := by
  obtain ⟨⟨b,i⟩,_,hx⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨op,dst⟩,_,e⟩ := List.mem_filterMap.mp hx
  simp only [global] at e
  split at e
  · obtain ⟨v,_,e⟩ := Option.bind_eq_some_iff.mp e
    rw [← Option.some.inj e]
    apply text_prefix
  · contradiction

theorem define_start (fn : Nat) (f : Func) : (defineLine fn f).text.startsWith "define " := by
  unfold defineLine
  dsimp only
  split <;> simp [Line.text]

/-- Scan the heading, including the optional public note and definition. -/
theorem globals_read (fn : Nat) (f : Func) {fs : Array Signature} (vf : validFn fs f = true) :
    ∃ c, Steps (globalStep fn) ((heading fn f).map Line.text ++ [""]) {} c ∧ Literals c f := by
  obtain ⟨_,bound,typed⟩ := FlowWires.typed vf
  have size : 0 + f.blocks.toList.length ≤ 100000 := by
    simpa using Nat.le_trans bound (by decide : maxBlocks ≤ 100000)
  have small : ∀ b ∈ f.blocks.toList, b.params.length + b.ops.length ≤ 100000 := by
    intro b hb
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hb
    exact Nat.le_trans (typed i b (by simpa using hi)).1 (by decide)
  obtain ⟨c,h,reads,_⟩ := block_steps fn 0 f.blocks.toList {} size small
  have start : Steps (globalStep fn) ((note f).map Line.text) {} {} := by
    apply steps_skip
    intro x hx
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hx
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
    simp only [globalStep,apart (text_prefix "; public " [s]) "@c" (by decide),Bool.false_eq_true,↓reduceIte]
    rfl
  have last : Steps (globalStep fn) [(defineLine fn f).text,""] c c := by
    refine .cons (t := c) ?_ (.cons ?_ .nil)
    · simp only [globalStep,apart (define_start fn f) "@c" (by decide),Bool.false_eq_true,↓reduceIte]
      rfl
    · simp only [globalStep,show "".startsWith "@c" = false by decide,Bool.false_eq_true,↓reduceIte]
      rfl
  refine ⟨c,?_,?_⟩
  · rw [heading,List.map_append,List.map_append,List.append_assoc]
    exact steps_append (steps_append start h) last
  · intro i b hb
    exact reads i b (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hb))

theorem public_name (fn : Nat) (f : Func) :
    publicName ((heading fn f).map Line.text ++ [""]) = f.exported := by
  unfold heading note
  cases e : f.exported with
  | some s =>
    simp only [Option.toList_some,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
    have he : Line.text ["; public ",s] = "; public " ++ s := by simp [Line.text]
    rw [he,publicName_print]
  | none =>
    simp only [Option.toList_none,List.map_nil,List.nil_append]
    cases eq : globals fn f with
    | nil =>
      simp only [publicName,List.nil_append,List.map_cons,List.map_nil,List.cons_append,List.head?_cons,
        Option.filter_some,apart (define_start fn f) "; public " (by decide),Bool.false_eq_true,↓reduceIte,Option.map_none]
    | cons l ls =>
      have start := globals_present fn f l (eq ▸ List.mem_cons_self ..)
      simp only [publicName,List.cons_append,List.map_cons,List.head?_cons,Option.filter_some,
        apart start "; public " (by decide),Bool.false_eq_true,↓reduceIte,Option.map_none]

end VastitasOracle.FlowGlobals
