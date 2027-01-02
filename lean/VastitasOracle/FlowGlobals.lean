import VastitasOracle.FlowShape
import VastitasOracle.FlowReports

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

/-- Every report is stored at its block. A block without a report has none. -/
def Reported (r : Reports) (f : Func) :=
  ∀ (i : Nat) (b : Block), f.blocks[i]? = some b → ∀ call, b.exit.call? = some call →
    r.getD i [] = call.places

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
    (e : s.literal = some v) (hi : i < 100000) (hd : dst < 100000) (c : Constants) (r : Reports) :
    globalStep fn (literalLine fn i dst v).text (c,r) = some (.yield (put c i dst v,r)) := by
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
  simp only [globalStep,apart start "@vq_at" (by decide),start,Bool.false_eq_true,↓reduceIte,back,bind,
    Option.bind_some,split,idx,read_global _ _ _ e hd,pure,put]

/-- The constant of a string literal begins with `@t`. -/
theorem text_start (fn i dst : Nat) (value : String) : (textGlobal fn i dst value).text.startsWith "@t" :=
  text_prefix "@t" _

/-- The scan of the heading passes the constant of a string literal: the
reader takes the literal from the tag of its call. -/
theorem text_step (fn i dst : Nat) (value : String) (c : Constants) (r : Reports) :
    globalStep fn (textGlobal fn i dst value).text (c,r) = some (.yield (c,r)) := by
  simp only [globalStep,apart (text_start fn i dst value) "@vq_at" (by decide),
    apart (text_start fn i dst value) "@c" (by decide),Bool.false_eq_true,↓reduceIte]
  rfl

private theorem one (fn i dst : Nat) (op : Op) (c : Constants) (r : Reports)
    (hi : i < 100000) (hd : dst < 100000) :
    ∃ c', Steps (globalStep fn) ((global fn i (op,dst)).toList.map Line.text) (c,r) (c',r) ∧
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
        exact .cons (global_step fn i dst e hi hd c r) .nil
      · simp [e,put]
      · intro j d h
        by_cases hj : j = i
        · subst j
          have ne := Nat.ne_of_lt (h.resolve_left (by simp))
          simp [put,Std.HashMap.getElem?_insert,Ne.symm ne]
        · simp [put,Std.HashMap.getD_insert,Ne.symm hj]
  | string value =>
    refine ⟨c,?_,by simp,by simp⟩
    simp only [global,pure,Option.toList_some,List.map_cons,List.map_nil]
    exact .cons (text_step fn i dst value c r) .nil
  | _ => exact ⟨c,.nil,by simp,by simp⟩

/-- Reading one block preserves all other blocks and the destinations
before start. This rules out overwriting an earlier literal. -/
private theorem op_steps (fn i start : Nat) (ops : List Op) (c : Constants) (r : Reports)
    (hi : i < 100000) (hd : start + ops.length ≤ 100000) :
    ∃ c', Steps (globalStep fn)
        (((ops.zipIdx start).filterMap (global fn i)).map Line.text) (c,r) (c',r) ∧
      (∀ (s : Step) (dst : Nat), (Op.exact s,dst) ∈ ops.zipIdx start →
        ∀ v, s.literal = some v → (c'.getD i {})[dst]? = some v) ∧
      (∀ j d : Nat, j ≠ i ∨ d < start → (c'.getD j {})[d]? = (c.getD j {})[d]?) := by
  induction ops generalizing start c with
  | nil => exact ⟨c,.nil,by simp,by simp⟩
  | cons op ops ih =>
    rw [List.length_cons] at hd
    obtain ⟨mid,first,hf,pf⟩ := one fn i start op c r hi (by omega)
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

private theorem block_steps (fn start : Nat) (bs : List Block) (c : Constants) (r : Reports)
    (hi : start + bs.length ≤ 100000)
    (hd : ∀ b ∈ bs, b.params.length + b.ops.length ≤ 100000) :
    ∃ c', Steps (globalStep fn) (((bs.zipIdx start).flatMap
      (fun (b,i) => (b.ops.zipIdx b.params.length).filterMap (global fn i))).map Line.text) (c,r) (c',r) ∧
      (∀ i b, (b,i) ∈ bs.zipIdx start → ∀ (s : Step) (dst : Nat), (Op.exact s,dst) ∈ b.ops.zipIdx b.params.length →
        ∀ v, s.literal = some v → (c'.getD i {})[dst]? = some v) ∧
      (∀ j d : Nat, j < start → (c'.getD j {})[d]? = (c.getD j {})[d]?) := by
  induction bs generalizing start c with
  | nil => exact ⟨c,.nil,by simp,by simp⟩
  | cons b bs ih =>
    rw [List.length_cons] at hi
    obtain ⟨mid,first,hf,pf⟩ := op_steps fn start _ _ c r (by omega) (hd b (.head _))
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

private theorem report_step (fn i : Nat) (hi : i < 100000) {ps : List MidIR.StorageEffects.SourcePlace}
    (ne : ps ≠ []) (valid : ∀ p ∈ ps, p.valid = true) (c : Constants) (r : Reports) :
    globalStep fn (FlowReports.constant i ps).text (c,r) = some (.yield (c,r.insert i ps)) := by
  have start := FlowReports.constant_start i ps
  obtain ⟨_,split,idx⟩ := FlowReports.index_read i hi valid
  simp only [globalStep,start,apart start "@c" (by decide),Bool.false_eq_true,↓reduceIte,split,idx,
    FlowReports.report_read i ne valid,bind,Option.bind_some,pure]

/-- A block has at most one report, so a later one does not replace it. -/
private theorem report_steps (fn start : Nat) (bs : List Block) (c : Constants) (r : Reports)
    (hi : start + bs.length ≤ 100000)
    (valid : ∀ b ∈ bs, ∀ call, b.exit.call? = some call → ∀ p ∈ call.places, p.valid = true)
    (empty : ∀ j, start ≤ j → r.getD j [] = []) :
    ∃ r', Steps (globalStep fn) (((bs.zipIdx start).filterMap
      (fun (b,i) => b.exit.call?.bind (reportLine i))).map Line.text) (c,r) (c,r') ∧
      (∀ i b, (b,i) ∈ bs.zipIdx start → ∀ call, b.exit.call? = some call → r'.getD i [] = call.places) ∧
      (∀ j, j < start → r'.getD j [] = r.getD j []) := by
  induction bs generalizing start r with
  | nil => exact ⟨r,.nil,by simp,by simp⟩
  | cons b bs ih =>
    rw [List.length_cons] at hi
    have rest := fun a ha => valid a (.tail _ ha)
    have first : ∃ mid, Steps (globalStep fn) ((b.exit.call?.bind (reportLine start)).toList.map Line.text)
        (c,r) (c,mid) ∧ (∀ call, b.exit.call? = some call → mid.getD start [] = call.places) ∧
        ∀ j, j ≠ start → mid.getD j [] = r.getD j [] := by
      cases hc : b.exit.call? with
      | none => exact ⟨r,.nil,by simp,fun _ _ => rfl⟩
      | some call =>
        rw [Option.bind_some]
        cases hl : reportLine start call with
        | none =>
          refine ⟨r,.nil,?_,fun _ _ => rfl⟩
          intro _ e
          cases e
          rw [empty _ (Nat.le_refl _),FlowReports.line_none hl]
        | some l =>
          obtain ⟨ne,rfl⟩ := FlowReports.line_some hl
          refine ⟨r.insert start call.places,.cons (report_step fn start (by omega) ne
            (valid b (.head _) call hc) c r) .nil,?_,?_⟩
          · intro _ e
            cases e
            simp
          · intro j hj
            simp [Std.HashMap.getD_insert,Ne.symm hj]
    obtain ⟨mid,one_,here,other⟩ := first
    obtain ⟨out,last,hl,pl⟩ := ih (start+1) mid (by omega) rest fun j hj => by
      rw [other j (by omega)]
      exact empty j (by omega)
    refine ⟨out,?_,?_,?_⟩
    · have all := steps_append one_ last
      rw [List.zipIdx_cons,List.filterMap_cons]
      dsimp only
      cases e : b.exit.call?.bind (reportLine start) <;> rw [e] at all <;> exact all
    · intro j a mem call eq
      rw [List.zipIdx_cons] at mem
      rcases List.mem_cons.mp mem with same | tail
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        rw [pl _ (Nat.lt_succ_self _)]
        exact here _ eq
      · exact hl _ _ tail _ eq
    · intro j h
      rw [pl _ (Nat.lt_succ_of_lt h),other _ (Nat.ne_of_lt h)]

theorem reports_present (f : Func) (l : Line) (h : l ∈ reports f) : l.text.startsWith "@vq_at" := by
  obtain ⟨⟨b,i⟩,_,e⟩ := List.mem_filterMap.mp h
  obtain ⟨call,_,e⟩ := Option.bind_eq_some_iff.mp e
  rw [(FlowReports.line_some e).2]
  exact FlowReports.constant_start _ _

theorem globals_present (fn : Nat) (f : Func) (l : Line) (h : l ∈ globals fn f) :
    l.text.startsWith "@c" ∨ l.text.startsWith "@t" := by
  obtain ⟨⟨b,i⟩,_,hx⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨op,dst⟩,_,e⟩ := List.mem_filterMap.mp hx
  cases op with
  | string value =>
    simp only [global,pure,Option.some.injEq] at e
    rw [← e]
    exact .inr (text_start fn i dst value)
  | exact step =>
    simp only [global] at e
    obtain ⟨v,_,e⟩ := Option.bind_eq_some_iff.mp e
    rw [← Option.some.inj e]
    exact .inl (text_prefix _ _)
  | _ => simp [global] at e

theorem define_start (fn : Nat) (f : Func) : (defineLine fn f).text.startsWith "define " := by
  unfold defineLine
  dsimp only
  split <;> simp [Line.text]

/-- Scan the heading, including the optional public note and definition. -/
theorem globals_read (fn : Nat) (f : Func) {fs : Array Signature} (vf : validFn fs f = true)
    (placed : FlowReports.Placed f) :
    ∃ c : Scanned, Steps (globalStep fn) ((heading fn f).map Line.text ++ [""]) ({},{}) c ∧
      Literals c.1 f ∧ Reported c.2 f := by
  obtain ⟨_,bound,typed⟩ := FlowWires.typed vf
  have size : 0 + f.blocks.toList.length ≤ 100000 := by
    simpa using Nat.le_trans bound (by decide : maxBlocks ≤ 100000)
  have small : ∀ b ∈ f.blocks.toList, b.params.length + b.ops.length ≤ 100000 := by
    intro b hb
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hb
    exact Nat.le_trans (typed i b (by simpa using hi)).1 (by decide)
  obtain ⟨c,h,reads,_⟩ := block_steps fn 0 f.blocks.toList {} {} size small
  obtain ⟨r,hr,reported,_⟩ := report_steps fn 0 f.blocks.toList c {} size placed (by simp)
  have start : Steps (globalStep fn) ((note f).map Line.text) ({},{}) ({},{}) := by
    apply steps_skip
    intro x hx
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hx
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
    simp only [globalStep,apart (text_prefix "; public " [s]) "@vq_at" (by decide),
      apart (text_prefix "; public " [s]) "@c" (by decide),Bool.false_eq_true,↓reduceIte]
    rfl
  have last : Steps (globalStep fn) [(defineLine fn f).text,""] (c,r) (c,r) := by
    refine .cons (t := (c,r)) ?_ (.cons ?_ .nil)
    · simp only [globalStep,apart (define_start fn f) "@vq_at" (by decide),
        apart (define_start fn f) "@c" (by decide),Bool.false_eq_true,↓reduceIte]
      rfl
    · simp only [globalStep,show "".startsWith "@vq_at" = false by decide,
        show "".startsWith "@c" = false by decide,Bool.false_eq_true,↓reduceIte]
      rfl
  refine ⟨(c,r),?_,?_,?_⟩
  · rw [heading,List.map_append,List.map_append,List.map_append,List.append_assoc]
    exact steps_append (steps_append (steps_append start h) hr) last
  · intro i b hb
    exact reads i b (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hb))
  · intro i b hb
    exact reported i b (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hb))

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
      cases er : reports f with
      | nil =>
        simp only [publicName,List.nil_append,List.map_cons,List.map_nil,List.cons_append,List.head?_cons,
          Option.filter_some,apart (define_start fn f) "; public " (by decide),Bool.false_eq_true,↓reduceIte,Option.map_none]
      | cons l ls =>
        have start := reports_present f l (er ▸ List.mem_cons_self ..)
        simp only [publicName,List.nil_append,List.cons_append,List.map_cons,List.head?_cons,Option.filter_some,
          apart start "; public " (by decide),Bool.false_eq_true,↓reduceIte,Option.map_none]
    | cons l ls =>
      rcases globals_present fn f l (eq ▸ List.mem_cons_self ..) with start | start <;>
        simp only [publicName,List.cons_append,List.map_cons,List.head?_cons,Option.filter_some,
          apart start "; public " (by decide),Bool.false_eq_true,↓reduceIte,Option.map_none]

end VastitasOracle.FlowGlobals
