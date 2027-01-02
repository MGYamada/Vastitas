import VastitasOracle.FlowDataTables

set_option autoImplicit false

namespace VastitasOracle.FlowData
open VastitasKernel.LLVM ExactFlow Framing VastitasKernel.Indexed.Core.Semantics

/-- Run the four original loops on one common stream of printed lines. A
table begins and ends within a stream, including the switch on narrow targets. -/
structure Runs (xs : List Line) (o : Outputs) (p : Calls) (t : Array FiniteTable) (d : Diagonals)
    (o' : Outputs) (p' : Calls) (t' : Array FiniteTable) (d' : Diagonals) : Prop where
  outputs : Steps outputStep (xs.map Line.text) o o'
  calls : Steps primitiveStep (xs.map Line.text) p p'
  tables : Steps tableStep (xs.map Line.text) (t,none,none) (t',none,none)
  diagonals : Steps diagonalStep (xs.map Line.text) d d'

variable {xs ys : List Line} {o o' o'' : Outputs} {p p' p'' : Calls} {t t' t'' : Array FiniteTable}
  {d d' d'' : Diagonals}

theorem Runs.nil : Runs [] o p t d o p t d := ⟨.nil,.nil,.nil,.nil⟩

theorem Runs.append (l : Runs xs o p t d o' p' t' d') (r : Runs ys o' p' t' d' o'' p'' t'' d'') :
    Runs (xs ++ ys) o p t d o'' p'' t'' d'' := by
  constructor
  all_goals rw [List.map_append]
  · exact steps_append l.outputs r.outputs
  · exact steps_append l.calls r.calls
  · exact steps_append l.tables r.tables
  · exact steps_append l.diagonals r.diagonals

theorem output_idle {line a : String} (h : line.startsWith a) (idle : OutputIdle a)
    (bound : o.size ≤ 4096) : outputStep line o = some (.yield o) := by
  simp only [outputStep,apart h _ idle.1,apart h _ idle.2,Bool.false_eq_true,↓reduceIte,guard,bound]
  rfl

theorem primitive_idle {line a : String} (h : line.startsWith a) (idle : Distinct a "@p")
    (p : Calls) : primitiveStep line p = some (.yield p) := by
  simp only [primitiveStep,apart h _ idle,Bool.false_eq_true,↓reduceIte]
  rfl

theorem diagonal_idle {line a : String} (h : line.startsWith a) (idle : Distinct a "@vq_diag")
    (d : Diagonals) : diagonalStep line d = some (.yield d) := by
  simp only [diagonalStep,apart h _ idle,Bool.false_eq_true,↓reduceIte]
  rfl

theorem Runs.blank (bound : o.size ≤ 4096) : Runs [[]] o p t d o p t d := by
  have empty : ∀ x : String, x ≠ "" → "".startsWith x = false := by
    intro x ne
    simpa using ne
  have h₁ := empty "; println " (by decide)
  have h₂ := empty "@show" (by decide)
  have h₃ := empty "@p" (by decide)
  have h₄ := empty "; table" (by decide)
  have h₅ := empty "@vq_t" (by decide)
  have h₆ := empty "define internal i32 @vq_t" (by decide)
  have h₇ := empty "@vq_diag" (by decide)
  constructor
  all_goals refine .cons ?_ .nil
  · simp only [Line.text,String.join_nil,outputStep,h₁,h₂,Bool.false_eq_true,↓reduceIte,guard,bound]
    rfl
  · simp only [Line.text,String.join_nil,primitiveStep,h₃,Bool.false_eq_true,↓reduceIte]
    rfl
  · simp only [Line.text,String.join_nil,tableStep,h₄,h₅,h₆,Bool.false_eq_true,↓reduceIte]
    rfl
  · simp only [Line.text,String.join_nil,diagonalStep,h₇,Bool.false_eq_true,↓reduceIte]
    rfl

theorem declared (bound : o.size ≤ 4096)
    (h : ∀ x ∈ xs, (Line.text x).startsWith "declare ") :
    Runs xs o p t d o p t d := by
  constructor
  all_goals
    apply steps_skip
    intro x hx
    obtain ⟨line,hx',rfl⟩ := List.mem_map.mp hx
  · exact output_idle (h line hx') (by decide) bound
  · exact primitive_idle (h line hx') (by decide) _
  · exact table_idle (h line hx') (by decide) _ _
  · exact diagonal_idle (h line hx') (by decide) _

theorem declares (a : String) (xs : List String) (h : a.startsWith "declare ") :
    (Line.text (a :: xs)).startsWith "declare " := by
  rw [String.startsWith_string_iff] at *
  exact h.trans (String.startsWith_string_iff.mp (text_prefix a xs))

theorem output_once (i : Nat) (l : Option String) (hi : i < 100000) (ho : o.size < 4096) :
    Runs [outputGlobal (i,l)] o p t d (o.push (i,l)) p t d := by
  rw [output_global]
  have idle : ∃ a : String, (Line.text (outputLine (i,l))).startsWith a ∧
      Distinct a "@p" ∧ TableIdle a ∧ Distinct a "@vq_diag" := by
    cases l with
    | none => exact ⟨"; println ", text_prefix _ [toString i],by decide⟩
    | some s =>
      refine ⟨"@show",?_,by decide⟩
      rw [Line.text,output_show]
      simp
  obtain ⟨_,h,hp,ht,hd⟩ := idle
  exact ⟨.cons (output_step _ _ _ hi ho) .nil,.cons (primitive_idle h hp _) .nil,
    .cons (table_idle h ht _ _) .nil,.cons (diagonal_idle h hd _) .nil⟩

theorem outputs (items : List (Nat × Option String)) (ho : o.size + items.length ≤ 4096)
    (hi : ∀ i ∈ items, i.1 < 100000) :
    Runs (items.map outputGlobal) o p t d (o.toList ++ items).toArray p t d := by
  induction items generalizing o with
  | nil => simp only [List.map_nil,List.append_nil,Array.toArray_toList]; exact .nil
  | cons a rest ih =>
    rw [List.length_cons] at ho
    have next := ih (o := o.push a) (by rw [Array.size_push]; omega) (fun i h => hi i (.tail _ h))
    rw [Array.toList_push,List.append_assoc,List.singleton_append] at next
    exact (output_once a.1 a.2 (hi a (.head _)) (by omega)).append next

theorem primitive_once (call : PrimitiveCall) (i : Nat) (ok : PrimitiveCall.decode call.encode = some call)
    (ho : o.size ≤ 4096) (hp : p.size < 4096) :
    Runs [primitiveGlobal (call,i)] o p t d o (p.push call) t d := by
  have h : (Line.text (primitiveGlobal (call,i))).startsWith "@p" := by apply text_prefix
  exact ⟨.cons (output_idle h (by decide) ho) .nil,.cons (primitive_step _ _ _ ok hp) .nil,
    .cons (table_idle h (by decide) _ _) .nil,.cons (diagonal_idle h (by decide) _) .nil⟩

theorem primitives (items : List PrimitiveCall) (id : Nat) (ho : o.size ≤ 4096)
    (hp : p.size + items.length ≤ 4096) (ok : ∀ a ∈ items, PrimitiveCall.decode a.encode = some a) :
    Runs ((items.zipIdx id).map primitiveGlobal) o p t d o (p.toList ++ items).toArray t d := by
  induction items generalizing id p with
  | nil => simp only [List.zipIdx_nil,List.map_nil,List.append_nil,Array.toArray_toList]; exact .nil
  | cons a rest ih =>
    rw [List.length_cons] at hp
    have next := ih (id+1) (p := p.push a) (by rw [Array.size_push]; omega) (fun i h => ok i (.tail _ h))
    rw [Array.toList_push,List.append_assoc,List.singleton_append] at next
    rw [List.zipIdx_cons,List.map_cons]
    exact (primitive_once a id (ok a (.head _)) ho (by omega)).append next

def diagLine (x : List UInt64 × Nat) : Line := [DiagonalConstant.line x.2 x.1]

theorem diagonal_once (words : List UInt64) (ho : o.size ≤ 4096) (hd : words.length ≤ 4096) :
    Runs [diagLine (words,d.size)] o p t d o p t (d.push words) := by
  have h : (Line.text (diagLine (words,d.size))).startsWith "@vq_diag" := by
    simp [Line.text,diagLine,line_eq,DiagonalConstant.name]
  have step := diagonal_step d words hd
  have text : Line.text (diagLine (words,d.size)) = DiagonalConstant.line d.size words := by
    simp [Line.text,diagLine]
  rw [← text] at step
  exact ⟨.cons (output_idle h (by decide) ho) .nil,.cons (primitive_idle h (by decide) _) .nil,
    .cons (table_idle h (by decide) _ _) .nil,.cons step .nil⟩

theorem diagonals (items : List (List UInt64)) (ho : o.size ≤ 4096)
    (hd : ∀ w ∈ items, w.length ≤ 4096) :
    Runs ((items.zipIdx d.size).map diagLine) o p t d o p t (d.toList ++ items).toArray := by
  induction items generalizing d with
  | nil => simp only [List.zipIdx_nil,List.map_nil,List.append_nil,Array.toArray_toList]; exact .nil
  | cons a rest ih =>
    have next := ih (d := d.push a) (fun i h => hd i (.tail _ h))
    rw [Array.toList_push,List.append_assoc,List.singleton_append,Array.size_push] at next
    rw [List.zipIdx_cons,List.map_cons]
    exact (diagonal_once a ho (hd a (.head _))).append next

theorem tables (narrow : Bool) (ts : Array FiniteTable) (ho : o.size ≤ 4096)
    (ht : ts.size ≤ 4096) (valid : ∀ x ∈ ts.toList, x.valid = true) :
    Runs (tablesLines narrow ts.toList 0) o p #[] d o p ts d := by
  have steps := tables_steps narrow 0 #[] ts.toList (by simpa using ht) valid
  rw [Array.toList_empty,List.nil_append,Array.toArray_toList] at steps
  refine ⟨?_,?_,steps,?_⟩
  all_goals
    apply steps_skip
    intro x hx
    obtain ⟨line,hx',rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,h,ho',hp,hd⟩ := tables_tags _ _ _ line hx'
  · exact output_idle h ho' ho
  · exact primitive_idle h hp _
  · exact diagonal_idle h hd _

theorem primitive_lines (c : Code) (ho : o.size ≤ 4096)
    (hp : c.primitives.size ≤ 4096)
    (ok : ∀ a ∈ c.primitives.toList, PrimitiveCall.decode a.encode = some a) :
    Runs (primitiveLines c) o #[] t d o c.primitives t d := by
  have h := primitives c.primitives.toList 0 (p := #[]) (t := t) (d := d) ho (by simpa using hp) ok
  rw [Array.toList_empty,List.nil_append,Array.toArray_toList] at h
  unfold primitiveLines
  refine h.append (declared ho ?_)
  intro line hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  apply text_prefix

theorem storage_lines (c : Code) (ho : o.size ≤ 4096)
    (hd : ∀ ds ∈ c.diagonals, ds.length ≤ 4096)
    (live : c.effects = false → c.diagonals = #[]) :
    Runs c.storageLines o p t #[] o p t c.diagonals := by
  have h := diagonals c.diagonals.toList (d := #[]) (t := t) (p := p) ho
    (fun w hw => hd w (Array.mem_toList_iff.mp hw))
  rw [Array.toList_empty,List.nil_append,Array.toArray_toList,Array.size_empty] at h
  unfold Code.storageLines
  dsimp only
  split
  · rename_i no
    rw [live (by simpa using no)]
    exact .nil
  · simp only [List.append_assoc]
    refine h.append (declared ho ?_)
    intro line hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hx
    rcases hx with (rfl | rfl) | hx | hx | ⟨_,_,rfl⟩
    · exact declares _ _ (by rw [String.startsWith_string_iff]; decide)
    · exact declares _ _ (by rw [String.startsWith_string_iff]; decide)
    · split at hx
      · obtain rfl := List.mem_singleton.mp hx
        apply declares
        rw [String.startsWith_string_iff]
        decide
      · contradiction
    · split at hx
      · obtain rfl := List.mem_singleton.mp hx
        exact declares _ _ (by rw [String.startsWith_string_iff]; decide)
      · contradiction
    · apply declares
      rw [String.startsWith_string_iff]
      decide

theorem output_lines (c : Code) (ho : c.outputs.size ≤ 4096)
    (hi : ∀ item ∈ c.outputs, item.1 < 100000) :
    Runs (if c.outputs.isEmpty then [] else
      ["declare void @vastitas_print_v1(ptr, i64, i32, ptr, i32)"] ::
      ["declare i32 @vastitas_output_finish_v1(i32)"] :: c.outputs.toList.map outputGlobal)
      #[] p t d c.outputs p t d := by
  split
  · rename_i empty
    rw [Array.isEmpty_iff.mp empty]
    exact .nil
  · have h := outputs c.outputs.toList (o := #[]) (p := p) (t := t) (d := d) (by simpa using ho)
      (fun i hh => hi i (Array.mem_toList_iff.mp hh))
    rw [Array.toList_empty,List.nil_append,Array.toArray_toList] at h
    have start : Runs [["declare void @vastitas_print_v1(ptr, i64, i32, ptr, i32)"],
        ["declare i32 @vastitas_output_finish_v1(i32)"]] #[] p t d #[] p t d := by
      apply declared (by decide)
      intro line hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact declares _ _ (by rw [String.startsWith_string_iff]; decide)
      · obtain rfl := List.mem_singleton.mp hx
        exact declares _ _ (by rw [String.startsWith_string_iff]; decide)
    exact start.append h

theorem prelude_lines (c : Code) (v : c.valid = true) (ho : c.outputs.size ≤ 4096)
    (hi : ∀ item ∈ c.outputs, item.1 < 100000)
    (hd : ∀ ds ∈ c.diagonals, ds.length ≤ 4096)
    (live : c.effects = false → c.diagonals = #[]) :
    Runs c.preludeLines #[] #[] #[] #[] c.outputs c.primitives #[] c.diagonals := by
  simp only [Code.valid,Code.validFrame,Bool.and_eq_true] at v
  have hp : c.primitives.size ≤ 4096 := of_decide_eq_true v.1.1.1.2
  have ok : ∀ a ∈ c.primitives.toList, PrimitiveCall.decode a.encode = some a := by
    intro a ha
    exact eq_of_beq (List.all_eq_true.mp v.1.1.2 a ha)
  unfold Code.preludeLines
  dsimp only
  refine Runs.append ?_ (storage_lines _ ho hd live)
  refine Runs.append ?_ (primitive_lines _ ho hp ok)
  have agg : Runs (if c.usesComplex then complexLines else [])
      c.outputs #[] #[] #[] c.outputs #[] #[] #[] := by
    split
    · have head : ∀ l ∈ complexLines, (Line.text l).startsWith "%z" := by
        simp only [complexLines,List.mem_cons,List.not_mem_nil,or_false]
        rintro l (rfl|rfl) <;> rw [String.startsWith_string_iff] <;> decide
      constructor
      all_goals
        apply steps_skip
        intro x hx
        obtain ⟨line,hx',rfl⟩ := List.mem_map.mp hx
      · exact output_idle (head line hx') (by decide) ho
      · exact primitive_idle (head line hx') (by decide) _
      · exact table_idle (head line hx') (by decide) _ _
      · exact diagonal_idle (head line hx') (by decide) _
    · exact Runs.nil
  refine Runs.append ?_ agg
  simp only [List.append_assoc]
  refine (output_lines c ho hi).append (declared ho ?_)
  intro x hx
  simp only [List.mem_append,List.mem_map] at hx
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | ⟨_,_,rfl⟩
  · split at hx
    · obtain rfl := List.mem_singleton.mp hx
      exact declares _ _ (by rw [String.startsWith_string_iff]; decide)
    · contradiction
  · split at hx
    · contradiction
    · obtain rfl := List.mem_singleton.mp hx
      exact declares _ _ (by rw [String.startsWith_string_iff]; decide)
  · split at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact declares _ _ (by rw [String.startsWith_string_iff]; decide)
      · obtain rfl := List.mem_singleton.mp hx
        exact declares _ _ (by rw [String.startsWith_string_iff]; decide)
    · contradiction
  · split at hx
    · obtain rfl := List.mem_singleton.mp hx
      exact declares _ _ (by rw [String.startsWith_string_iff]; decide)
    · contradiction
  · split at hx
    · obtain rfl := List.mem_singleton.mp hx
      exact declares _ _ (by rw [String.startsWith_string_iff]; decide)
    · contradiction
  · split at hx
    · simp only [conversionLines,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact declares _ _ (by rw [String.startsWith_string_iff]; decide)
    · contradiction
  · split at hx
    · simp only [optionLines,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact declares _ _ (by rw [String.startsWith_string_iff]; decide)
    · contradiction
  · split at hx
    · simp only [vecLines,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact declares _ _ (by rw [String.startsWith_string_iff]; decide)
    · contradiction
  · split at hx
    · simp only [resultLines,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        exact declares _ _ (by rw [String.startsWith_string_iff]; decide)
    · contradiction
  · split at hx
    · simp only [textLines,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact declares _ _ (by rw [String.startsWith_string_iff]; decide)
    · contradiction
  · apply text_prefix

/-- All data sections of the printer are inverted under the actual numerical
guards. Diagonals must be empty when storage is absent, as the printer omits
the entire section in that case. -/
theorem printed_prelude {c : Code} {p : String}
    (v : c.valid = true) (ho : c.outputs.size ≤ 4096)
    (hi : ∀ item ∈ c.outputs, item.1 < 100000)
    (hd : ∀ ds ∈ c.diagonals, ds.length ≤ 4096)
    (live : c.effects = false → c.diagonals = #[])
    (hp : p.splitOn "\n" = [""] ++ (c.preludeLines ++ tablesLines c.narrow c.tables.toList 0).map Line.text ++ [""]) :
    Prelude p c := by
  have pre := prelude_lines c v ho hi hd live
  simp only [Code.valid,Code.validFrame,Code.validTables,Bool.and_eq_true] at v
  have checks := v.1.1.1.1.1.1.1
  have ts := tables c.narrow c.tables (p := c.primitives) (d := c.diagonals) ho
    (of_decide_eq_true checks.1.1) (List.all_eq_true.mp checks.1.2)
  have all := ((Runs.blank (by decide : (#[] : Outputs).size ≤ 4096)).append (pre.append ts)).append
    (Runs.blank ho)
  unfold Prelude
  rw [hp]
  have eq : [""] ++ (c.preludeLines ++ tablesLines c.narrow c.tables.toList 0).map Line.text ++ [""] =
      ([[]] ++ (c.preludeLines ++ tablesLines c.narrow c.tables.toList 0) ++ [[]]).map Line.text := by
    simp only [List.map_append,List.map_cons,List.map_nil]; rfl
  rw [eq]
  exact ⟨all.outputs,all.calls,⟨_,all.tables,rfl⟩,all.diagonals⟩

end VastitasOracle.FlowData
