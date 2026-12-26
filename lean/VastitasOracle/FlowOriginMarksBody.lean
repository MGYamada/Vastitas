import VastitasOracle.FlowOriginMarksLines

set_option autoImplicit false
namespace VastitasOracle.FlowOriginMarks
open VastitasKernel LLVM LLVM.ExactFlow Framing FlowPieces

def Named (c : Code) := ∀ f ∈ c.functions.toList, ∀ s, f.exported = some s → Spelling s

theorem functions {P : Line → Prop} {c : Code} (placed : ∀ f ∈ c.functions.toList, FlowReports.Placed f)
    (head : ∀ f ∈ c.functions.toList, P ["; flow -> ",f.result.name])
    (body : ∀ f ∈ c.functions.toList, ∀ l, Part f l → P l) :
    ∀ l ∈ prints c c.functions.toList 0, P l := by
  generalize e : c.functions.toList = xs at *
  suffices ∀ i, ∀ l ∈ prints c xs i, P l from this 0
  clear e
  induction xs with
  | nil => simp [prints, functionsLines]
  | cons f fs ih =>
    intro i l h
    rw [show prints c (f :: fs) i = functionLines c.narrow c.signatures c.tables c.diagonals i f
      (if c.entry == some i then c.outputs else #[]) ++ prints c fs (i+1) by rfl] at h
    cases List.mem_append.mp h with
    | inl h =>
      generalize (if c.entry == some i then c.outputs else #[]) = sites at h
      have shape : functionLines c.narrow c.signatures c.tables c.diagonals i f sites =
          ["; flow -> ", f.result.name] :: (functionLines c.narrow c.signatures c.tables c.diagonals i f sites).tail := rfl
      rw [shape] at h
      cases List.mem_cons.mp h with
      | inl e => rw [e]; exact head f (.head ..)
      | inr h => exact body f (.head ..) l (function_tail _ _ _ _ _ _ _ (placed f (.head ..)) l h)
    | inr h => exact ih (fun _ hf => placed _ (.tail _ hf)) (fun _ hf => head _ (.tail _ hf)) (fun _ hf => body _ (.tail _ hf)) _ l h

theorem export_control {c : Code} (v : c.valid = true) {f : Func} (mf : f ∈ c.functions.toList)
    {s : String} (h : f.exported = some s) : '\n' ∉ s.toList := by
  simp only [Code.valid,Code.validFrame,Bool.and_eq_true] at v
  have ex := v.1.1.1.1.2
  split at ex
  · simp only [Bool.and_eq_true,List.all_eq_true] at ex
    have none := ex.2 f mf
    simp [h] at none
  · simp only [Bool.and_eq_true,List.all_eq_true] at ex
    have ok := ex.2 f mf
    simp only [h,Option.all_some,validName,List.all_eq_true,decide_eq_true_eq] at ok
    exact fun mem => absurd (ok _ mem) (by decide +kernel)

theorem no_lf {c : Code} (v : c.valid = true) :
    ∀ l ∈ c.bodyLines, '\n' ∉ l.text.toList := by
  intro l hl
  unfold Code.bodyLines at hl
  simp only [List.mem_append] at hl
  rcases hl with ((h | h) | h) | h
  · exact OK.no_lf (prelude c _ h)
  · exact OK.no_lf (tables _ _ _ _ h)
  · refine functions (c := c) (P := fun l => '\n' ∉ l.text.toList) (FlowReports.all_placed v) ?_ ?_ l h
    · intro f _
      simp only [Line.text,String.join_cons,String.join_nil,String.append_empty,
        String.toList_append,List.mem_append]
      exact fun h => h.elim (by decide +kernel) (kind _).no_lf
    · intro f mf l hint
      cases hint with
      | simple ok => exact OK.no_lf ok
      | block ok =>
        rw [Line.text,String.join_cons,String.toList_append,List.mem_append]
        exact fun h => h.elim (by decide +kernel) (OK.no_lf ok)
      | note eq =>
        simp only [Line.text,String.join_cons,String.join_nil,String.append_empty,
          String.toList_append,List.mem_append]
        exact fun h => h.elim (by decide +kernel) (export_control v mf eq)
  · have shape : c.mainLines = [] ∨ c.mainLines = ["define i32 @main() {"] :: c.mainLines.tail := by
      unfold Code.mainLines
      cases c.entry <;> first | exact .inl rfl | exact .inr rfl
    rcases shape with e | e
    · rw [e] at h; contradiction
    · rw [e] at h
      cases List.mem_cons.mp h with
      | inl e => rw [e]; decide +kernel
      | inr h => exact OK.no_lf (main c _ h)

theorem Part.reserve {c : Code} {f : Func} {l : Line}
    (h : Part f l) (named : Named c) (mem : f ∈ c.functions.toList) :
    (¬ mainMark <:+: utf l.text) ∧ (¬ flowMark <:+: utf l.text) := by
  cases h with
  | simple ok => exact ⟨OK.main ok, OK.flow ok⟩
  | block ok =>
    rw [Line.text,String.join_cons]
    refine ⟨?_,block_flow ok⟩
    rw [utf_append]
    have r : OK (" block (" ++ _) := OK.append (by decide +kernel) ok
    have no := main_tag r
    rw [utf_append] at no
    exact no
  | note eq =>
    have safe := named f mem _ eq
    simp only [Line.text,String.join_cons,String.join_nil,String.append_empty]
    exact ⟨safe.1,safe.2.1⟩

theorem rendered {mark : Octets} {ls : List Line} (ne : mark ≠ []) (nl : 10 ∉ mark)
    (h : ∀ l ∈ ls, ¬ mark <:+: utf l.text) : ¬ mark <:+: utf (render ls) := by
  induction ls with
  | nil =>
    change ¬ mark <:+: []
    simpa using ne
  | cons l ls ih =>
    rw [show render (l :: ls) = l.text ++ "\n" ++ render ls by simp [render],
      String.append_assoc,utf_append,utf_append]
    exact newline nl (h _ (.head ..)) (ih (fun l hl => h _ (.tail _ hl)))

theorem outer {c : Code} (placed : ∀ f ∈ c.functions.toList, FlowReports.Placed f) (named : Named c) :
    ∀ x ∈ prefixBytes c :: closing c, ¬ mainMark <:+: x := by
  intro x hx
  cases List.mem_cons.mp hx with
  | inl e =>
    have before : utf ("\n" ++ render (c.preludeLines ++ tablesLines c.narrow c.tables.toList 0 ++
        prints c c.functions.toList 0)) = prefixBytes c := by
      rw [render_append, ← String.append_assoc, utf_append]
      exact print_functions ..
    rw [e,← before,utf_append]
    apply newline (a := []) (by decide +kernel) (by decide +kernel)
    apply rendered (by decide +kernel) (by decide +kernel)
    intro l hl
    cases List.mem_append.mp hl with
    | inl h => exact OK.main (LS.app (prelude c) (tables _ _ _) l h)
    | inr h =>
      refine functions (c := c) (P := fun l => ¬ mainMark <:+: utf l.text) placed
        ?_ (fun _ mem _ part => (part.reserve named mem).1) l h
      intro f _
      have ok := main_tag (OK.append (s := " flow -> ") (by decide +kernel) (kind f.result))
      rw [utf_append] at ok
      simp only [Line.text,String.join_cons,String.join_nil,String.append_empty,utf_append]
      exact ok
  | inr h =>
    unfold closing at h
    split at h
    · contradiction
    · rw [List.mem_singleton.mp h,utf_append]
      apply newline (a := []) (by decide +kernel) (by decide +kernel)
      exact rendered (by decide +kernel) (by decide +kernel) fun l hl => OK.main (main c l hl)

theorem inner {c : Code} (placed : ∀ f ∈ c.functions.toList, FlowReports.Placed f) (named : Named c) : ∀ x ∈ pieces c, ¬ flowMark <:+: x := by
  intro x hx
  cases List.mem_cons.mp hx with
  | inl e =>
    rw [e,front,utf_append]
    apply newline (a := []) (by decide +kernel) (by decide +kernel)
    exact rendered (by decide +kernel) (by decide +kernel) fun l hl =>
      OK.flow (LS.app (prelude c) (tables _ _ _) l hl)
  | inr h =>
    obtain ⟨⟨f,i⟩,mem,rfl⟩ := List.mem_map.mp h
    have hf : f ∈ c.functions.toList := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp mem)
    dsimp only [sectionText]
    rw [String.append_assoc,utf_append,utf_append]
    apply newline (by decide +kernel) (kind f.result).flow
    apply rendered (by decide +kernel) (by decide +kernel)
    intro l hl
    simp only [prints,functionsLines,List.append_nil] at hl
    exact ((function_tail _ _ _ _ _ _ _ (placed f hf) l hl).reserve named hf).2

theorem artifact_names {json main} {req : ResourceSource.Wire.CheckedInput json main}
    {header : TargetHeader} (a : Artifact req header) : Named a.model :=
  fun f mem s eq => identifier_spelling (FlowOriginBounds.artifact_export_name a f mem s eq)

end VastitasOracle.FlowOriginMarks
