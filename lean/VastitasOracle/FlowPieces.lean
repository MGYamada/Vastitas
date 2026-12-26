import VastitasOracle.FlowReadback

set_option autoImplicit false

namespace VastitasOracle.FlowPieces
open VastitasKernel.LLVM ExactFlow Framing

/-- A separator without a newline cannot straddle two lines. -/
private theorem before_newline {m xs rest : Octets} (nl : 10 ∉ m)
    (h : m <+: xs ++ 10 :: rest) : m <+: xs := by
  induction xs generalizing m with
  | nil =>
    cases m with
    | nil => exact List.prefix_rfl
    | cons b bs =>
      have eq := (List.cons_prefix_cons.mp h).1
      subst b
      simp at nl
  | cons a xs ih =>
    cases m with
    | nil => simp
    | cons b bs =>
      have e := List.cons_prefix_cons.mp h
      exact List.cons_prefix_cons.mpr ⟨e.1,ih (by simp_all) e.2⟩

private theorem prepend_line {m xs rest p : Octets} {ps : List Octets}
    (nl : 10 ∉ m) (nonempty : m ≠ []) (clean : ¬ m <:+: xs)
    (h : Layout m rest (p :: ps)) :
    Layout m (xs ++ 10 :: rest) ((xs ++ 10 :: p) :: ps) := by
  induction xs with
  | nil =>
    apply Layout.data _ h
    intro hp
    exact nonempty (by simpa using before_newline (xs := []) nl hp)
  | cons b xs ih =>
    exact Layout.data (fun hp => clean (before_newline (xs := b :: xs) nl hp).isInfix)
      (ih fun hi => clean (List.infix_cons hi))

/-- All pieces except the last end in a newline. Checking each piece for a
reserved substring suffices, without running cut on the assembled bytes. -/
theorem joined {m : Octets} (nl : 10 ∉ m) (ne : m ≠ []) (parts : List Octets)
    (nonempty : parts ≠ []) (clean : ∀ p ∈ parts, ¬ m <:+: p)
    (ends : ∀ p ∈ parts, ∃ q, p = q ++ [10]) :
    Layout m (List.intercalate m parts) parts := by
  induction parts with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨q,rfl⟩ := ends p (by simp)
    have no : ¬ m <:+: q := fun h => clean _ (List.mem_cons_self ..) (List.infix_append_of_infix_left h)
    cases ps with
    | nil =>
      simpa using (prepend_line nl ne no Layout.empty)
    | cons p ps =>
      have tail := ih (by simp) (fun _ h => clean _ (List.mem_cons_of_mem _ h))
        (fun _ h => ends _ (List.mem_cons_of_mem _ h))
      rw [List.intercalate_cons_cons]
      simpa [List.append_assoc] using (prepend_line nl ne no (Layout.boundary tail))

def render (lines : List Line) := String.join (lines.map fun l => l.text ++ "\n")

theorem render_append (xs ys : List Line) : render (xs ++ ys) = render xs ++ render ys := by
  simp [render]

private theorem render_intercalate (xs : List Line) (h : xs ≠ []) :
    render xs = String.intercalate "\n" (xs.map Line.text) ++ "\n" := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => simp [render]
    | cons b bs =>
      rw [show render (a :: b :: bs) = a.text ++ "\n" ++ render (b :: bs) by simp [render],
        ih (by simp)]
      simp [String.intercalate_cons_cons,String.append_assoc]

def prints (c : Code) := functionsLines c.narrow c.signatures c.tables c.diagonals c.entry c.outputs

def sectionText (c : Code) (i : Nat) (f : Func) :=
  f.result.name ++ "\n" ++ render (prints c [f] i).tail

theorem single (c : Code) (i : Nat) (f : Func) :
    render (prints c [f] i) = "; flow -> " ++ sectionText c i f := by
  have first : prints c [f] i = ["; flow -> ",f.result.name] :: (prints c [f] i).tail := by rfl
  conv => lhs; rw [first]
  simp [render, sectionText, Line.text, String.append_assoc]

def front (c : Code) :=
  "\n" ++ render (c.preludeLines ++ tablesLines c.narrow c.tables.toList 0)

def sections (c : Code) (fs : List Func) (i : Nat) :=
  (fs.zipIdx i).map fun (f,j) => utf (sectionText c j f)

theorem print_functions (c : Code) (fs : List Func) (i : Nat) (p : Octets) :
    p ++ utf (render (prints c fs i)) = List.intercalate flowMark (p :: sections c fs i) := by
  induction fs generalizing p i with
  | nil =>
    change p ++ [] = _
    simp [sections]
  | cons f fs ih =>
    have split : prints c (f :: fs) i = prints c [f] i ++ prints c fs (i+1) := by
      simpa [prints] using functionsLines_append c.narrow c.signatures c.tables c.diagonals
        c.entry c.outputs fs [f] i
    rw [split,render_append,single,utf_append,utf_append]
    change p ++ (flowMark ++ _ ++ _) = List.intercalate flowMark (p :: utf (sectionText c i f) :: sections c fs (i+1))
    rw [List.intercalate_cons_cons, ← ih]
    simp [List.append_assoc]

theorem function_sections (c : Code) (fs : List Func) (i : Nat)
    (localSections : ∀ t ∈ fs.zipIdx i, Section t.2 (sectionText c t.2 t.1) t.1) :
    Functions i (sections c fs i) fs := by
  induction fs generalizing i with
  | nil => exact .nil
  | cons f fs ih =>
    rw [List.zipIdx_cons] at localSections
    exact .cons (localSections (f,i) (by simp)) (ih _ fun t ht => localSections t (List.mem_cons_of_mem _ ht))

def pieces (c : Code) := utf (front c) :: sections c c.functions.toList 0
def prefixBytes (c : Code) := List.intercalate flowMark (pieces c)
def closing (c : Code) : List Octets :=
  match c.entry with
  | none => []
  | some _ => [utf ("\n" ++ render c.mainLines.tail)]

theorem body_eq (c : Code) (nonempty : c.bodyLines ≠ []) :
    body c = List.intercalate mainMark (prefixBytes c :: closing c) := by
  have before : utf ("\n" ++ render (c.preludeLines ++ tablesLines c.narrow c.tables.toList 0 ++
      prints c c.functions.toList 0)) = prefixBytes c := by
    rw [render_append, ← String.append_assoc, utf_append]
    exact print_functions ..
  unfold body
  rw [String.append_assoc,← render_intercalate _ nonempty]
  change utf ("\n" ++ render (_ ++ c.mainLines)) = _
  unfold prints at before
  rw [render_append, ← String.append_assoc,utf_append,before]
  cases e : c.entry with
  | none => simp [closing,e,Code.mainLines,render,show utf "" = [] by rfl]
  | some i =>
    have first : c.mainLines = ["define i32 @main() {"] :: c.mainLines.tail := by
      unfold Code.mainLines
      rw [e]
      rfl
    have start : render c.mainLines = "define i32 @main() {" ++ ("\n" ++ render c.mainLines.tail) := by
      conv => lhs; rw [first]
      rw [← String.append_assoc]
      simp [render,Line.text]
    rw [start,utf_append]
    simp [closing,e,List.intercalate_cons_cons,mainMark,List.append_assoc]

private theorem render_end (s : String) (ls : List Line) :
    ∃ y, utf (s ++ "\n" ++ render ls) = y ++ [10] := by
  rcases List.eq_nil_or_concat ls with rfl | ⟨xs,b,rfl⟩
  · exact ⟨utf s,by simp [render,utf_append,show utf "\n" = [10] by rfl]⟩
  · rw [List.concat_eq_append,render_append]
    simp only [render,List.map_cons,List.map_nil,String.join_cons,String.join_nil,
      String.append_empty,← String.append_assoc]
    rw [utf_append]
    exact ⟨_,rfl⟩

theorem pieces_end (c : Code) : ∀ p ∈ pieces c, ∃ y, p = y ++ [10] := by
  intro p hp
  cases List.mem_cons.mp hp with
  | inl e =>
    subst p
    simpa [front] using render_end "" (c.preludeLines ++ tablesLines c.narrow c.tables.toList 0)
  | inr e =>
    obtain ⟨⟨f,i⟩,_,rfl⟩ := List.mem_map.mp e
    exact render_end _ _

private theorem join_end (m : Octets) (xs : List Octets) (h : xs ≠ [])
    (ends : ∀ x ∈ xs, ∃ y, x = y ++ [10]) :
    ∃ y, List.intercalate m xs = y ++ [10] := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => simpa using ends a (by simp)
    | cons b bs =>
      obtain ⟨ys,e⟩ := ih (by simp) (fun x hx => ends x (List.mem_cons_of_mem a hx))
      rw [List.intercalate_cons_cons,e,← List.append_assoc]
      exact ⟨_,rfl⟩

theorem module_end (c : Code) : ∀ p ∈ prefixBytes c :: closing c, ∃ y, p = y ++ [10] := by
  intro p hp
  cases List.mem_cons.mp hp with
  | inl e =>
    subst p
    exact join_end _ _ (by simp [pieces]) (pieces_end c)
  | inr e =>
    unfold closing at e
    split at e
    · contradiction
    · simp only [List.mem_singleton] at e
      rw [e]
      simpa using render_end "" c.mainLines.tail

/-- A compositional sufficient condition on the printer's own fragments.
No whole-buffer read or split, or successful publication, is a premise. -/
theorem of_pieces (c : Code) (nonempty : c.bodyLines ≠ [])
    (outer : ∀ x ∈ prefixBytes c :: closing c, ¬ mainMark <:+: x)
    (inner : ∀ x ∈ pieces c, ¬ flowMark <:+: x)
    (pre : Prelude (front c) c) (entry : Entry (closing c) c.entry)
    (fs : ∀ t ∈ c.functions.toList.zipIdx, Section t.2 (sectionText c t.2 t.1) t.1) :
    Components c := by
  refine ⟨prefixBytes c,closing c,front c,sections c c.functions.toList 0,?_,?_,function_sections c _ _ fs,entry,pre⟩
  · rw [body_eq c nonempty]
    exact joined (by decide) (by decide) _ (by simp) outer (module_end c)
  · exact joined (by decide) (by decide) (pieces c) (by simp [pieces]) inner (pieces_end c)

end VastitasOracle.FlowPieces
