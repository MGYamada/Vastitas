import VastitasOracle.FlowOriginMarksBody

set_option autoImplicit false

namespace VastitasOracle.FlowOriginMarks
open VastitasKernel LLVM ExactFlow Framing

private theorem intercalate_member {α : Type} {x : List α} {xs : List (List α)}
    (sep : List α) (mem : x ∈ xs) : x <:+: List.intercalate sep xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    cases ys with
    | nil => rw [List.mem_singleton.mp mem]; simp
    | cons z zs =>
      rw [List.intercalate_cons_cons,List.append_assoc]
      cases List.mem_cons.mp mem with
      | inl e =>
        rw [e]
        exact (List.prefix_append ..).isInfix
      | inr h => exact List.infix_append_of_infix_right (List.infix_append_of_infix_right (ih h))

/-- A scanner piece contains no occurrence of the separator that ended it.
The prefix check is on the unread suffix and hence covers partial matches. -/
private theorem clear {m xs : Octets} {ps : List Octets} (ne : m ≠ []) (h : Layout m xs ps) :
    ∀ p ∈ ps, ¬ m <:+: p := by
  induction h with
  | empty => simpa using ne
  | @boundary xs ps h ih =>
    intro p hp
    cases List.mem_cons.mp hp with
    | inl e => simpa [e] using ne
    | inr mem => exact ih p mem
  | @data b xs p ps avoid h ih =>
    have first : p <+: xs := by
      rw [← h.rejoin]
      cases ps with
      | nil => simp
      | cons x xs =>
        rw [List.intercalate_cons_cons,List.append_assoc]
        exact List.prefix_append ..
    intro q hq
    cases List.mem_cons.mp hq with
    | inl e =>
      rw [e,List.infix_cons_iff]
      exact fun hit => hit.elim (fun pre => avoid (pre.trans (List.cons_prefix_cons.mpr ⟨rfl,first⟩)))
        (ih p (.head ..))
    | inr mem => exact ih q (.tail _ mem)

private theorem function_member {i : Nat} {xs : List Octets} {fs : List Func}
    (h : Functions i xs fs) (f : Func) (mem : f ∈ fs) :
    ∃ j s, utf s ∈ xs ∧ Section j s f := by
  induction h with
  | nil => contradiction
  | @cons i s g xs fs one _ ih =>
    cases List.mem_cons.mp mem with
    | inl e => rw [e]; exact ⟨i,s,.head _,one⟩
    | inr h =>
      obtain ⟨j,t,found,sect⟩ := ih h
      exact ⟨j,t,.tail _ found,sect⟩

private theorem public_line {ls : List String} {name : String} (h : publicName ls = some name) :
    "; public " ++ name ∈ ls := by
  cases ls with
  | nil => contradiction
  | cons line rest =>
    have start : line.startsWith "; public " := by
      simp only [publicName,List.head?_cons,Option.filter_some] at h
      split at h
      · assumption
      · contradiction
    obtain ⟨tail,eq⟩ := String.startsWith_string_iff.mp start
    have shape : line = "; public " ++ String.ofList tail := by
      rw [←String.toList_inj,String.toList_append,String.toList_ofList (l := tail)]; exact eq.symm
    rw [shape,publicName_print] at h
    rw [shape,Option.some.inj h]
    exact .head _

private theorem string_member (m : String) {s : String} {xs : List String} (mem : s ∈ xs) :
    ∃ p q, p ++ s ++ q = String.intercalate m xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      rw [List.mem_singleton.mp mem]
      exact ⟨"","",by simp⟩
    | cons y ys =>
      rw [String.intercalate_cons_cons]
      cases List.mem_cons.mp mem with
      | inl eq =>
        rw [eq]
        exact ⟨"",m ++ String.intercalate m (y :: ys), by simp [String.append_assoc]⟩
      | inr h =>
        obtain ⟨p,q,e⟩ := ih h
        exact ⟨x ++ m ++ p,q,by simp [← e,String.append_assoc]⟩

private theorem below {s a m : String} (mem : a ∈ s.splitOn m)
    (eq : String.intercalate m (s.splitOn m) = s) :
    (utf a <:+: utf s) ∧ (a.toList <:+: s.toList) := by
  obtain ⟨p,q,split⟩ := string_member m mem
  have found := split.trans eq
  constructor
  · exact ⟨utf p,utf q,by rw [←utf_append,←utf_append,found]⟩
  · exact ⟨p.toList,q.toList,by rw [←String.toList_append,←String.toList_append,found]⟩

/-- A successful read recovers each export from a single public comment.
The line belongs to a block-free heading inside one function section.
The two byte partitions exclude both remaining separators. -/
theorem necessary {c : Code} (h : Components c) : Named c := by
  obtain ⟨prefix_,main_,pre,sections,outer_,inner_,functions_,_,_⟩ := h
  intro f mem name exported
  obtain ⟨i,s,hs,section_⟩ := function_member functions_ f mem
  obtain ⟨head,parts,ret,lines,_,_,eq,_,first,_,pub,_,_,_⟩ := section_
  have noMain := clear (by decide +kernel) outer_ prefix_ (.head ..)
  have noFlow := clear (by decide +kernel) inner_ (utf s) (.tail _ hs)
  have part : utf s <:+: prefix_ := by
    rw [←inner_.rejoin]
    exact intercalate_member _ (.tail _ hs)
  obtain ⟨rejoin,noblock⟩ := FlowSplit.splitOn_facts "; block (" s ⟨';'," block (".toList,rfl,by decide⟩
  obtain ⟨rest,nolf⟩ := FlowSplit.splitOn_facts "\n" head ⟨'\n',[],rfl,by decide⟩
  have heading : head ∈ s.splitOn "; block (" := by rw [eq]; exact .head ..
  have note : "; public " ++ name ∈ head.splitOn "\n" := by
    rw [first]
    exact .tail _ (public_line (pub.trans exported))
  have line := below note rest
  have bytes := line.1.trans (below heading rejoin).1
  exact ⟨fun hit => noMain ((hit.trans bytes).trans part),fun hit => noFlow (hit.trans bytes),
    fun hit => noblock _ heading (hit.trans line.2),
    fun hit => nolf _ note (by
      obtain ⟨p,q,eq⟩ := List.append_of_mem hit
      exact ⟨p,q,by rw [eq,List.append_assoc]; rfl⟩)⟩

end VastitasOracle.FlowOriginMarks
