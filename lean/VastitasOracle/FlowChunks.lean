import VastitasOracle.FlowGlobals
import VastitasOracle.FlowOriginMarksLines

set_option autoImplicit false

namespace VastitasOracle.FlowChunks
open VastitasKernel LLVM ExactFlow Framing FlowShape FlowMachine FlowPieces FlowOriginMarks

/-! Show that the block delimiter never occurs within an individual
chunk of a printed function, even across its line boundaries. -/
private theorem declarations_ok (fn : Nat) (f : Func) (placed : FlowReports.Placed f) :
    LS (globals fn f ++ (reports f ++ [defineLine fn f])) := by
  refine LS.app ?_ (LS.app ?_ (LS.cons ?_ LS.nil))
  · intro l hl
    obtain ⟨⟨b,i⟩,_,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨_,_,h⟩ := List.mem_filterMap.mp h
    simp only [global] at h
    split at h
    · -- The constant of a string literal: its bytes are digits after backslashes.
      rename_i value _
      have bytes : OK (escapedText value) := by rw [FlowData.escaped_text]; exact escaped _
      rw [← Option.some.inj h]
      unfold textGlobal textName constantScope
      safeParts
    split at h <;> try contradiction
    obtain ⟨_,hv,h⟩ := Option.bind_eq_some_iff.mp h
    have ok := literal hv
    rw [← Option.some.inj h]
    unfold constantName constantScope
    safeParts
  · intro l hl
    obtain ⟨⟨b,_⟩,hb,h⟩ := List.mem_filterMap.mp hl
    obtain ⟨call,hc,h⟩ := Option.bind_eq_some_iff.mp h
    exact report h (placed b (List.fst_mem_of_mem_zipIdx hb) call hc)
  · simp only [defineLine,fnName,reg]
    safeParts
    all_goals split <;> safeParts
    all_goals first | (change OK "define "; decide +kernel) | (split <;> safeParts)

/-- Public comments only need the actual delimiter exclusions. Ordinary
declarations satisfy the stronger alphabet invariant of the printer. -/
theorem heading_ok (fn : Nat) (f : Func) (placed : FlowReports.Placed f)
    (named : ∀ s, f.exported = some s → Spelling s) :
    ∀ l ∈ heading fn f, (¬ "; block (".toList <:+: l.text.toList) ∧ '\n' ∉ l.text.toList := by
  intro l hl
  rw [heading,List.append_assoc,List.append_assoc] at hl
  rcases List.mem_append.mp hl with mem | mem
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    have e : f.exported = some s := by simpa using hs
    rw [Line.text,String.join_cons,String.join_cons,String.join_nil,String.append_empty]
    exact (named s e).2.2
  · have ok := declarations_ok fn f placed l mem
    exact ⟨OK.no_block ok, OK.no_lf ok⟩

theorem heading_single (fn : Nat) (f : Func) (placed : FlowReports.Placed f)
    (named : ∀ s, f.exported = some s → Spelling s) :
    Single (heading fn f) :=
  fun l hl => (heading_ok fn f placed named l hl).2

private theorem body_ok (c : Code) (fn : Nat) (f : Func) (v : Item) :
    LS (label v.2 :: following c fn f v) := by
  have h : LS (block c fn f v).tail := block_tail _ _ _ _ _ _ _ _ _ _
  rw [block_eq,List.tail_cons] at h
  exact h

private theorem sig_ok (b : Block) : L (sig b) :=
  L.app (names_ok b.params) (L.cons (by decide +kernel) L.nil)

theorem block_single (c : Code) (fn : Nat) (f : Func) (v : Item) :
    Single (block c fn f v) := by
  rw [block_eq]
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hl
  · rw [Line.text,String.join_cons,String.toList_append,List.mem_append]
    exact fun h => h.elim (by decide) (OK.no_lf (sig_ok v.1))
  · exact OK.no_lf (body_ok c fn f v _ hl)

private theorem delimiter {m a b : List Char} (nl : '\n' ∉ m)
    (ha : ¬ m <:+: a) (hb : ¬ m <:+: b) : ¬ m <:+: a ++ '\n' :: b := by
  intro h
  rcases List.infix_append_iff.mp h with h | h | ⟨x,y,e,_,p⟩
  · exact ha h
  · cases List.infix_cons_iff.mp h with
    | inl pref =>
      cases m with
      | nil => exact ha (by simp)
      | cons t ts => exact nl ((List.cons_prefix_cons.mp pref).1 ▸ List.mem_cons_self ..)
    | inr h => exact hb h
  · cases y with
    | nil =>
      rw [List.append_nil] at e
      subst x
      exact ha (by assumption : m <:+ a).isInfix
    | cons t ts =>
      have eq := (List.cons_prefix_cons.mp p).1
      subst t
      exact nl (by rw [e]; simp)

private theorem clear (xs : List Line) (all : ∀ l ∈ xs, ¬ "; block (".toList <:+: l.text.toList)
    (s : String) (hs : OK s) :
    ¬ "; block (".toList <:+: (s ++ "\n" ++ render xs).toList := by
  suffices ¬ "; block (".toList <:+: (render xs).toList by
    rw [String.append_assoc,String.toList_append,String.toList_append]
    exact delimiter (by decide) hs.no_block this
  induction xs with
  | nil => decide
  | cons l ls ih =>
    rw [show render (l :: ls) = l.text ++ "\n" ++ render ls by simp [render],String.append_assoc,
      String.toList_append,String.toList_append]
    exact delimiter (by decide) (all l (.head _)) (ih (fun a h => all a (.tail _ h)))

theorem chunk_clear (c : Code) (fn : Nat) (f : Func) (placed : FlowReports.Placed f)
    (named : ∀ s, f.exported = some s → Spelling s) :
    ∀ x ∈ chunks c fn f, ¬ "; block (".toList <:+: x.toList := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact clear (heading fn f) (fun l hl => (heading_ok fn f placed named l hl).1) _ (kind f.result)
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    have last : LS (footer f v) := by unfold footer; split <;> safeParts
    have all := LS.app (body_ok c fn f v) last
    exact clear ((label v.2 :: following c fn f v) ++ footer f v)
      (fun l hl => OK.no_block (all l hl)) _ (sig_ok v.1)

end VastitasOracle.FlowChunks
