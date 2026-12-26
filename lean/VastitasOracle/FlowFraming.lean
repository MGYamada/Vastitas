import VastitasKernel.LLVM.ExactFlowParse

set_option autoImplicit false

namespace VastitasKernel.LLVM.ExactFlow
namespace Framing
abbrev Octets := List UInt8

def utf (s : String) := s.toUTF8.data.toList
def text (bs : Octets) := String.fromUTF8? ⟨bs.toArray⟩

theorem text_utf (s : String) : text (utf s) = some s := by
  change String.fromUTF8? ⟨s.toByteArray.data.toList.toArray⟩ = some s
  simp [String.fromUTF8?, s.isValidUTF8]
  rfl

theorem utf_text {bs : Octets} {s : String} (h : text bs = some s) : utf s = bs := by
  unfold text String.fromUTF8? at h
  split at h
  · cases h
    exact List.toList_toArray
  · contradiction

theorem utf_append (s t : String) : utf (s ++ t) = utf s ++ utf t :=
  ByteArray.toList_data_append

/-- Even for a short body, the bounded window includes the whole header.
The unread end of that window and the untouched bytes reconstruct the body. -/
theorem header_window (h : TargetHeader) (xs : Octets) :
    TargetHeader.readPrefix ((h.print ++ xs).take TargetHeader.maxBytes) =
      some (h, xs.take (TargetHeader.maxBytes - h.print.length)) ∧
    xs.take (TargetHeader.maxBytes - h.print.length) ++
      (h.print ++ xs).drop TargetHeader.maxBytes = xs := by
  simp [List.take_append, List.drop_append, List.take_of_length_le h.print_length_le,
    List.drop_eq_nil_of_le h.print_length_le, TargetHeader.readPrefix_append]

/-- A leftmost, non-overlapping partition. A data octet must not start a
separator, including a match across the end of a piece. -/
inductive Layout (mark : Octets) : Octets → List Octets → Prop
  | empty : Layout mark [] [[]]
  | data {b xs p ps} : ¬ mark <+: b :: xs → Layout mark xs (p :: ps) →
      Layout mark (b :: xs) ((b :: p) :: ps)
  | boundary {xs ps} : Layout mark xs ps → Layout mark (mark ++ xs) ([] :: ps)

variable {m xs : Octets} {ps : List Octets}

private theorem skip_mark (m rest xs p : Octets) (ps : List Octets) :
    cut m (rest ++ xs) rest.length p ps = cut m xs 0 p ps := by
  induction rest with
  | nil => rfl
  | cons b rest ih => rw [List.cons_append, List.length_cons, cut, ih]

private theorem cut_mark (hm : m ≠ []) (xs p : Octets) (ps : List Octets) :
    cut m (m ++ xs) 0 p ps = cut m xs 0 [] (p.reverse :: ps) := by
  cases m with
  | nil => contradiction
  | cons b bs =>
    have hp : (b :: bs).isPrefixOf (b :: (bs ++ xs)) = true :=
      List.isPrefixOf_iff_prefix.mpr ⟨xs,rfl⟩
    rw [List.cons_append, cut, ite_eq_left hp, List.length_cons, Nat.add_sub_cancel, skip_mark]

theorem Layout.exists (hm : m ≠ []) (xs : Octets) : ∃ p ps, Layout m xs (p :: ps) := by
  induction n : xs.length using Nat.strongRecOn generalizing xs with
  | ind k ih =>
    cases xs with
    | nil => exact ⟨_,_,.empty⟩
    | cons b xs =>
      by_cases h : m <+: b :: xs
      · obtain ⟨ys, e⟩ := h
        have lt : ys.length < (b :: xs).length := by
          rw [← e, List.length_append]
          have := List.length_pos_iff.mpr hm
          omega
        obtain ⟨p, ps, hl⟩ := ih _ (by rw [← n]; exact lt) ys rfl
        exact ⟨[],p :: ps,e ▸ Layout.boundary hl⟩
      · obtain ⟨p, ps, hl⟩ := ih _ (by rw [← n]; simp) xs rfl
        exact ⟨_,_,.data h hl⟩

private theorem Layout.acc (hm : m ≠ []) (l : Layout m xs ps) (p : Octets) (done : List Octets) :
    cut m xs 0 p done = done.reverse ++
      ((p.reverse ++ ps.headD []) :: ps.tail) := by
  induction l generalizing p done with
  | empty => simp [cut]
  | data hn _ ih =>
    rw [cut, ite_eq_right (mt List.isPrefixOf_iff_prefix.mp hn), ih]
    simp
  | boundary h ih =>
    rw [cut_mark hm, ih]
    cases h <;> simp

theorem cut_iff (hm : m ≠ []) : cut m xs = ps ↔ Layout m xs ps := by
  have eq : ∀ qs, Layout m xs qs → cut m xs = qs := by
    intro qs l
    have h := l.acc hm [] []
    cases l <;> simpa using h
  constructor
  · intro h
    obtain ⟨p, qs, l⟩ := Layout.exists hm xs
    rwa [← h, eq _ l]
  · exact eq _

/-- Framing never invents bytes. -/
theorem Layout.rejoin (h : Layout m xs ps) : List.intercalate m ps = xs := by
  induction h with
  | empty => rfl
  | @data b xs p ps _ _ ih =>
    cases ps <;> exact congrArg (b :: ·) ih
  | boundary h ih =>
    cases h <;> simp [List.intercalate] at ih ⊢ <;> simp [ih]

end Framing
end VastitasKernel.LLVM.ExactFlow
