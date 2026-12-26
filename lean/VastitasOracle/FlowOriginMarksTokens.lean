import VastitasOracle.FlowOriginMarks

set_option autoImplicit false
namespace VastitasOracle.FlowOriginMarks
open VastitasKernel LLVM LLVM.ExactFlow Framing FlowData

theorem OK.chars {s : String} (h : OK s) :
    ∀ a ∈ s.toList, a.val ≤ 127 ∧ a ≠ '\n' := by
  unfold OK at h
  generalize s.toList = xs at *
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [clean,allowed,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
    exact List.forall_mem_cons.mpr ⟨h.1.1.1,ih h.2⟩

theorem OK.no_lf {s : String} (h : OK s) : '\n' ∉ s.toList :=
  fun mem => (h.chars _ mem).2 rfl

theorem skip {xs ys : List Char} (ok : clean (xs ++ ys)) : clean ys := by
  induction xs with
  | nil => exact ok
  | cons a xs ih => exact ih (Bool.and_eq_true _ _ |>.mp ok).2

theorem OK.no_block {s : String} (h : OK s) : ¬ "; block (".toList <:+: s.toList := by
  rintro ⟨p,q,eq⟩
  unfold OK at h
  rw [←eq,List.append_assoc] at h
  have impossible := skip h
  change (false && _) = true at impossible
  contradiction

theorem OK.no_flow {s : String} (h : OK s) : ¬ "; flow -> ".toList <:+: s.toList := by
  rintro ⟨p,q,eq⟩
  unfold OK at h
  rw [←eq,List.append_assoc] at h
  have impossible := skip h
  change (false && _) = true at impossible
  contradiction

theorem OK.no_main {s : String} (h : OK s) : ¬ "define i32 @main() {".toList <:+: s.toList := by
  rintro ⟨p,q,eq⟩
  unfold OK at h
  rw [←eq,List.append_assoc] at h
  have tail := skip h
  have impossible := skip (xs := "define i32 ".toList) (ys := "@main() {".toList ++ q) tail
  change (false && _) = true at impossible
  contradiction

def unpack (b : UInt8) : Char := Char.ofNat b.toNat

theorem restore (s : String) (h : ∀ c ∈ s.toList, c.val ≤ 127) : (utf s).map unpack = s.toList := by
  change s.toByteArray.data.toList.map unpack = _
  rw [← String.utf8Encode_toList]
  generalize s.toList = xs at *
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have lo := h x (.head ..)
    have lt : x.val.toNat ≤ 127 := lo
    rw [List.utf8Encode_cons,List.utf8Encode_singleton,String.utf8EncodeChar_eq_singleton (Char.utf8Size_eq_one_iff.mpr lo)]
    simp only [ByteArray.data_append,Array.toList_append,List.map_append]
    rw [ih (fun _ hx => h _ (.tail _ hx))]
    change unpack x.toUInt8 :: xs = _
    congr 1
    unfold unpack
    have e : x.toUInt8.toNat = x.toNat := by
      change x.val.toNat % 256 = x.val.toNat
      omega
    rw [e,Char.ofNat_toNat]


theorem OK.main {s : String} (ok : OK s) : ¬ mainMark <:+: utf s := by
  intro h
  have eq := h.map unpack
  rw [restore s fun c hc => (ok.chars c hc).1] at eq
  exact ok.no_main eq

theorem OK.flow {s : String} (ok : OK s) : ¬ flowMark <:+: utf s := by
  intro h
  have eq := h.map unpack
  rw [restore s fun c hc => (ok.chars c hc).1] at eq
  exact ok.no_flow eq

/-- The module and function scanners use bytes, while the block and
line scanners use characters. Check the full exported comment in each. -/
def Spelling (s : String) : Prop :=
  (¬ mainMark <:+: utf ("; public " ++ s)) ∧ (¬ flowMark <:+: utf ("; public " ++ s)) ∧
  (¬ "; block (".toList <:+: ("; public " ++ s).toList) ∧ '\n' ∉ ("; public " ++ s).toList

theorem identifier_spelling {s : String} (h : Checker.Internal.validName s = true) : Spelling s := by
  have ok := OK.append (s := "; public ") (by decide +kernel) (ident h)
  exact ⟨ok.main,ok.flow,ok.no_block,ok.no_lf⟩

theorem main_tag {s : String} (ok : OK s) : ¬ mainMark <:+: (59 :: utf s) := by
  intro h
  cases List.infix_cons_iff.mp h with
  | inl p => exact absurd (p.head (by decide +kernel))  (by change ¬ (100 : UInt8) = 59; decide)
  | inr p => exact ok.main p

theorem block_flow {s : String} (ok : OK s) : ¬ flowMark <:+: utf ("; block (" ++ s) := by
  rw [utf_append]
  intro h
  cases List.infix_cons_iff.mp (show flowMark <:+: 59 :: (utf " block (" ++ utf s) from h) with
  | inl p =>
    have p' : 59 :: 32 :: 102 :: _ <+: (59 :: 32 :: 98 :: (_ ++ utf s) : Octets) := p
    exact absurd (List.cons_prefix_cons.mp (List.cons_prefix_cons.mp
      (List.cons_prefix_cons.mp p').2).2).1 (by decide +kernel)
  | inr p =>
    rw [← utf_append] at p
    exact (OK.append (by decide +kernel) ok).flow p

theorem newline {m a b : Octets} (nl : 10 ∉ m)
    (ha : ¬ m <:+: a) (hb : ¬ m <:+: b) : ¬ m <:+: a ++ 10 :: b := by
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

end VastitasOracle.FlowOriginMarks
