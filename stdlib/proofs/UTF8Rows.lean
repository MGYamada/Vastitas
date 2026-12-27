import stdlib.proofs.UTF8

/-! Equivalence with the byte ranges of Unicode Table 3-7.
The range grammar mentions neither Lean's decoder nor a scalar value. -/
namespace Vastitas.UTF8

def Continuation (x : UInt8) : Prop := 0x80 ≤ x.toNat ∧ x.toNat ≤ 0xbf

def ThreeStart (w x : UInt8) : Prop :=
  (w.toNat = 0xe0 ∧ 0xa0 ≤ x.toNat ∧ x.toNat ≤ 0xbf) ∨
  (0xe1 ≤ w.toNat ∧ w.toNat ≤ 0xec ∧ Continuation x) ∨
  (w.toNat = 0xed ∧ 0x80 ≤ x.toNat ∧ x.toNat ≤ 0x9f) ∨
  (0xee ≤ w.toNat ∧ w.toNat ≤ 0xef ∧ Continuation x)

def FourStart (w x : UInt8) : Prop :=
  (w.toNat = 0xf0 ∧ 0x90 ≤ x.toNat ∧ x.toNat ≤ 0xbf) ∨
  (0xf1 ≤ w.toNat ∧ w.toNat ≤ 0xf3 ∧ Continuation x) ∨
  (w.toNat = 0xf4 ∧ 0x80 ≤ x.toNat ∧ x.toNat ≤ 0x8f)

inductive Row : List UInt8 → Prop where
  | one {w : UInt8} : w.toNat ≤ 0x7f → Row [w]
  | two {w x : UInt8} : 0xc2 ≤ w.toNat → w.toNat ≤ 0xdf → Continuation x → Row [w, x]
  | three {w x y : UInt8} : ThreeStart w x → Continuation y → Row [w, x, y]
  | four {w x y z : UInt8} : FourStart w x → Continuation y → Continuation z → Row [w, x, y, z]

inductive Rows : ByteArray → Prop where
  | empty : Rows .empty
  | cons {l : List UInt8} {b : ByteArray} : Row l → Rows b → Rows (l.toByteArray ++ b)

theorem encode_row (c : Char) : Row (String.utf8EncodeChar c) := by
  have valid : IsScalar c.val.toNat := c.valid
  unfold IsScalar at valid
  simp only [String.utf8EncodeChar]
  split
  · apply Row.one
    simp only [UInt8.toNat_ofNat']
    omega
  split
  · apply Row.two <;> simp only [Continuation, UInt8.toNat_ofNat'] <;> omega
  split
  · apply Row.three <;> simp only [ThreeStart, Continuation, UInt8.toNat_ofNat'] <;> omega
  · apply Row.four <;> simp only [FourStart, Continuation, UInt8.toNat_ofNat'] <;> omega

private theorem of_scalar {xs : List UInt8} (n : Nat) (h : IsScalar n)
    (enc : ∀ c : Char, c.val.toNat = n → String.utf8EncodeChar c = xs) :
    ∃ c : Char, String.utf8EncodeChar c = xs := by
  obtain ⟨c, hc⟩ := (scalar_iff n).mp h
  exact ⟨c, enc c hc⟩

theorem Row.encoded {xs : List UInt8} (h : Row xs) :
    ∃ c : Char, String.utf8EncodeChar c = xs := by
  cases h with
  | @one w hw =>
    apply of_scalar w.toNat (by unfold IsScalar; omega)
    intro c hc
    simp [String.utf8EncodeChar, hc, hw]
  | @two w x hw hw' hx =>
    unfold Continuation at hx
    apply of_scalar ((w.toNat - 0xc0) * 64 + (x.toNat - 0x80)) (by unfold IsScalar; omega)
    intro c hc
    simp only [String.utf8EncodeChar, ite_eq_right (show ¬c.val.toNat ≤ 127 by omega),
      ite_eq_left (show c.val.toNat ≤ 2047 by omega), List.cons.injEq, eq_self, and_true, ← UInt8.toNat_inj,
      UInt8.toNat_ofNat']
    omega
  | @three w x y hw hy =>
    simp only [ThreeStart, Continuation] at hw hy
    apply of_scalar ((w.toNat - 0xe0) * 4096 + (x.toNat - 0x80) * 64 + (y.toNat - 0x80))
      (by unfold IsScalar; omega)
    intro c hc
    simp only [String.utf8EncodeChar, ite_eq_right (show ¬c.val.toNat ≤ 127 by omega),
      ite_eq_right (show ¬c.val.toNat ≤ 2047 by omega), ite_eq_left (show c.val.toNat ≤ 65535 by omega),
      List.cons.injEq, eq_self, and_true, ← UInt8.toNat_inj, UInt8.toNat_ofNat']
    omega
  | @four w x y z hw hy hz =>
    simp only [FourStart, Continuation] at hw hy hz
    apply of_scalar ((w.toNat - 0xf0) * 262144 + (x.toNat - 0x80) * 4096 +
      (y.toNat - 0x80) * 64 + (z.toNat - 0x80)) (by unfold IsScalar; omega)
    intro c hc
    simp only [String.utf8EncodeChar, ite_eq_right (show ¬c.val.toNat ≤ 127 by omega),
      ite_eq_right (show ¬c.val.toNat ≤ 2047 by omega), ite_eq_right (show ¬c.val.toNat ≤ 65535 by omega),
      List.cons.injEq, eq_self, and_true, ← UInt8.toNat_inj, UInt8.toNat_ofNat']
    omega

theorem wellFormed_iff_rows {b : ByteArray} : WellFormed b ↔ Rows b := by
  constructor
  · rintro ⟨xs, rfl⟩
    induction xs with
    | nil => rw [encode_nil]; exact .empty
    | cons c xs ih => rw [encode_cons]; exact .cons (encode_row c) ih
  · intro h
    induction h with
    | empty => exact wellFormed_empty
    | cons row _ ih =>
      obtain ⟨c, rfl⟩ := row.encoded
      obtain ⟨xs, rfl⟩ := ih
      exact ⟨c :: xs, encode_cons c xs⟩

end Vastitas.UTF8
