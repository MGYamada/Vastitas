import Init.Data.String.Basic

/-! The mathematical text invariant of std::utf8. A scalar is a Lean Char.
There is no IO, storage policy or compiler primitive in these definitions. -/

set_option autoImplicit false
namespace Vastitas.UTF8

def IsScalar (n : Nat) : Prop := n < 0xd800 ∨ (0xdfff < n ∧ n < 0x110000)

theorem scalar_iff (n : Nat) : IsScalar n ↔ ∃ c : Char, c.toNat = n := by
  constructor
  · intro h
    have lt : n < UInt32.size := by
      unfold IsScalar at h
      change n < 4294967296
      omega
    exact ⟨⟨UInt32.ofNatLT n lt, by simpa [IsScalar, UInt32.isValidChar, Nat.isValidChar,
      UInt32.toNat_ofNatLT] using h⟩, by simp [Char.toNat, UInt32.toNat_ofNatLT]⟩
  · rintro ⟨c, rfl⟩
    exact c.valid

def encode (c : Char) : ByteArray := (String.utf8EncodeChar c).toByteArray

def encodeAll (xs : List Char) : ByteArray := (String.ofList xs).toByteArray

theorem encodeAll_eq (xs : List Char) : encodeAll xs = xs.utf8Encode :=
  String.toByteArray_ofList

def WellFormed (b : ByteArray) : Prop := ∃ xs, encodeAll xs = b

def decode (b : ByteArray) : Option (List Char) := b.utf8Decode?.map Array.toList

theorem encode_size (c : Char) : 1 ≤ (encode c).size ∧ (encode c).size ≤ 4 := by
  simpa [encode] using And.intro (Nat.succ_le_of_lt c.utf8Size_pos) c.utf8Size_le_four

/-- The scanner can recognize a single scalar even if the remaining
bytes are malformed. It need not validate the whole input in advance. -/
theorem decode_at_iff {b : ByteArray} {i : Nat} {c : Char} :
    b.utf8DecodeChar? i = some c ↔ ∃ rest, b.extract i b.size = encode c ++ rest := by
  rw [ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract]
  constructor
  · exact ByteArray.exists_of_utf8DecodeChar?_eq_some
  · rintro ⟨rest, h⟩
    rw [h]
    exact ByteArray.utf8DecodeChar?_utf8EncodeChar_append

@[simp] theorem encode_nil : encodeAll [] = ByteArray.empty := by
  rw [encodeAll_eq, List.utf8Encode_nil]

theorem encode_cons (c : Char) (xs : List Char) :
    encodeAll (c :: xs) = encode c ++ encodeAll xs := by
  rw [encodeAll_eq, List.utf8Encode_cons, List.utf8Encode_singleton, encodeAll_eq]
  rfl

theorem encode_append (xs ys : List Char) :
    encodeAll (xs ++ ys) = encodeAll xs ++ encodeAll ys := by
  simp only [encodeAll_eq, List.utf8Encode_append]

theorem wellFormed_iff {b : ByteArray} : WellFormed b ↔ b.IsValidUTF8 := by
  constructor
  · rintro ⟨xs, rfl⟩
    exact .intro xs (encodeAll_eq xs).symm
  · rintro ⟨xs, rfl⟩
    exact ⟨xs, encodeAll_eq xs⟩

theorem wellFormed_encode (xs : List Char) : WellFormed (encodeAll xs) := ⟨xs, rfl⟩

theorem wellFormed_empty : WellFormed ByteArray.empty := ⟨[], encode_nil⟩

theorem WellFormed.append {b d : ByteArray} (hb : WellFormed b) (hd : WellFormed d) :
    WellFormed (b ++ d) :=
  wellFormed_iff.mpr ((wellFormed_iff.mp hb).append (wellFormed_iff.mp hd))

@[simp] theorem decode_encode (xs : List Char) : decode (encodeAll xs) = some xs := by
  simp [decode, encodeAll]

theorem decode_some_iff {b : ByteArray} {xs : List Char} :
    decode b = some xs ↔ encodeAll xs = b := by
  constructor
  · intro h
    have valid : b.IsValidUTF8 := ByteArray.isSome_utf8Decode?_iff.mp (by
      have hs := congrArg Option.isSome h
      simpa [decode] using hs)
    obtain ⟨ys, rfl⟩ := wellFormed_iff.mpr valid
    simp only [decode_encode, Option.some.injEq] at h
    rw [h]
  · rintro rfl
    exact decode_encode xs

theorem decode_none_iff {b : ByteArray} : decode b = none ↔ ¬ WellFormed b := by
  simp [WellFormed, ← decode_some_iff, Option.eq_none_iff_forall_not_mem]

theorem encode_injective {xs ys : List Char} (h : encodeAll xs = encodeAll ys) :
    xs = ys := by
  simpa using congrArg decode h

/-- The inverse on the image. Together with encode_nil and encode_append
these inverse equations give the isomorphism for concatenation. -/
def inverse (b : ByteArray) (h : WellFormed b) : List Char :=
  (decode b).get (by obtain ⟨_, rfl⟩ := h; simp)

theorem encode_inverse (b : ByteArray) (h : WellFormed b) :
    encodeAll (inverse b h) = b :=
  decode_some_iff.mp (Option.some_get _).symm

theorem inverse_encode (xs : List Char) :
    inverse (encodeAll xs) (wellFormed_encode xs) = xs :=
  encode_injective (encode_inverse _ _)

theorem inverse_append {b d : ByteArray} (hb : WellFormed b) (hd : WellFormed d) :
    inverse (b ++ d) (hb.append hd) = inverse b hb ++ inverse d hd := by
  apply encode_injective
  rw [encode_append, encode_inverse, encode_inverse, encode_inverse]

/-- Both pieces must be valid. The bound rules out clamped extracts. -/
def Boundary (b : ByteArray) (i : Nat) : Prop :=
  i ≤ b.size ∧ WellFormed (b.extract 0 i) ∧ WellFormed (b.extract i b.size)

theorem boundary_iff {b : ByteArray} {i : Nat} :
    Boundary b i ↔ ∃ p q : ByteArray, p ++ q = b ∧ p.size = i ∧ WellFormed p ∧ WellFormed q := by
  constructor
  · intro h
    refine ⟨_, _, ?_, ?_, h.2.1, h.2.2⟩
    · simp [ByteArray.extract_append_extract, Nat.max_eq_right h.1]
    · simp [Nat.min_eq_left h.1]
  · rintro ⟨p, q, rfl, rfl, hp, hq⟩
    refine ⟨by simp, ?_, ?_⟩
    · rwa [ByteArray.extract_append_eq_left rfl]
    · rwa [ByteArray.extract_append_eq_right rfl ByteArray.size_append]

theorem Boundary.whole {b : ByteArray} {i : Nat} (h : Boundary b i) : WellFormed b := by
  have ht := h.2.1.append h.2.2
  simpa [ByteArray.extract_append_extract, Nat.max_eq_right h.1] using ht

theorem endpoints {b : ByteArray} (h : WellFormed b) :
    Boundary b 0 ∧ Boundary b b.size := by
  simp [Boundary, h, wellFormed_empty]

theorem boundary_empty_iff {i : Nat} : Boundary ByteArray.empty i ↔ i = 0 := by
  constructor
  · exact fun h => Nat.eq_zero_of_le_zero h.1
  · rintro rfl
    exact (endpoints wellFormed_empty).1

theorem slice {b : ByteArray} {i j : Nat} (hi : Boundary b i) (hj : Boundary b j)
    (h : i ≤ j) : WellFormed (b.extract i j) := by
  let s := String.ofByteArray b (wellFormed_iff.mp hi.whole)
  have left : (⟨i⟩ : String.Pos.Raw).IsValid s :=
    String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero.mpr ⟨hi.1, wellFormed_iff.mp hi.2.1⟩
  have right : (⟨j⟩ : String.Pos.Raw).IsValid s :=
    String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero.mpr ⟨hj.1, wellFormed_iff.mp hj.2.1⟩
  exact wellFormed_iff.mpr ((String.Pos.Raw.isValidUTF8_extract_iff (s := s)
    ⟨i⟩ ⟨j⟩ h right.le_rawEndPos).mpr (.inr ⟨left, right⟩))

instance (b : ByteArray) : Decidable (WellFormed b) :=
  decidable_of_iff (decode b ≠ none) (by simp [decode_none_iff])

instance (b : ByteArray) (i : Nat) : Decidable (Boundary b i) := by
  unfold Boundary
  infer_instance

end Vastitas.UTF8
