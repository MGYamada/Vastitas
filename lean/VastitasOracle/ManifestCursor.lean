import VastitasKernel.ManifestMetadata

set_option autoImplicit false

namespace VastitasOracle.ManifestCursor
open VastitasKernel.ManifestMetadata

/-- Advance only while the current UTF-8 character matches. Every successful iteration consumes a byte. -/
private def skip (chars : List Char) (endByte : Nat) (pred : Char → Bool) :
    Nat → String.Pos.Raw → String.Pos.Raw
  | 0, pos => pos
  | fuel + 1, pos =>
    let c := String.Pos.Raw.utf8GetAux chars 0 pos
    if pos.byteIdx < endByte && pred c then skip chars endByte pred fuel (pos + c) else pos

private theorem skip_eq (t : String) (stop pos : String.Pos.Raw) (pred : Char → Bool) (fuel : Nat)
    (enough : stop.byteIdx - pos.byteIdx ≤ fuel) :
    Substring.Raw.takeWhileAux t stop pred pos = skip t.toList stop.byteIdx pred fuel pos := by
  induction fuel generalizing pos with
  | zero =>
    have done : ¬ pos < stop := by change ¬ pos.byteIdx < stop.byteIdx; omega
    rw [Substring.Raw.takeWhileAux]
    simp [done, skip]
  | succ fuel ih =>
    rw [Substring.Raw.takeWhileAux]
    by_cases more : pos < stop
    · have idx : pos.byteIdx < stop.byteIdx := more
      cases h : pred (pos.get t) with
      | false =>
        change pred (String.Pos.Raw.utf8GetAux t.toList 0 pos) = false at h
        simp [skip, more, idx, h]
      | true =>
        change pred (String.Pos.Raw.utf8GetAux t.toList 0 pos) = true at h
        simp only [more, ↓reduceIte, h, skip, idx, decide_true, Bool.true_and]
        apply ih
        have advance := String.Pos.Raw.lt_next t pos
        change pos.byteIdx < (pos.next t).byteIdx at advance
        omega
    · have idx : ¬ pos.byteIdx < stop.byteIdx := more
      simp [skip, more, idx]

/-- Reuse the manifest's certified character list for every position in its trace. -/
def charReader (chars : List Char) (size : Nat) : Reader :=
  ⟨size, String.Pos.Raw.utf8GetAux? chars 0,
    (fun pos => pos + String.Pos.Raw.utf8GetAux chars 0 pos),
    (fun pred pos => skip chars size pred (size - pos.byteIdx) pos),
    (fun b e => if b.byteIdx ≥ e.byteIdx then "" else
      String.ofList (String.Pos.Raw.extract.go₁ chars 0 b e))⟩

theorem reader_eq (t : String) {chars : List Char} {size : Nat}
    (spelling : t.toList = chars) (extent : t.utf8ByteSize = size) :
    Reader.ofString t = charReader chars size := by
  subst chars; subst size
  have scanning : String.Pos.Raw.nextWhile t = fun pred pos =>
      skip t.toList t.utf8ByteSize pred (t.utf8ByteSize - pos.byteIdx) pos := by
    funext pred pos
    exact skip_eq t t.rawEndPos pos pred _ (Nat.le_refl _)
  unfold Reader.ofString charReader
  rw [scanning]
  rfl

private abbrev extent (cs : List Char) := (cs.map Char.utf8Size).sum

private theorem before_start (cs : List Char) (i p : String.Pos.Raw) (before : p.byteIdx < i.byteIdx) :
    String.Pos.Raw.utf8GetAux? cs i p = none := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    have ne : i ≠ p := fun eq => by subst i; omega
    rw [String.Pos.Raw.utf8GetAux?, ite_eq_right ne]
    apply ih
    simp only [String.Pos.Raw.byteIdx_add_char]
    omega

private theorem lookup_append (xs ys : List Char) (i p : String.Pos.Raw) :
    String.Pos.Raw.utf8GetAux? (xs ++ ys) i p =
      if p.byteIdx < i.byteIdx + extent xs then String.Pos.Raw.utf8GetAux? xs i p
      else String.Pos.Raw.utf8GetAux? ys ⟨i.byteIdx + extent xs⟩ p := by
  induction xs generalizing i with
  | nil =>
    simp only [List.nil_append, extent, List.map_nil, List.sum_nil, Nat.add_zero, String.Pos.Raw.utf8GetAux?]
    split
    · apply before_start; assumption
    · rfl
  | cons c xs ih =>
    by_cases eq : i = p
    · subst p
      have inside : i.byteIdx < i.byteIdx + extent (c :: xs) := by
        simp only [extent, List.map_cons, List.sum_cons]
        have := c.utf8Size_pos
        omega
      simp [String.Pos.Raw.utf8GetAux?, inside]
    · simp only [List.cons_append, String.Pos.Raw.utf8GetAux?, ite_eq_right eq, extent,
        List.map_cons, List.sum_cons]
      rw [ih]
      simp [extent, String.Pos.Raw.byteIdx_add_char, Nat.add_assoc]

private theorem get_default (cs : List Char) (i p : String.Pos.Raw) :
    (String.Pos.Raw.utf8GetAux? cs i p).getD default = String.Pos.Raw.utf8GetAux cs i p := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    by_cases eq : i = p <;> simp only [String.Pos.Raw.utf8GetAux?, String.Pos.Raw.utf8GetAux, eq,
      ↓reduceIte]
    · rfl
    · exact ih _

/-- Read a physical byte position through checked splits at UTF-8 character boundaries. -/
structure Piece (bytes : Nat) where
  text : String
  chars : List Char
  spelling : text.toList = chars
  width : (chars.map Char.utf8Size).sum = bytes
  lookup : String.Pos.Raw → String.Pos.Raw → Option Char
  correct : ∀ i p, lookup i p = String.Pos.Raw.utf8GetAux? chars i p

def Piece.literal {bytes : Nat} (s : String) (cs : List Char) (spelled : s = String.ofList cs)
    (sized : (cs.map Char.utf8Size).sum = bytes) : Piece bytes :=
  ⟨s, cs, by simp [spelled], sized, String.Pos.Raw.utf8GetAux? cs, fun _ _ => rfl⟩

def Piece.append {m n : Nat} (a : Piece m) (b : Piece n) : Piece (m + n) where
  text := a.text ++ b.text
  chars := a.chars ++ b.chars
  spelling := by rw [String.toList_append, a.spelling, b.spelling]
  width := by simp [List.map_append, List.sum_append, a.width, b.width]
  lookup i p := if p.byteIdx < i.byteIdx + m then a.lookup i p else b.lookup ⟨i.byteIdx + m⟩ p
  correct i p := by rw [lookup_append, a.correct, b.correct]; simp only [extent, a.width]

theorem Piece.byteSize {bytes : Nat} (piece : Piece bytes) : piece.text.utf8ByteSize = bytes := by
  have size (cs : List Char) : (String.ofList cs).utf8ByteSize = (cs.map Char.utf8Size).sum := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [← List.singleton_append, String.ofList_append, String.utf8ByteSize_append,
        ← String.singleton_eq_ofList, String.utf8ByteSize_singleton, ih]
      rfl
  simpa only [String.ofList_toList] using
    (size piece.text.toList).trans (piece.spelling ▸ piece.width)

private def skipLookup (get : String.Pos.Raw → Char) (endByte : Nat) (pred : Char → Bool) :
    Nat → String.Pos.Raw → String.Pos.Raw
  | 0, pos => pos
  | fuel + 1, pos =>
    let c := get pos
    if pos.byteIdx < endByte && pred c then skipLookup get endByte pred fuel (pos + c) else pos

private theorem skip_lookup {bytes : Nat} (piece : Piece bytes) (size : Nat) (pred : Char → Bool) (fuel : Nat) (pos : String.Pos.Raw) :
    skipLookup (fun p => (piece.lookup 0 p).getD default) size pred fuel pos = skip piece.chars size pred fuel pos := by
  have same : (fun p => (piece.lookup 0 p).getD default) = String.Pos.Raw.utf8GetAux piece.chars 0 :=
    funext fun p => by rw [piece.correct, get_default]
  rw [same]
  induction fuel generalizing pos with
  | zero => rfl
  | succ fuel ih =>
    simp only [skipLookup, skip]
    split
    · apply ih
    · rfl


def Piece.reader {bytes : Nat} (piece : Piece bytes) : Reader :=
  ⟨bytes, piece.lookup 0, fun pos => pos + (piece.lookup 0 pos).getD default,
    fun pred pos => skipLookup (fun p => (piece.lookup 0 p).getD default) bytes pred (bytes - pos.byteIdx) pos,
    (charReader piece.chars bytes).extract⟩

theorem Piece.reader_eq {bytes : Nat} (piece : Piece bytes) (physical : String) (text : physical = piece.text)
    (size : physical.utf8ByteSize = bytes) : Reader.ofString physical = piece.reader := by
  rw [ManifestCursor.reader_eq physical (text ▸ piece.spelling) size]
  have peek : piece.lookup 0 = String.Pos.Raw.utf8GetAux? piece.chars 0 := funext (piece.correct 0)
  have scanning : (fun pred pos => skipLookup (fun p => (piece.lookup 0 p).getD default) bytes pred
        (bytes - pos.byteIdx) pos) =
      (fun pred pos => skip piece.chars bytes pred (bytes - pos.byteIdx) pos) :=
    funext fun pred => funext fun pos => skip_lookup piece bytes pred _ pos
  unfold Piece.reader charReader
  rw [scanning, peek]
  simp only [get_default]

/-- A checked transition consumes one unit of the public reader's byte-derived budget. -/
theorem yieldStep {text : String} {n : Nat} {s t : Cursor} {p q : String.Pos.Raw}
    (step : Cursor.step text s p = some (.yield t, q)) :
    Cursor.scan text (n + 1) s p = Cursor.scan text n t q := by
  change Cursor.stepWith (Reader.ofString text) s p = _ at step
  simp [Cursor.scan, Cursor.scanWith, step]

theorem doneStep {text : String} {n : Nat} {s t : Cursor} {p q : String.Pos.Raw}
    (step : Cursor.step text s p = some (.done t, q)) :
    Cursor.scan text (n + 1) s p = some (t, q) := by
  change Cursor.stepWith (Reader.ofString text) s p = _ at step
  simp [Cursor.scan, Cursor.scanWith, step]

/-- The initial position, each transition and the final document refer to the same physical text. -/
theorem readMetadataFields {text : String} {n : Nat} {p q : String.Pos.Raw} {final : Cursor} {metadata : Metadata}
    (start : Cursor.start? text = some p)
    (budget : text.utf8ByteSize + 2 = n)
    (scan : Cursor.scan text n {} p = some (final, q))
    (finish : (Cursor.document? text final q).map (·.metadata) = some metadata) :
    read? text = some metadata := by
  unfold read? readDocument?
  rw [start]
  change (Option.bind (Cursor.scan text (text.utf8ByteSize + 2) {} p) _).map _ = _
  rw [budget, scan]
  exact finish

theorem readMetadata {text : String} {n : Nat} {p q : String.Pos.Raw} {final : Cursor} {doc : Document}
    (start : Cursor.start? text = some p)
    (budget : text.utf8ByteSize + 2 = n)
    (scan : Cursor.scan text n {} p = some (final, q))
    (finish : Cursor.document? text final q = some doc) :
    read? text = some doc.metadata := by
  unfold read? readDocument?
  rw [start]
  change (Option.bind (Cursor.scan text (text.utf8ByteSize + 2) {} p) _).map _ = _
  rw [budget, scan]
  change (Cursor.document? text final q).map _ = _
  rw [finish]
  rfl

end VastitasOracle.ManifestCursor
