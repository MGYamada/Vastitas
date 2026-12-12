import VastitasKernel.ManifestMetadata

set_option autoImplicit false

namespace VastitasOracle.ManifestCursor
open VastitasKernel.ManifestMetadata

/-- Advance only while the character that `get` reads matches. Every successful
iteration consumes a byte. Readers that share `get` share this scan. -/
def skipWith (get : String.Pos.Raw → Char) (endByte : Nat) (pred : Char → Bool) :
    Nat → String.Pos.Raw → String.Pos.Raw
  | 0, pos => pos
  | fuel + 1, pos =>
    let c := get pos
    if pos.byteIdx < endByte && pred c then skipWith get endByte pred fuel (pos + c) else pos

private theorem skip_eq (t : String) (stop pos : String.Pos.Raw) (pred : Char → Bool) (fuel : Nat)
    (enough : stop.byteIdx - pos.byteIdx ≤ fuel) :
    Substring.Raw.takeWhileAux t stop pred pos =
      skipWith (String.Pos.Raw.utf8GetAux t.toList 0) stop.byteIdx pred fuel pos := by
  induction fuel generalizing pos with
  | zero =>
    have done : ¬ pos < stop := by change ¬ pos.byteIdx < stop.byteIdx; omega
    rw [Substring.Raw.takeWhileAux]
    simp [done, skipWith]
  | succ fuel ih =>
    rw [Substring.Raw.takeWhileAux]
    by_cases more : pos < stop
    · have idx : pos.byteIdx < stop.byteIdx := more
      cases h : pred (pos.get t) with
      | false =>
        change pred (String.Pos.Raw.utf8GetAux t.toList 0 pos) = false at h
        simp [skipWith, more, idx, h]
      | true =>
        change pred (String.Pos.Raw.utf8GetAux t.toList 0 pos) = true at h
        simp only [more, ↓reduceIte, h, skipWith, idx, decide_true, Bool.true_and]
        apply ih
        have advance := String.Pos.Raw.lt_next t pos
        change pos.byteIdx < (pos.next t).byteIdx at advance
        omega
    · have idx : ¬ pos.byteIdx < stop.byteIdx := more
      simp [skipWith, more, idx]

/-- Reuse the manifest's certified character list for every position in its trace. -/
def charReader (chars : List Char) (size : Nat) : Reader :=
  ⟨size, String.Pos.Raw.utf8GetAux? chars 0,
    (fun pos => pos + String.Pos.Raw.utf8GetAux chars 0 pos),
    (fun pred pos => skipWith (String.Pos.Raw.utf8GetAux chars 0) size pred (size - pos.byteIdx) pos),
    (fun b e => if b.byteIdx ≥ e.byteIdx then "" else
      String.ofList (String.Pos.Raw.extract.go₁ chars 0 b e))⟩

theorem reader_eq (t : String) {chars : List Char} {size : Nat}
    (spelling : t.toList = chars) (extent : t.utf8ByteSize = size) :
    Reader.ofString t = charReader chars size := by
  subst chars; subst size
  have scanning : String.Pos.Raw.nextWhile t = fun pred pos =>
      skipWith (String.Pos.Raw.utf8GetAux t.toList 0) t.utf8ByteSize pred
        (t.utf8ByteSize - pos.byteIdx) pos := by
    funext pred pos
    exact skip_eq t t.rawEndPos pos pred _ (Nat.le_refl _)
  unfold Reader.ofString charReader
  rw [scanning]
  rfl

/-- UTF-8 bytes of a character list. -/
abbrev extent (cs : List Char) := (cs.map Char.utf8Size).sum

theorem before_start (cs : List Char) (i p : String.Pos.Raw) (before : p.byteIdx < i.byteIdx) :
    String.Pos.Raw.utf8GetAux? cs i p = none := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    have ne : i ≠ p := fun eq => by subst i; omega
    rw [String.Pos.Raw.utf8GetAux?, ite_eq_right ne]
    apply ih
    simp only [String.Pos.Raw.byteIdx_add_char]
    omega

theorem lookup_append (xs ys : List Char) (i p : String.Pos.Raw) :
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

theorem get_default (cs : List Char) (i p : String.Pos.Raw) :
    (String.Pos.Raw.utf8GetAux? cs i p).getD default = String.Pos.Raw.utf8GetAux cs i p := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    by_cases eq : i = p <;> simp only [String.Pos.Raw.utf8GetAux?, String.Pos.Raw.utf8GetAux, eq,
      ↓reduceIte]
    · rfl
    · exact ih _

theorem extent_append (xs ys : List Char) : extent (xs ++ ys) = extent xs + extent ys := by
  simp [extent, List.sum_append]

/-- End of the matching prefix starting at a UTF-8 boundary in this leaf.
Offsets between boundaries round up here. The public reader handles those separately. -/
private def spanEnd (pred : Char → Bool) : List Char → Nat → Nat
  | [], _ => 0
  | c :: cs, off =>
    if off = 0 ∧ !pred c then 0 else c.utf8Size + spanEnd pred cs (off - c.utf8Size)

private def joinedEnd (m : Nat) (left right : Nat → Nat) (off : Nat) : Nat :=
  if off < m then
    let stop := left off
    if stop < m then stop else m + right 0
  else m + right (off - m)

private theorem span_append (pred : Char → Bool) (xs ys : List Char) (off : Nat) :
    spanEnd pred (xs ++ ys) off = joinedEnd (extent xs) (spanEnd pred xs) (spanEnd pred ys) off := by
  induction xs generalizing off with
  | nil => simp [joinedEnd, extent]
  | cons c cs ih =>
    have size := c.utf8Size_pos
    simp only [List.cons_append, spanEnd, show extent (c :: cs) = c.utf8Size + extent cs from rfl]
    rw [ih]
    unfold joinedEnd
    by_cases h : off = 0 ∧ !pred c
    · have pos : 0 < c.utf8Size + extent cs := by omega
      simp [h, pos]
    · simp only [h, ↓reduceIte, Nat.sub_sub]
      by_cases small : off < c.utf8Size + extent cs
      · simp only [small, ↓reduceIte, Nat.add_lt_add_iff_left]
        by_cases left : off - c.utf8Size < extent cs
        · simp only [left, ↓reduceIte]
          split <;> omega
        · have empty : extent cs = 0 := by omega
          simp [empty, show off - c.utf8Size = 0 by omega]
      · have beyond : ¬off - c.utf8Size < extent cs := by omega
        simp only [small, beyond, ↓reduceIte, Nat.add_assoc]

private theorem atBoundary {cs : List Char} {i pos : String.Pos.Raw} {c : Char}
    (found : String.Pos.Raw.utf8GetAux? cs i pos = some c) :
    ∃ left right, cs = left ++ c :: right ∧ pos.byteIdx = i.byteIdx + extent left := by
  induction cs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    simp only [String.Pos.Raw.utf8GetAux?] at found
    split at found
    · cases found
      exact ⟨[], xs, rfl, by subst pos; rfl⟩
    · obtain ⟨left, right, rfl, atPos⟩ := ih found
      exact ⟨x :: left, right, rfl, by simpa [extent, String.Pos.Raw.byteIdx_add_char, Nat.add_assoc] using atPos⟩

private theorem skip_boundary (pred : Char → Bool) (left right : List Char) (fuel : Nat)
    (enough : extent right ≤ fuel) :
    skipWith (String.Pos.Raw.utf8GetAux (left ++ right) 0) (extent left + extent right) pred fuel ⟨extent left⟩ =
      ⟨extent left + spanEnd pred right 0⟩ := by
  induction right generalizing left fuel with
  | nil => cases fuel <;> simp [skipWith, extent, spanEnd]
  | cons c cs ih =>
    have width : extent (c :: cs) = c.utf8Size + extent cs := rfl
    have size := c.utf8Size_pos
    cases fuel with
    | zero => omega
    | succ n =>
      have lookup : String.Pos.Raw.utf8GetAux (left ++ c :: cs) 0 ⟨extent left⟩ = c := by
        rw [← get_default, lookup_append]
        simp [String.Pos.Raw.utf8GetAux?]
      have inner := ih (left ++ [c]) n (by omega)
      have step : (⟨extent left⟩ : String.Pos.Raw) + c = ⟨extent left + c.utf8Size⟩ := rfl
      have more : 0 < c.utf8Size + extent cs := by omega
      cases h : pred c <;> simp [skipWith, lookup, width, h, spanEnd, step, more] <;>
        simpa [extent_append, extent, List.append_assoc, Nat.add_assoc] using inner

private def window : List Char → Nat → Nat → Nat → List Char
  | [], _, _, _ => []
  | c :: cs, base, lo, hi =>
    let tail := window cs (base + c.utf8Size) lo hi
    if lo ≤ base ∧ base < hi then c :: tail else tail

private theorem window_append (xs ys : List Char) (base lo hi : Nat) :
    window (xs ++ ys) base lo hi = window xs base lo hi ++ window ys (base + extent xs) lo hi := by
  induction xs generalizing base with
  | nil => simp [window, extent]
  | cons c cs ih =>
    simp only [List.cons_append, window, ih, show extent (c :: cs) = c.utf8Size + extent cs from rfl,
      Nat.add_assoc]
    split <;> rfl

private theorem window_outside (cs : List Char) (base lo hi : Nat)
    (apart : base + extent cs ≤ lo ∨ hi ≤ base) : window cs base lo hi = [] := by
  induction cs generalizing base with
  | nil => rfl
  | cons c cs ih =>
    have size := c.utf8Size_pos
    change base + (c.utf8Size + extent cs) ≤ lo ∨ hi ≤ base at apart
    rw [window, ite_eq_right (by omega), ih _ (by omega)]

private theorem window_inside (cs : List Char) (base lo hi : Nat)
    (starts : lo ≤ base) (ends : base + extent cs ≤ hi) : window cs base lo hi = cs := by
  induction cs generalizing base with
  | nil => rfl
  | cons c cs ih =>
    have size := c.utf8Size_pos
    change base + (c.utf8Size + extent cs) ≤ hi at ends
    rw [window, ite_eq_left (by omega), ih _ (by omega) (by omega)]

private theorem take_middle (mid post : List Char) (base : Nat) :
    String.Pos.Raw.extract.go₂ (mid ++ post) ⟨base⟩ ⟨base + extent mid⟩ = mid := by
  induction mid generalizing base with
  | nil => cases post <;> simp [String.Pos.Raw.extract.go₂, extent]
  | cons c cs ih =>
    have size := c.utf8Size_pos
    have ne : (⟨base⟩ : String.Pos.Raw) ≠ ⟨base + extent (c :: cs)⟩ := by
      simp only [ne_eq, String.Pos.Raw.mk.injEq, extent, List.map_cons, List.sum_cons]; omega
    simp only [List.cons_append, String.Pos.Raw.extract.go₂, ne, ↓reduceIte, List.cons.injEq, true_and]
    rw [show (⟨base⟩ : String.Pos.Raw) + c = ⟨base + c.utf8Size⟩ from rfl]
    simpa only [show extent (c :: cs) = c.utf8Size + extent cs from rfl, Nat.add_assoc] using ih (base + c.utf8Size)

private theorem extract_middle (pre mid post : List Char) (base : Nat) :
    String.Pos.Raw.extract.go₁ (pre ++ mid ++ post) ⟨base⟩ ⟨base + extent pre⟩
      ⟨base + extent pre + extent mid⟩ = mid := by
  induction pre generalizing base with
  | nil =>
    simp only [List.nil_append, extent, List.map_nil, List.sum_nil, Nat.add_zero]
    have h := take_middle mid post base
    cases he : mid ++ post with
    | nil =>
      change [] = mid
      simpa only [he, String.Pos.Raw.extract.go₂] using h
    | cons c cs => simpa only [String.Pos.Raw.extract.go₁, ite_true, he] using h
  | cons c cs ih =>
    have size := c.utf8Size_pos
    have ne : (⟨base⟩ : String.Pos.Raw) ≠ ⟨base + extent (c :: cs)⟩ := by
      simp only [ne_eq, String.Pos.Raw.mk.injEq, extent, List.map_cons, List.sum_cons]; omega
    simp only [List.cons_append, String.Pos.Raw.extract.go₁, ne, ↓reduceIte]
    rw [show (⟨base⟩ : String.Pos.Raw) + c = ⟨base + c.utf8Size⟩ from rfl]
    simpa only [show extent (c :: cs) = c.utf8Size + extent cs from rfl, Nat.add_assoc] using
      ih (base + c.utf8Size)

/-- Read a physical byte position through checked splits at UTF-8 character boundaries. -/
structure Piece (bytes : Nat) where
  text : String
  chars : List Char
  spelling : text.toList = chars
  width : (chars.map Char.utf8Size).sum = bytes
  lookup : String.Pos.Raw → String.Pos.Raw → Option Char
  correct : ∀ i p, lookup i p = String.Pos.Raw.utf8GetAux? chars i p
  span : (Char → Bool) → Nat → Nat
  span_correct : ∀ pred off, span pred off = spanEnd pred chars off
  range : Nat → Nat → Nat → List Char
  range_correct : ∀ base lo hi, range base lo hi = window chars base lo hi

def Piece.literal {bytes : Nat} (s : String) (cs : List Char) (spelled : s = String.ofList cs)
    (sized : (cs.map Char.utf8Size).sum = bytes) : Piece bytes :=
  ⟨s, cs, by simp [spelled], sized, String.Pos.Raw.utf8GetAux? cs, fun _ _ => rfl,
    fun pred => spanEnd pred cs, fun _ _ => rfl, window cs, fun _ _ _ => rfl⟩

def Piece.append {m n : Nat} (a : Piece m) (b : Piece n) : Piece (m + n) where
  text := a.text ++ b.text
  chars := a.chars ++ b.chars
  spelling := by rw [String.toList_append, a.spelling, b.spelling]
  width := by simp [List.map_append, List.sum_append, a.width, b.width]
  lookup i p := if p.byteIdx < i.byteIdx + m then a.lookup i p else b.lookup ⟨i.byteIdx + m⟩ p
  correct i p := by rw [lookup_append, a.correct, b.correct]; simp only [extent, a.width]
  span pred := joinedEnd m (a.span pred) (b.span pred)
  span_correct pred off := by
    rw [span_append, ← funext (a.span_correct pred), ← funext (b.span_correct pred)]
    simp only [extent, a.width]
  range base lo hi := if base + (m+n) ≤ lo ∨ hi ≤ base then [] else
    a.range base lo hi ++ b.range (base + m) lo hi
  range_correct base lo hi := by
    split
    · symm; apply window_outside
      simpa only [extent_append, extent, a.width, b.width] using ‹_ ∨ _›
    · simp only [window_append, a.range_correct, b.range_correct, extent, a.width]

private theorem span_all (cs : List Char) (pred : Char → Bool) (accepts : ∀ c ∈ cs, pred c = true)
    (off : Nat) : spanEnd pred cs off = extent cs := by
  induction cs generalizing off with
  | nil => rfl
  | cons c cs ih =>
    have first := accepts c (by simp)
    have rest := ih (fun d member => accepts d (by simp [member])) (off - c.utf8Size)
    simp [spanEnd, first, rest, extent]

/-- A small checked alphabet can discharge a whole matching subtree at once. -/
def Piece.withAlphabet {n : Nat} (piece : Piece n) (alphabet : List Char)
    (covered : ∀ c ∈ piece.chars, c ∈ alphabet) : Piece n :=
  {piece with
   span := fun pred off => if alphabet.all pred then n else piece.span pred off
   span_correct := by
     intro pred off
     split
     · rename_i matched
       rw [span_all _ _ (fun c member => List.all_eq_true.mp matched c (covered c member))]
       exact piece.width.symm
     · exact piece.span_correct pred off}

theorem alphabetAppend {m n : Nat} {a : Piece m} {b : Piece n} {xs ys zs : List Char}
    (left : ∀ c ∈ a.chars, c ∈ xs) (right : ∀ c ∈ b.chars, c ∈ ys)
    (first : ∀ c ∈ xs, c ∈ zs) (second : ∀ c ∈ ys, c ∈ zs) :
    ∀ c ∈ (a.append b).chars, c ∈ zs := by
  intro c member
  rcases List.mem_append.mp member with h | h
  · exact first c (left c h)
  · exact second c (right c h)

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

private def Piece.skipFrom {bytes : Nat} (piece : Piece bytes) (pred : Char → Bool) (pos : String.Pos.Raw) :
    String.Pos.Raw :=
  if (piece.lookup 0 pos).isSome then ⟨piece.span pred pos.byteIdx⟩
  else skipWith (String.Pos.Raw.utf8GetAux piece.chars 0) bytes pred (bytes - pos.byteIdx) pos

private theorem Piece.skipFrom_eq {bytes : Nat} (piece : Piece bytes) (pred : Char → Bool) (pos : String.Pos.Raw) :
    piece.skipFrom pred pos =
      skipWith (String.Pos.Raw.utf8GetAux piece.chars 0) bytes pred (bytes - pos.byteIdx) pos := by
  unfold skipFrom
  cases found : piece.lookup 0 pos with
  | none => rfl
  | some c =>
    rw [piece.correct] at found
    obtain ⟨left, right, spelling, atPos⟩ := atBoundary found
    have atPos : pos = ⟨extent left⟩ := by cases pos; simp_all
    have width : bytes = extent left + extent (c :: right) := by
      rw [← extent_append, ← spelling]
      exact piece.width.symm
    simp only [Option.isSome_some, ↓reduceIte, piece.span_correct, spelling, atPos,
      span_append, joinedEnd, Nat.lt_irrefl, Nat.sub_self]
    rw [width, skip_boundary _ _ _ _ (by omega)]

private def Piece.slice {bytes : Nat} (piece : Piece bytes) (b e : String.Pos.Raw) : String :=
  if b.byteIdx ≥ e.byteIdx then ""
  else if (piece.lookup 0 b).isSome && (e.byteIdx == bytes || (piece.lookup 0 e).isSome) then
    String.ofList (piece.range 0 b.byteIdx e.byteIdx)
  else (charReader piece.chars bytes).extract b e

private theorem Piece.slice_eq {bytes : Nat} (piece : Piece bytes) (b e : String.Pos.Raw) :
    piece.slice b e = (charReader piece.chars bytes).extract b e := by
  unfold slice
  split
  · simp [charReader, *]
  split
  · rename_i checked
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isSome_iff_exists] at checked
    obtain ⟨⟨c, atBegin⟩, endPos⟩ := checked
    rw [piece.correct] at atBegin
    obtain ⟨pre, tail, parts, atBegin⟩ := atBoundary atBegin
    obtain ⟨throughEnd, post, rest, atEnd⟩ : ∃ xs ys, piece.chars = xs ++ ys ∧ e.byteIdx = extent xs := by
      rcases endPos with atEnd | ⟨last, found⟩
      · exact ⟨_, [], (List.append_nil _).symm, atEnd.trans piece.width.symm⟩
      · rw [piece.correct] at found
        obtain ⟨xs, ys, split, atEnd⟩ := atBoundary found
        exact ⟨xs, last :: ys, split, by simpa using atEnd⟩
    rcases List.append_eq_append_iff.mp (parts.symm.trans rest) with ⟨mid, rfl, _⟩ | ⟨extra, rfl, _⟩
    · rw [extent_append] at atEnd
      have beginPos : b = ⟨extent pre⟩ := by cases b; simp_all
      have stopPos : e = ⟨extent pre + extent mid⟩ := by cases e; simp_all
      have increasing : ¬extent pre + extent mid ≤ extent pre := by
        have := ‹¬b.byteIdx ≥ e.byteIdx›
        rw [beginPos, stopPos] at this
        exact this
      simp only [charReader, piece.range_correct, rest, beginPos, stopPos, increasing, ↓reduceIte]
      apply congrArg String.ofList
      have reads := extract_middle pre mid post 0
      simp only [Nat.zero_add] at reads
      apply Eq.trans _ reads.symm
      rw [window_append, window_append, Nat.zero_add, extent_append]
      rw [window_outside pre _ _ _ (Or.inl (by omega)), window_inside mid _ _ _ (by omega) (by omega),
        window_outside post _ _ _ (Or.inr (by omega))]
      simp
    · rw [extent_append] at atBegin
      omega
  · rfl

def Piece.reader {bytes : Nat} (piece : Piece bytes) : Reader :=
  ⟨bytes, piece.lookup 0, fun pos => pos + (piece.lookup 0 pos).getD default,
    piece.skipFrom,
    piece.slice⟩

theorem Piece.reader_eq {bytes : Nat} (piece : Piece bytes) (physical : String) (text : physical = piece.text)
    (size : physical.utf8ByteSize = bytes) : Reader.ofString physical = piece.reader := by
  rw [ManifestCursor.reader_eq physical (text ▸ piece.spelling) size]
  have peek : piece.lookup 0 = String.Pos.Raw.utf8GetAux? piece.chars 0 := funext (piece.correct 0)
  have scanning : piece.skipFrom =
      (fun pred pos => skipWith (String.Pos.Raw.utf8GetAux piece.chars 0) bytes pred (bytes - pos.byteIdx) pos) :=
    funext fun pred => funext fun pos => piece.skipFrom_eq pred pos
  have slicing : piece.slice = (charReader piece.chars bytes).extract :=
    funext fun b => funext fun e => piece.slice_eq b e
  unfold Piece.reader
  rw [slicing]
  unfold charReader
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

/-- The same checked transitions also recover the complete manifest document,
including the dependency paths and optional geometry fields. -/
theorem readDocument {text : String} {n : Nat} {p q : String.Pos.Raw} {final : Cursor} {doc : Document}
    (start : Cursor.start? text = some p)
    (budget : text.utf8ByteSize + 2 = n)
    (scan : Cursor.scan text n {} p = some (final, q))
    (finish : Cursor.document? text final q = some doc) :
    readDocument? text = some doc := by
  unfold readDocument?
  rw [start]
  change Option.bind (Cursor.scan text (text.utf8ByteSize + 2) {} p) _ = _
  rw [budget, scan]
  exact finish

theorem readMetadata {text : String} {n : Nat} {p q : String.Pos.Raw} {final : Cursor} {doc : Document}
    (start : Cursor.start? text = some p)
    (budget : text.utf8ByteSize + 2 = n)
    (scan : Cursor.scan text n {} p = some (final, q))
    (finish : Cursor.document? text final q = some doc) :
    read? text = some doc.metadata := by
  simp only [read?, readDocument start budget scan finish, Option.map_some]

end VastitasOracle.ManifestCursor
