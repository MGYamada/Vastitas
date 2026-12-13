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

/-! ### Slot readers

A slot reader holds a text in one numeral: slot `p`, the 21 bits from bit
`21 * p`, is one plus the code point of the character that starts at byte `p`,
and 0 at every other byte. A peek is one shift and one remainder, which the
kernel evaluates on the numeral directly. A text spelled by `chars` is read
through `slotReader chars n size` once the kernel checks `slots chars 0 = n`. -/

/-- The slots of `cs` when its first character starts at byte `p`. -/
def slots : List Char → Nat → Nat
  | [], _ => 0
  | c :: cs, p => (c.toNat + 1) <<< (21 * p) + slots cs (p + c.utf8Size)

/-- The character whose slot is at byte `p`, if one starts there. -/
def slotPeek (n : Nat) (p : String.Pos.Raw) : Option Char :=
  match (n >>> (21 * p.byteIdx)) % 2097152 with
  | 0 => none
  | v + 1 => some (Char.ofNat v)

/-- The characters read from byte `p` until byte `e`, the end of the text or a
position between characters. -/
def charsBetween (peek : String.Pos.Raw → Option Char) (e : Nat) : Nat → Nat → List Char
  | 0, _ => []
  | fuel + 1, p =>
    if p = e then [] else
      match peek ⟨p⟩ with
      | none => []
      | some c => c :: charsBetween peek e fuel (p + c.utf8Size)

/-- `charReader chars size` with the peeks of `peek`. Extraction between two
character boundaries reads the peeks. Other extractions, which the public
lexer does not request, read `chars`. -/
def peekReader (chars : List Char) (peek : String.Pos.Raw → Option Char) (size : Nat) : Reader :=
  ⟨size, peek, (fun pos => pos + (peek pos).getD default),
    (fun pred pos => skipWith (fun p => (peek p).getD default) size pred (size - pos.byteIdx) pos),
    (fun b e => if b.byteIdx ≥ e.byteIdx then "" else
      if (peek b).isSome && (e.byteIdx == size || (peek e).isSome) then
        String.ofList (charsBetween peek e.byteIdx (e.byteIdx - b.byteIdx) b.byteIdx)
      else (charReader chars size).extract b e)⟩

/-- The reader of `chars` through the slots of the numeral `n`. -/
def slotReader (chars : List Char) (n size : Nat) : Reader :=
  peekReader chars (slotPeek n) size

private theorem slot_char_bound (c : Char) : c.toNat + 1 < 2 ^ 21 := by
  have valid := c.valid
  unfold isValidChar at valid
  change c.val.toNat + 1 < 2097152
  rcases valid with h | ⟨_, h⟩
  · exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ h) (by decide)
  · exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ h) (by decide)

private theorem slots_dvd (cs : List Char) (i : Nat) : 2 ^ (21 * i) ∣ slots cs i := by
  induction cs generalizing i with
  | nil => exact Nat.dvd_zero _
  | cons c cs ih =>
    rw [slots, Nat.shiftLeft_eq]
    exact Nat.dvd_add (Nat.dvd_mul_left _ _) (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (ih _))

/-- The remainder of the slot at byte `p`. -/
private theorem slot_eq (n p : Nat) : (n >>> (21 * p)) % 2097152 = n / 2 ^ (21 * p) % 2 ^ 21 := by
  rw [Nat.shiftRight_eq_div_pow]

/-- Slots before byte `i` of a multiple of `2 ^ (21 * i)` are empty. -/
private theorem slot_before {n i p : Nat} (multiple : 2 ^ (21 * i) ∣ n) (before : p < i) :
    n / 2 ^ (21 * p) % 2 ^ 21 = 0 := by
  obtain ⟨k, rfl⟩ := multiple
  have split : 2 ^ (21 * i) = 2 ^ (21 * p) * (2 ^ 21 * 2 ^ (21 * (i - p - 1))) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  rw [split, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_assoc]
  exact Nat.mul_mod_right _ _

/-- The slot at byte `i` of a character slot plus the slots after it. -/
private theorem slot_at {x y i : Nat} (small : x < 2 ^ 21) (rest : 2 ^ (21 * (i + 1)) ∣ y) :
    (x * 2 ^ (21 * i) + y) / 2 ^ (21 * i) % 2 ^ 21 = x := by
  obtain ⟨k, rfl⟩ := rest
  have split : 2 ^ (21 * (i + 1)) = 2 ^ (21 * i) * 2 ^ 21 := by
    rw [← Nat.pow_add]
    congr 1
  rw [split, Nat.mul_assoc, Nat.mul_comm x, ← Nat.mul_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
    Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt small

/-- Slots after byte `i` do not see the slot at `i`. -/
private theorem slot_after {x y i p : Nat} (small : x < 2 ^ (21 * (i + 1))) (rest : 2 ^ (21 * (i + 1)) ∣ y)
    (after : i < p) : (x + y) / 2 ^ (21 * p) = y / 2 ^ (21 * p) := by
  obtain ⟨k, rfl⟩ := rest
  have split : 2 ^ (21 * p) = 2 ^ (21 * (i + 1)) * 2 ^ (21 * (p - i - 1)) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.div_eq_of_lt small, Nat.zero_add]

/-- Every peek of the slots of `cs` from byte `i` reads `cs` from `i`. -/
theorem slotPeek_slots (cs : List Char) (i : Nat) (p : String.Pos.Raw) :
    String.Pos.Raw.utf8GetAux? cs ⟨i⟩ p = slotPeek (slots cs i) p := by
  induction cs generalizing i with
  | nil =>
    simp only [String.Pos.Raw.utf8GetAux?, slotPeek, slots, Nat.zero_shiftRight, Nat.zero_mod]
  | cons c cs ih =>
    have size := c.utf8Size_pos
    have rest : 2 ^ (21 * (i + 1)) ∣ slots cs (i + c.utf8Size) :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (slots_dvd cs _)
    have bound := slot_char_bound c
    simp only [String.Pos.Raw.utf8GetAux?, slotPeek, slots, slot_eq, Nat.shiftLeft_eq]
    by_cases here : (⟨i⟩ : String.Pos.Raw) = p
    · subst p
      simp only [↓reduceIte, slot_at bound rest, Char.ofNat_toNat]
    · simp only [here, ↓reduceIte]
      rw [show (⟨i⟩ : String.Pos.Raw) + c = ⟨i + c.utf8Size⟩ from rfl, ih, slotPeek, slot_eq]
      have ne : i ≠ p.byteIdx := fun eq => here (by cases p; simp_all)
      by_cases before : p.byteIdx < i
      · have whole : 2 ^ (21 * i) ∣ (c.toNat + 1) * 2 ^ (21 * i) + slots cs (i + c.utf8Size) :=
          Nat.dvd_add (Nat.dvd_mul_left _ _) (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) rest)
        rw [slot_before whole before, slot_before rest (by omega)]
      · have small : (c.toNat + 1) * 2 ^ (21 * i) < 2 ^ (21 * (i + 1)) := by
          rw [show 21 * (i + 1) = 21 * i + 21 by omega, Nat.pow_add, Nat.mul_comm (2 ^ (21 * i))]
          exact Nat.mul_lt_mul_of_pos_right bound (Nat.two_pow_pos _)
        rw [slot_after small rest (by omega)]

private theorem length_le_extent (cs : List Char) : cs.length ≤ extent cs := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    have := c.utf8Size_pos
    simp only [List.length_cons, extent, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Reading from a character boundary to a later one yields the characters between them. -/
private theorem charsBetween_middle (pre mid post : List Char) (fuel : Nat) (enough : mid.length ≤ fuel) :
    charsBetween (String.Pos.Raw.utf8GetAux? (pre ++ mid ++ post) 0) (extent pre + extent mid) fuel
      (extent pre) = mid := by
  induction mid generalizing pre fuel with
  | nil => cases fuel <;> simp [charsBetween, extent]
  | cons c ms ih =>
    have size := c.utf8Size_pos
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at enough; omega⟩
    have width : extent (c :: ms) = c.utf8Size + extent ms := rfl
    have peek : String.Pos.Raw.utf8GetAux? (pre ++ (c :: ms) ++ post) 0 ⟨extent pre⟩ = some c := by
      rw [List.append_assoc, lookup_append]
      simp [String.Pos.Raw.utf8GetAux?]
    have next := ih (pre ++ [c]) fuel (by simp at enough; omega)
    simp only [List.append_assoc, List.singleton_append, extent_append] at next
    simp only [charsBetween, width]
    split
    · omega
    · rw [peek]
      simpa [extent, Nat.add_assoc, List.append_assoc] using next

private theorem slotReader_extract (chars : List Char) (b e : String.Pos.Raw) :
    (if b.byteIdx ≥ e.byteIdx then "" else
      if (String.Pos.Raw.utf8GetAux? chars 0 b).isSome &&
          (e.byteIdx == extent chars || (String.Pos.Raw.utf8GetAux? chars 0 e).isSome) then
        String.ofList (charsBetween (String.Pos.Raw.utf8GetAux? chars 0) e.byteIdx (e.byteIdx - b.byteIdx) b.byteIdx)
      else (charReader chars (extent chars)).extract b e) =
      (charReader chars (extent chars)).extract b e := by
  split
  · simp [charReader, *]
  split
  · rename_i increasing checked
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isSome_iff_exists] at checked
    obtain ⟨⟨c, atBegin⟩, endPos⟩ := checked
    obtain ⟨pre, tail, parts, atBegin⟩ := atBoundary atBegin
    obtain ⟨throughEnd, post, rest, atEnd⟩ : ∃ xs ys, chars = xs ++ ys ∧ e.byteIdx = extent xs := by
      rcases endPos with atEnd | ⟨last, found⟩
      · exact ⟨_, [], (List.append_nil _).symm, atEnd⟩
      · obtain ⟨xs, ys, split, atEnd⟩ := atBoundary found
        exact ⟨xs, last :: ys, split, by simpa using atEnd⟩
    rcases List.append_eq_append_iff.mp (parts.symm.trans rest) with ⟨mid, rfl, _⟩ | ⟨extra, rfl, _⟩
    · rw [extent_append] at atEnd
      have beginPos : b = ⟨extent pre⟩ := by cases b; simp_all
      have stopPos : e = ⟨extent pre + extent mid⟩ := by cases e; simp_all
      have later : ¬extent pre + extent mid ≤ extent pre := by
        rw [beginPos, stopPos] at increasing
        exact increasing
      have enough : mid.length ≤ extent pre + extent mid - extent pre := by
        have := length_le_extent mid
        omega
      subst rest
      have reads := extract_middle pre mid post 0
      simp only [Nat.zero_add] at reads
      simp only [charReader, beginPos, stopPos, later, ↓reduceIte, ge_iff_le]
      rw [charsBetween_middle pre mid post _ enough]
      exact congrArg String.ofList reads.symm
    · rw [extent_append] at atBegin
      omega
  · rfl

/-- Spellings of two texts spell their concatenation. -/
theorem spelledAppend {a b : String} {ca cb : List Char} (left : a = String.ofList ca)
    (right : b = String.ofList cb) : a ++ b = String.ofList (ca ++ cb) := by
  rw [left, right, String.ofList_append]

/-- The slot reader of a spelled text is its public reader. -/
theorem slotReader_eq (t : String) {chars : List Char} {n size : Nat}
    (spelling : t = String.ofList chars) (width : extent chars = size) (encoded : slots chars 0 = n) :
    Reader.ofString t = slotReader chars n size := by
  subst encoded
  have sized : t.utf8ByteSize = size := by
    rw [← width, spelling]
    clear spelling width
    induction chars with
    | nil => rfl
    | cons c cs ih =>
      rw [← List.singleton_append, String.ofList_append, String.utf8ByteSize_append,
        ← String.singleton_eq_ofList, String.utf8ByteSize_singleton, ih]
      rfl
  rw [reader_eq t (by rw [spelling, String.toList_ofList]) sized]
  subst size
  have peek : String.Pos.Raw.utf8GetAux? chars 0 = slotPeek (slots chars 0) :=
    funext (slotPeek_slots chars 0)
  have getter : (fun p => (slotPeek (slots chars 0) p).getD default) = String.Pos.Raw.utf8GetAux chars 0 := by
    funext p
    rw [← peek, get_default]
  have extract : ∀ b e, (slotReader chars (slots chars 0) (extent chars)).extract b e =
      (charReader chars (extent chars)).extract b e := by
    intro b e
    have := slotReader_extract chars b e
    rw [peek] at this
    exact this
  have whole : slotReader chars (slots chars 0) (extent chars) =
      ⟨extent chars, slotPeek (slots chars 0), (fun pos => pos + String.Pos.Raw.utf8GetAux chars 0 pos),
        (fun pred pos => skipWith (String.Pos.Raw.utf8GetAux chars 0) (extent chars) pred
          (extent chars - pos.byteIdx) pos),
        (charReader chars (extent chars)).extract⟩ := by
    rw [← getter]
    exact congrArg (Reader.mk _ _ _ _) (funext fun b => funext fun e => extract b e)
  rw [whole, ← peek]
  rfl

/-! ### Slot trees

A slot tree holds the slots of a text one leaf at a time. Each leaf numeral
holds the slots of its own characters from byte 0, so the kernel checks a
leaf without the rest of the text, and leaves with the same characters share
one check. A node sends a peek below its split to its left subtree and the
rest, shifted by the split, to its right subtree. A peek reads one bounded
numeral after a number of comparisons equal to the depth of the tree.
`Spells.collapse` instead reads a checked tree through one numeral that the
kernel assembles from its leaves, so each peek costs one shift. -/

inductive SlotTree where
  | leaf (slots size : Nat)
  | node (left : SlotTree) (split : Nat) (right : SlotTree) (size : Nat)

namespace SlotTree

/-- The bytes that the tree covers. -/
def size : SlotTree → Nat
  | .leaf _ size | .node _ _ _ size => size

/-- The character whose slot is at byte `p`, if one starts there. -/
def peek : SlotTree → Nat → Option Char
  | .leaf n _, p => slotPeek n ⟨p⟩
  | .node left split right _, p => if p < split then left.peek p else right.peek (p - split)

/-- The tree holds the slots of `cs`. -/
inductive Spells : SlotTree → List Char → Prop
  | leaf {cs : List Char} {n size : Nat} (encoded : slots cs 0 = n) (width : extent cs = size) :
      Spells (.leaf n size) cs
  | node {left right : SlotTree} {xs ys : List Char} {split size : Nat}
      (l : Spells left xs) (r : Spells right ys) (atSplit : left.size = split)
      (total : split + right.size = size) : Spells (.node left split right size) (xs ++ ys)

/-- One kernel evaluation checks the numeral and the width of a leaf. -/
theorem Spells.check {cs : List Char} {n size : Nat}
    (checked : (Nat.beq (slots cs 0) n && Nat.beq (extent cs) size) = true) : Spells (.leaf n size) cs := by
  simp only [Bool.and_eq_true] at checked
  exact .leaf (Nat.eq_of_beq_eq_true checked.1) (Nat.eq_of_beq_eq_true checked.2)

theorem Spells.width {t : SlotTree} {cs : List Char} (h : t.Spells cs) : extent cs = t.size := by
  induction h with
  | leaf _ width => exact width
  | node _ _ atSplit total left right =>
    rw [extent_append, left, right, atSplit]
    exact total

private theorem lookup_shift (cs : List Char) (i k p : Nat) :
    String.Pos.Raw.utf8GetAux? cs ⟨i + k⟩ ⟨p + k⟩ = String.Pos.Raw.utf8GetAux? cs ⟨i⟩ ⟨p⟩ := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    have shifted : (⟨i + k⟩ : String.Pos.Raw) + c = ⟨(i + c.utf8Size) + k⟩ := by
      simp only [String.Pos.Raw.ext_iff, String.Pos.Raw.byteIdx_add_char]
      omega
    have same : ((⟨i + k⟩ : String.Pos.Raw) = ⟨p + k⟩) = ((⟨i⟩ : String.Pos.Raw) = ⟨p⟩) := by
      simp only [String.Pos.Raw.mk.injEq, Nat.add_right_cancel_iff]
    simp only [String.Pos.Raw.utf8GetAux?, same, shifted, ih]
    rfl

/-- Every peek of a tree reads the characters that it spells. -/
theorem Spells.peek {t : SlotTree} {cs : List Char} (h : t.Spells cs) (p : Nat) :
    t.peek p = String.Pos.Raw.utf8GetAux? cs ⟨0⟩ ⟨p⟩ := by
  induction h generalizing p with
  | leaf encoded _ =>
    subst encoded
    exact (slotPeek_slots _ 0 ⟨p⟩).symm
  | @node left right xs ys split size l _ atSplit _ ihl ihr =>
    rw [SlotTree.peek, lookup_append, ← atSplit, ← l.width]
    simp only [Nat.zero_add]
    split
    · exact ihl p
    · rename_i after
      have shifted := lookup_shift ys 0 (extent xs) (p - extent xs)
      rw [Nat.zero_add, Nat.sub_add_cancel (by omega)] at shifted
      rw [ihr, shifted]

/-- The slots of the whole tree in one numeral. -/
def numeral : SlotTree → Nat
  | .leaf n _ => n
  | .node left split right _ => left.numeral + right.numeral <<< (21 * split)

private theorem slots_append (xs ys : List Char) (i : Nat) :
    slots (xs ++ ys) i = slots xs i + slots ys (i + extent xs) := by
  induction xs generalizing i with
  | nil => simp [slots, extent]
  | cons c xs ih =>
    simp only [List.cons_append, slots, ih, extent, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem slots_shift (cs : List Char) (i k : Nat) : slots cs (i + k) = slots cs i <<< (21 * k) := by
  induction cs generalizing i with
  | nil => simp [slots]
  | cons c cs ih =>
    simp only [slots, Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_add]
    rw [show i + k + c.utf8Size = i + c.utf8Size + k by omega, ih, Nat.shiftLeft_eq]

theorem Spells.numeral {t : SlotTree} {cs : List Char} (h : t.Spells cs) : slots cs 0 = t.numeral := by
  induction h with
  | leaf encoded _ => exact encoded
  | @node _ _ _ ys split _ l _ atSplit _ left right =>
    have shifted := slots_shift ys 0 split
    rw [Nat.zero_add] at shifted
    rw [slots_append, Nat.zero_add, l.width, atSplit, shifted, left, right]
    rfl

/-- A subtree read through one numeral. The kernel assembles the numeral from
the checked leaves with big-number shifts when a peek first needs it, so no
character is checked again and no numeral of the whole subtree is written out. -/
theorem Spells.collapse {t : SlotTree} {cs : List Char} (h : t.Spells cs) :
    (SlotTree.leaf t.numeral t.size).Spells cs :=
  .leaf h.numeral h.width

end SlotTree

/-- The reader of `chars` through the peeks of a slot tree. -/
def treeReader (chars : List Char) (t : SlotTree) : Reader :=
  peekReader chars (fun p => t.peek p.byteIdx) t.size

/-- The tree reader of a spelled text is its public reader. -/
theorem treeReader_eq (text : String) {chars : List Char} {t : SlotTree}
    (spelling : text = String.ofList chars) (tree : t.Spells chars) : Reader.ofString text = treeReader chars t := by
  rw [slotReader_eq text spelling tree.width rfl]
  unfold slotReader treeReader
  congr 1
  funext p
  rw [tree.peek, slotPeek_slots]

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
