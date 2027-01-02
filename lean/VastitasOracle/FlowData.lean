import VastitasOracle.FlowReadback
import VastitasOracle.FlowSplit

set_option autoImplicit false

namespace VastitasOracle.FlowData
open VastitasKernel.LLVM ExactFlow Framing

/-! Read decimal fields and LLVM byte escapes in the printer’s data lines.
The proofs follow the reader’s range loops and the printer’s byte-array loop,
including the little-endian assembly of each 64-bit word. -/
theorem digits (n : Nat) : ∀ c ∈ (toString n).toList, c.isDigit := by
  change ∀ c ∈ n.repr.toList, c.isDigit
  rw [Nat.toList_repr]
  exact fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

theorem size_ascii (s : String) (ascii : ∀ c ∈ s.toList, c.val ≤ 127) :
    s.utf8ByteSize = s.length := by
  suffices ∀ cs : List Char, (∀ c ∈ cs, c.val ≤ 127) →
      (String.ofList cs).utf8ByteSize = cs.length by simpa [String.length_toList] using this s.toList ascii
  intro cs
  induction cs with
  | nil => intro; rfl
  | cons c cs ih =>
    intro h
    have small := h c (.head ..)
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
        ih (fun x hx => h x (.tail _ hx)), List.length_cons]
    rw [Char.utf8Size_eq_one_iff.mpr small,Nat.add_comm]

theorem decimal_size (n : Nat) : (toString n).utf8ByteSize = (toString n).length := by
  apply size_ascii
  intro c hc
  have hd := digits _ _ hc
  simp [Char.isDigit] at hd
  exact UInt32.le_trans hd.2 (by decide)

private theorem byte_at (data : ByteArray) (i : Nat) :
    data[i]? = data.data.toList[i]? := by
  rw [Array.getElem?_toList]
  rfl

private theorem run {σ : Type} (step : Nat → σ → Option (ForInStep σ)) (state : Nat → σ) (n : Nat)
    (yielding : ∀ i < n, step i (state i) = some (.yield (state (i+1)))) :
    forIn [:n] (state 0) step = some (state n) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  suffices ∀ len start, start + len = n →
      forIn (List.range' start len) (state start) step = some (state n) from this n 0 (by omega)
  intro len
  induction len with
  | zero =>
    intro start h
    rw [Nat.add_zero] at h
    subst start
    rfl
  | succ len ih =>
    intro start h
    rw [List.range'_succ,List.forIn_cons,yielding start (by omega)]
    exact ih (start+1) (by omega)

private theorem escaped_at {xs : Octets} {i : Nat} {b : UInt8} (h : xs[i]? = some b) :
    (Bytes.escape xs)[3*i]? = some 92 ∧
    (Bytes.escape xs)[3*i+1]? = some (Bytes.hexDigit (b.toNat/16)) ∧
    (Bytes.escape xs)[3*i+2]? = some (Bytes.hexDigit (b.toNat%16)) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    cases i with
    | zero => simp at h; subst a; exact ⟨rfl,rfl,rfl⟩
    | succ i =>
      have e := ih (i := i) h
      rw [Nat.mul_succ]
      exact e

private def assemble (w : UInt64) : Nat → UInt64
  | 0 => 0
  | j+1 => assemble w j ||| (((w >>> (8*j).toUInt64).toUInt8.toUInt64) <<< (8*j).toUInt64)

/-- At iteration n, exactly the low 8n bits have been restored. -/
private theorem reassemble (w : UInt64) : assemble w 8 = w := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have spec (n : Nat) (le : n ≤ 8) :
      (assemble w n).toBitVec.getLsbD i = (decide (i < 8*n) && w.toBitVec.getLsbD i) := by
    induction n with
    | zero => simp [assemble]
    | succ n ih =>
      have shift : 8*n % 64 = 8*n := Nat.mod_eq_of_lt (by omega)
      rw [assemble,UInt64.toBitVec_or,BitVec.getLsbD_or,ih (by omega),
          UInt64.toBitVec_shiftLeft,UInt8.toBitVec_toUInt64,UInt64.toBitVec_toUInt8,UInt64.toBitVec_shiftRight]
      by_cases h : i < 8*n
      · simp [h, shift, show i < 8*(n+1) by omega]
      · simp [h,shift,hi,show i-8*n < 64 by omega, show 8*n+(i-8*n) = i by omega,
          show i-8*n < 8 ↔ i < 8*(n+1) by omega]
  simpa [hi] using spec 8 (by decide)

def low (w : UInt64) (j : Nat) := (w >>> (8*j).toUInt64).toUInt8
def wordData (w : UInt64) : Octets := (List.range 8).map (low w)

private theorem wordData_at (xs : List UInt64) (i : Nat) (hi : i < xs.length) (j : Nat) (hj : j < 8) :
    (xs.flatMap wordData)[8*i+j]? = some (low xs[i] j) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons w xs ih =>
    have len : (wordData w).length = 8 := by simp [wordData]
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (by omega)]
      simp [wordData,List.getElem?_range hj]
    | succ i =>
      rw [List.getElem?_append_right (by omega),len,show 8*(i+1)+j-8=8*i+j by omega]
      exact ih i (by simpa using hi)

def wordStep (data : ByteArray) (i j : Nat) (word : UInt64) : Option (ForInStep UInt64) := do
  let p := 24*i + 3*j
  guard (data[p]? == some 92)
  let byte ← Bytes.parseByte (← data[p+1]?) (← data[p+2]?)
  return .yield (word ||| (byte.toUInt64 <<< (8*j).toUInt64))

def wordsStep (data : ByteArray) (i : Nat) (words : List UInt64) :
    Option (ForInStep (List UInt64)) := do
  let word ← forIn [:8] 0 (wordStep data i)
  return .yield (word :: words)

theorem read_word (xs : List UInt64) (i : Nat) (hi : i < xs.length)
    (data : ByteArray) (bytes : data.data.toList = Bytes.escape (xs.flatMap wordData)) :
    forIn [:8] 0 (wordStep data i) = some xs[i] := by
  conv => rhs; rw [← reassemble xs[i]]
  apply run (state := assemble xs[i])
  intro j hj
  obtain ⟨start,high,tail⟩ := escaped_at (wordData_at xs i hi j hj)
  have pos : 24*i+3*j = 3*(8*i+j) := by omega
  simp only [wordStep,byte_at,bytes,pos,start,high,tail,beq_self_eq_true,guard,↓reduceIte,
    bind,Option.bind_some,pure,Bytes.parseByte_hexDigits]
  rfl

theorem read_words (xs : List UInt64) (data : ByteArray)
    (bytes : data.data.toList = Bytes.escape (xs.flatMap wordData)) :
    forIn [:xs.length] [] (wordsStep data) = some xs.reverse := by
  have go := run (wordsStep data) (fun n => (xs.take n).reverse) xs.length
  simp only [List.take_zero,List.reverse_nil,List.take_length] at go
  apply go
  intro i hi
  rw [List.take_succ_eq_append_getElem hi,List.reverse_append]
  unfold wordsStep
  rw [read_word xs i hi data bytes]
  rfl

private theorem words_length (is : List Nat) (data : ByteArray) (acc out : List UInt64)
    (h : forIn is acc (wordsStep data) = some out) : out.length = acc.length + is.length := by
  induction is generalizing acc with
  | nil =>
    cases Option.some.inj h
    rfl
  | cons i is ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step,hs,hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,_,hw⟩ := Option.bind_eq_some_iff.mp hs
    have e : ForInStep.yield (w :: acc) = step := Option.some.inj hw
    subst step
    have := ih (w :: acc) hr
    simp only [List.length_cons] at *
    omega

/-- Even a noncanonical input cannot bypass the per-table word limit. -/
theorem diagonal_bound {i : Nat} {line : String} {xs : List UInt64}
    (h : DiagonalConstant.readLine i line = some xs) : xs.length ≤ 4096 := by
  unfold DiagonalConstant.readLine at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  case _ =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨size,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨payload,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨words,step,h⟩ := Option.bind_eq_some_iff.mp h
    have out : words.reverse = xs := Option.some.inj h
    have bound : size ≤ 8*4096 := by
      unfold guard at ok
      split at ok
      · rename_i good
        simp only [Bool.and_eq_true,decide_eq_true_eq] at good
        exact good.1.1
      · contradiction
    change forIn [:size / 8] [] (wordsStep payload.toString.toUTF8) = some words at step
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at step
    have len := words_length _ _ _ _ step
    simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,
      List.length_range', List.length_nil, Nat.zero_add] at len
    rw [← out,List.length_reverse,len]
    omega
  contradiction

theorem prelude_diagonal_bound {c : Code} {p : String} (pr : Prelude p c) :
    ∀ ds ∈ c.diagonals, ds.length ≤ 4096 := by
  suffices ∀ (lines : List String) (ini fin : Diagonals), Steps diagonalStep lines ini fin →
      (∀ ds ∈ ini, ds.length ≤ 4096) → ∀ ds ∈ fin, ds.length ≤ 4096 from
    this _ _ _ pr.2.2.2 (by simp)
  intro lines ini fin h good
  induction h with
  | nil => exact good
  | @cons x xs s t u step _ ih =>
    apply ih
    unfold diagonalStep at step
    split at step
    · obtain ⟨ds,hr,he⟩ := Option.bind_eq_some_iff.mp step
      have : s.push ds = t := ForInStep.yield.inj (Option.some.inj he)
      rw [← this]
      intro d hd
      rcases Array.mem_push.mp hd with hd | hd
      · exact good d hd
      · exact hd ▸ diagonal_bound hr
    · have : s = t := ForInStep.yield.inj (Option.some.inj step)
      rwa [← this]

theorem parsed_diagonal_bound {bs : Octets} {c : Code} (h : parse bs = some c) :
    ∀ ds ∈ c.diagonals, ds.length ≤ 4096 := by
  obtain ⟨_,_,_,_,_,_,_,_,p⟩ := ((parse_iff_components ..).mp h).2.2.2
  exact prelude_diagonal_bound p

def hexChar (i : Nat) := Char.ofNat (Bytes.hexDigit i).toNat

private theorem hex_print : ∀ i : Fin 16,
    utf (String.singleton (hexChar i)) = [Bytes.hexDigit i] ∧ hexChar i ≠ ' ' ∧
    hexChar i ≠ '\n' ∧ hexChar i ≠ '"' := by decide +kernel

/-- The same escapes represented as text, so the delimiters can be checked
before taking the UTF-8 bytes of the payload. -/
def escapeText : Octets → String
  | [] => ""
  | b :: bs => "\\" ++ (String.singleton (hexChar (b.toNat/16)) ++
                      (String.singleton (hexChar (b.toNat%16)) ++ escapeText bs))

theorem utf_escapeText (bs : Octets) : utf (escapeText bs) = Bytes.escape bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have bnd : b.toNat < 256 := b.toNat_lt_size
    rw [escapeText,utf_append,utf_append,utf_append,ih,
        (hex_print ⟨b.toNat / 16,by omega⟩).1,(hex_print ⟨b.toNat % 16,by omega⟩).1]
    rfl

theorem escapeText_safe (bs : Octets) :
    ' ' ∉ (escapeText bs).toList ∧ '\n' ∉ (escapeText bs).toList ∧ '"' ∉ (escapeText bs).toList := by
  induction bs with
  | nil => simp [escapeText]
  | cons b bs ih =>
    have bnd : b.toNat < 256 := b.toNat_lt_size
    have high := (hex_print ⟨b.toNat / 16,by omega⟩).2
    have low := (hex_print ⟨b.toNat % 16,by omega⟩).2
    simp [escapeText]
    grind

theorem escapeText_append (xs ys : Octets) :
    escapeText (xs ++ ys) = escapeText xs ++ escapeText ys := by
  induction xs with
  | nil => simp [escapeText]
  | cons _ _ ih => simp [escapeText,ih,String.append_assoc]

theorem escapeText_literal (bs : Octets) :
    String.fromUTF8! ⟨(Bytes.escape bs).toArray⟩ = escapeText bs := by
  rw [← utf_escapeText]
  change String.fromUTF8! ⟨(escapeText bs).toByteArray.data.toList.toArray⟩ = _
  simp [String.fromUTF8!, (escapeText bs).isValidUTF8]
  rfl

def renderedWords (xs : List UInt64) :=
  String.join (xs.map fun w => String.fromUTF8! ⟨(Bytes.escape (wordData w)).toArray⟩)

theorem renderedWords_eq (xs : List UInt64) :
    renderedWords xs = escapeText (xs.flatMap wordData) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold renderedWords at *
    rw [List.map_cons, String.join_cons, escapeText_literal, ih,List.flatMap_cons,escapeText_append]

theorem line_eq (i : Nat) (xs : List UInt64) :
    DiagonalConstant.line i xs = DiagonalConstant.name i ++
      (" = private constant [" ++ toString (8 * xs.length) ++ " x i8] c\"") ++
      escapeText (xs.flatMap wordData) ++ "\"" := by
  rw [← renderedWords_eq]
  rfl

theorem dropPrefix (p s : String) :
    ∃ r : String.Slice, (p ++ s).dropPrefix? p = some r ∧ r.toString = s := by
  change ∃ r : String.Slice, (p ++ s).toSlice.dropPrefix? p = some r ∧ r.copy = s
  cases h : (p ++ s).toSlice.dropPrefix? p with
  | none =>
    have := String.Slice.dropPrefix?_eq_none_iff.mp h
    simp at this
  | some r =>
    have e := String.Slice.eq_append_of_dropPrefix?_string_eq_some h
    simp at e
    exact ⟨r,rfl,e.symm⟩

theorem dropSuffix (s p : String) :
    ∃ r : String.Slice, (s ++ p).dropSuffix? p = some r ∧ r.toString = s := by
  change ∃ r : String.Slice, (s ++ p).toSlice.dropSuffix? p = some r ∧ r.copy = s
  cases h : (s ++ p).toSlice.dropSuffix? p with
  | none =>
    have := String.Slice.dropSuffix?_eq_none_iff.mp h
    simp only [String.Slice.endsWith_string_eq_false_iff, String.copy_toSlice, String.toList_append] at this
    exact False.elim (this ⟨_,rfl⟩)
  | some r =>
    have e := String.Slice.eq_append_of_dropSuffix?_string_eq_some h
    simp at e
    exact ⟨r,rfl,e.symm⟩

theorem escapeText_size (bs : Octets) : (escapeText bs).toUTF8.size = 3 * bs.length := by
  have h := congrArg List.length (utf_escapeText bs)
  simp only [utf,Array.length_toList,Bytes.escape_length] at h
  exact h

theorem wordData_length (xs : List UInt64) : (xs.flatMap wordData).length = 8*xs.length := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    rw [List.flatMap_cons, List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    simp [wordData]

theorem decimal_safe {c : Char} (e : c.isDigit = false) (n : Nat) : c ∉ (toString n).toList := by
  intro h
  exact Bool.noConfusion (e.symm.trans (digits n c h))

theorem split_payload (n : Nat) (bs : Octets) :
    (toString n ++ " x i8] c\"" ++ (escapeText bs ++ "\"")).splitOn " x i8] c\"" =
    [toString n,escapeText bs ++ "\""] := by
  apply FlowSplit.splitOn_simple _ _ _ ' ' "x i8] c\"".toList rfl (decimal_safe rfl n)
  simp only [String.toList_append,List.mem_append, (escapeText_safe bs).1,false_or]
  decide

theorem decimal_toNat (n : Nat) : (toString n).toNat? = some n := Nat.toNat?_repr n

theorem decimal_small {n : Nat} (h : n < 100000) : (toString n).utf8ByteSize ≤ 5 := by
  rw [decimal_size]
  exact (Nat.length_repr_le_iff (by decide : 0 < 5)).mpr h

theorem diagonal (i : Nat) (xs : List UInt64) (len : xs.length ≤ 4096) :
    DiagonalConstant.readLine i (DiagonalConstant.line i xs) = some xs := by
  let bs := xs.flatMap wordData
  let n := 8 * xs.length
  let head := DiagonalConstant.name i ++ " = private constant ["
  let rest := toString n ++ " x i8] c\"" ++ (escapeText bs ++ "\"")
  have e : DiagonalConstant.line i xs = head ++ rest := by
    simp only [line_eq,head,rest,n,bs,String.append_assoc]
  have size := decimal_small (show n < 100000 by unfold n; omega)
  have bytes : (escapeText bs).toUTF8.size = 3*n := by rw [escapeText_size, wordData_length]
  have bound : n ≤ 8*4096 := by unfold n; omega
  have multiple : n % 8 = 0 := by simp [n]
  obtain ⟨r,h₁,h₂⟩ := dropPrefix head rest
  obtain ⟨s,h₃,h₄⟩ := dropSuffix (escapeText bs) "\""
  unfold DiagonalConstant.readLine
  rw [e,h₁]
  simp only [bind, Option.bind_some,h₂,rest,split_payload,guard,size,↓reduceIte,
    pure,decimal_toNat,h₃,h₄,bound,multiple,bytes,beq_self_eq_true,decide_true,Bool.and_self]
  change (forIn [:n/8] [] (wordsStep (escapeText bs).toUTF8) >>= fun ws => pure ws.reverse) = some xs
  rw [show n/8 = xs.length by unfold n; omega,read_words xs _ (utf_escapeText bs)]
  simp

/-- The per-table bound is necessary and sufficient for the printed line. -/
theorem diagonal_iff (i : Nat) (xs : List UInt64) :
    DiagonalConstant.readLine i (DiagonalConstant.line i xs) = some xs ↔ xs.length ≤ 4096 :=
  ⟨diagonal_bound, diagonal i xs⟩

theorem diagonal_step (s : Diagonals) (xs : List UInt64) (len : xs.length ≤ 4096) :
    diagonalStep (DiagonalConstant.line s.size xs) s = some (.yield (s.push xs)) := by
  have e : (DiagonalConstant.line s.size xs).startsWith "@vq_diag" := by
    simp [line_eq,DiagonalConstant.name]
  simp only [diagonalStep,e,↓reduceIte,diagonal _ _ len]
  rfl

theorem strip (p s t : String) : ExactLibrary.strip (p ++ s ++ t) p t = some s := by
  have left : (p ++ s ++ t).startsWith p := by simp
  have right : (p ++ s ++ t).endsWith t := by
    change (p ++ s ++ t).toSlice.endsWith t
    simp only [String.Slice.endsWith_string_iff, String.copy_toSlice, String.toList_append]
    exact ⟨_,rfl⟩
  have large : (p ++ s ++ t).length ≥ p.length + t.length := by simp
  have eq : (((p ++ s ++ t).drop p.length).dropEnd t.length).toString = s := by
    change _root_.String.Slice.copy _ = _
    apply String.toList_inj.mp
    rw [String.Slice.toList_copy_dropEnd,String.toList_copy_drop,String.toList_append,String.toList_append,
        List.append_assoc, ← String.length_toList (s := p),List.drop_left, List.length_append, String.length_toList (s := t),
        Nat.add_sub_cancel,List.take_left]
  simp only [ExactLibrary.strip,left,right,large,decide_true,Bool.and_self,guard,↓reduceIte,eq]
  rfl

theorem indexOf (p : String) (i : Nat) (hi : i < 100000) :
    ExactLibrary.indexOf (p ++ toString i) p = some i := by
  have e := strip p (toString i) ""
  rw [String.append_empty] at e
  have size := decimal_small hi
  rw [decimal_size] at size
  simp only [ExactLibrary.indexOf,e,bind,Option.bind_some,guard,size,↓reduceIte,pure,decimal_toNat]

private def outputByte (b : UInt8) (data : ByteArray) : Id (ForInStep ByteArray) :=
  .yield (((data.push 92).push (Bytes.hexDigit (b.toNat / 16))).push (Bytes.hexDigit (b.toNat % 16)))

/-- The printer appends escapes for the remaining i bytes to its accumulator. -/
private theorem print_bytes_loop (bytes : ByteArray) (i : Nat) (h : i ≤ bytes.size) (init : ByteArray) :
    (ByteArray.forIn.loop bytes outputByte i h init).run.data.toList =
    init.data.toList ++ Bytes.escape (bytes.data.toList.drop (bytes.size - i)) := by
  induction i generalizing init with
  | zero =>
    have size : bytes.data.toList.length = bytes.size := by rw [Array.length_toList]; rfl
    rw [Nat.sub_zero, ←size,List.drop_length]
    change init.data.toList = init.data.toList ++ []
    simp
  | succ i ih =>
    have size : bytes.data.toList.length = bytes.size := by rw [Array.length_toList]; rfl
    have ge : bytes.size - (i+1) < bytes.data.toList.length := by omega
    have E : bytes.data.toList[bytes.size - (i+1)] = bytes[bytes.size - 1 - i] := by
      rw [Array.getElem_toList]
      show bytes[bytes.size - (i+1)] = _
      congr 1 <;> omega
    rw [List.drop_eq_getElem_cons ge,E,show bytes.size - (i+1) + 1 = bytes.size - i by omega]
    rw [ByteArray.forIn.loop]
    dsimp only [outputByte,bind,pure,Id.run]
    unfold Id.run at ih
    rw [ih]
    simp [Bytes.escape]

theorem print_bytes (bytes : ByteArray) :
    (forIn bytes ByteArray.empty outputByte).run = ⟨(Bytes.escape bytes.data.toList).toArray⟩ := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  have h := print_bytes_loop bytes bytes.size (by omega) ByteArray.empty
  rw [Nat.sub_self,List.drop_zero] at h
  rw [List.toList_toArray]
  exact h

def readByte (data : ByteArray) (i : Nat) (bytes : ByteArray) : Option (ForInStep ByteArray) := do
  guard (data[3*i]? == some 92)
  return .yield (bytes.push (← Bytes.parseByte (← data[3*i+1]?) (← data[3*i+2]?)))

theorem read_bytes (bytes : ByteArray) (data : ByteArray)
    (h : data.data.toList = Bytes.escape bytes.data.toList) :
    forIn [:bytes.size] ByteArray.empty (readByte data) = some bytes := by
  have go := run (readByte data) (fun i => ⟨(bytes.data.toList.take i).toArray⟩) bytes.data.toList.length
  simp only [List.take_zero,List.take_length,Array.toArray_toList] at go
  apply go
  intro i hi
  have hi' : i < bytes.data.toList.length := by simpa using hi
  obtain ⟨start,high,tail⟩ := escaped_at (List.getElem?_eq_getElem hi')
  simp only [readByte,byte_at,h,start,high,tail,beq_self_eq_true,guard,↓reduceIte,
    bind,Option.bind_some,pure,Bytes.parseByte_hexDigits,List.take_succ_eq_append_getElem hi']
  simp [ByteArray.push]

/-- The text before the separator does not have its second character. -/
theorem split_before (a m b : String) (c d : Char) (t : List Char)
    (hm : m.toList = c :: d :: t) (diff : c ≠ d)
    (left : d ∉ a.toList) (right : ¬ m.toList <:+: b.toList) : (a ++ m ++ b).splitOn m = [a,b] := by
  apply FlowSplit.splitOn_pair
  · intro h
    rw [h] at hm
    simp at hm
  · intro x y h ne pref
    rw [hm] at pref
    cases y with
    | nil => contradiction
    | cons e y =>
      cases y with
      | nil =>
        have eq := (List.cons_prefix_cons.mp (List.cons_prefix_cons.mp pref).2).1
        exact diff eq.symm
      | cons f y =>
        have eq := (List.cons_prefix_cons.mp (List.cons_prefix_cons.mp pref).2).1
        exact left (h ▸ List.mem_append_right _ (List.Mem.tail e (eq ▸ List.Mem.head _)))
  · exact right

theorem split_second (a m b : String) (c d : Char) (t : List Char)
    (hm : m.toList = c :: d :: t) (diff : c ≠ d)
    (left : d ∉ a.toList) (right : d ∉ b.toList) : (a ++ m ++ b).splitOn m = [a,b] :=
  split_before a m b c d t hm diff left fun h => right (h.subset (by rw [hm]; simp))

theorem escape_clean {c : Char} (hc : c ≠ '\\') (he : ∀ j : Fin 16, c ≠ hexChar j)
    (bs : Octets) : c ∉ (escapeText bs).toList := by
  induction bs with
  | nil => simp [escapeText]
  | cons b bs ih =>
    have bnd : b.toNat < 256 := b.toNat_lt_size
    have high := he ⟨b.toNat / 16,by omega⟩
    have low := he ⟨b.toNat % 16,by omega⟩
    rw [escapeText]
    simp only [String.toList_append,List.mem_append,String.toList_singleton,List.mem_singleton,
      ih,high,low,or_false]
    exact fun h => hc (List.mem_singleton.mp h)

private theorem split_show (i n : Nat) (bs : Octets) :
    ("@show" ++ toString i ++ " = private constant [" ++
      (toString n ++ " x i8] c\"" ++ (escapeText bs ++ "\""))).splitOn " = private constant [" =
    ["@show" ++ toString i,toString n ++ " x i8] c\"" ++ (escapeText bs ++ "\"")] := by
  apply split_second _ _ _ ' ' '=' " private constant [".toList rfl (by decide)
  · simp only [String.toList_append,List.mem_append,decimal_safe (c := '=') rfl,or_false]
    decide
  · simp only [String.toList_append,List.mem_append,decimal_safe (c := '=') rfl,false_or,
      escape_clean (c := '=') (by decide) (by decide +kernel)]
    decide

/-- Expose the printer’s byte loop. The identity with outputGlobal below
is checked by definitional equality. -/
def outputLine (item : Nat × Option String) : Line := Id.run do
  let (i, some label) := item | return ["; println ", toString item.1]
  let data ← forIn label.toUTF8 ByteArray.empty outputByte
  return ["@show", toString i, " = private constant [", toString label.utf8ByteSize,
    " x i8] c\"", String.fromUTF8! data, "\""]

theorem output_show (i : Nat) (s : String) :
    String.join (outputLine (i,some s)) = "@show" ++ toString i ++ " = private constant [" ++
      (toString s.utf8ByteSize ++ " x i8] c\"" ++ (escapeText (utf s) ++ "\"")) := by
  change String.join ["@show",toString i," = private constant [", toString s.utf8ByteSize,
    " x i8] c\"", String.fromUTF8! (forIn s.toUTF8 ByteArray.empty outputByte).run, "\""] = _
  rw [print_bytes, escapeText_literal]
  simp [String.append_assoc, utf]

theorem output_println (i : Nat) :
    String.join (outputLine (i,none)) = "; println " ++ toString i := by
  change String.join ["; println ",toString i] = _
  simp

theorem from_utf (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  change String.fromUTF8? s.toByteArray = _
  simp [String.fromUTF8?, s.isValidUTF8]
  rfl

/-- Labels can contain arbitrary UTF-8, including quotes, NUL and newlines. -/
theorem output_step (os : Outputs) (i : Nat) (l : Option String) (hi : i < 100000)
    (ho : os.size < 4096) :
    outputStep (String.join (outputLine (i,l))) os = some (.yield (os.push (i,l))) := by
  have limit : os.size + 1 ≤ 4096 := ho
  cases l with
  | none =>
    rw [output_println]
    have starts : ("; println " ++ toString i).startsWith "; println " := by simp
    simp only [outputStep,starts,↓reduceIte,indexOf _ _ hi,bind,Option.bind_some,
      guard,Array.size_push,limit,pure]
  | some s =>
    let line := "@show" ++ toString i ++ " = private constant [" ++
      (toString s.utf8ByteSize ++ " x i8] c\"" ++ (escapeText (utf s) ++ "\""))
    have starts : line.startsWith "@show" := by simp [line]
    have nope : line.startsWith "; println " = false := by
      rw [String.startsWith_string_eq_false_iff]
      unfold line
      simp only [String.toList_append,List.append_assoc]
      intro h
      exact (by decide : ';' ≠ '@') (List.cons_prefix_cons.mp h).1
    have unquote := strip "" (escapeText (utf s)) "\""
    rw [String.empty_append] at unquote
    have bytes := read_bytes s.toUTF8 _ (utf_escapeText (utf s))
    have len : (utf s).length = s.toUTF8.size := by simp [utf]
    have size := escapeText_size (utf s)
    rw [len] at size
    unfold line at nope starts
    rw [output_show]
    simp only [outputStep,nope,starts,↓reduceIte,split_show,split_payload,unquote,bind,Option.bind_some,
      size, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 3),beq_self_eq_true,guard,pure]
    change Option.bind (forIn [:s.toUTF8.size] ByteArray.empty (readByte (escapeText (utf s)).toUTF8)) _ = _
    rw [bytes]
    simp only [Option.bind_some, indexOf _ _ hi, from_utf,Array.size_push,limit,↓reduceIte]

theorem output_global : outputGlobal = outputLine := by rfl

/-- The printer of a string literal has the byte loop of the printer of a
label. -/
theorem escaped_text (s : String) : escapedText s = escapeText (utf s) := by
  change String.fromUTF8! (forIn s.toUTF8 ByteArray.empty outputByte).run = _
  rw [print_bytes, escapeText_literal]
  rfl

/-- The reader of a string literal reads the bytes that its printer writes,
also a quote, a NUL and a line break. -/
theorem read_text (s : String) : readText ("x" ++ escapedText s) = some s := by
  rw [escaped_text]
  have unquote := strip "x" (escapeText (utf s)) ""
  rw [String.append_empty] at unquote
  have bytes := read_bytes s.toUTF8 _ (utf_escapeText (utf s))
  have len : (utf s).length = s.toUTF8.size := by simp [utf]
  have size := escapeText_size (utf s)
  rw [len] at size
  simp only [readText, unquote, bind, Option.bind_some, size, Nat.mul_mod_right,
    Nat.mul_div_cancel_left _ (by decide : 0 < 3), beq_self_eq_true, guard, pure, ↓reduceIte]
  change Option.bind (forIn [:s.toUTF8.size] ByteArray.empty (readByte (escapeText (utf s)).toUTF8)) _ = _
  rw [bytes]
  simp only [Option.bind_some, from_utf]

open VastitasKernel.Indexed.Core.Semantics

theorem int_safe {c : Char} (d : c.isDigit = false) (m : c ≠ '-') (i : Int) :
    c ∉ (toString i).toList := by
  cases i with
  | ofNat n => exact decimal_safe d n
  | negSucc n =>
    change c ∉ ("-" ++ toString (n+1)).toList
    rw [String.toList_append,List.mem_append]
    exact fun h => (h.resolve_right (decimal_safe d _)) |> fun x => m (List.mem_singleton.mp x)

theorem intercalate_safe {c : Char} {sep : String} {xs : List String}
    (s : c ∉ sep.toList) (h : ∀ x ∈ xs, c ∉ x.toList) :
    c ∉ (String.intercalate sep xs).toList := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := h _ (List.Mem.head _)
    have tail := ih (fun y hy => h y (.tail _ hy))
    cases xs with
    | nil => simpa using head
    | cons y ys =>
      simp only [String.intercalate_cons_cons,String.toList_append,List.mem_append,head,s,tail,
        or_false,not_false_eq_true]

theorem primitive_safe {c : Char} (d : c.isDigit = false) (m : c ≠ '-') (p : c ≠ ' ')
    (call : PrimitiveCall) : c ∉ call.encode.toList := by
  unfold PrimitiveCall.encode
  apply intercalate_safe (fun h => p (List.mem_singleton.mp h))
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact int_safe d m i

def primitiveGlobal (item : PrimitiveCall × Nat) : Line :=
  let (call,i) := item
  let text := call.encode
  ["@p", toString i, " = private constant [", toString (text.length + 1), " x i8] c\"", text, "\\00\""]

/-- Code.validFrame supplies the inverse for the decimal payload. This
step proves that the LLVM delimiters preserve that exact payload. -/
theorem primitive_step (ps : Calls) (i : Nat) (call : PrimitiveCall)
    (back : PrimitiveCall.decode call.encode = some call) (bound : ps.size < 4096) :
    primitiveStep (Line.text (primitiveGlobal (call,i))) ps = some (.yield (ps.push call)) := by
  let tag := "@p" ++ toString i ++ " = private constant [" ++ toString (call.encode.length + 1)
  have format : Line.text (primitiveGlobal (call,i)) = tag ++ " x i8] c\"" ++ (call.encode ++ "\\00\"") := by
    simp [Line.text,primitiveGlobal,tag,String.append_assoc]
  have split := split_second tag " x i8] c\"" (call.encode ++ "\\00\"") ' ' 'x' " i8] c\"".toList rfl
    (by decide) (by
      simp only [tag,String.toList_append,List.mem_append,decimal_safe (c := 'x') rfl,or_false]
      decide) (by
      simp only [String.toList_append,List.mem_append,primitive_safe (c := 'x') rfl (by decide) (by decide),false_or]
      decide)
  have start : (tag ++ " x i8] c\"" ++ (call.encode ++ "\\00\"")).startsWith "@p" := by simp [tag]
  have unquote := strip "" call.encode "\\00\""
  rw [String.empty_append] at unquote
  rw [format]
  simp only [primitiveStep,start,↓reduceIte,split,guard,bound,unquote,bind,Option.bind_some,pure,back]

theorem steps_append {α σ : Type} {step : α → σ → Option (ForInStep σ)} {xs ys : List α}
    {s t u : σ} (l : Steps step xs s t) (r : Steps step ys t u) : Steps step (xs ++ ys) s u := by
  induction l with
  | nil => exact r
  | cons h _ ih => exact .cons h (ih r)

theorem steps_skip {α σ : Type} {step : α → σ → Option (ForInStep σ)} {xs : List α} {s : σ}
    (skip : ∀ x ∈ xs, step x s = some (.yield s)) : Steps step xs s s := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (skip x (.head _)) (ih fun y hy => skip y (.tail _ hy))

end VastitasOracle.FlowData
