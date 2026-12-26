import Std
set_option autoImplicit false

namespace VastitasOracle.FlowSplit
open String
private abbrev Cs := List Char
private def pos (xs : Cs) : Pos.Raw := ⟨(String.ofList xs).utf8ByteSize⟩
private theorem move (xs : Cs) (a : Char) : pos (xs ++ [a]) = pos xs + a := by
  apply Pos.Raw.ext
  simp [pos, String.ofList_cons]

private theorem cat (xs ys : Cs) :
    (pos (xs ++ ys)).byteIdx = (pos xs).byteIdx + (pos ys).byteIdx := by simp [pos]

private theorem diff (xs ys : Cs) : (pos (xs ++ ys)).unoffsetBy (pos ys) = pos xs := by
  apply Pos.Raw.ext
  rw [Pos.Raw.byteIdx_unoffsetBy,cat,Nat.add_sub_cancel]

private theorem advance (xs : Cs) (a : Char) (ys : Cs) : (pos xs).byteIdx < (pos (xs ++ a :: ys)).byteIdx := by
  rw [cat]
  simp only [pos,String.ofList_cons,String.utf8ByteSize_append,String.utf8ByteSize_singleton]
  have := a.utf8Size_pos
  omega

private theorem before {s : String} {xs ys : Cs} {a : Char} (h : s.toList = xs ++ a :: ys) :
    (pos xs).atEnd s = false := by
  have lt := advance xs a ys
  rw [← h] at lt
  simp only [pos, String.ofList_toList] at lt
  exact decide_eq_false (Nat.not_le.mpr lt)

private theorem done {s : String} {xs : Cs} (h : s.toList = xs) : (pos xs).atEnd s = true := by
  simp [← h,Pos.Raw.atEnd,pos]

private theorem get_aux (c : Char) (ys pre xs : Cs) :
    Pos.Raw.utf8GetAux (xs ++ c :: ys) (pos pre) (pos (pre ++ xs)) = c := by
  induction xs generalizing pre with
  | nil => simp [Pos.Raw.utf8GetAux]
  | cons a xs ih =>
    have ne : pos pre ≠ pos (pre ++ a :: xs) := fun he => (Nat.ne_of_lt (advance pre a xs)) (congrArg _ he)
    rw [List.cons_append,Pos.Raw.utf8GetAux,ite_eq_right ne,← move,List.append_cons pre a xs,ih]

private theorem get {s : String} {xs ys : Cs} {c : Char} (h : s.toList = xs ++ c :: ys) :
    (pos xs).get s = c := by
  rw [Pos.Raw.get,h]
  exact get_aux c ys [] xs

private theorem next {s : String} {xs ys : Cs} {c : Char} (h : s.toList = xs ++ c :: ys) :
    (pos xs).next s = pos (xs ++ [c]) := by rw [Pos.Raw.next,get h,move]

private theorem second (pre xs ys : Cs) :
    Pos.Raw.extract.go₂ (xs ++ ys) (pos pre) (pos (pre ++ xs)) = xs := by
  induction xs generalizing pre with
  | nil => cases ys <;> simp [Pos.Raw.extract.go₂]
  | cons a xs ih =>
    have ne : pos pre ≠ pos (pre ++ a :: xs) := fun he => (Nat.ne_of_lt (advance pre a xs)) (congrArg _ he)
    rw [List.cons_append,Pos.Raw.extract.go₂,ite_eq_right ne,← move,List.append_cons pre a xs,ih]

private theorem first (pre xs ys zs : Cs) :
    Pos.Raw.extract.go₁ (xs ++ (ys ++ zs)) (pos pre) (pos (pre ++ xs)) (pos (pre ++ xs ++ ys)) = ys := by
  induction xs generalizing pre with
  | nil =>
    rw [List.append_nil,List.nil_append]
    cases ys with
    | nil => cases zs <;> simp [Pos.Raw.extract.go₁,Pos.Raw.extract.go₂]
    | cons b ys =>
      rw [List.cons_append, Pos.Raw.extract.go₁,ite_eq_left rfl]
      exact second pre (b :: ys) zs
  | cons a xs ih =>
    have ne : pos pre ≠ pos (pre ++ a :: xs) := fun he => (Nat.ne_of_lt (advance pre a xs)) (congrArg _ he)
    rw [List.cons_append,Pos.Raw.extract.go₁,ite_eq_right ne,← move,List.append_cons pre a xs,ih]

private theorem extract {s : String} {xs ys zs : Cs} (h : s.toList = xs ++ ys ++ zs) :
    (pos xs).extract s (pos (xs ++ ys)) = String.ofList ys := by
  rw [Pos.Raw.extract]
  cases ys with
  | nil => simp
  | cons c cs =>
    rw [ite_eq_right (Nat.not_le.mpr (advance xs c cs)), h,List.append_assoc]
    exact congrArg _ (first [] xs (c::cs) zs)

variable {s m : String}

/-- After a partial match, either restart one character later or finish
at the end of a short final piece. -/
private theorem miss (b : Pos.Raw) (r : List String) (p hit x y : Cs)
    (hs : s.toList = p ++ hit ++ x) (hm : m.toList = hit ++ y)
    (no : ¬ y <+: x) :
    s.splitOnAux m b (pos (p ++ hit)) (pos hit) r =
      if x.length < y.length ∧ x <+: y then
        (b.extract s (pos s.toList) :: r).reverse
      else s.splitOnAux m b ((pos p).next s) 0 r := by
  induction y generalizing hit x with
  | nil => simp at no
  | cons a y ih =>
    cases x with
    | nil =>
      rw [List.append_nil] at hs
      rw [String.splitOnAux,ite_eq_left (done hs)]
      simp [hs]
    | cons c x =>
      rw [String.splitOnAux,ite_eq_right (by simp [before hs]),get hs,get hm]
      by_cases h : c = a
      · subst c
        have n : ¬ y <+: x := fun h => no (List.cons_prefix_cons.mpr ⟨rfl,h⟩)
        cases y with
        | nil => simp at n
        | cons d y =>
          rw [ite_eq_left (by simp), next hs,next hm,List.append_assoc p hit]
          have hm' : m.toList = hit ++ [a] ++ d :: y := by simpa using hm
          rw [ite_eq_right (by simp [before hm'])]
          simpa using ih (hit ++ [a]) x (by simpa using hs) hm' n
      · rw [ite_eq_right (by simpa using h),diff]
        simp [h]

private theorem found (b : Pos.Raw) (r : List String) (p hit x rest : Cs)
    (hs : s.toList = p ++ hit ++ (x ++ rest)) (hm : m.toList = hit ++ x) (ne : x ≠ []) :
    s.splitOnAux m b (pos (p ++ hit)) (pos hit) r =
      s.splitOnAux m (pos (p ++ m.toList)) (pos (p ++ m.toList)) 0 (b.extract s (pos p) :: r) := by
  induction x generalizing hit with
  | nil => contradiction
  | cons a x ih =>
    rw [List.cons_append] at hs
    rw [String.splitOnAux,ite_eq_right (by simp [before hs]),get hs,get hm,
      ite_eq_left (by simp),next hs,next hm,List.append_assoc p hit]
    cases x with
    | nil => rw [ite_eq_left (done hm),diff,hm]
    | cons d x =>
      have hm' : m.toList = hit ++ [a] ++ d :: x := by simpa using hm
      rw [ite_eq_right (by simp [before hm'])]
      exact ih (hit ++ [a]) (by simpa using hs) hm' (by simp)

private theorem final_piece (r : List String) (p seen xs : Cs) (hs : s.toList = p ++ seen ++ xs)
    (clean : ¬ m.toList <:+: xs) :
    s.splitOnAux m (pos p) (pos (p ++ seen)) 0 r =
      (String.ofList (seen ++ xs) :: r).reverse := by
  induction xs generalizing seen with
  | nil =>
    rw [List.append_nil] at hs
    rw [String.splitOnAux,ite_eq_left (done hs),List.append_nil,
      extract (zs := []) (by simpa using hs)]
  | cons c xs ih =>
    have no : ¬ m.toList <+: c :: xs := fun h => clean h.isInfix
    have he := miss (s := s) (m := m) (pos p) r (p ++ seen) [] _ _ (by simpa using hs) rfl no
    rw [List.append_nil] at he
    rw [show (0 : Pos.Raw) = pos [] by rfl,he]
    split
    · rw [hs,List.append_assoc,extract (zs := []) (by simp [hs])]
    · rw [next hs,List.append_assoc p seen]
      simpa using ih (seen ++ [c]) (by simpa using hs) (fun h => clean (List.infix_cons h))


def Clear (a m b : String) : Prop := ∀ x y : List Char, a.toList = x ++ y → y ≠ [] →
  ¬ m.toList <+: y ++ m.toList ++ b.toList

private theorem scan (r : List String) (p seen xs rest : Cs)
    (hs : s.toList = p ++ seen ++ xs ++ m.toList ++ rest)
    (ne : m.toList ≠ [])
    (clear : ∀ u v, xs = u ++ v → v ≠ [] → ¬ m.toList <+: v ++ m.toList ++ rest) :
    s.splitOnAux m (pos p) (pos (p ++ seen)) 0 r =
      s.splitOnAux m (pos (p ++ seen ++ xs ++ m.toList)) (pos (p ++ seen ++ xs ++ m.toList))
        0 (String.ofList (seen ++ xs) :: r) := by
  induction xs generalizing seen with
  | nil =>
    simp only [List.append_nil] at hs ⊢
    have hf := found (s := s) (m := m) (pos p) r (p ++ seen) [] m.toList rest
      (by simpa [List.append_assoc] using hs) rfl ne
    rw [List.append_nil,extract (zs := m.toList ++ rest) (by simpa [List.append_assoc] using hs)] at hf
    exact hf
  | cons c xs ih =>
    have no := clear [] (c::xs) rfl (by simp)
    have h := miss (s := s) (m := m) (pos p) r (p ++ seen) [] _ m.toList
      (by simpa [List.append_assoc] using hs) rfl no
    rw [List.append_nil,ite_eq_right (by simp only [List.length_append,List.length_cons]; omega)] at h
    have hs' : s.toList = p ++ seen ++ (c :: (xs ++ m.toList ++ rest)) := by simpa [List.append_assoc] using hs
    rw [show (0 : Pos.Raw) = pos [] by rfl,h,next hs',List.append_assoc p seen]
    simpa [List.append_assoc] using! ih (seen ++ [c]) (by simpa [List.append_assoc] using hs)
      (fun u v hv => clear (c::u) v (by simp [hv]))

theorem splitOn_pair (a m b : String) (ne : m ≠ "")
    (first : ∀ x y : List Char, a.toList = x ++ y → y ≠ [] → ¬ m.toList <+: y ++ m.toList ++ b.toList)
    (last : ¬ m.toList <:+: b.toList) : (a ++ m ++ b).splitOn m = [a,b] := by
  have h := scan (s := a ++ m ++ b) (m := m) [] [] [] _ _ (by simp)
    (by simpa using ne) first
  have k := final_piece (s := a ++ m ++ b) [a] (a.toList ++ m.toList) [] _ (by simp) last
  simp only [List.nil_append, String.ofList_toList,List.append_nil] at h k
  rw [String.splitOn,ite_eq_right (by simpa using ne)]
  change String.splitOnAux _ _ (pos []) (pos []) _ _ = _
  rw [h,k]
  rfl

theorem splitOn_simple (a m b : String) (c : Char) (t : List Char)
    (hm : m.toList = c :: t) (left : c ∉ a.toList) (right : c ∉ b.toList) :
    (a ++ m ++ b).splitOn m = [a,b] := by
  apply splitOn_pair
  · intro e
    simp [e] at hm
  · intro x y eq hy
    cases y with
    | nil => contradiction
    | cons d ds =>
      simp only [hm,List.cons_append,List.cons_prefix_cons]
      exact fun h => left (by simp [eq,h.1])
  · rw [hm]
    exact fun h => right (h.subset (by simp))

theorem splitOn_single (a m : String) (ne : m ≠ "") (clean : ¬ m.toList <:+: a.toList) :
    a.splitOn m = [a] := by
  have k := final_piece (s := a) [] [] [] a.toList rfl clean
  simp only [List.nil_append,String.ofList_toList,List.reverse_singleton] at k
  rw [String.splitOn,ite_eq_right (by simpa using ne)]
  exact k

private theorem before_char {a : Char} {m y r : Cs} (no : a ∉ m) (h : m <+: y ++ a :: r) :
    m <+: y := by
  induction y generalizing m with
  | nil =>
    cases m with
    | nil => simp
    | cons b bs => exact False.elim (no (by simp [(List.cons_prefix_cons.mp h).1]))
  | cons b bs ih =>
    cases m with
    | nil => simp
    | cons c cs =>
      obtain ⟨e,h'⟩ := List.cons_prefix_cons.mp h
      exact List.cons_prefix_cons.mpr ⟨e, ih (by simp_all) h'⟩

theorem clear_of_unbordered {a m : String} (b : String)
    (unbordered : ∃ d t, m.toList = d::t ∧ d ∉ t) (safe : ¬ m.toList <:+: a.toList) :
    Clear a m b := by
  obtain ⟨d,t,h,hd⟩ := unbordered
  intro u v e hv bad
  apply safe
  rw [e]
  apply List.infix_append_of_infix_right
  apply List.IsPrefix.isInfix
  cases v with
  | nil => contradiction
  | cons c cs =>
    rw [h, List.append_assoc, List.cons_append, List.cons_append] at bad
    obtain ⟨e',k⟩ := List.cons_prefix_cons.mp bad
    rw [h]
    exact List.cons_prefix_cons.mpr ⟨e',before_char hd k⟩

private theorem pieces (xs : List String) (ne : xs ≠ [])
    (hm : m.toList ≠ []) (first : ∀ x ∈ xs, ∀ b, Clear x m b)
    (safe : ∀ x ∈ xs, ¬ m.toList <:+: x.toList) (p : Cs) (r : List String)
    (hs : s.toList = p ++ (String.intercalate m xs).toList) :
    s.splitOnAux m (pos p) (pos p) 0 r = r.reverse ++ xs := by
  induction xs generalizing p r with
  | nil => contradiction
  | cons a xs ih =>
    have clean := safe a (by simp)
    cases xs with
    | nil =>
      simpa using final_piece (s := s) r p [] a.toList (by simpa using hs) clean
    | cons b bs =>
      rw [String.intercalate_cons_cons] at hs
      let tail := String.intercalate m (b::bs)
      have he := scan (s := s) (m := m) r p [] a.toList tail.toList
        (by simpa [tail,List.append_assoc] using hs) hm (first a (by simp) tail)
      simp only [List.append_nil,List.nil_append,String.ofList_toList] at he
      rw [he, ih (by simp) (fun x hx => first x (.tail _ hx)) (fun x hx => safe x (.tail _ hx)) _ _ (by simpa [List.append_assoc] using hs)]
      simp

theorem splitOn_intercalate (m : String) (xs : List String) (ne : xs ≠ [])
    (unbordered : ∃ a t, m.toList = a::t ∧ a ∉ t)
    (safe : ∀ x ∈ xs, ¬ m.toList <:+: x.toList) :
    (String.intercalate m xs).splitOn m = xs := by
  have hm : m ≠ "" := by
    obtain ⟨_,_,e,_⟩ := unbordered
    intro h
    simp [h] at e
  rw [String.splitOn,ite_eq_right (by simpa using hm)]
  exact pieces xs ne (by simpa using hm) (fun x hx b => clear_of_unbordered b unbordered (safe _ hx)) safe [] [] rfl

theorem splitOn_intercalate_second (m : String) (xs : List String) (ne : xs ≠ [])
    (c d : Char) (t : List Char) (hm : m.toList = c :: d :: t) (diff : c ≠ d)
    (safe : ∀ x ∈ xs, d ∉ x.toList) : (String.intercalate m xs).splitOn m = xs := by
  have hn : m.toList ≠ [] := by simp [hm]
  rw [String.splitOn,ite_eq_right (by simpa using hn)]
  refine pieces xs ne hn ?_ ?_ [] [] rfl
  · intro a ha b x y h ne pref
    have left := safe a ha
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
  · intro a ha h
    exact safe a ha (h.subset (by simp [hm]))

/-- A separator may repeat its first character when no piece has it. -/
theorem splitOn_intercalate_fresh (m : String) (xs : List String) (ne : xs ≠ [])
    (c : Char) (t : List Char) (hm : m.toList = c :: t)
    (safe : ∀ x ∈ xs, c ∉ x.toList) : (String.intercalate m xs).splitOn m = xs := by
  have hn : m.toList ≠ [] := by simp [hm]
  rw [String.splitOn,ite_eq_right (by simpa using hn)]
  refine pieces xs ne hn ?_ ?_ [] [] rfl
  · intro a ha b x y h ne pref
    rw [hm] at pref
    cases y with
    | nil => contradiction
    | cons e y =>
      exact safe a ha (h ▸ List.mem_append_right _ ((List.cons_prefix_cons.mp pref).1 ▸ List.Mem.head _))
  · intro a ha h
    exact safe a ha (h.subset (by simp [hm]))

private theorem accum (s m : String) (b i j : Pos.Raw) (r : List String) :
    r.reverse <+: s.splitOnAux m b i j r := by
  fun_induction String.splitOnAux
  · simp +zetaDelta
  · rename_i ih
    apply List.IsPrefix.trans _ ih; simp
  · assumption
  · assumption

theorem splitOn_first (a m b : String)
    (unbordered : ∃ d t, m.toList = d::t ∧ d ∉ t) (safe : ¬ m.toList <:+: a.toList) :
    ∃ rest, (a ++ m ++ b).splitOn m = a :: rest := by
  have hm : m.toList ≠ [] := by obtain ⟨_,_,e,_⟩ := unbordered; simp [e]
  have h := scan (s := a ++ m ++ b) (m := m) [] [] [] _ _ (by simp)
    hm (clear_of_unbordered b unbordered safe)
  simp only [List.nil_append, String.ofList_toList,List.append_nil] at h
  rw [String.splitOn,ite_eq_right (by simpa using hm)]
  change ∃ rest, String.splitOnAux _ _ (pos []) (pos []) _ _ = _
  rw [h]
  obtain ⟨rest,k⟩ := accum (a ++ m ++ b) m (pos (a.toList ++ m.toList)) (pos (a.toList ++ m.toList)) 0 [a]
  exact ⟨rest,k.symm⟩

private theorem earliest (mark xs : List Char) (h : mark <:+: xs) (ne : mark ≠ []) :
    ∃ a b, xs = a ++ (mark ++ b) ∧ ¬ mark <:+: a := by
  induction xs with
  | nil => exact False.elim (ne (by simpa using h))
  | cons c xs ih =>
    by_cases p : mark <+: c :: xs
    · obtain ⟨b,e⟩ := p
      exact ⟨[],b,e.symm,by simpa using ne⟩
    obtain ⟨a,b,e,no⟩ := ih ((List.infix_cons_iff.mp h).resolve_left p)
    refine ⟨c::a,b,by simp [e],fun bad => ?_⟩
    have hp := (List.infix_cons_iff.mp bad).resolve_right no
    apply p
    rw [e]
    exact List.prefix_append_of_prefix hp

private theorem factors (m s : String) (ne : m.toList ≠ []) :
    ∃ xs : List String, xs ≠ [] ∧ String.intercalate m xs = s ∧
      ∀ x ∈ xs, ¬ m.toList <:+: x.toList := by
  by_cases h : m.toList <:+: s.toList
  · obtain ⟨a,b,e,no⟩ := earliest _ _ h ne
    have lt : (String.ofList b).toList.length < s.toList.length := by
      have pos := List.length_pos_iff.mpr ne
      rw [e,List.length_append,List.length_append,String.toList_ofList]
      omega
    obtain ⟨xs,hxs,hcat,hno⟩ := factors m (String.ofList b) ne
    refine ⟨String.ofList a :: xs,by simp,?_,?_⟩
    · cases xs with
      | nil => contradiction
      | cons x xs =>
        rw [String.intercalate_cons_cons,hcat,← String.toList_inj,e]
        simp [List.append_assoc]
    · intro y hy
      cases List.mem_cons.mp hy with
      | inl he => simpa [he] using no
      | inr mem => exact hno y mem
  · exact ⟨[s],by simp,by simp,by simpa using h⟩
termination_by s.toList.length
decreasing_by exact lt

/-- Conversely every field really occurs in the original text and none
contains an unconsumed separator. This applies also to noncanonical input. -/
theorem splitOn_facts (m s : String) (unbordered : ∃ a t, m.toList = a::t ∧ a ∉ t) :
    String.intercalate m (s.splitOn m) = s ∧
    ∀ x ∈ s.splitOn m, ¬ m.toList <:+: x.toList := by
  have ne : m.toList ≠ [] := by obtain ⟨_,_,eq,_⟩ := unbordered; simp [eq]
  obtain ⟨xs,hxs,rfl,clean⟩ := factors m s ne
  rw [splitOn_intercalate m xs hxs unbordered clean]
  exact ⟨rfl,clean⟩

end VastitasOracle.FlowSplit
