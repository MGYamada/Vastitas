import Std
set_option autoImplicit false
namespace VastitasOracle.FlowReplace
open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model
open ForwardStringSearcher

private def rest (m : String) (xs : List String) :=
  match xs with
  | [] => ""
  | _ :: _ => m ++ String.intercalate m xs

private theorem join (x m : String) (xs : List String) :
    String.intercalate m (x::xs) = x ++ rest m xs := by
  cases xs <;> simp [rest,String.intercalate_cons_cons,String.append_assoc]

private def add {s : Slice} (r acc : String) : SearchStep s → String
  | .matched .. => acc ++ r
  | .rejected i j => acc ++ (s.slice! i j).copy

private theorem model {m : String} {c : Char} {tail : List Char}
    (hm : m.toList = c::tail) (r : String)
    {s : Slice} {start : s.Pos} {ls : List (SearchStep s)}
    (h : IsValidSearchFrom m start ls)
    (xs : List String) (x pre acc : String) (hx : c ∉ x.toList)
    (safe : ∀ y ∈ xs, c ∉ y.toList)
    (split : start.Splits pre (x ++ rest m xs)) :
    ls.foldl (add r) acc = acc ++ (x ++ rest r xs) := by
  have hn : m ≠ "" := by intro eq; simp [eq] at hm
  induction h generalizing xs x pre acc with
  | endPos =>
    have e := (Slice.splits_endPos_iff.mp split).2
    cases xs <;> simp_all [rest]
  | matched h _ ih =>
    obtain ⟨a,b,h₁,h₂⟩ := isLongestMatchAt_iff_splits.mp h
    have head := split.eq_right h₁
    have empty : x = "" := by
      rw [← String.toList_inj] at head
      simp only [String.toList_append,hm,List.cons_append] at head
      cases he : x.toList with
      | nil => simpa using he
      | cons d ds => rw [he,List.cons_append] at head; exact False.elim (hx (by simp [he,(List.cons.inj head).1]))
    subst x
    rw [String.empty_append] at head
    cases xs with
    | nil => simp [rest,hn] at head
    | cons y ys =>
      rw [rest,join] at head
      cases (String.append_right_inj _).mp head
      rw [List.foldl_cons,add,ih ys y _ _ (safe _ (.head ..)) (fun z hz => safe _ (.tail _ hz)) h₂]
      simp only [rest,join,String.empty_append,String.append_assoc]
  | @mismatched ls i j lt reject _ ih =>
    let mid := Slice.Pos.ofEqAppend (show s.copy = (pre ++ x) ++ rest m xs by rw [split.eq_append,String.append_assoc])
    have atMid : mid.Splits (pre ++ x) (rest m xs) := Slice.Pos.splits_ofEqAppend _
    have lo : i ≤ mid := (split.le_iff_exists_eq_append atMid).mpr ⟨x,rfl,rfl⟩
    have hi : j ≤ mid := by
      apply Std.not_lt.mp
      intro bad
      cases xs with
      | nil => have := (Slice.Pos.splits_empty_right_iff.mp atMid).1; simp [this] at bad
      | cons y ys => exact reject mid lo bad (matchesAt_iff_splits.mpr ⟨_,_,atMid⟩)
    obtain ⟨piece,ep,eq⟩ := (split.le_iff_exists_eq_append j.splits).mp (Std.le_of_lt lt)
    obtain ⟨rem,_,er⟩ := (j.splits.le_iff_exists_eq_append atMid).mp hi
    have e : x = piece ++ rem := by
      rw [er,←String.append_assoc] at eq
      exact (String.append_left_inj _).mp eq
    have newSplit : j.Splits (pre ++ piece) (rem ++ rest m xs) := by rw [← ep,← er]; exact j.splits
    have cut : (s.slice! i j).copy = piece := by
      rw [Slice.slice!,dite_eq_left (Std.le_of_lt lt)]
      exact (Slice.copy_slice_eq_iff_splits.mpr ⟨pre,_,by rw [← eq]; exact split,by rw [← ep]; exact j.splits⟩).choose_spec
    have clean : c ∉ rem.toList := fun hc => hx (by simp [e,hc])
    rw [List.foldl_cons,add,cut,ih xs rem _ _ clean safe newSplit,e]
    simp [String.append_assoc]

theorem replace (m r : String) (c : Char) (tail : List Char) (hm : m.toList = c :: tail)
    (xs : List String) (hne : xs ≠ []) (safe : ∀ x ∈ xs, c ∉ x.toList) :
    (String.intercalate m xs).replace m r = String.intercalate r xs := by
  have hn : m ≠ "" := by intro eq; simp [eq] at hm
  letI := lawfulToForwardSearcherModel hn
  cases xs with
  | nil => contradiction
  | cons x xs =>
    let s := (String.intercalate m (x :: xs)).toSlice
    have h := model hm r ((lawfulToForwardSearcherModel hn).isValidSearchFrom_toList s)
      xs x "" "" (safe _ (.head ..)) (fun y hy => safe _ (.tail _ hy)) (by simp [s,join])
    rw [String.replace,Slice.replace,← Std.Iter.foldl_toList]
    rw [String.empty_append,← join] at h
    refine Eq.trans (congrArg (fun f => List.foldl f "" (ToForwardSearcher.toSearcher m s).toList) ?_) h
    funext a step
    cases step <;> simp [add,s]
    exact String.copy_toSlice
end VastitasOracle.FlowReplace
