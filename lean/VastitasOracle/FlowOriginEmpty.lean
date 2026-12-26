import VastitasOracle.FlowDataPrelude

set_option autoImplicit false
namespace VastitasOracle.FlowOriginBounds
open VastitasKernel LLVM ExactFlow Framing FlowData

private theorem separators (ls : List String) :
    ls.length ≤ (utf (String.intercalate "\n" ls)).length + 1 := by
  induction ls with
  | nil => exact Nat.zero_le _
  | cons a ls ih =>
    cases ls with
    | nil => exact Nat.succ_le_succ (Nat.zero_le _)
    | cons b bs =>
      rw [List.length_cons,String.intercalate_cons_cons,utf_append,utf_append,List.length_append,
        List.length_append,show (utf "\n").length = 1 from rfl]
      omega

theorem body_length (c : Code) : c.bodyLines.length ≤ c.print.length := by
  have n := separators (c.bodyLines.map Line.text)
  rw [List.length_map] at n
  change _ ≤ (c.header.print ++ body c).length
  simp only [body,utf_append,List.length_append,show (utf "\n").length = 1 from rfl]
  omega

/-- A live pool prints one line per diagonal table, even for an empty
table. The byte ceiling therefore bounds all referenced table numbers. -/
theorem diagonal_count (c : Code) (live : c.effects = false → c.diagonals = #[])
    (size : c.print.length ≤ ExactLibrary.maxBytes) : c.diagonals.size < 100000000 := by
  cases h : c.effects with
  | false => rw [live h]; decide
  | true =>
    have lines := Nat.le_trans (body_length c) size
    simp only [Code.bodyLines,Code.preludeLines,Code.storageLines,h,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,List.length_append,List.length_map,List.length_zipIdx,
      Array.length_toList,ExactLibrary.maxBytes] at lines
    omega

theorem empty_components (c : Code) (live : c.effects = false → c.diagonals = #[])
    (valid : c.valid = true) (ne : c.bodyLines = []) : Components c := by
  have bodyEq : body c = [10,10] := by rw [body,ne]; rfl
  simp only [Code.bodyLines,List.append_eq_nil_iff] at ne
  obtain ⟨⟨⟨pre,ts⟩,fs⟩,ms⟩ := ne
  have empty : c.functions.toList = [] := by
    cases h : c.functions.toList with
    | nil => rfl
    | cons f rest =>
      rw [h,functionsLines,List.append_eq_nil_iff] at fs
      have bad := fs.1
      simp only [functionLines,Id.run,bind,pure,List.cons_append] at bad
      contradiction
  have tabs : c.tables.toList = [] := by
    cases h : c.tables.toList with
    | nil => rfl
    | cons t rest =>
      rw [h,tablesLines,List.append_eq_nil_iff] at ts
      have bad := ts.1
      unfold tableLines at bad
      split at bad <;> simp at bad
  have entry : c.entry = none := by
    cases h : c.entry with
    | none => rfl
    | some i => simp [Code.mainLines,h] at ms
  have outputs : c.outputs = #[] := by
    simp only [Code.valid,Code.validFrame,entry,Bool.and_eq_true,Array.isEmpty_iff] at valid
    exact valid.1.1.1.1.2.1
  have diag : c.diagonals = #[] := live (by simp [Code.effects,empty])
  have primitives : c.primitives = #[] := by
    simp only [Code.preludeLines,List.append_eq_nil_iff,primitiveLines,List.map_eq_nil_iff] at pre
    have zero := congrArg List.length pre.1.2.1
    simp at zero
    exact zero
  have tableArr : c.tables = #[] := by simpa using tabs
  refine ⟨[10,10],[],"\n\n",[],?_,?_,?_,?_,?_⟩
  · rw [bodyEq]
    exact .data (by decide +kernel) (.data (by decide +kernel) .empty)
  · change Layout flowMark [10,10] [[10,10]]
    exact .data (by decide +kernel) (.data (by decide +kernel) .empty)
  · rw [empty]; exact .nil
  · rw [entry]; rfl
  · unfold Prelude
    have split : "\n\n".splitOn "\n" = ["","",""] := by
      have h := FlowSplit.splitOn_intercalate "\n" ["","",""] (by decide)
        ⟨'\n', [], rfl, by decide⟩ (by simp)
      simpa using h
    rw [outputs,diag,primitives,tableArr,split]
    have blank : Runs [[]] #[] #[] #[] #[] #[] #[] #[] #[] := Runs.blank (by decide)
    have run := blank.append (blank.append blank)
    exact ⟨run.outputs,run.calls,⟨_,run.tables,rfl⟩,run.diagonals⟩

end VastitasOracle.FlowOriginBounds
