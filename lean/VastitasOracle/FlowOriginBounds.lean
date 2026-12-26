import VastitasOracle.FlowPublication

set_option autoImplicit false

namespace VastitasOracle.FlowOriginBounds
open VastitasKernel LLVM LLVM.ExactFlow MidIR.StorageEffects Storage ResourceSource

theorem diagonal_bound {d : Diagonal} {dimension limit : Nat}
    (h : d.valid dimension limit = true) : d.entries.length ≤ 4096 := by
  simp only [Diagonal.valid, Bool.and_eq_true] at h
  have len := h.1
  split at len
  · rw [eq_of_beq len]
    decide
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at len
    exact len.2

/-- These two local definitions expose the private match tree of the
storage checker. The change of goal in call_bound checks definitional equality. -/
private def readView : List Nat → Option (Layout × List Nat)
  | _id :: offset :: rows :: columns :: leading :: transposed :: rest =>
    some (⟨offset, rows, columns, leading, transposed == 1⟩, rest)
  | _ => none

/-- Interpret the physical view shapes exactly as the native calls do. The
logical resource checker supplies the ownership and nominal metric evidence. -/
def validDiagonals (c : Call) : Bool := Id.run do
  if c.target.diagonalCount == 0 then return c.diagonals.isEmpty
  let tag :: args := c.arguments | return false
  let limit := if tag < 2 then 2^53 else 2^24
  let some (a, rest) := readView args | return false
  let some (b, rest) := readView rest | return false
  match c.target, c.diagonals with
  | .diagonalScale, [w] => return (!b.transposed && a.logicalColumns == 1 && b.columns == 1 &&
      a.logicalRows == b.rows && w.valid a.logicalRows limit)
  | .diagonalAdjoint, [source,target] => return (!b.transposed &&
      a.logicalRows == b.columns && a.logicalColumns == b.rows &&
      source.valid a.logicalColumns limit && target.valid a.logicalRows limit)
  | .diagonalPair, [w] =>
    let some (out, rest) := readView rest | return false
    let some (scratch, _) := readView rest | return false
    return (!out.transposed && !scratch.transposed && out.rows == 1 && out.columns == 1 &&
      a.logicalColumns == 1 && b.logicalColumns == 1 && scratch.columns == 1 &&
      a.logicalRows == scratch.rows && b.logicalRows == scratch.rows && w.valid scratch.rows limit)
  | _, _ => return false

theorem call_bound {c : Call} (h : c.valid = true) :
    ∀ d ∈ c.diagonals, d.entries.length ≤ 4096 := by
  simp only [Call.valid,Bool.and_eq_true] at h
  have ok : validDiagonals c = true := h.1.1.2
  unfold validDiagonals at ok
  dsimp only [Id.run,pure,bind] at ok
  split at ok
  · have no : c.diagonals = [] := by simpa using ok
    simp [no]
  repeat' first | contradiction | split at ok
  all_goals
    simp only [Bool.and_eq_true] at ok
    simp_all
    first | exact diagonal_bound ok.2 | exact ⟨diagonal_bound ok.1.2, diagonal_bound ok.2⟩

theorem site_bound {α : Type} {s : Site α} (h : s.valid = true) :
    ∀ d ∈ s.diagonals, d.entries.length ≤ 4096 := by
  simp only [Site.valid,Bool.and_eq_true,Option.any_eq_true] at h
  obtain ⟨c,call,ok⟩ := h.1.1.1.1
  simp only [Site.call,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at call
  obtain ⟨_,_,rfl⟩ := call
  exact call_bound ok

private abbrev Pool := Array (List UInt64) × Std.HashMap (List UInt64) Nat
private def Bounded (p : Pool) : Prop := ∀ ds ∈ p.1, ds.length ≤ 4096

private theorem array_bound {α : Type} {xs : Array α} {p : Pool} {f : Pool → α → Pool}
    (ok : Bounded p) (each : ∀ i : Fin xs.size, ∀ acc, Bounded acc → Bounded (f acc xs[i])) :
    Bounded (xs.foldl f p) :=
  Array.foldl_induction (fun _ => Bounded) ok each

private theorem list_bound {α : Type} {xs : List α} {p : Pool} {f : Pool → α → Pool}
    (ok : Bounded p) (each : ∀ x ∈ xs, ∀ acc, Bounded acc → Bounded (f acc x)) :
    Bounded (xs.foldl f p) := by
  induction xs generalizing p with
  | nil => exact ok
  | cons x xs ih =>
    exact ih (each x (by simp) p ok) (fun x hx => each x (List.mem_cons_of_mem _ hx))

private theorem original_bound {α β : Type} {s : Site α} {s' : Site β} {slot : α → Option β}
    (h : s.mapM slot = some s') (ok : s'.valid = true) :
    ∀ d ∈ s.diagonals, d.entries.length ≤ 4096 := by
  simp only [Site.mapM, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨_,_,rfl⟩ := h
  have bound := site_bound ok
  exact bound

/-- Every coefficient table inserted by the execution-module traversal fits
the reader's per-table bound. This proof uses no parser or publication witness. -/
theorem translate_diagonal_limit {m : MidIR.Module .execution} {header outputs names} {c : Code}
    (h : translate m header outputs names = some c) :
    ∀ ds ∈ c.diagonals, ds.length ≤ 4096 := by
  have src : c.diagonals = (diagonalTables m).1 := by
    simp only [translate, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := h
    exact congrArg Code.diagonals h.symm
  obtain ⟨_,_,valid,mapped⟩ := FlowRefinement.translate_module h
  rw [src]
  change Bounded (diagonalTables m)
  unfold diagonalTables
  apply array_bound (by simp [Bounded])
  intro i pool ih
  apply array_bound ih
  intro j acc keep
  obtain ⟨fn,hit,translated⟩ := Support.mapM_some_getElem? (Support.array_list_mapM mapped)
    (show m.functions.toList[i.val]? = some m.functions[i] from by simp)
  obtain ⟨_,_,_,_,blocks⟩ := FlowRefinement.translate_function translated
  obtain ⟨blk,found,lowered⟩ := blocks j.val _ (Array.getElem?_eq_getElem j.isLt)
  obtain ⟨_,_,_,_,_,exit⟩ := FlowRefinement.translate_block lowered
  have ok := valid fn (List.mem_of_getElem? hit)
  simp only [Func.validData, List.all_eq_true, Bool.and_eq_true] at ok
  have site := (ok blk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? found))).2
  rw [src] at site
  dsimp only at exit ⊢
  generalize m.functions[i].blocks[j].term = term at exit ⊢
  generalize blk.exit = out at exit site
  cases exit with
  | invoke lowered resolved =>
    simp only [Table.for, Table.of] at resolved
    simp only [resolved,Option.any_some,Bool.and_eq_true] at site
    apply list_bound keep
    intro d hd pool ranges
    obtain ⟨tables,ids⟩ := pool
    dsimp only
    split
    · exact ranges
    · intro ds mem
      cases Array.mem_push.mp mem with
      | inl prev => exact ranges _ prev
      | inr e => rw [e]; exact original_bound lowered site.1 d hd
  | _ => exact keep

theorem artifact_diagonal_limit {json main} {req : Wire.CheckedInput json main}
    {header : TargetHeader} (a : Artifact req header) :
    ∀ ds ∈ a.model.diagonals, ds.length ≤ 4096 := translate_diagonal_limit a.lowered

end VastitasOracle.FlowOriginBounds
