import VastitasKernel.ManifestBindings
import Std.Data.TreeMap.Lemmas

set_option autoImplicit false

/-! Follow one package path through the public file index. Later occurrences
replace earlier ones. An unmatched path has no index. -/
namespace VastitasOracle.ManifestIndex
open VastitasKernel PhysicalSources ManifestBindings

theorem fromPath (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  simp [String.fromUTF8?, String.toUTF8_eq_toByteArray, s.isValidUTF8, String.fromUTF8]

private abbrev Index := Std.TreeMap String Nat
private abbrev IndexRange := Std.Legacy.Range
private def each (f : File) (s : Index × IndexRange) : Id (ForInStep (Index × IndexRange)) :=
  match Std.Stream.next? s.2 with
  | none => pure (.done (s.1, s.2))
  | some (i, tail) =>
    match String.fromUTF8? f.path with
    | some k => pure (.yield (s.1.insert k i, tail))
    | none => pure (.yield (s.1, tail))

private def visit (key : String) (s : Option Nat × Nat) (file : File) : Option Nat × Nat :=
  (if String.fromUTF8? file.path = some key then some s.2 else s.1, s.2 + 1)

private theorem loop (key : String) (fs : List File) (idx : Index) (i stop : Nat)
    (enough : i + fs.length ≤ stop) :
    ((forIn fs (idx, [i:stop]) each).run.1)[key]? =
      (fs.foldl (visit key) (idx[key]?, i)).1 := by
  induction fs generalizing i idx with
  | nil => rfl
  | cons f fs ih =>
    have lt : i < stop := by simp at enough; omega
    have rem : i + 1 + fs.length ≤ stop := by simp at enough; omega
    simp only [List.forIn_cons, List.foldl_cons]
    have next : Std.Stream.next? ([i:stop] : IndexRange) = some (i, [i + 1:stop]) := by
      simp [Std.Stream.next?, lt]
    cases path : String.fromUTF8? f.path with
    | none =>
      simpa [each, next, path, visit, pure, bind, Id.run] using ih idx (i + 1) rem
    | some label =>
      by_cases same : label = key
      · subst label
        simpa [each, next, path, visit, pure, bind, Id.run, Std.TreeMap.getElem?_insert] using
          ih (idx.insert key i) (i + 1) rem
      · simpa [each, next, path, visit, pure, bind, Id.run, Std.TreeMap.getElem?_insert,
          Std.LawfulEqCmp.compare_eq_iff_eq, same] using ih (idx.insert label i) (i + 1) rem

/-- The most recent row for this owner, and the next row number. -/
def selected (fs : Array File) (owner : String) : Option Nat × Nat :=
  fs.foldl (visit owner) (none, 0)

theorem atOwner (layout : Layout) (owner : String) :
    (physicalFileIndex layout).get? owner = (selected layout.files owner).1 := by
  rcases layout with ⟨⟨fs⟩, entry⟩
  change (physicalFileIndex ⟨fs.toArray, entry⟩).get? owner = _
  unfold physicalFileIndex
  dsimp only
  rw [List.forIn_toArray]
  apply Eq.trans (b := ((forIn fs ((∅ : Index), [0:fs.length]) each).run.1)[owner]?)
  · apply congrArg (fun s : Index × IndexRange => s.1.get? owner)
    apply congrArg (fun f => (forIn fs ((∅ : Index), [0:fs.length]) f : Id (Index × IndexRange)).run)
    funext file state
    unfold each
    cases h : Std.Stream.next? state.2 with
    | none => rfl
    | some item => cases item; cases String.fromUTF8? file.path <;> rfl
  · simpa [selected] using loop owner fs ∅ 0 fs.length (by simp)

theorem pushOwner {fs : Array File} {f : File} {owner : String} {old : Option Nat} {n : Nat}
    (before : selected fs owner = (old, n)) (path : f.path = owner.toUTF8) :
    selected (fs.push f) owner = (some n, n + 1) := by
  simp only [selected, Array.foldl_push]
  change visit owner (selected fs owner) f = _
  rw [before]
  unfold visit
  rw [path, fromPath]
  simp

theorem pushOther {fs : Array File} {f : File} {owner : String} {old : Option Nat} {n : Nat}
    (before : selected fs owner = (old, n)) (different : String.fromUTF8? f.path ≠ some owner) :
    selected (fs.push f) owner = (old, n + 1) := by
  simp only [selected, Array.foldl_push]
  change visit owner (selected fs owner) f = _
  simp [before, visit, different]

theorem foundText {layout : Layout} {owner : String} {n size : Nat} {file : File}
    (found : selected layout.files owner = (some n, size))
    (row : layout.files[n]? = some file) (path : file.path = owner.toUTF8) :
    (manifestFile? layout (physicalFileIndex layout) owner).map (·.text) = some file.text := by
  unfold manifestFile?
  rw [atOwner, found]
  simp only [Option.bind_some, bind, row]
  rw [path]
  simp [guard, pure]

/-- Every manifest selected by the proposed index either occurs at the indicated row
of the prefix, or its path has not occurred in the prefix. -/
def Covers (fs : Array File) (index : String → Option Nat) : Prop :=
  ∀ owner row, index owner = some row →
    selected fs owner = (some row, fs.size) ∨
    (selected fs owner = (none, fs.size) ∧ ∀ file ∈ fs, String.fromUTF8? file.path ≠ some owner)

theorem coversEmpty (index : String → Option Nat) : Covers #[] index := by
  intro owner row found
  exact Or.inr ⟨rfl, by simp⟩

/-- One lookup of the physical path checks this row for all package owners. -/
theorem coversPush {fs : Array File} {file : File} {index : String → Option Nat}
    (before : Covers fs index)
    (atRow : (String.fromUTF8? file.path).bind index = none ∨
      (String.fromUTF8? file.path).bind index = some fs.size) : Covers (fs.push file) index := by
  intro owner row indexed
  have step : selected (fs.push file) owner = visit owner (selected fs owner) file := by
    simp [selected]
  rw [step, Array.size_push]
  by_cases same : String.fromUTF8? file.path = some owner
  · simp only [same, Option.bind_some, indexed, reduceCtorEq, Option.some.injEq, false_or] at atRow
    rcases before owner row indexed with found | ⟨found, _⟩ <;>
      exact Or.inl (by simp [visit, found, same, atRow])
  · rcases before owner row indexed with found | ⟨missing, absent⟩
    · exact Or.inl (by simp [visit, same, found])
    · refine Or.inr ⟨by simp [visit, same, missing], ?_⟩
      intro f member
      rcases Array.mem_push.mp member with old | rfl
      · exact absent f old
      · exact same

theorem coveredText {layout : Layout} {index : String → Option Nat} {owner : String}
    {n : Nat} {file : File} (rows : Covers layout.files index) (indexed : index owner = some n)
    (row : layout.files[n]? = some file) (path : file.path = owner.toUTF8) :
    (manifestFile? layout (physicalFileIndex layout) owner).map (·.text) = some file.text := by
  rcases rows owner n indexed with found | ⟨_, absent⟩
  · exact foundText found row path
  · exact False.elim (absent file (Array.mem_of_getElem? row) (path ▸ fromPath owner))

end VastitasOracle.ManifestIndex
