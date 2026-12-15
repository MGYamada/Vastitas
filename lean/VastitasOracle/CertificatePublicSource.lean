import VastitasKernel.ResourceProtocol
import VastitasOracle.ManifestIndex
import VastitasOracle.ScanSegments
import VastitasOracle.ScanRequests

set_option autoImplicit false

namespace VastitasOracle.CertificatePublicSource
open VastitasKernel

/-- The two words that can trigger the exact-header and realization scan. -/
def clear (chars : List Char) : Bool :=
  !(("resource".toList.isInfixOf_internal chars) || ("indexed".toList.isInfixOf_internal chars))

private theorem clear_iff (xs : List Char) : clear xs = true ↔
    (¬ "resource".toList <:+: xs) ∧ (¬ "indexed".toList <:+: xs) := by
  simp [clear, ← List.isInfixOf_internal_iff_isInfix]

/-- Eight characters on either side suffice to check either word across a join.
The trailing characters are stored in reverse order. -/
structure Checked (s : String) (first lastRev : List Char) : Prop where
  firstChars : s.toList.take 8 = first
  lastChars : s.toList.reverse.take 8 = lastRev
  scanned : clear s.toList = true

theorem leaf {s : String} {chars : List Char} (spelling : s = String.ofList chars)
    (scanned : clear chars = true) : Checked s (chars.take 8) (chars.reverse.take 8) := by
  subst s
  exact ⟨by simp, by simp, by simpa using scanned⟩

private theorem clipped (xs ys : List Char) (k : Nat) :
    (xs ++ ys).take k = (xs.take k ++ ys.take k).take k := by
  simp only [List.take_append, List.take_take, List.length_take, Nat.min_self]
  congr 2
  omega

private theorem absent_join {word xs ys : List Char} (short : word.length ≤ 8)
    (left : ¬ word <:+: xs) (right : ¬ word <:+: ys)
    (boundary : ¬ word <:+: (xs.reverse.take 8).reverse ++ ys.take 8) : ¬ word <:+: xs ++ ys := by
  intro h
  obtain hl | hr | ⟨a, b, eqn, ha, hb⟩ := List.infix_append_iff.mp h
  · exact left hl
  · exact right hr
  · apply boundary
    apply List.infix_append_iff.mpr
    refine Or.inr (Or.inr ⟨a, b, eqn, ?_, ?_⟩)
    · apply List.reverse_prefix.mp
      rw [List.reverse_reverse, List.prefix_take_iff]
      refine ⟨List.reverse_prefix.mpr ha, ?_⟩
      simp only [eqn, List.length_append] at short
      simp only [List.length_reverse]
      omega
    · apply List.prefix_take_iff.mpr
      refine ⟨hb, ?_⟩
      simp only [eqn, List.length_append] at short
      omega

theorem append {a b : String} {af al bf bl : List Char} (left : Checked a af al)
    (right : Checked b bf bl) (boundary : clear (al.reverse ++ bf) = true) :
    Checked (a ++ b) ((af ++ bf).take 8) ((bl ++ al).take 8) := by
  obtain ⟨fa, la, ca⟩ := left
  obtain ⟨fb, lb, cb⟩ := right
  subst af; subst al; subst bf; subst bl
  refine ⟨?_, ?_, ?_⟩
  · rw [String.toList_append, clipped]
  · rw [String.toList_append, List.reverse_append, clipped]
  · rw [String.toList_append]
    obtain ⟨ar, ai⟩ := (clear_iff _).mp ca
    obtain ⟨br, bi⟩ := (clear_iff _).mp cb
    obtain ⟨cr, ci⟩ := (clear_iff _).mp boundary
    exact (clear_iff _).mpr ⟨absent_join (by decide) ar br cr, absent_join (by decide) ai bi ci⟩

theorem noExactHeaders {s : String} {first lastRev : List Char} (h : Checked s first lastRev) :
    AssemblyText.mayHaveExactHeaders s = false := by
  obtain ⟨r, i⟩ := (clear_iff _).mp h.scanned
  simp [AssemblyText.mayHaveExactHeaders, String.contains_string_eq_false_iff.mpr r,
    String.contains_string_eq_false_iff.mpr i]

/-- Physical manifests are skipped by the exact declaration scanner. -/
def namedManifests (p : ResourceSource.Program) : Std.TreeSet String :=
  if p.root == flatPackageId.source then {} else .ofList (p.packages.map (·.id.source))

/-- A file has no trigger, has a path selected as a manifest by this program,
or passes the scan of a request without exact declarations or realizations. -/
def CanSkip (p : ResourceSource.Program) (f : PhysicalSources.File) : Prop :=
  AssemblyText.mayHaveExactHeaders f.text = false ∨
    (String.fromUTF8? f.path).any (namedManifests p).contains = true ∨
    (AssemblyText.checkExactHeaders f.text f.offset "" [] {}).toBool = true

theorem manifestCanSkip {p : ResourceSource.Program} {pkg : ResourceSource.Package}
    {f : PhysicalSources.File} {n : Nat} (disk : (p.root == flatPackageId.source) = false)
    (row : p.packages[n]? = some pkg) (path : f.path = pkg.id.source.toUTF8) : CanSkip p f := by
  refine Or.inr (Or.inl ?_)
  rw [path, ManifestIndex.fromPath]
  change (namedManifests p).contains pkg.id.source = true
  simp only [namedManifests, disk, Bool.false_eq_true, ↓reduceIte, Std.TreeSet.contains_ofList]
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨pkg, List.mem_of_getElem? row, rfl⟩)

/-- A file with a trigger whose scan the kernel checks in segments: `ends`
chains the checked segments from the initial state, and the fuel of the public
scan covers their steps. -/
theorem segmentedCanSkip {p : ResourceSource.Program} {path : ByteArray} {offset : Nat} {text : String}
    {input : ManifestMetadata.Reader} {n : Nat} (reader : ManifestMetadata.Reader.ofString text = input)
    (ends : ScanSegments.Ends ⟨input, offset⟩ n .initial) (bound : n ≤ input.utf8ByteSize + 1) :
    CanSkip p ⟨path, offset, text⟩ := by
  refine Or.inr (Or.inr ?_)
  unfold AssemblyText.checkExactHeaders SourceText.File.ofText AssemblyText.checkExactHeadersIn
  rw [reader]
  obtain ⟨r, ended⟩ := ends _ bound #[]
  exact (congrArg Except.toBool ended).trans rfl

private theorem scannedFiles (p : ResourceSource.Program) (fs : List PhysicalSources.File) (i : Nat)
    (quiet : ∀ f ∈ fs, CanSkip p f) :
    ExactModelSource.scanFiles ⟨fs.toArray,i⟩ p AssemblyText.mayHaveExactHeaders {} = .ok {} := by
  simp only [ExactModelSource.scanFiles, AssemblyText.SourceChecks.isEmpty, AssemblyText.OffsetTable.isEmpty_empty]
  dsimp
  simp only [Bool.false_and, Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [List.forIn_toArray]
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have tail := fun x (hx : x ∈ fs) => quiet x (List.mem_cons_of_mem _ hx)
    rcases quiet f (List.mem_cons_self ..) with h | h | h
    · simpa [List.forIn_cons, h, apply_ite, bind, pure, Except.bind, Except.pure] using ih tail
    · unfold namedManifests at h
      simp only [List.forIn_cons]
      simp only [h, ↓reduceIte, pure_bind]
      exact ih tail
    · obtain ⟨r, hr⟩ : ∃ r, AssemblyText.checkExactHeaders f.text f.offset "" [] {} = .ok r := by
        revert h
        cases AssemblyText.checkExactHeaders f.text f.offset "" [] {} with
        | error => simp [Except.toBool]
        | ok r => exact fun _ => ⟨r, rfl⟩
      simpa [List.forIn_cons, hr, apply_ite, bind, pure, Except.bind, Except.pure] using ih tail

theorem sourceLayout {p : ResourceSource.Program} {layout : PhysicalSources.Layout}
    (quiet : ∀ f ∈ layout.files, CanSkip p f) :
    ExactModelSource.scanFiles layout p AssemblyText.mayHaveExactHeaders {} = .ok {} := by
  cases layout with
  | mk files entry =>
    simpa using scannedFiles p files.toList entry (fun f hf => quiet f (by simpa using hf))

/-- Extend file coverage by the row used in the physical layout proof. -/
theorem quietPush {fs : Array PhysicalSources.File} {file : PhysicalSources.File}
    (before : ∀ f ∈ fs, AssemblyText.mayHaveExactHeaders f.text = false)
    (last : AssemblyText.mayHaveExactHeaders file.text = false) :
    ∀ f ∈ fs.push file, AssemblyText.mayHaveExactHeaders f.text = false := by
  intro f member
  rcases Array.mem_push.mp member with contained | rfl
  · exact before f contained
  · exact last

theorem flatLayout {p : ResourceSource.Program} {layout : PhysicalSources.Layout}
    (flat : (p.root == flatPackageId.source) = true)
    (quiet : ∀ f ∈ layout.files, AssemblyText.mayHaveExactHeaders f.text = false) :
    ExactModelSource.scanFiles layout p AssemblyText.mayHaveExactHeaders {} = .ok {} := by
  apply sourceLayout
  intro file member
  simp only [CanSkip, namedManifests, flat, ↓reduceIte]
  exact Or.inl (quiet file member)

theorem sourcePush {p : ResourceSource.Program} {fs : Array PhysicalSources.File} {file : PhysicalSources.File}
    (before : ∀ f ∈ fs, CanSkip p f) (last : CanSkip p file) : ∀ f ∈ fs.push file, CanSkip p f := by
  intro f member
  rcases Array.mem_push.mp member with contained | rfl
  · exact before f contained
  · exact last

/-- The public physical-source scan for a single flat file whose text contains neither trigger. -/
theorem singleFlat {p : ResourceSource.Program} {file : PhysicalSources.File}
    (flat : (p.root == flatPackageId.source) = true)
    (quiet : AssemblyText.mayHaveExactHeaders file.text = false) :
    ExactModelSource.scanFiles ⟨#[file], 0⟩ p AssemblyText.mayHaveExactHeaders {} = .ok {} := by
  cases spelling : String.fromUTF8? file.path <;>
    simp [ExactModelSource.scanFiles, flat, AssemblyText.SourceChecks.isEmpty, spelling, quiet,
      pure, Except.pure] <;> rfl

/-- The public physical-source scan for a single file that `CanSkip` admits,
such as a flat file whose text the kernel scans. -/
theorem singleSkip {p : ResourceSource.Program} {file : PhysicalSources.File} {entry : Nat}
    (skip : CanSkip p file) :
    ExactModelSource.scanFiles ⟨#[file], entry⟩ p AssemblyText.mayHaveExactHeaders {} = .ok {} := by
  apply sourceLayout
  intro f member
  rw [Array.mem_singleton.mp member]
  exact skip

open Lean ResourceSource in
/-- The sole package uses its physical manifest row and the public TOML reader. -/
theorem singleManifest {layout : PhysicalSources.Layout} {p : Program} {pkg : Package} {text : String}
    (packages : p.packages = [pkg])
    (found : (Wire.manifestFile? layout (Wire.physicalFileIndex layout) pkg.id.source).map
      (·.text) = some text)
    (parsed : ManifestMetadata.read? text = some ⟨pkg.id.name, pkg.id.version, currentEdition⟩) :
    Wire.mismatchedManifest? layout p = none := by
  unfold Wire.mismatchedManifest?
  split
  · rfl
  · rw [packages]
    cases h : Wire.manifestFile? layout (Wire.physicalFileIndex layout) pkg.id.source with
    | none => simp [h] at found
    | some file =>
      have eqn : file.text = text := by simpa [h] using found
      simp [List.find?, h, eqn, parsed]

open Lean ResourceSource in
/-- The public package header agrees with its indexed physical manifest. -/
def MetadataMatches (layout : PhysicalSources.Layout) (pkg : Package) : Prop :=
  ((Wire.manifestFile? layout (Wire.physicalFileIndex layout) pkg.id.source).bind
    fun file => ManifestMetadata.read? file.text) = some ⟨pkg.id.name, pkg.id.version, currentEdition⟩

open Lean ResourceSource in
theorem metadataOfRead {layout : PhysicalSources.Layout} {pkg : Package} {text : String}
    (found : (Wire.manifestFile? layout (Wire.physicalFileIndex layout) pkg.id.source).map
      (·.text) = some text)
    (parsed : ManifestMetadata.read? text = some ⟨pkg.id.name, pkg.id.version, currentEdition⟩) :
    MetadataMatches layout pkg := by
  unfold MetadataMatches
  cases h : Wire.manifestFile? layout (Wire.physicalFileIndex layout) pkg.id.source with
  | none => simp [h] at found
  | some file =>
    have eqn : file.text = text := by simpa [h] using found
    simpa [eqn] using parsed

open Lean ResourceSource in
theorem allManifests {layout : PhysicalSources.Layout} {p : Program}
    (checked : ∀ pkg ∈ p.packages, MetadataMatches layout pkg) : Wire.mismatchedManifest? layout p = none := by
  unfold Wire.mismatchedManifest?
  split
  · rfl
  · apply List.find?_eq_none.mpr
    intro pkg member
    simp [show _ = _ from checked pkg member]

open Lean ResourceSource in
/-- Replaying the header, identities, operators, physical manifest metadata and exact-source checks
yields the result of the public protocol decoder on the same request. -/
theorem program_of_sources {j : Json} {raw : Program} {layout : PhysicalSources.Layout}
    (fields : Wire.decodeFields j = .ok raw)
    (ids : (Wire.reservedIdentities raw.root raw.packages).isOk = true)
    (ops : (Wire.operatorNames raw).isOk = true)
    (physical : PhysicalSources.layout j = .ok layout)
    (manifests : Wire.mismatchedManifest? layout raw = none)
    (geometry : ExactModelSource.check layout raw = .ok ()) : (Wire.program j).isOk = true := by
  cases hi : Wire.reservedIdentities raw.root raw.packages with
  | error e => simp [hi, Except.isOk, Except.toBool] at ids
  | ok _ =>
    cases hn : Wire.operatorNames raw with
    | error e => simp [hn, Except.isOk, Except.toBool] at ops
    | ok names =>
      let p := {raw with operatorValues := names}
      have checkedMetadata : Wire.mismatchedManifest? layout p = none := manifests
      have model : ExactModelSource.check layout p = .ok () := geometry
      have h : Wire.sourceCandidate j = .ok p := by
        simp [Wire.sourceCandidate, fields, hi, hn, p, bind, Except.bind, pure, Except.pure]
      simp [Wire.program, h, Wire.exactSources, physical, checkedMetadata, model, bind, Except.bind, pure, Except.pure,
        Except.isOk, Except.toBool]

end VastitasOracle.CertificatePublicSource
