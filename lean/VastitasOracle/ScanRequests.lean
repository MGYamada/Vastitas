import VastitasKernel.ExactModelSource
import VastitasOracle.ScanSegments

set_option autoImplicit false

/-! # The exact-declaration scan of a request

`ExactModelSource.check` collects the exact declarations and realization
statements of a program (`ExactModelSource.request`) and scans every physical
file for them. The scan erases each one it finds, and the check requires
both tables to be empty afterwards. `ScanSegments` covers the empty request,
which only the files with a trigger need. This module covers a request without
edit declarations: a step of its scan changes only the two tables
(`scanStep_plain`). -/

namespace VastitasOracle.ScanRequests
open VastitasKernel VastitasKernel.SourceText VastitasKernel.AssemblyText

private theorem bind_ok {ε α β : Type} {x : Except ε α} {k : α → Except ε β} {r : β}
    (h : (x >>= k) = .ok r) : ∃ a, x = .ok a ∧ k a = .ok r := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem throw_ok {ε α : Type} {e : ε} {a : α} (h : (throw e : Except ε α) = .ok a) : False := by
  cases h

private theorem pure_ok {ε α : Type} {a b : α} (h : (pure a : Except ε α) = .ok b) : a = b := by
  cases h; rfl

/-- `a` and `b` are the same request apart from their exact headers and
realization calls. -/
def Agree (a b : SourceChecks) : Prop :=
  {a with headers := .empty, calls := .empty} = {b with headers := .empty, calls := .empty}

theorem Agree.refl (a : SourceChecks) : Agree a a := rfl

theorem Agree.trans {a b c : SourceChecks} (ab : Agree a b) (bc : Agree b c) : Agree a c := Eq.trans ab bc

theorem Agree.edits {a b : SourceChecks} (h : Agree a b) : a.edits = b.edits := congrArg (·.edits) h

theorem agree_calls (a : SourceChecks) (calls : OffsetTable RealizationCall) : Agree {a with calls} a := rfl

theorem agree_headers (a : SourceChecks) (headers : OffsetTable ExactHeader) : Agree {a with headers} a := rfl

/-- A request that agrees with `b` is `b` with its own tables. -/
theorem Agree.eq {a b : SourceChecks} (h : Agree a b) : a = {b with headers := a.headers, calls := a.calls} := by
  cases a; cases b; cases h; rfl

/-- A resource function of a request without edit declarations changes only its
realization calls. -/
theorem resourceBlock_plain {f : File} {owner : ResourceOwner} :
    ∀ (fuel : Nat) {c : Cursor} {branches : List ResourceBranch} {index : Nat} {checks : SourceChecks}
      {t : Token} {n : Nat} {out : SourceChecks}, checks.edits = none →
      resourceBlock f owner fuel c branches index checks = .ok (t, n, out) → Agree out checks
  | 0, _, _, _, _, _, _, _, _, h => by simp [resourceBlock] at h
  | fuel + 1, c, branches, index, checks, t, n, out, plain, h => by
    have ih : ∀ {c branches index checks t n out}, checks.edits = none →
        resourceBlock f owner fuel c branches index checks = .ok (t, n, out) → Agree out checks :=
      fun p h => resourceBlock_plain fuel p h
    rw [resourceBlock] at h
    obtain ⟨head, _, h⟩ := bind_ok h
    split at h
    all_goals try simp only [plain, Option.isSome_none, Option.isNone_none, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte] at h
    · exact (throw_ok h).elim
    · cases pure_ok h; exact Agree.refl _
    · split at h
      · repeat obtain ⟨_, _, h⟩ := bind_ok h
        cases pure_ok h; exact Agree.refl _
      · obtain ⟨_, h', _⟩ := bind_ok h
        exact (throw_ok h').elim
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok h
          obtain ⟨_, _, h⟩ := bind_ok h
          obtain ⟨⟨_, _, yes⟩, inner, h⟩ := bind_ok h
          have ay : Agree yes checks := ih plain inner
          obtain ⟨_, _, h⟩ := bind_ok h
          obtain ⟨_, _, h⟩ := bind_ok h
          obtain ⟨_, _, h⟩ := bind_ok h
          obtain ⟨⟨_, _, no⟩, inner', h⟩ := bind_ok h
          have an : Agree no yes := ih (ay.edits.trans plain) inner'
          have pn : no.edits = none := an.edits.trans (ay.edits.trans plain)
          simp only [pn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
          exact (ih pn h).trans (an.trans ay)
        · exact (throw_ok h).elim
      · obtain ⟨_, h, _⟩ := bind_ok h
        exact (throw_ok h).elim
    · obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      exact ih plain h
    · obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      exact ih plain h
    · obtain ⟨_, _, h⟩ := bind_ok h
      split at h
      · split at h
        · split at h
          · repeat obtain ⟨_, _, h⟩ := bind_ok h
            split at h
            · exact (ih rfl h).trans (by simp [Agree, plain])
            · obtain ⟨_, h, _⟩ := bind_ok h
              exact (throw_ok h).elim
          · obtain ⟨_, h, _⟩ := bind_ok h
            exact (throw_ok h).elim
        · obtain ⟨_, h, _⟩ := bind_ok h
          exact (throw_ok h).elim
      · obtain ⟨_, _, h⟩ := bind_ok h
        simp only [pure_bind, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        all_goals first
          | exact ih plain h
          | (rename_i e _; rw [plain] at e; cases e)

/-- A step of the scan of a request without edit declarations changes only its
exact headers and realization calls. -/
theorem scanStep_plain {f : File} {pkg : String} {s next : ScanState} {pushed : Option (List String)}
    (plain : s.checks.edits = none) (h : scanStep f pkg s = .ok (.inl (next, pushed))) :
    Agree next.checks s.checks := by
  obtain ⟨c, scope, reversedPath, checks⟩ := s
  dsimp only at plain ⊢
  rw [scanStep] at h
  simp only [plain, Option.isSome_none, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, pure_bind] at h
  repeat' (first
    | exact (throw_ok h).elim
    | (cases pure_ok h; done)
    | (cases pure_ok h; first | exact Agree.refl _ | simp [Agree, plain])
    | (obtain ⟨⟨_, _, xc⟩, hx, h⟩ := bind_ok h
       have a := resourceBlock_plain _ plain hx
       simp only [a.edits.trans plain, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
       cases pure_ok h
       exact a)
    | (obtain ⟨_, _, h⟩ := bind_ok h)
    | (split at h))

/-- A step that ends the scan returns its request. -/
theorem scanStep_done {f : File} {pkg : String} {s : ScanState} {done : SourceChecks}
    (plain : s.checks.edits = none) (h : scanStep f pkg s = .ok (.inr done)) : done = s.checks := by
  obtain ⟨c, scope, reversedPath, checks⟩ := s
  dsimp only at plain ⊢
  rw [scanStep] at h
  simp only [plain, Option.isSome_none, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, pure_bind] at h
  repeat' (first
    | exact (throw_ok h).elim
    | (cases pure_ok h; done)
    | (cases pure_ok h; rfl)
    | (obtain ⟨⟨_, _, xc⟩, hx, h⟩ := bind_ok h
       have a := resourceBlock_plain _ plain hx
       simp only [a.edits.trans plain, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
       cases pure_ok h)
    | (obtain ⟨_, _, h⟩ := bind_ok h)
    | (split at h))

/-! ## Segments of the scan of a request -/

open ScanSegments (Boundary boundaryOf)

/-- A state of the scan of a request between two steps: its boundary and the two tables. -/
structure Mark where
  boundary : Boundary
  headers : OffsetTable ExactHeader
  calls : OffsetTable RealizationCall
  deriving DecidableEq

/-- The state with mark `m` of the scan of `base`. -/
def Mark.state (base : SourceChecks) (m : Mark) : ScanState :=
  ⟨m.boundary.cursor, m.boundary.scope, m.boundary.reversedPath, {base with headers := m.headers, calls := m.calls}⟩

/-- The mark of a scan state. -/
def markOf (s : ScanState) : Mark := ⟨boundaryOf s, s.checks.headers, s.checks.calls⟩

/-- `k` steps of the scan from `s` push the external modules `pushed` and reach
a state with mark `m`. The kernel evaluates this check; a trace proposes `k`,
`m` and `pushed`. -/
def reaches (f : File) (pkg : String) : Nat → ScanState → Mark → List (List String) → Bool
  | 0, s, m, pushed => decide (markOf s = m) && pushed.isEmpty
  | k + 1, s, m, pushed =>
    match scanStep f pkg s, pushed with
    | .ok (.inl (next, none)), pushed => reaches f pkg k next m pushed
    | .ok (.inl (next, some path)), first :: rest => decide (path = first) && reaches f pkg k next m rest
    | _, _ => false

/-- The scan from `s` pushes `pushed` and ends within `k` steps with the tables
`headers` and `calls`. -/
def finishes (f : File) (pkg : String) (headers : OffsetTable ExactHeader) (calls : OffsetTable RealizationCall) :
    Nat → ScanState → List (List String) → Bool
  | 0, _, _ => false
  | k + 1, s, pushed =>
    match scanStep f pkg s, pushed with
    | .ok (.inl (next, none)), pushed => finishes f pkg headers calls k next pushed
    | .ok (.inl (next, some path)), first :: rest => decide (path = first) && finishes f pkg headers calls k next rest
    | .ok (.inr done), [] => decide (done.headers = headers) && decide (done.calls = calls)
    | _, _ => false

private theorem scanExact_succ {f : File} {pkg : String} {n : Nat} {s next : ScanState}
    {pushed : Option (List String)} (h : scanStep f pkg s = .ok (.inl (next, pushed))) (e : Array (List String)) :
    scanExact f pkg (n + 1) s e = scanExact f pkg n next (match pushed with | none => e | some p => e.push p) := by
  cases pushed <;> simp only [scanExact, h, bind, Except.bind]

private theorem push_append (e : Array (List String)) (p : List String) (rest : List (List String)) :
    e.push p ++ rest.toArray = e ++ (p :: rest).toArray := by
  apply Array.toList_inj.mp
  simp

private theorem state_of_mark {s : ScanState} {base : SourceChecks} (same : Agree s.checks base) :
    (markOf s).state base = s := by
  obtain ⟨c, scope, path, checks⟩ := s
  have := same.eq
  simp only [Mark.state, markOf, boundaryOf] at this ⊢
  rw [← this]

/-- A checked segment replaces its steps of the scan, whatever fuel remains
after them and whatever external modules came before them. -/
theorem reaches_sound {f : File} {pkg : String} {base : SourceChecks} (plain : base.edits = none) :
    ∀ {k : Nat} {s : ScanState} {m : Mark} {pushed : List (List String)}, Agree s.checks base →
      reaches f pkg k s m pushed = true →
      ∀ n e, scanExact f pkg (n + k) s e = scanExact f pkg n (m.state base) (e ++ pushed.toArray)
  | 0, s, m, pushed, same, h, n, e => by
    simp only [reaches, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [state_of_mark same]
    simp
  | k + 1, s, m, pushed, same, h, n, e => by
    unfold reaches at h
    split at h
    · rename_i next step
      have next_same := (scanStep_plain (same.edits.trans plain) step).trans same
      rw [← Nat.add_assoc, scanExact_succ step]
      exact reaches_sound plain next_same h n e
    · rename_i next path first rest step
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      have next_same := (scanStep_plain (same.edits.trans plain) step).trans same
      rw [← Nat.add_assoc, scanExact_succ step, reaches_sound plain next_same h n, push_append]
    · cases h

/-- A checked final segment ends the scan within any larger fuel. -/
theorem finishes_sound {f : File} {pkg : String} {base : SourceChecks} (plain : base.edits = none)
    {headers : OffsetTable ExactHeader} {calls : OffsetTable RealizationCall} :
    ∀ {k : Nat} {s : ScanState} {pushed : List (List String)}, Agree s.checks base →
      finishes f pkg headers calls k s pushed = true → ∀ n, k ≤ n → ∀ e,
        scanExact f pkg n s e = .ok (e ++ pushed.toArray, {base with headers, calls})
  | 0, _, _, _, h, _, _, _ => by cases h
  | k + 1, s, pushed, same, h, n, le, e => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold finishes at h
    split at h
    · rename_i next step
      have next_same := (scanStep_plain (same.edits.trans plain) step).trans same
      rw [scanExact_succ step]
      exact finishes_sound plain next_same h m (by omega) e
    · rename_i next path first rest step
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      have next_same := (scanStep_plain (same.edits.trans plain) step).trans same
      rw [scanExact_succ step, finishes_sound plain next_same h m (by omega), push_append]
    · rename_i done step
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := scanStep_done (same.edits.trans plain) step
      subst this
      simp only [scanExact, step, bind, Except.bind, pure, Except.pure]
      rw [← same.eq]
      simp
    · cases h

/-- The scan of `base` from mark `a` pushes `pushed` and ends within any fuel of
at least `n` steps with the tables `headers` and `calls`, whatever external
modules came before it. -/
def Scans (f : File) (pkg : String) (base : SourceChecks) (n : Nat) (a : Mark) (pushed : List (List String))
    (headers : OffsetTable ExactHeader) (calls : OffsetTable RealizationCall) : Prop :=
  ∀ m, n ≤ m → ∀ e, scanExact f pkg m (a.state base) e = .ok (e ++ pushed.toArray, {base with headers, calls})

/-- The last segment of a scan. -/
theorem Scans.finish {f : File} {pkg : String} {base : SourceChecks} {k : Nat} {a : Mark}
    {pushed : List (List String)} {headers : OffsetTable ExactHeader} {calls : OffsetTable RealizationCall}
    (plain : base.edits = none) (h : finishes f pkg headers calls k (a.state base) pushed = true) :
    Scans f pkg base k a pushed headers calls :=
  finishes_sound plain rfl h

/-- A segment followed by the rest of the scan. -/
theorem Scans.step {f : File} {pkg : String} {base : SourceChecks} {k n : Nat} {a b : Mark}
    {first rest pushed : List (List String)} {headers : OffsetTable ExactHeader}
    {calls : OffsetTable RealizationCall} (plain : base.edits = none)
    (h : reaches f pkg k (a.state base) b first = true) (tail : Scans f pkg base n b rest headers calls)
    (join : first ++ rest = pushed) : Scans f pkg base (n + k) a pushed headers calls := by
  intro m le e
  have split := reaches_sound plain (show Agree (a.state base).checks base from rfl) h (m - k) e
  rw [Nat.sub_add_cancel (by omega)] at split
  rw [split, tail (m - k) (by omega), ← join]
  congr 2
  apply Array.toList_inj.mp
  simp

/-! ## The package walk of a request -/

/-- `t` without the entries at `keys`, which a certificate spells as the
program's request tables less the entries that the walk erased. -/
def eraseAll {α : Type} (t : OffsetTable α) (keys : List Nat) : OffsetTable α := keys.foldl OffsetTable.erase t

/-- The scan of one physical source file in the package walk: its package and
module, whether it is the entry module, the request tables before and after it
and the external modules it declares. -/
structure FileScan where
  pkg : String
  path : List String
  entry : Bool
  headers : OffsetTable ExactHeader
  calls : OffsetTable RealizationCall
  external : Array (List String)
  headersAfter : OffsetTable ExactHeader
  callsAfter : OffsetTable RealizationCall

/-- The request that the package walk scans file `i` with. -/
def FileScan.input (s : FileScan) (i : Nat) : SourceChecks :=
  {headers := s.headers, calls := s.calls, allowAssembly := s.entry, fileIndex := i}

/-- The public scan of `file`, the `i`th physical file, gives `s`. -/
def FileScan.Holds (s : FileScan) (file : PhysicalSources.File) (i : Nat) : Prop :=
  checkExactHeaders file.text file.offset s.pkg s.path (s.input i) =
    .ok (s.external, {s.input i with headers := s.headersAfter, calls := s.callsAfter})

/-- The initial mark of the scan of a file in module `path`. -/
def FileScan.start (s : FileScan) : Mark := ⟨⟨{}, {}, s.path.reverse⟩, s.headers, s.calls⟩

/-- A file scan whose segments the kernel checked through a reader of its text. -/
theorem FileScan.holds {s : FileScan} {path : ByteArray} {offset i n : Nat} {text : String}
    {input : ManifestMetadata.Reader} {pushed : List (List String)}
    (reader : ManifestMetadata.Reader.ofString text = input)
    (scans : Scans ⟨input, offset⟩ s.pkg (s.input i) n s.start pushed s.headersAfter s.callsAfter)
    (bound : n ≤ input.utf8ByteSize + 1) (external : pushed.toArray = s.external) :
    s.Holds ⟨path, offset, text⟩ i := by
  unfold FileScan.Holds checkExactHeaders SourceText.File.ofText checkExactHeadersIn
  dsimp only
  rw [reader, ← external]
  have := scans _ bound #[]
  simp only [List.toArray, Array.empty_append] at this
  exact this

/-- Every source file of the walk has a checked scan. -/
inductive AllHold : List PhysicalSources.File → List (Option FileScan) → Nat → Prop
  | nil (i : Nat) : AllHold [] [] i
  | manifest {f : PhysicalSources.File} {fs : List PhysicalSources.File} {rows : List (Option FileScan)} {i : Nat} :
    AllHold fs rows (i + 1) → AllHold (f :: fs) (none :: rows) i
  | source {f : PhysicalSources.File} {fs : List PhysicalSources.File} {s : FileScan}
    {rows : List (Option FileScan)} {i : Nat} :
    s.Holds f i → AllHold fs rows (i + 1) → AllHold (f :: fs) (some s :: rows) i

/-- The package walk of `ExactModelSource.scanPackages` with the scan of each
source file read from `rows`, which ends with every module read and both tables
empty. The kernel evaluates it without scanning a file. -/
def replay (root : String) (manifests : Std.TreeSet String) :
    List PhysicalSources.File → List (Option FileScan) → OffsetTable ExactHeader → OffsetTable RealizationCall →
      List (String × List (List String)) → Bool
  | [], [], headers, calls, pending => pending.isEmpty && headers.isEmpty && calls.isEmpty
  | file :: files, row :: rows, headers, calls, pending =>
    match (String.fromUTF8? file.path).filter manifests.contains, row, pending with
    | some name, none, _ => replay root manifests files rows headers calls ((name, [[]]) :: pending)
    | none, some s, (pkg, path :: rest) :: ancestors =>
      decide (s.pkg = pkg) && decide (s.path = path) && decide (s.entry = (pkg == root && path.isEmpty)) &&
        decide (s.headers = headers) && decide (s.calls = calls) &&
        replay root manifests files rows s.headersAfter s.callsAfter
          (if (s.external.toList ++ rest).isEmpty then ancestors else (pkg, s.external.toList ++ rest) :: ancestors)
    | _, _, _ => false
  | _, _, _, _, _ => false

/-- A request of the package walk without edit declarations: only its tables,
entry flag and file index can differ from the empty request. -/
def Plain (c : SourceChecks) : Prop :=
  {c with headers := .empty, calls := .empty, allowAssembly := false, fileIndex := 0} = {}

private theorem Plain.edits {c : SourceChecks} (h : Plain c) : c.edits = none := congrArg (·.edits) h

private theorem Plain.input {c : SourceChecks} (h : Plain c) (entry : Bool) (i : Nat) :
    {c with allowAssembly := entry, fileIndex := i} =
      {headers := c.headers, calls := c.calls, allowAssembly := entry, fileIndex := i} := by
  cases c
  simp only [Plain, SourceChecks.mk.injEq] at h
  obtain ⟨-, -, h1, h2, h3, h4, h5, -, h6, -, h7, h8, h9, h10, h11⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rfl

/-- The package walk of a plain request agrees with its replay. -/
theorem scanPackages_of_replay {root : String} {entryFile : Nat} {manifests : Std.TreeSet String} :
    ∀ {files : List PhysicalSources.File} {rows : List (Option FileScan)} {i : Nat},
      AllHold files rows i → ∀ {checks : SourceChecks} {pending : List (String × List (List String))},
      Plain checks → replay root manifests files rows checks.headers checks.calls pending = true →
      ∃ out, ExactModelSource.scanPackages root entryFile manifests files i checks pending = .ok out ∧
        out.headers.isEmpty = true ∧ out.calls.isEmpty = true := by
  intro files rows i holds
  induction holds with
  | nil i =>
    intro checks pending plain h
    simp only [replay, Bool.and_eq_true] at h
    obtain ⟨⟨empty, headers⟩, calls⟩ := h
    refine ⟨checks, ?_, headers, calls⟩
    simp [ExactModelSource.scanPackages, empty, pure, Except.pure]
  | @manifest f fs rows i _ ih =>
    intro checks pending plain h
    cases hm : (String.fromUTF8? f.path).filter manifests.contains with
    | none => simp [replay, hm] at h
    | some name =>
      simp only [replay, hm] at h
      obtain ⟨out, scanned, empty⟩ := ih plain h
      refine ⟨out, ?_, empty⟩
      rw [ExactModelSource.scanPackages.eq_def]
      dsimp only
      rw [hm]
      exact scanned
  | @source f fs s rows i scan _ ih =>
    intro checks pending plain h
    cases hm : (String.fromUTF8? f.path).filter manifests.contains with
    | some name => simp [replay, hm] at h
    | none =>
      rcases pending with _ | ⟨⟨pkg, _ | ⟨path, rest⟩⟩, ancestors⟩
      · simp [replay, hm] at h
      · simp [replay, hm] at h
      simp only [replay, hm, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, entry⟩, headers⟩, calls⟩, h⟩ := h
      have input : {checks with allowAssembly := (s.pkg == root && s.path.isEmpty), fileIndex := i} = s.input i := by
        rw [plain.input]
        simp only [FileScan.input, headers, calls, entry]
      have scanned : checkExactHeaders f.text f.offset s.pkg s.path
          {checks with allowAssembly := (s.pkg == root && s.path.isEmpty), fileIndex := i} =
            .ok (s.external, {s.input i with headers := s.headersAfter, calls := s.callsAfter}) := by
        rw [input]; exact scan
      obtain ⟨out, walked, empty⟩ := ih (checks := {s.input i with headers := s.headersAfter, calls := s.callsAfter})
        rfl h
      refine ⟨out, ?_, empty⟩
      rw [ExactModelSource.scanPackages.eq_def]
      dsimp only
      rw [hm]
      dsimp only
      rw [scanned]
      simp only [plain.edits, Option.isSome_none, Bool.false_and, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, bind, Except.bind]
      exact walked

/-- The exact-source check of a package program whose request is not empty: the
kernel decodes the request, checks the scan of each source file in segments and
replays the package walk over those scans. -/
theorem check_of_replay {layout : PhysicalSources.Layout} {p : ResourceSource.Program}
    {r : ExactModelSource.Request} {rows : List (Option FileScan)}
    (request : ExactModelSource.request p = .ok r)
    (nonempty : (r.headers.isEmpty && r.calls.isEmpty) = false)
    (packaged : (p.root == flatPackageId.source) = false)
    (holds : AllHold layout.files.toList rows 0)
    (replayed : replay p.root (.ofList (p.packages.map (·.id.source))) layout.files.toList rows
      r.headers r.calls [] = true) :
    ExactModelSource.check layout p = .ok () := by
  obtain ⟨out, walked, headers, calls⟩ :=
    scanPackages_of_replay (entryFile := layout.entry) holds (checks := r.checks) rfl replayed
  have scanned : ExactModelSource.scanFiles layout p mayHaveExactHeaders r.checks = .ok out := by
    unfold ExactModelSource.scanFiles
    simp only [ExactModelSource.Request.checks, SourceChecks.isEmpty] at nonempty ⊢
    simp only [packaged, Option.isSome_none, Option.isNone_none, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, nonempty, ↓reduceIte, Option.any_none, Bool.or_false]
    exact walked
  unfold ExactModelSource.check
  simp only [request, scanned, headers, calls, bind, Except.bind, pure, Except.pure, ↓reduceIte]

end VastitasOracle.ScanRequests
