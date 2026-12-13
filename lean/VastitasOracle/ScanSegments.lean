import VastitasKernel.AssemblyText

set_option autoImplicit false

/-! # Segments of the exact-declaration scan

`CanSkip` asks the kernel to run the exact-declaration scan of the empty
request on a whole text. This module splits that run at states that an
untrusted trace proposes. The empty request has no edit declarations, exact
headers or realizations, so no step of its scan changes the request
(`scanStep_quiet`). The scan collects external modules outside its state, so a
state between two steps is determined by its cursor, scope and module path
(`Boundary`), which have decidable equality, and the kernel checks each
segment with one bounded evaluation (`reaches`, `finishes`) whatever external
modules came before it. -/

namespace VastitasOracle.ScanSegments
open VastitasKernel VastitasKernel.SourceText VastitasKernel.AssemblyText

/-- A request that compares no edit declaration, exact header or realization. -/
structure Quiet (checks : SourceChecks) : Prop where
  edits : checks.edits = none
  headers : checks.headers = .empty
  calls : checks.calls = .empty

private theorem bind_ok {ε α β : Type} {x : Except ε α} {k : α → Except ε β} {r : β}
    (h : (x >>= k) = .ok r) : ∃ a, x = .ok a ∧ k a = .ok r := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem throw_ok {ε α : Type} {e : ε} {a : α} (h : (throw e : Except ε α) = .ok a) : False := by
  cases h

private theorem pure_ok {ε α : Type} {a b : α} (h : (pure a : Except ε α) = .ok b) : a = b := by
  cases h; rfl

/-- A resource function of a quiet request returns the request unchanged. -/
theorem resourceBlock_quiet {f : File} {owner : ResourceOwner} :
    ∀ (fuel : Nat) {c : Cursor} {branches : List ResourceBranch} {index : Nat} {checks : SourceChecks}
      {t : Token} {n : Nat} {out : SourceChecks}, Quiet checks →
      resourceBlock f owner fuel c branches index checks = .ok (t, n, out) → out = checks
  | 0, _, _, _, _, _, _, _, _, h => by simp [resourceBlock] at h
  | fuel + 1, c, branches, index, checks, t, n, out, quiet, h => by
    have ih : ∀ {c branches index checks t n out}, Quiet checks →
        resourceBlock f owner fuel c branches index checks = .ok (t, n, out) → out = checks :=
      fun q h => resourceBlock_quiet fuel q h
    rw [resourceBlock] at h
    obtain ⟨head, _, h⟩ := bind_ok h
    split at h
    all_goals try simp only [quiet.edits, quiet.calls, Option.isSome_none, Option.isNone_none, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, OffsetTable.get?] at h
    · exact (throw_ok h).elim
    · exact (Prod.mk.inj (Prod.mk.inj (pure_ok h)).2).2.symm
    · split at h
      · repeat obtain ⟨_, _, h⟩ := bind_ok h
        exact (Prod.mk.inj (Prod.mk.inj (pure_ok h)).2).2.symm
      · obtain ⟨_, h', _⟩ := bind_ok h
        exact (throw_ok h').elim
    · split at h
      · obtain ⟨_, _, h1⟩ := bind_ok h
        split at h1
        · obtain ⟨_, _, h2⟩ := bind_ok h1
          obtain ⟨_, _, h3⟩ := bind_ok h2
          obtain ⟨⟨_, _, yes⟩, inner, h4⟩ := bind_ok h3
          obtain ⟨_, _, h5⟩ := bind_ok h4
          obtain ⟨_, _, h6⟩ := bind_ok h5
          obtain ⟨_, _, h7⟩ := bind_ok h6
          obtain ⟨⟨_, _, no⟩, inner', h8⟩ := bind_ok h7
          have same : yes = checks := ih quiet inner
          subst same
          have same : no = yes := ih quiet inner'
          subst same
          simp only [quiet.edits, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h8
          exact ih quiet h8
        · exact (throw_ok h1).elim
      · obtain ⟨_, h, _⟩ := bind_ok h
        exact (throw_ok h).elim
    · obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      exact ih quiet h
    · obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      exact ih quiet h
    · obtain ⟨lift, _, h⟩ := bind_ok h
      split at h
      · obtain ⟨_, h, _⟩ := bind_ok h
        exact (throw_ok h).elim
      · obtain ⟨_, _, h⟩ := bind_ok h
        simp only [pure_bind, Bool.false_eq_true, ↓reduceIte, quiet.edits] at h
        exact ih quiet h

/-- A step of the scan of a quiet request leaves the request unchanged. -/
theorem scanStep_quiet {f : File} {pkg : String} {s next : ScanState} {pushed : Option (List String)}
    (quiet : Quiet s.checks) (h : scanStep f pkg s = .ok (.inl (next, pushed))) : next.checks = s.checks := by
  obtain ⟨c, scope, reversedPath, checks⟩ := s
  dsimp only at quiet ⊢
  rw [scanStep] at h
  simp only [quiet.edits, quiet.headers, Option.isSome_none, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, OffsetTable.get?, pure_bind] at h
  repeat' (first
    | exact (throw_ok h).elim
    | (cases pure_ok h; rfl)
    | (cases pure_ok h; done)
    | (obtain ⟨x, hx, h⟩ := bind_ok h
       obtain ⟨_, _, xc⟩ := x
       rw [resourceBlock_quiet _ quiet hx] at h
       simp only [quiet.edits, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h)
    | (obtain ⟨_, _, h⟩ := bind_ok h)
    | (split at h))

/-- The empty request is quiet. -/
theorem quiet_empty : Quiet {} := ⟨rfl, rfl, rfl⟩

/-- A state of the empty-request scan at a segment boundary, without the request. -/
structure Boundary where
  cursor : Cursor
  scope : Scope
  reversedPath : List String
  deriving DecidableEq

/-- The state of the empty-request scan at this boundary. -/
def Boundary.state (b : Boundary) : ScanState := ⟨b.cursor, b.scope, b.reversedPath, {}⟩

/-- The state before the first token of a file in the root module. -/
def Boundary.initial : Boundary := ⟨{}, {}, []⟩

/-- The boundary of a scan state. -/
def boundaryOf (s : ScanState) : Boundary := ⟨s.cursor, s.scope, s.reversedPath⟩

/-- `k` steps of the empty-request scan from `s` reach a state with boundary `b`.
The kernel evaluates this check; a trace proposes `k` and `b`. -/
def reaches (f : File) : Nat → ScanState → Boundary → Bool
  | 0, s, b => decide (boundaryOf s = b)
  | k + 1, s, b =>
    match scanStep f "" s with
    | .ok (.inl (next, _)) => reaches f k next b
    | _ => false

/-- The empty-request scan from `s` ends without an error within `k` steps. -/
def finishes (f : File) : Nat → ScanState → Bool
  | 0, _ => false
  | k + 1, s =>
    match scanStep f "" s with
    | .ok (.inl (next, _)) => finishes f k next
    | .ok (.inr _) => true
    | .error _ => false

private theorem scanExact_succ {f : File} {pkg : String} {n : Nat} {s next : ScanState}
    {pushed : Option (List String)} (h : scanStep f pkg s = .ok (.inl (next, pushed))) (e : Array (List String)) :
    ∃ e', scanExact f pkg (n + 1) s e = scanExact f pkg n next e' := by
  cases pushed with
  | none => exact ⟨e, by simp only [scanExact, h, bind, Except.bind]⟩
  | some path => exact ⟨e.push path, by simp only [scanExact, h, bind, Except.bind]⟩

/-- A checked segment replaces its steps of the scan, whatever fuel remains
after them and whatever external modules came before them. -/
theorem reaches_sound {f : File} :
    ∀ {k : Nat} {s : ScanState} {b : Boundary}, Quiet s.checks → reaches f k s b = true →
      ∀ n e, ∃ e', scanExact f "" (n + k) s e = scanExact f "" n ⟨b.cursor, b.scope, b.reversedPath, s.checks⟩ e'
  | 0, s, b, _, h, n, e => by
    obtain rfl : boundaryOf s = b := of_decide_eq_true h
    exact ⟨e, rfl⟩
  | k + 1, s, b, quiet, h, n, e => by
    unfold reaches at h
    split at h
    · rename_i next pushed step
      have same := scanStep_quiet quiet step
      obtain ⟨e', first⟩ := scanExact_succ (n := n + k) step e
      obtain ⟨e'', rest⟩ := reaches_sound (same ▸ quiet) h n e'
      exact ⟨e'', by rw [← Nat.add_assoc, first, rest, same]⟩
    · cases h

/-- A checked final segment ends the scan within any larger fuel. -/
theorem finishes_sound {f : File} :
    ∀ {k : Nat} {s : ScanState}, finishes f k s = true → ∀ n, k ≤ n → ∀ e, ∃ r, scanExact f "" n s e = .ok r
  | 0, _, h, _, _, _ => by cases h
  | k + 1, s, h, n, le, e => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold finishes at h
    split at h
    · rename_i next pushed step
      obtain ⟨e', first⟩ := scanExact_succ (n := m) step e
      rw [first]
      exact finishes_sound h m (by omega) e'
    · rename_i done step
      exact ⟨(e, done), by simp only [scanExact, step, bind, Except.bind, pure, Except.pure]⟩
    · cases h

/-- The empty-request scan from boundary `b` ends without an error within any
fuel of at least `n` steps, whatever external modules came before it. -/
def Ends (f : File) (n : Nat) (b : Boundary) : Prop :=
  ∀ m, n ≤ m → ∀ e, ∃ r, scanExact f "" m b.state e = .ok r

/-- The last segment of a scan. -/
theorem Ends.finish {f : File} {k : Nat} {b : Boundary} (h : finishes f k b.state = true) : Ends f k b :=
  finishes_sound h

/-- A segment followed by the rest of the scan. -/
theorem Ends.step {f : File} {k n : Nat} {a b : Boundary} (h : reaches f k a.state b = true) (rest : Ends f n b) :
    Ends f (n + k) a := by
  intro m le e
  obtain ⟨e', split⟩ := reaches_sound quiet_empty h (m - k) e
  rw [Nat.sub_add_cancel (by omega)] at split
  rw [split]
  exact rest (m - k) (by omega) e'

end VastitasOracle.ScanSegments
