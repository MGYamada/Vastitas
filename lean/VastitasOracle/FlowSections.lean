import VastitasOracle.FlowFraming

set_option autoImplicit false
namespace VastitasKernel.LLVM.ExactFlow
open ExactLibrary

/-- The literals and the reports that the heading of a function declares. -/
abbrev Scanned := Constants × Reports

namespace Framing

theorem readKind_name (k : Kind) : readKind k.name = some k := by
  cases k with
  | pair e => cases e <;> decide
  | real f | complex f => cases f <;> decide
  | _ => decide

def publicName (ls : List String) :=
  (ls.head?.filter (·.startsWith "; public ")).map fun line => (line.drop 9).toString

theorem publicName_print (s : String) (ls : List String) :
    publicName (("; public " ++ s) :: ls) = some s := by
  simp [publicName, ← String.toList_inj]
  exact ⟨"; public " ++ s, by simp⟩

/-- A trace gives a separate check at each line or block. The accumulator
retains both the dense index and the phi inputs from earlier blocks. -/
inductive Steps {α σ : Type} (step : α → σ → Option (ForInStep σ)) :
    List α → σ → σ → Prop where
  | nil {s} : Steps step [] s s
  | cons {x xs s t u} : step x s = some (.yield t) → Steps step xs t u → Steps step (x :: xs) s u

theorem steps_iff {α σ : Type} (step : α → σ → Option (ForInStep σ))
    (next : ∀ x s t, step x s = some (.done t) → False)
    (xs : List α) (s u : σ) : forIn xs s step = some u ↔ Steps step xs s u := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro h
      have : s = u := Option.some.inj h
      subst u
      exact .nil
    · rintro ⟨⟩
      rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    constructor
    · intro h
      obtain ⟨a,ha,ht⟩ := Option.bind_eq_some_iff.mp h
      cases a with
      | done t => exact (next _ _ _ ha).elim
      | yield t => exact .cons ha ((ih t).mp ht)
    · intro h
      cases h with
      | cons ha ht =>
        rw [ha]
        exact (ih _).mpr ht

def globalStep (fn : Nat) (line : String) (s : Scanned) : Option (ForInStep Scanned) := do
  let mut constants := s.1
  let mut reports := s.2
  if line.startsWith "@vq_at" then
    let name :: _ := line.splitOn " = " | none
    reports := reports.insert (← indexOf name "@vq_at") (← readReport line)
  if line.startsWith "@c" then
    let block :: _ := (← strip line (s!"@c{fn}_") "").splitOn "_" | none
    let i ← indexOf block ""
    let (slot,value) ← readGlobal line (constantScope fn i).text
    constants := constants.insert i ((constants.getD i {}).insert slot value)
  return .yield (constants,reports)

abbrev State := Array Block × PhiInputs

def blockStep (c : Scanned) (fn : Nat) (part : String) (s : State) : Option (ForInStep State) := do
  let (b,more) ← readBlock c.1 c.2 fn s.1.size part s.2
  return .yield (s.1.push b, more)

def connect (wires : PhiInputs) (i : Nat) (b : Block) : Block :=
  let attach (e : Edge) := { e with args := (wires.getD (i,e.dest) #[]).toList }
  { b with exit := match b.exit with
    | .ret r => .ret r | .jump e => .jump (attach e) | .branch r y n => .branch r (attach y) (attach n)
    | .invoke call y n => .invoke call (attach y) (attach n) | .fail refusal => .fail refusal }

theorem connect_edges (w : PhiInputs) (i : Nat) (b : Block)
    (args : ∀ e ∈ b.exit.edges, (w.getD (i,e.dest) #[]).toList = e.args) :
    connect w i b = b := by
  obtain ⟨p,ops,e⟩ := b
  cases e <;> simp [Exit.edges] at args <;> simp_all [connect]

/-- Local evidence for a single function. The raw blocks are unconnected.
Only after the last block can a back edge receive all its arguments. -/
def Section (fn : Nat) (s : String) (f : Func) : Prop :=
  ∃ head parts ret lines scanned st,
    s.splitOn "; block (" = head :: parts ∧
    (0 < parts.length ∧ parts.length ≤ maxBlocks) ∧
    head.splitOn "\n" = ret :: lines ∧ readKind ret = some f.result ∧
    publicName lines = f.exported ∧
    Steps (globalStep fn) lines ({},{}) scanned ∧
    Steps (blockStep scanned fn) parts (#[], {}) (st : State) ∧
    st.1.mapIdx (connect st.2) = f.blocks

private theorem global_next (fn : Nat) (x : String) (s t : Scanned) :
    globalStep fn x s = some (.done t) → False := by
  intro h
  simp only [globalStep,pure,bind] at h
  repeat' first
    | (simp only [Option.some.injEq,reduceCtorEq] at h; done)
    | split at h
    | obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h

private theorem block_next (c : Scanned) (fn : Nat) (x : String) (s t : State) :
    blockStep c fn x s = some (.done t) → False := by
  intro h
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  simp [pure] at h

private theorem readFunction_eq (s : String) (fn : Nat) :
    readFunction s fn = (do
      let head :: parts := s.splitOn "; block (" | none
      guard (0 < parts.length && parts.length ≤ maxBlocks)
      let ret :: lines := head.splitOn "\n" | none
      let result ← readKind ret
      let scanned ← forIn lines ({},{}) (globalStep fn)
      let st ← forIn parts (#[], {}) (blockStep scanned fn)
      return ⟨result, st.1.mapIdx (connect st.2), publicName lines⟩) := by rfl

theorem readFunction_iff (s : String) (fn : Nat) (f : Func) :
    readFunction s fn = some f ↔ Section fn s f := by
  rw [readFunction_eq]
  unfold Section
  cases hs : s.splitOn "; block (" with
  | nil => simp
  | cons head parts =>
    by_cases bounds : 0 < parts.length ∧ parts.length ≤ maxBlocks
    · have ok : (decide (0 < parts.length) && decide (parts.length ≤ maxBlocks)) = true := by simp [bounds]
      simp only [ok, guard, ↓reduceIte, pure_bind]
      cases hl : head.splitOn "\n" with
      | nil => simp [hl]
      | cons ret lines =>
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
          steps_iff _ (global_next fn), steps_iff _ (block_next _ fn)]
        constructor
        · rintro ⟨k,hk,c,hc,st,hst,rfl⟩
          exact ⟨_,_,_,_,_,_,rfl,bounds,hl,hk,rfl,hc,hst,rfl⟩
        · rintro ⟨_,_,_,_,c,st,he,_,h,hk,hn,hc,hst,hb⟩
          cases he
          rw [hl] at h
          cases h
          exact ⟨_,hk,_,hc,_,hst,by rw [hb,hn]⟩
    · have bad : (decide (0 < parts.length) && decide (parts.length ≤ maxBlocks)) = false := by simpa using bounds
      simp [bad, guard, bind, Option.bind]
      intro lo hi
      exact (bounds ⟨lo,hi⟩).elim
end Framing
end VastitasKernel.LLVM.ExactFlow
