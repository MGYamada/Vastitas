import VastitasOracle.FlowMachine
import VastitasOracle.FlowWiresPhi
import VastitasOracle.FlowEntry

set_option autoImplicit false
namespace VastitasOracle.FlowMachine
open VastitasKernel LLVM ExactFlow Framing ExactLibrary FlowPieces

/-- Proof object for a physical block. The stubs after a terminator are
unconstrained here and are checked by canonical byte equality. -/
inductive Lines (step : String → Frame → Option (ForInStep Frame)) :
    List String → Frame → Result → Prop
  | empty {s r} : s.1 = some r → Lines step [] s r
  | more {x xs s t r} : step x s = some (.yield t) → Lines step xs t r → Lines step (x::xs) s r
  | stop {x xs s t r} : step x s = some (.done t) → t.1 = some r → Lines step (x::xs) s r

theorem prefix_lines {step : String → Frame → Option (ForInStep Frame)}
    {xs ys : List String} {s t : Frame} {r : Result}
    (h : Steps step xs s t) (k : Lines step ys t r) : Lines step (xs ++ ys) s r := by
  induction h with
  | nil => exact k
  | cons e _ ih => exact .more e (ih k)

private theorem chain' {α β : Type} {x : Option α} {f g : α → Option β} (eq : ∀ z, f z = g z) :
    (x >>= f) = (x >>= g) := congrArg (fun k => x >>= k) (funext eq)

theorem finish_iff (step : String → Frame → Option (ForInStep Frame))
    (ls : List String) (s : Frame) (r : Result) : finish step ls s = some r ↔ Lines step ls s r := by
  have he (ls : List String) (s : Frame) :
      finish step ls s = (forIn ls s step >>= fun t => t.1) := by
    unfold finish
    apply chain'
    intro t
    cases t.1 <;> rfl
  induction ls generalizing s with
  | nil =>
    rw [he]
    constructor
    · exact fun h => .empty h
    · intro h; cases h; assumption
  | cons l ls ih =>
    rw [he,List.forIn_cons]
    constructor
    · intro h
      obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u,hu,eq⟩ := Option.bind_eq_some_iff.mp ha
      cases u with
      | done t =>
        have : t = a := Option.some.inj eq
        exact .stop hu (this.symm ▸ h)
      | yield t =>
        apply Lines.more hu
        apply (ih t).mp
        rw [he]
        exact Option.bind_eq_some_iff.mpr ⟨_,eq,h⟩
    · intro h
      cases h with
      | stop hu e => rw [hu]; exact e
      | more hu k => rw [hu]; exact (he ls _ ▸ (ih _).mpr k : (forIn ls _ step >>= fun t => t.1) = some r)

theorem signature (ps : List Kind) : strip (Line.text (names ps ++ [")"])) "" ")" =
    some (names ps).text := by
  simpa [Line.text] using FlowData.strip "" (names ps).text ")"

theorem block_iff (c : Scanned) (fn i : Nat) (w : PhiInputs)
    (ps : List Kind) (s : String) (rest : List String)
    (split : s.splitOn "\n" = (names ps ++ [")"]).text :: s!"b{i}:" :: rest)
    (r : Result) : readBlock c.1 c.2 fn i s w = some r ↔ Lines (row c fn i ps) rest (initial w) r := by
  rw [readBlock_eq,split]
  simp only [signature,bind,Option.bind_some,FlowWires.names_read,beq_self_eq_true,guard,↓reduceIte,pure]
  exact finish_iff ..

theorem intercalate (xs : List Line) :
    render xs = String.intercalate "\n" (xs.map Line.text ++ [""]) := by
  induction xs with
  | nil => simp [render]
  | cons x xs ih =>
    rw [show render (x::xs) = x.text ++ "\n" ++ render xs by simp [render],ih]
    simp only [List.map_cons,List.cons_append]
    cases xs <;> simp [String.intercalate_cons_cons]

def Single (xs : List Line) := ∀ l ∈ xs, '\n' ∉ l.text.toList

theorem rendered (s : String) (xs : List Line) (h : Single xs) (hs : '\n' ∉ s.toList) :
    (s ++ "\n" ++ render xs).splitOn "\n" = s :: (xs.map Line.text ++ [""]) := by
  rw [intercalate]
  have e : s ++ "\n" ++ String.intercalate "\n" (xs.map Line.text ++ [""]) =
      String.intercalate "\n" (s :: (xs.map Line.text ++ [""])) := by
    cases xs <;> simp [String.intercalate_cons_cons]
  rw [e]
  apply FlowSplit.splitOn_intercalate _ _ (by simp) ⟨'\n',[],rfl,by simp⟩
  intro x hx hi
  have nl := hi.subset (by decide : '\n' ∈ "\n".toList)
  simp only [List.mem_cons, List.mem_append, List.mem_map,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | ⟨l,hl,rfl⟩ | rfl
  · contradiction
  · exact h l hl nl
  · contradiction

theorem front_split (c : Code) (h : Single c.bodyLines) :
    (front c).splitOn "\n" = [""] ++ (c.preludeLines ++ tablesLines c.narrow c.tables.toList 0).map Line.text ++ [""] := by
  have hs : Single (c.preludeLines ++ tablesLines c.narrow c.tables.toList 0) :=
    fun l hl => h l (List.mem_append_left _ (List.mem_append_left _ hl))
  simpa [front] using rendered "" _ hs (by decide)

def running (w : PhiInputs) (ops : Array ExactFlow.Op) : Frame :=
  (none,ops,none,none,#[],none,none,none,none,w)

end VastitasOracle.FlowMachine
