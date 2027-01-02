import VastitasOracle.FlowOriginMarksOps
import VastitasOracle.FlowOriginMarksTokens
import VastitasOracle.FlowReports

set_option autoImplicit false
namespace VastitasOracle.FlowOriginMarks
open VastitasKernel LLVM LLVM.ExactFlow Framing FlowData

theorem table (narrow : Bool) (idx : Nat) (t : FiniteTable) : LS (tableLines narrow idx t) := by
  cases narrow <;> simp only [tableLines,tableName,Bool.false_eq_true,↓reduceIte]
  all_goals safeParts

theorem tables (narrow : Bool) (ts : List FiniteTable) (i : Nat) : LS (tablesLines narrow ts i) := by
  induction ts generalizing i with
  | nil => exact LS.nil
  | cons t ts ih => exact LS.app (table _ _ _) (ih _)

theorem storage (c : Code) : LS c.storageLines := by
  simp only [Code.storageLines,runtime,line_eq,DiagonalConstant.name]
  safeParts
  split
  all_goals safeParts
  all_goals try unfold storagePrototype storageSymbol
  all_goals try split
  all_goals safeParts

theorem show_line (item : Nat × Option String) : L (outputGlobal item) := by
  unfold L Line.text
  rw [output_global]
  rcases item with ⟨i,_|s⟩
  · rw [output_println]
    safeParts
  · rw [output_show]
    safeParts

theorem prelude (c : Code) : LS c.preludeLines := by
  simp only [Code.preludeLines,primitiveLines,primitiveSymbol,conversionLines,optionLines,vecLines,resultLines,
    complexLines,textLines]
  safeParts
  all_goals first
    | with_reducible apply storage
    | (unfold declaration stepSymbol; safeParts)
    | (split <;> safeParts)
  all_goals first
    | with_reducible apply show_line
    | (unfold initializer; split <;> decide +kernel)
    | (unfold textLines; decide +kernel)

theorem main (c : Code) : LS c.mainLines.tail := by
  unfold Code.mainLines
  cases h : c.entry with
  | none => exact LS.nil
  | some i =>
    simp only [Option.map_some,Option.getD_some,List.cons_append,List.tail_cons,fnName]
    safeParts
    all_goals split <;> safeParts
    all_goals try unfold initializer
    all_goals split <;> safeParts
    all_goals split <;> safeParts

theorem names_ok (ks : List ExactLibrary.Kind) : L (names ks) := by
  unfold names
  safeParts

inductive Part (f : Func) : Line → Prop
  | simple {l} (h : L l) : Part f l
  | block {p} (h : L p) : Part f ("; block (" :: p)
  | note {s} (h : f.exported = some s) : Part f ["; public ",s]

theorem block_part (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable)
    (diagonals : Array (List UInt64)) (fn i : Nat) (result : ExactLibrary.Kind)
    (b : Block) (incoming : List (Nat × Array Nat)) (output : Option (Option String))
    (f : Func) : ∀ l ∈ blockLines narrow fs tables diagonals fn i result b incoming output, Part f l := by
  have shape : blockLines narrow fs tables diagonals fn i result b incoming output =
      ("; block (" :: (names b.params ++ [")"])) ::
        (blockLines narrow fs tables diagonals fn i result b incoming output).tail := rfl
  intro l hl
  rw [shape] at hl
  cases List.mem_cons.mp hl with
  | inl h => rw [h]; exact .block (L.app (names_ok _) (L.cons (by decide +kernel) L.nil))
  | inr h => exact .simple (block_tail _ _ _ _ _ _ _ _ _ _ _ h)

theorem literal {s : ExactLibrary.Step} {v : String} (h : s.literal = some v) : OK v := by
  cases s <;> simp only [ExactLibrary.Step.literal,Option.some.injEq] at h <;> try contradiction
  all_goals rw [←h]; safeParts

theorem path_part {s : String} (h : ∀ c ∈ s.toList, FlowReports.nameChar c = true) : OK s := by
  apply OK.none
  · intro c hc
    have v := h c hc
    simp only [FlowReports.nameChar,Char.isAlphanum,Char.isAlpha,Char.isUpper,Char.isLower,Char.isDigit,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
    rcases v with ((((⟨_,v⟩ | ⟨_,v⟩) | ⟨_,v⟩) | rfl) | rfl) | rfl <;>
      first | decide | exact UInt32.le_trans v (by decide)
  all_goals intro hit; exact absurd (h _ hit) (by decide +kernel)

/-- The names in a report have none of the reserved tokens. -/
theorem report {i : Nat} {call : StorageCall} {l : Line} (h : reportLine i call = some l)
    (valid : ∀ p ∈ call.places, p.valid = true) : L l := by
  rw [(FlowReports.line_some h).2]
  have places : L (reportText call.places) := by
    refine L.sep (by decide +kernel) ?_
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have parts : LS (p.function.map fun part => [part]) := by
      intro y hy
      obtain ⟨part,hpart,rfl⟩ := List.mem_map.mp hy
      exact L.cons (path_part ((FlowReports.spelled (valid p hp)).chars part hpart)) L.nil
    exact L.app (by safeParts) (L.sep (by decide +kernel) parts)
  unfold FlowReports.constant reportName
  safeParts

theorem function_tail (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable)
    (diagonals : Array (List UInt64)) (fn : Nat) (f : Func) (sites : Array (Nat × Option String))
    (placed : FlowReports.Placed f) :
    ∀ l ∈ (functionLines narrow fs tables diagonals fn f sites).tail, Part f l := by
  intro l hl
  simp only [functionLines,Id.run,pure,bind,List.cons_append,List.nil_append,List.tail_cons,
    List.mem_append,List.mem_singleton] at hl
  rcases hl with ((((h | h) | h) | h) | h) | h
  · split at h
    · obtain rfl := List.mem_singleton.mp h
      exact .note (by assumption)
    · contradiction
  · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨_,_,h⟩ := List.mem_filterMap.mp h
    split at h
    · -- The constant of a string literal: its bytes are digits after backslashes.
      rename_i value _
      have bytes : OK (escapedText value) := by rw [FlowData.escaped_text]; exact escaped _
      rw [← Option.some.inj h]
      apply Part.simple
      unfold textGlobal textName constantScope
      safeParts
    split at h <;> try contradiction
    obtain ⟨_,hv,h⟩ := Option.bind_eq_some_iff.mp h
    have ok := literal hv
    rw [← Option.some.inj h]
    apply Part.simple
    unfold constantName constantScope
    safeParts
  · obtain ⟨⟨b,_⟩,hb,h⟩ := List.mem_filterMap.mp h
    obtain ⟨call,hc,h⟩ := Option.bind_eq_some_iff.mp h
    exact .simple (report h (placed b (List.fst_mem_of_mem_zipIdx hb) call hc))
  · rw [h]
    apply Part.simple
    simp only [fnName,reg]
    safeParts
    all_goals split <;> safeParts
    all_goals first | (change OK "define "; decide +kernel) | (split <;> safeParts)
  · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
    exact block_part _ _ _ _ _ _ _ _ _ _ f l h
  · rw [h]
    apply Part.simple
    safeParts
end VastitasOracle.FlowOriginMarks
