import VastitasOracle.FlowOriginMarksOps
import VastitasOracle.FlowOriginMarksTokens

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
  simp only [Code.preludeLines,primitiveLines,primitiveSymbol]
  safeParts
  all_goals first
    | with_reducible apply storage
    | (unfold declaration stepSymbol; safeParts)
    | (split <;> safeParts)
  all_goals first | with_reducible apply show_line | (unfold initializer; split <;> decide +kernel)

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

theorem function_tail (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable)
    (diagonals : Array (List UInt64)) (fn : Nat) (f : Func) (sites : Array (Nat × Option String)) :
    ∀ l ∈ (functionLines narrow fs tables diagonals fn f sites).tail, Part f l := by
  intro l hl
  simp only [functionLines,Id.run,pure,bind,List.cons_append,List.nil_append,List.tail_cons,
    List.mem_append,List.mem_singleton] at hl
  rcases hl with (((h | h) | h) | h) | h
  · split at h
    · obtain rfl := List.mem_singleton.mp h
      exact .note (by assumption)
    · contradiction
  · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨_,_,h⟩ := List.mem_filterMap.mp h
    split at h <;> try contradiction
    obtain ⟨_,hv,h⟩ := Option.bind_eq_some_iff.mp h
    have ok := literal hv
    rw [← Option.some.inj h]
    apply Part.simple
    unfold constantName constantScope
    safeParts
  · rw [h]
    apply Part.simple
    simp only [fnName,reg]
    safeParts
    all_goals split <;> safeParts
    all_goals change OK "define "; decide +kernel
  · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
    exact block_part _ _ _ _ _ _ _ _ _ _ f l h
  · rw [h]
    apply Part.simple
    safeParts
end VastitasOracle.FlowOriginMarks
