import VastitasOracle.FlowDataPrelude
import VastitasOracle.FlowOriginMarksBody
import VastitasOracle.FlowTrace
import VastitasOracle.FlowWiresOutputs

set_option autoImplicit false

namespace VastitasOracle.FlowDormant
open VastitasKernel LLVM ExactFlow Framing FlowPieces

/-- With no storage effects, removing the pool changes neither the checks
of the blocks nor the storage declarations. -/
private theorem erase_valid {c : Code} (v : c.valid = true) (off : c.effects = false) :
    { c with diagonals := #[] }.valid = true := by
  simp only [Code.valid,Code.validFrame,Code.validStorage,Bool.and_eq_true] at v ⊢
  refine ⟨⟨⟨⟨⟨⟨⟨v.1.1.1.1.1.1.1,⟨by rfl,v.1.1.1.1.1.1.2.2⟩⟩,
    v.1.1.1.1.1.2⟩,?_⟩,v.1.1.1.2⟩,v.1.1.2⟩,v.1.2⟩,?_⟩
  · have entry := v.1.1.1.1.2
    cases e : c.entry <;> rw [e] at entry <;> exact entry
  · simp only [Code.effects,Func.effects,List.any_eq_false] at off
    apply List.all_eq_true.mpr
    intro f hf
    have old := Bool.and_eq_true_iff.mp (List.all_eq_true.mp v.2 f hf)
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,old.2⟩
    intro b hb
    have none := List.any_eq_false.mp (Bool.eq_false_iff.mpr (off f hf)) b hb
    have checks := List.all_eq_true.mp old.1 b hb
    cases e : b.exit <;> rw [e] at none checks <;> first | contradiction | exact checks

private theorem same_front {c : Code} (off : c.effects = false) :
    { c with diagonals := #[] }.preludeLines = c.preludeLines := by
  have none : { c with diagonals := #[] }.effects = false := off
  simp only [Code.preludeLines,Code.storageLines,off,none,Bool.not_false,↓reduceIte]
  rfl

private theorem head_eq {m xs a b : Octets} {as bs : List Octets} (ne : m ≠ [])
    (one : Layout m xs (a :: as)) (two : Layout m xs (b :: bs)) : a = b :=
  (List.cons.inj (((cut_iff ne).mpr one).symm.trans ((cut_iff ne).mpr two))).1

private theorem identify {c : Code} (placed : ∀ f ∈ c.functions.toList, FlowReports.Placed f) (parts : Components c) (named : FlowOriginMarks.Named c)
    (ne : c.bodyLines ≠ []) : Prelude (front c) c := by
  obtain ⟨x,_,s,_,hm,hf,_,_,pre⟩ := parts
  rw [body_eq c ne] at hm
  have eq := head_eq (by decide) hm
    (joined (by decide) (by decide) _ (by simp) (FlowOriginMarks.outer placed named) (module_end c))
  rw [eq] at hf
  have es := head_eq (by decide) hf
    (joined (by decide) (by decide) (pieces c) (by simp [FlowPieces.pieces])
      (FlowOriginMarks.inner placed named) (pieces_end c))
  have textEq := congrArg text es
  rw [text_utf,text_utf] at textEq
  rwa [← Option.some.inj textEq]

private theorem empty {c : Code} (parts : Components c) (blank : c.bodyLines = []) :
    c.diagonals = #[] := by
  obtain ⟨x,_,s,_,hm,hf,_,_,pre⟩ := parts
  rw [body,blank] at hm
  have eq : x = [10,10] := head_eq (bs := []) (by decide) hm
    (.data (by decide +kernel) (.data (by decide +kernel) .empty))
  rw [eq] at hf
  have es : utf s = utf "\n\n" := head_eq (bs := []) (by decide) hf
    (.data (by decide +kernel) (.data (by decide +kernel) .empty))
  have textEq := congrArg text es
  rw [text_utf,text_utf] at textEq
  rw [Option.some.inj textEq] at pre
  have split : "\n\n".splitOn "\n" = ["","",""] := by
    have h := FlowSplit.splitOn_intercalate "\n" ["","",""] (by decide)
      ⟨'\n', [], rfl, by decide⟩ (by simp)
    simpa using h
  have b : FlowData.Runs [[]] #[] #[] #[] #[] #[] #[] #[] #[] := FlowData.Runs.blank (by decide)
  have none : Steps diagonalStep ["","",""] #[] #[] := (b.append (b.append b)).diagonals
  have parsed := (diagonals_iff _ _).mpr pre.2.2.2
  have no : readDiagonals "\n\n" = some #[] := (diagonals_iff _ _).mpr (split ▸ none)
  exact Option.some.inj (parsed.symm.trans no)

/-- If storage is disabled the printer omits the entire pool. A successful
canonical read therefore forces the pool of diagonal tables to be empty. -/
theorem necessary {c : Code} (v : c.valid = true) (parts : Components c)
    (named : FlowOriginMarks.Named c) (off : c.effects = false) : c.diagonals = #[] := by
  by_cases blank : c.bodyLines = []
  · exact empty parts blank
  have actual := identify (FlowReports.all_placed v) parts named blank
  let erased := { c with diagonals := #[] }
  have ok : erased.valid = true := erase_valid v off
  have split := FlowMachine.front_split c (FlowOriginMarks.no_lf v)
  rw [← same_front off] at split
  have expected : Prelude (front c) erased :=
    FlowData.printed_prelude ok parts.outputs_bound (FlowWires.output_indices ok)
      (by simp [erased]) (fun _ => rfl) split
  have old := (diagonals_iff _ _).mpr actual.2.2.2
  have new := (diagonals_iff _ _).mpr expected.2.2.2
  exact Option.some.inj (old.symm.trans new)

end VastitasOracle.FlowDormant
