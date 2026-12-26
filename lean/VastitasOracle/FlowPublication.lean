import VastitasOracle.FlowPieces
import VastitasOracle.FlowRefinement
import VastitasKernel.LLVM.Emission

set_option autoImplicit false

namespace VastitasOracle.FlowPublication
open VastitasKernel LLVM LLVM.ExactFlow LLVM.ExactFlow.Framing LLVM.ExactLibrary
open ResourceSource

private theorem digit : ∀ i : Fin 16,
    utf (String.singleton (Char.ofNat (Bytes.hexDigit i.val).toNat)) = [Bytes.hexDigit i.val] := by
  decide +kernel

theorem escape_text (bs : Octets) : ∃ s, utf s = Bytes.escape bs := by
  induction bs with
  | nil => exact ⟨"",rfl⟩
  | cons b bs ih =>
    obtain ⟨s,hs⟩ := ih
    have bound : b.toNat < 256 := b.toNat_lt_size
    let hi : Fin 16 := ⟨b.toNat / 16,by omega⟩
    let lo : Fin 16 := ⟨b.toNat % 16,by omega⟩
    refine ⟨"\\" ++ (String.singleton (Char.ofNat (Bytes.hexDigit hi.val).toNat) ++
      (String.singleton (Char.ofNat (Bytes.hexDigit lo.val).toNat) ++ s)),?_⟩
    rw [utf_append,utf_append,utf_append,digit hi,digit lo,hs]
    rfl

theorem quote_text (bs : Octets) : ∃ s, utf s = Bytes.quote bs := by
  obtain ⟨s,hs⟩ := escape_text bs
  exact ⟨"\"" ++ (s ++ "\""),by rw [utf_append,utf_append,hs]; rfl⟩

/-- Conversion to a String cannot itself be the reason for refusal. -/
theorem print_text (c : Code) : ∃ s, utf s = c.print := by
  obtain ⟨t,ht⟩ := quote_text c.header.triple.bytes
  obtain ⟨d,hd⟩ := quote_text c.header.dataLayout.bytes
  refine ⟨(((("target triple = " ++ t) ++ "\ntarget datalayout = ") ++ d) ++ "\n") ++
    ("\n" ++ String.intercalate "\n" (c.bodyLines.map Line.text) ++ "\n"),?_⟩
  rw [utf_append,utf_append,utf_append,utf_append,utf_append,ht,hd]
  rfl

def SafeName (s : String) : Prop :=
  ¬ "; flow -> ".toList <:+: s.toList ∧ ¬ "; block (".toList <:+: s.toList ∧
    ¬ "define i32 @main() {".toList <:+: s.toList

theorem identifier_safe {s : String} (ok : Checker.Internal.validName s = true) : SafeName s := by
  have space : ' ' ∉ s.toList := by
    unfold Checker.Internal.validName at ok
    cases h : s.toList with
    | nil => simp
    | cons a as' =>
      rw [h] at ok
      simp only [Bool.and_eq_true, List.all_eq_true] at ok
      intro mem
      cases List.mem_cons.mp mem with
      | inl ha =>
        subst a
        exact absurd ok.1 (by decide)
      | inr ha => exact absurd (ok.2 _ ha) (by decide)
  exact ⟨fun h => space (h.subset (by decide)),fun h => space (h.subset (by decide)),
    fun h => space (h.subset (by decide))⟩

variable {json : Lean.Json} {main : Bool} {header : TargetHeader} {req : Wire.CheckedInput json main}

/-- This fact uses translation alone, before any text is read. -/
theorem before_read (a : Artifact req header) :
    a.model.valid = true ∧ a.model.functions.size ≤ 4096 ∧
    a.model.entry = a.exe.entry ∧ a.model.outputs = a.linked.outputs ∧
    (∀ call ∈ a.model.primitives.toList, Indexed.Core.Semantics.PrimitiveCall.decode call.encode = some call) := by
  have v := FlowRefinement.translate_valid a.lowered
  obtain ⟨_,entry,outputs⟩ := FlowRefinement.translate_frame a.lowered
  refine ⟨v,Code.function_bound v,entry,outputs,?_⟩
  simp only [Code.valid, Code.validFrame, Bool.and_eq_true, List.all_eq_true] at v
  exact fun call mem => eq_of_beq (v.1.1.2 call mem)

private theorem unchanged {α β : Type} {xs : Array α} {init : β} {step : β → α → β}
    (same : ∀ i : Fin xs.size, ∀ acc, step acc xs[i] = acc) : xs.foldl step init = init :=
  Array.foldl_induction (fun _ b => b = init) rfl (fun i b h => (same i b).trans h)

/-- Translation populates the pool only at an invoke. In particular the
unprinted diagonal counterexample cannot be an artifact, even before parsing. -/
theorem no_dormant (a : Artifact req header) (noneUsed : a.model.effects = false) :
    a.model.diagonals = #[] := by
  have src : a.model.diagonals = (diagonalTables a.exe).1 := by
    have h := a.lowered
    simp only [translate, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := h
    exact congrArg Code.diagonals h.symm
  have mapped := Support.array_list_mapM (FlowRefinement.translate_module a.lowered).2.2.2
  rw [src]
  unfold diagonalTables
  refine congrArg Prod.fst (a₂ := ((#[], ∅) : Array (List UInt64) × Std.HashMap (List UInt64) Nat)) ?_
  apply unchanged
  intro i pool
  apply unchanged
  intro j accum
  have existsFn := Support.mapM_some_getElem? mapped
    (show a.exe.functions.toList[i.val]? = some a.exe.functions[i] from by simp)
  obtain ⟨fn,hit,translated⟩ := existsFn
  obtain ⟨_,_,_,_,blocks⟩ := FlowRefinement.translate_function translated
  obtain ⟨blk,found,lowered⟩ := blocks j.val _ (Array.getElem?_eq_getElem j.isLt)
  obtain ⟨_,_,_,_,_,exit⟩ := FlowRefinement.translate_block lowered
  have pureFn := (List.any_eq_false.mp noneUsed) fn (List.mem_of_getElem? hit)
  have pureB := (List.any_eq_false.mp (Bool.eq_false_iff.mpr pureFn)) blk
    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? found))
  dsimp only at pureB ⊢
  generalize a.exe.functions[i].blocks[j].term = term at exit ⊢
  generalize blk.exit = out at exit pureB
  cases exit <;> first | rfl | exact (pureB rfl).elim

/-- Track an exported comment back to the execution function chosen by
exportNames, independently of the canonical byte check. -/
theorem exported_owner (a : Artifact req header) (fn : Func) (mem : fn ∈ a.model.functions.toList)
    (s : String) (name : fn.exported = some s) :
    a.exe.entry = none ∧ ∃ f ∈ a.exe.functions, f.id.owner.name = s := by
  have mapped := (FlowRefinement.translate_module a.lowered).2.2.2
  obtain ⟨f,_,hf⟩ := Support.mapM_some_mem (Support.array_list_mapM mapped) _ mem
  simp only [translateFn, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at hf
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := hf
  change (exportNames req a.exe)[f.coreId]?.join = some s at name
  have empty : a.exe.entry = none := by
    cases h : a.exe.entry with
    | none => rfl
    | some i => simp [exportNames,h] at name
  refine ⟨empty,?_⟩
  simp only [exportNames,empty,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
    Array.getElem?_map] at name
  cases found : a.exe.functions[f.coreId]? with
  | none => simp [found] at name
  | some g =>
    rw [found] at name
    simp only [Option.map_some,Option.join_some] at name
    split at name
    · exact ⟨g,Array.mem_of_getElem? found,Option.some.inj name⟩
    · contradiction

theorem export_safe (a : Artifact req header)
    (names : ∀ f ∈ a.exe.functions, Checker.Internal.validName f.id.owner.name = true) :
    ∀ f ∈ a.model.functions.toList, ∀ s, f.exported = some s → SafeName s := by
  intro f mem s eq
  obtain ⟨_,g,hg,rfl⟩ := exported_owner a f mem s eq
  exact identifier_safe (names g hg)

def model : Emission.Output json header → Code
  | .program a .. => a.model
  | .library a .. => a.model

/-- Necessary conditions for both constructors of the published output.
This is an inversion of the publication witness, not a preflight result. -/
theorem published (o : Emission.Output json header) :
    (model o).valid = true ∧ utf o.text = (model o).print ∧
    (model o).print.length ≤ maxBytes ∧ Components (model o) := by
  cases o with
  | program _ _ read | library _ _ read => exact (parse_iff_components ..).mp read

end VastitasOracle.FlowPublication
