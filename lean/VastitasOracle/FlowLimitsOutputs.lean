import VastitasOracle.FlowData
set_option autoImplicit false
namespace VastitasOracle.FlowLimits
open VastitasKernel LLVM ExactFlow ExactLibrary

def block (n i : Nat) : Block :=
  if i = 0 then ⟨[], [.unit], .jump ⟨1,[0]⟩⟩
  else if i = n then ⟨[.unit],[],.fail none⟩
  else ⟨[.unit],[],.jump ⟨i+1,[0]⟩⟩

def chain (n : Nat) : Func := ⟨.status,((List.range (n+1)).map (block n)).toArray,none⟩
def observed (n : Nat) : Code :=
  { header := ⟨⟨[65],by decide⟩,⟨[65],by decide⟩⟩
    functions := #[chain n]
    entry := some 0
    outputs := ((List.range n).map fun i => (i+1,none)).toArray }

theorem lookup (n i : Nat) (h : i ≤ n) : (chain n).blocks[i]? = some (block n i) := by
  simp [chain,List.getElem?_range (show i < n + 1 by omega)]

private theorem run {σ α : Type} {n : Nat} {g : Nat → α} {s : σ}
    {step : α → σ → Id (ForInStep σ)} {out : Id σ}
    (loop : forIn ((List.range n).map g) s step = out)
    (inv : Nat → σ → Prop) (init : inv 0 s)
    (ok : ∀ i, i < n → ∀ t, inv i t → ∃ u, step (g i) t = .yield u ∧ inv (i+1) u) :
    inv n out := by
  subst out
  suffices ∀ m i, i + m = n → ∀ a, inv i a → inv n (forIn ((List.range' i m).map g) a step) by
    rw [List.range_eq_range']
    exact this n 0 (by omega) _ init
  intro m
  induction m with
  | zero => intro i h a ha; rw [←h]; exact ha
  | succ m ih =>
    intro i h a ha
    obtain ⟨u,hu,good⟩ := ok i (by omega) _ ha
    rw [List.range'_succ,List.map_cons,List.forIn_cons,hu]
    exact ih _ (by omega) u good

theorem entry (n : Nat) : (observed n).validEntry 0 = true := by
  simp only [Code.validEntry,Id.run,←Array.forIn_toList]
  rw [show (observed n).functions[0]? = some (chain n) from rfl]
  have hp : (chain n).params = some [] := by rw [Func.params,lookup n _ (by omega)]; rfl
  simp only [hp,show (some ([] : List Kind) == some [] && [Kind.int,.status].contains (chain n).result) = true from rfl,↓reduceIte]
  generalize loop : forIn (m := Id) (observed n).outputs.toList ((none,0,0) : Option Bool × Nat × Nat) _ = out
  simp only [observed,List.toList_toArray] at loop
  have h := run loop (fun i s => s = (none,i,0)) rfl (by
    intro i hi t ht
    subst t
    refine ⟨(none,i+1,0),?_,rfl⟩
    simp only [lookup n _ hi,block,Nat.succ_ne_zero,↓reduceIte]
    split <;> simp [maxLabelBytes,pure])
  rw [show out = (none,n,0) from h]
  rfl


private theorem zips (g : Nat → Block) (n : Nat) :
    ((List.range n).map g).zipIdx = (List.range n).map fun i => (g i,i) := by
  rw [List.range_eq_range']
  suffices ∀ k, ((List.range' k n).map g).zipIdx k = (List.range' k n).map fun i => (g i,i) from this 0
  induction n with
  | zero => intros; rfl
  | succ n ih => intro k; simp [List.range'_succ,List.zipIdx_cons,ih]

private abbrev State := Option Bool × Array Bool × List Nat × Nat
private def Inv (n i : Nat) (s : State) : Prop :=
  s.1 = none ∧ (i ≤ n → s.2.1.size = n+1 ∧ s.2.1[i]? = some true ∧ s.2.2.2 = i*2)

theorem fn (n : Nat) (lo : 0 < n) (hi : n ≤ 5000) (fs : Array Signature) : validFn fs (chain n) = true := by
  have size : (chain n).blocks.size = n+1 := by simp [chain]
  have top : (0 < (chain n).blocks.size && (chain n).blocks.size ≤ maxBlocks) = true := by
    simp [size,maxBlocks,maxSlots]; omega
  have xs : (chain n).blocks.toList.zipIdx = (List.range (n+1)).map fun i => (block n i,i) := by
    simp [chain,zips]
  simp only [validFn,top,↓reduceIte,Id.run,xs]
  rw [size]
  generalize loop : forIn (m := Id) ((List.range (n+1)).map fun i => (block n i,i)) ((none,_,[],0) : State) _ = out
  have h := run loop (Inv n) (by simp [Inv,Nat.add_comm]) (by
    intro i h t inv
    obtain ⟨sz,ix,work⟩ := inv.2 (by omega)
    by_cases last : i = n
    · subst i
      refine ⟨(none,t.2.1,t.2.2.1,n*2+1),?_,by simp [Inv,Nat.not_succ_le_self]⟩
      have limit : n*2+1 ≤ Limits.elaborationWork := by
        have : Limits.elaborationWork = 1000000 := rfl
        omega
      simp [block,Nat.ne_of_gt lo,ix,work,Block.slotKinds,Exit.edges,limit,maxSlots,pure,bind]
    · refine ⟨(none,t.2.1.set! (i+1) true,t.2.2.1,i*2+2),?_,?_⟩
      · have limit : i*2+1+1 ≤ Limits.elaborationWork := by
          have : Limits.elaborationWork = 1000000 := rfl
          omega
        have nxt := lookup n (i+1) (by omega)
        have pm : (block n (i+1)).params = [.unit] := by simp only [block,Nat.succ_ne_zero,↓reduceIte]; split <;> rfl
        generalize block n (i+1) = dst at nxt pm
        by_cases zero : i = 0
        · subst i
          simp [block,ix,work,Block.slotKinds,Exit.edges,maxSlots,nxt,Op.result,Op.inputs,pm,bind,pure]
          decide
        · simp [block,last,zero,ix,work,Block.slotKinds,Exit.edges,limit,maxSlots,nxt,pm,bind,pure,Nat.not_succ_le_self]
      · simp [Inv,Array.set!,Array.getElem?_setIfInBounds,sz,Nat.add_mul]
        omega)
  simp only [bind,h.1]
  rfl

theorem calls (n : Nat) : (chain n).callees = [] := by
  simp [Func.callees,chain]
  intro i _
  unfold block
  split <;> try split
  all_goals simp

theorem data (n : Nat) : (chain n).validData 0 #[] #[] = true := by
  simp [Func.validData,chain]
  intro i _
  by_cases h : i = 0
  · simp [block,h,Op.validPrimitive]
  · simp only [block,h,↓reduceIte]
    split <;> simp

theorem valid (n : Nat) (lo : 0 < n) (hi : n ≤ 5000) : (observed n).valid = true := by
  have ac : (observed n).callsEnd = true := by
    simp [Code.callsEnd,observed,calls]
  have st : (observed n).validStorage = true := by
    have noTransfer : (chain n).blocks.toList.any Block.usesTransfer = false := by
      simp only [chain,List.toList_toArray,List.any_eq_false, List.forall_mem_map]
      intro i _
      unfold block
      repeat' split
      all_goals intro impossible; cases impossible
    have exactCells : (chain n).exchangesMatch = true := by
      rw [Func.exchangesMatch,noTransfer]
      rfl
    simp [Code.validStorage,observed,calls,maxBytes,exactCells]
  have frame : (observed n).validFrame = true := by
    simp only [Code.validFrame,st,ac,show (observed n).entry = some 0 from rfl,entry]
    rfl
  rw [Code.valid,frame]
  change (true && ((chain n).validData 0 #[] #[] && validFn (observed n).signatures (chain n) && true)) = true
  rw [data,fn n lo hi]
  rfl

theorem outputs_rejected (n : Nat) (long : 4096 < n) (hi : n ≤ 5000) :
    (observed n).valid = true ∧ (observed n).outputs.size = n ∧
    readModule (observed n).print ≠ some (observed n) ∧
    parse (observed n).print ≠ some (observed n) := by
  have len : (observed n).outputs.size = n := by simp [observed]
  have many : 4096 < (observed n).outputs.size := len.symm ▸ long
  exact ⟨valid n (by omega) hi,len,
    fun h => Nat.not_le.mpr many ((readModule_iff_components _).mp h).2.2.outputs_bound,
    reject_many_outputs many⟩
end VastitasOracle.FlowLimits
