import VastitasOracle.FlowMachine
import VastitasOracle.FlowWiresValid
import VastitasOracle.FlowDataTables
set_option autoImplicit false

namespace VastitasOracle.FlowWires
open VastitasKernel LLVM ExactLibrary ExactFlow Framing

theorem names_text (ks : List Kind) : (names ks).text = String.intercalate ", " (ks.map Kind.name) := by
  simp [Line.text,names,FlowData.join_separated,Function.comp_def]

theorem names_fields (ks : List Kind) : fields (names ks).text = ks.map Kind.name := by
  rw [names_text]
  cases ks with
  | nil => rfl
  | cons k ks =>
    have ok : ∀ k : Kind, k.name ≠ "" ∧ ',' ∉ k.name.toList := by
      intro k
      cases k with
      | pair p => cases p <;> decide
      | real f | complex f => cases f <;> decide
      | _ => decide
    have nonempty : String.intercalate ", " ((k::ks).map Kind.name) ≠ "" := by
      cases ks with
      | nil => simpa using (ok k).1
      | cons x xs => simp [String.intercalate_cons_cons,(ok k).1]
    rw [fields, ite_eq_right (by simpa using nonempty)]
    refine FlowSplit.splitOn_intercalate _ _ (by simp) ⟨',',[' '],rfl,by decide⟩ ?_
    rintro _ h bad
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact (ok x).2 (bad.subset (by decide))

theorem names_read (ks : List Kind) : (fields (names ks).text).mapM readKind = some ks := by
  rw [names_fields]
  induction ks with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.mapM_cons,readKind_name,ih]
    rfl

theorem read_signature (ks : List Kind) :
    (do
      let s ← strip (Line.text (names ks ++ [")"])) "" ")"
      (fields s).mapM readKind) = some ks := by
  have h := FlowData.strip "" (names ks).text ")"
  rw [String.empty_append] at h
  simp only [Line.text,String.join_append,String.join_cons,String.join_nil,String.append_empty]
  rw [show strip (String.join (names ks) ++ ")") "" ")" = _ from h]
  exact names_read ks

theorem read_slot (i s : Nat) (hs : s < 100000) : readSlot i (reg i s).text = some s := by
  have back := FlowData.indexOf (s!"%b{i}v") s hs
  rw [readSlot,← back]
  congr 1


def leg (dst s : Nat) (l : Nat × Array Nat) : String :=
  (reg l.1 (l.2[s]?.getD 0)).text ++ ", %e" ++ (toString l.1 ++ "_" ++ toString dst)

def legStep (i : Nat) (part : String) (inputs : PhiInputs) : Option (ForInStep PhiInputs) := do
  let [value,label] := part.splitOn ", %e" | none
  let [origin,target] := label.splitOn "_" | none
  let pred ← indexOf origin ""
  guard ((← indexOf target "") == i)
  let arg ← readSlot pred value
  return .yield (inputs.insert (pred,i) ((inputs.getD (pred,i) #[]).push arg))

theorem leg_step (dst s : Nat) (l : Nat × Array Nat) (w : PhiInputs)
    (hd : dst < 100000) (hl : l.1 < 100000 ∧ l.2[s]?.getD 0 < 100000) :
    legStep dst (leg dst s l) w = some (.yield (write dst s w l)) := by
  have comma := FlowData.decimal_safe (c := ',') (by decide)
  simp at comma
  have us := FlowData.decimal_safe (c := '_') (by decide)
  have origin := FlowData.indexOf "" _ hl.1
  have target := FlowData.indexOf "" _ hd
  rw [String.empty_append] at origin target
  rw [legStep,leg, FlowSplit.splitOn_simple _ _ _ ',' [' ','%','e'] rfl
    (by simp [Line.text,reg,comma]) (by simp [comma])]
  have split := FlowSplit.splitOn_simple (toString l.1) "_" (toString dst) '_' [] rfl (us _) (us _)
  simp only [split,origin,target,bind,Option.bind_some,guard,beq_self_eq_true,↓reduceIte,
    pure,read_slot _ _ hl.2]
  rfl

theorem leg_loop (dst s : Nat) (legs : Row) (w : PhiInputs)
    (hd : dst < 100000) (hl : ∀ l ∈ legs, l.1 < 100000 ∧ l.2[s]?.getD 0 < 100000) :
    forIn (legs.map (leg dst s)) w (legStep dst) = some (legs.foldl (write dst s) w) := by
  induction legs generalizing w with
  | nil => rfl
  | cons l ls ih =>
    rw [List.map_cons,List.forIn_cons,leg_step _ _ _ _ hd (hl _ (by simp)),List.foldl_cons]
    exact ih _ (fun _ h => hl _ (.tail _ h))

def phiText (i slot : Nat) (k : Kind) (legs : Row) :=
  k.abi ++ " [ " ++ String.intercalate " ], [ " (legs.map (leg i slot)) ++ " ]"

theorem legs_split (dst s : Nat) (legs : Row) (ne : legs ≠ []) :
    (String.intercalate " ], [ " (legs.map (leg dst s))).splitOn " ], [ " = legs.map (leg dst s) := by
  apply FlowSplit.splitOn_intercalate_second _ _ (by simp [ne]) ' ' ']' [',',' ','[',' '] rfl (by decide)
  intro _ h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  have close := FlowData.decimal_safe (c := ']') (by decide)
  simp at close
  simp [leg,Line.text,reg,close]


theorem reg_type (k : Kind) : k.abi ∈ registerTypes := by
  cases k with
  | pair p => cases p <;> decide
  | real f | complex f => cases f <;> decide
  | _ => decide

private theorem ty_unique (k : Kind) (t : String) (ht : t ∈ registerTypes)
    (bt : (k.abi ++ " [ ").toList <+: (t ++ " [ ").toList ∨
      (t ++ " [ ").toList <+: (k.abi ++ " [ ").toList) : t = k.abi := by
  have abi := reg_type k
  generalize k.abi = a at *
  simp only [registerTypes,List.mem_cons,List.not_mem_nil,or_false] at ht abi
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases abi with rfl|rfl|rfl|rfl|rfl|rfl <;>
    revert bt <;> decide


theorem phi_type (k : Kind) (rest : String) :
    registerTypes.find? (fun ty => (k.abi ++ " [ " ++ rest).startsWith (ty ++ " [ ")) =
      some k.abi := by
  have hit : (k.abi ++ " [ " ++ rest).startsWith (k.abi ++ " [ ") := by simp
  cases h : registerTypes.find? _ with
  | none => exact (List.find?_eq_none.mp h _ (reg_type k) hit).elim
  | some t =>
    have other : (k.abi ++ " [ " ++ rest).startsWith (t ++ " [ ") := by have z := List.find?_some h; exact z
    exact congrArg some (ty_unique k t (List.mem_of_find?_eq_some h)
      (List.prefix_or_prefix_of_prefix (String.startsWith_string_iff.mp hit)
        (String.startsWith_string_iff.mp other)))

theorem phi_read (dst s : Nat) (k : Kind) (legs : Row) (w : PhiInputs) (ne : legs ≠ [])
    (hd : dst < 100000) (hl : ∀ l ∈ legs, l.1 < 100000 ∧ l.2[s]?.getD 0 < 100000) :
    readPhi dst w (phiText dst s k legs) = some (legs.foldl (write dst s) w) := by
  let tail := String.intercalate " ], [ " (legs.map (leg dst s))
  have hit := phi_type k (tail ++ " ]")
  rw [←String.append_assoc] at hit
  unfold tail at hit
  have step := leg_loop dst s legs w hd hl
  unfold readPhi phiText
  simp only [hit,Option.bind_eq_bind,Option.bind_some,Option.pure_def,FlowData.strip,legs_split dst s legs ne]
  change (forIn _ _ (legStep dst)).bind some = _
  rw [step]; rfl

def legLine (i s : Nat) (e : Nat × Array Nat) : Line :=
  "[ " :: reg e.1 (e.2[s]?.getD 0) ++ ", %" :: edgeLabel e.1 i ++ [" ]"]

def phiLine (i : Nat) (legs : Row) (t : Kind × Nat) : Line :=
  "  " :: reg i t.2 ++ [" = phi ",t.1.abi," "] ++ separated ", " (legs.map (legLine i t.2))

def phis (i : Nat) (b : Block) (legs : Row) :=
  if i == 0 then [] else b.params.zipIdx.map (phiLine i legs)

private theorem joined_legs (i s : Nat) (legs : Row) (ne : legs ≠ []) :
    String.join (separated ", " (legs.map (legLine i s))) =
      "[ " ++ String.intercalate " ], [ " (legs.map (leg i s)) ++ " ]" := by
  have head (x : Nat × Array Nat) :
      String.join (legLine i s x) = "[ " ++ leg i s x ++ " ]" := by
    simp [legLine,edgeLabel,leg,Line.text,String.append_assoc]
    rw [←String.append_assoc]; rfl
  induction legs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simpa [separated] using head x
    | cons y ys =>
      rw [List.map_cons,separated,String.join_append,head,String.join_cons,ih (by simp)] <;> try simp
      all_goals simp [String.append_assoc]
      rw [←String.append_assoc,←String.append_assoc]; rfl

theorem phi_text (i s : Nat) (k : Kind) (legs : Row) (ne : legs ≠ []) :
    (phiLine i legs (k,s)).text =
      "  " ++ (reg i s).text ++ " = " ++ ("phi " ++ phiText i s k legs) := by
  simp only [phiLine,Line.text,String.join_cons,String.join_append,String.join_nil,
    joined_legs i s legs ne,phiText,String.append_empty,String.append_assoc]
  rfl

theorem phi_split (i s : Nat) (k : Kind) (legs : Row) (ne : legs ≠ []) :
    (phiLine i legs (k,s)).text.splitOn " = " =
      ["  " ++ (reg i s).text,"phi " ++ phiText i s k legs] := by
  rw [phi_text i s k legs ne]
  have eq := FlowData.decimal_safe (c := '=') (by decide)
  simp at eq
  apply FlowData.split_second _ _ _ ' ' '=' [' '] rfl (by decide)
  · simp [reg,Line.text,eq]
  · have abi : '=' ∉ k.abi.toList := by
      have mem := reg_type k
      generalize k.abi = a at *
      simp [registerTypes] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have clean : '=' ∉ (String.intercalate " ], [ " (legs.map (leg i s))).toList := by
      apply FlowData.intercalate_safe (by decide)
      intro x hx
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
      simp [leg,Line.text,reg,eq]
    simp at clean
    simp [phiText,clean,abi]

set_option maxHeartbeats 600000 in
theorem phi_step (c : Scanned) (fn i s : Nat) (k : Kind) (params : List Kind)
    (legs : Row) (w : PhiInputs) (ne : legs ≠ []) (nz : i ≠ 0)
    (hi : i < 100000) (hs : s < 100000) (hp : s < params.length)
    (hl : ∀ l ∈ legs, l.1 < 100000 ∧ l.2[s]?.getD 0 < 100000) :
    FlowMachine.row c fn i params (phiLine i legs (k,s)).text (FlowMachine.initial w) =
      some (.yield (FlowMachine.initial (legs.foldl (write i s) w))) := by
  let line := (phiLine i legs (k,s)).text
  have start : line.startsWith "  %b" := by
    unfold line
    rw [phi_text _ _ _ _ ne]
    apply String.startsWith_string_iff.mpr
    simp [Line.text,reg]
  have matchi : line.startsWith (s!"  %b{i}v") := by
    unfold line
    rw [phi_text _ _ _ _ ne]
    change _root_.String.startsWith _ ("  %b" ++ toString i ++ "v") = true
    apply String.startsWith_string_iff.mpr
    simp [Line.text,reg]
  have pre := FlowData.apart start
  have notBase : line.startsWith "  %base" = false := by
    rw [String.startsWith_string_eq_false_iff]
    intro bad
    have d := FlowData.decimal_safe (c := 'a') (by decide) i
    have p := List.prefix_or_prefix_of_prefix (String.startsWith_string_iff.mp matchi) bad
    change ("  %b" ++ toString i ++ "v").toList <+: _ ∨ _ <+: ("  %b" ++ toString i ++ "v").toList at p
    exact p.elim (fun h => (show 'v' ∉ "  %base".toList by decide) (h.subset (by simp)))
      (fun h => (show 'a' ∉ ("  %b" ++ toString i ++ "v").toList by simp at d; simp [d]) (h.subset (by decide)))
  have nonzero : (i != 0) = true := bne_iff_ne.mpr nz
  have lhs := FlowData.strip "  " (reg i s).text ""
  have rhs := FlowData.strip "phi " (phiText i s k legs) ""
  rw [String.append_empty] at lhs rhs
  have ph : ("phi " ++ phiText i s k legs).startsWith "phi " := by simp
  change FlowMachine.row c fn i params line _ = _
  have eq : line.splitOn " = " = _ := phi_split i s k legs ne
  simp only [FlowMachine.initial,FlowMachine.row,pre "  %cmp" (by decide),
    pre "  %ok" (by decide),pre "  %cell" (by decide),pre "  %in" (by decide),
    notBase,pre "  %row" (by decide),pre "  %zero" (by decide),
    pre "  %product" (by decide),pre "  %quotient" (by decide),List.any_cons,List.any_nil,
    Bool.false_or,Bool.false_eq_true,↓reduceIte,matchi,eq,lhs,rhs,ph,
    Option.bind_eq_bind,Option.bind_some,read_slot _ _ hs,nonzero,
    guard,hp,decide_true,Bool.and_self,Option.pure_def,phi_read _ _ _ _ _ ne hi hl]
  rfl

theorem phis_steps (c : Scanned) (fn : Nat) (f : Func) (i : Nat) (b : Block) (w : PhiInputs)
    (hi : i < 100000) (hp : b.params.length ≤ 100000)
    (ne : i ≠ 0 → (predecessors f)[i]?.getD [] ≠ [])
    (hl : ∀ l ∈ (predecessors f)[i]?.getD [], ∀ s : Nat,
      l.1 < 100000 ∧ l.2[s]?.getD 0 < 100000) :
    Steps (FlowMachine.row c fn i b.params) ((phis i b ((predecessors f)[i]?.getD [])).map Line.text)
      (FlowMachine.initial w) (FlowMachine.initial (collect f w (b,i))) := by
  simp only [phis,collect,beq_iff_eq]
  split
  · exact .nil
  rename_i nz
  have lt : ∀ t ∈ b.params.zipIdx, t.2 < b.params.length := by
    rintro ⟨k,s⟩ h
    exact (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp h)).choose
  generalize b.params.zipIdx = ps at *
  induction ps generalizing w with
  | nil => exact .nil
  | cons t ts ih =>
    have hs := lt t (by simp)
    exact .cons (phi_step c fn i t.2 t.1 b.params _ w (ne nz) nz hi (by omega) hs
      (fun x h => hl x h t.2)) (ih _ (fun _ h => lt _ (.tail _ h)))


theorem slot_count {fs : Array Signature} {b : Block} {slots : Array Kind}
    (h : b.slotKinds fs = some slots) : slots.size = b.params.length + b.ops.length := by
  simp only [Block.slotKinds,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨r,m,rfl⟩ := h
  simp [(Support.mapM_some_index m).1]

theorem phi_bounds {fs : Array Signature} {f : Func} (valid : validFn fs f = true) (i : Nat) :
    ∀ l ∈ (predecessors f)[i]?.getD [], ∀ s : Nat,
      l.1 < 100000 ∧ l.2[s]?.getD 0 < 100000 := by
  refine predecessors_all f i _ ?_
  intro src b at_ e he s
  obtain ⟨_,bound,all⟩ := typed valid
  have lt := (Array.getElem?_eq_some_iff.mp at_).choose
  obtain ⟨len,slots,has,_,_,ex⟩ := all _ _ at_
  obtain ⟨_,_,_,arg⟩ := ex _ he
  have small := slot_count has
  unfold maxBlocks maxSlots at bound
  unfold maxSlots at len
  simp only [List.getElem?_toArray]
  constructor
  · omega
  cases h : e.args[s]? with
  | none => exact Nat.zero_lt_succ _
  | some x =>
    obtain ⟨k,_,hk⟩ := Support.mapM_some_getElem? arg h
    have ix := (Array.getElem?_eq_some_iff.mp hk).choose
    change x < 100000
    omega

theorem phis_valid (c : Scanned) (fn : Nat) {fs : Array Signature} {f : Func}
    (valid : validFn fs f = true) {i : Nat} {b : Block} (hit : f.blocks[i]? = some b)
    (w : PhiInputs) :
    Steps (FlowMachine.row c fn i b.params) ((phis i b ((predecessors f)[i]?.getD [])).map Line.text)
      (FlowMachine.initial w) (FlowMachine.initial (collect f w (b,i))) := by
  obtain ⟨_,bound,all⟩ := typed valid
  have lt := (Array.getElem?_eq_some_iff.mp hit).choose
  have small := (all _ _ hit).1
  unfold maxBlocks maxSlots at bound
  unfold maxSlots at small
  exact phis_steps c fn f i b w (by omega) (by omega) (nonempty valid hit) (phi_bounds valid i)
end VastitasOracle.FlowWires
