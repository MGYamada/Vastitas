import VastitasOracle.FlowCalls
set_option autoImplicit false
namespace VastitasOracle.FlowExact
open VastitasKernel LLVM ExactLibrary ExactFlow Framing FlowMachine FlowWires FlowCalls MidIR

def prefixReg (i : Nat) := "%b" ++ toString i ++ "v"

def refs : Step → List Nat
  | .apply _ as => as
  | .compare _ _ a b => [a,b]
  | _ => []

def argument (p : String) (n : Nat) := "ptr " ++ p ++ toString n
def vals (p : String) (xs : List Nat) := String.intercalate ", " (xs.map (argument p))
def argv (p : String) (fn i dst : Nat) (s : Step) :=
  if s.literal.isSome then "ptr @c" ++ (constantScope fn i).text ++ toString dst
  else vals p (refs s)

def rhs (p : String) (fn i dst : Nat) (s : Step) :=
  "call " ++ s.abi ++ " " ++ (symbol s.callee ++ "(" ++ (argv p fn i dst s ++ ")"))

def spelled (p : String) (fn i dst : Nat) (s : Step) :=
  "  " ++ (p ++ toString dst) ++ " = " ++ rhs p fn i dst s

theorem symbol_eq (s : Step) : (stepSymbol s).text = symbol s.callee := by
  have e : (stepName s).text = s.callee := by
    cases s with
    | compare sort op _ _ => cases sort <;> cases op <;> rfl
    | apply op _ => cases op <;> simp [Line.text,stepName,Step.callee,ExactOp.name] <;> rfl
    | _ => simp [Line.text,stepName]
  change String.join (stepName s) = _ at e
  simp [Line.text,stepSymbol,e,symbol,String.append_assoc]

theorem step_eq (s : Step) (fn i dst : Nat) :
    (stepLine s fn i dst).text = spelled (prefixReg i) fn i dst s := by
  have e (s : Step) : String.join (stepSymbol s) = symbol s.callee := symbol_eq s
  have regEq (x : Nat) : String.join (reg i x) = prefixReg i ++ toString x := by
    simp [reg,prefixReg,String.append_assoc]
  have act : String.join ∘ (fun x => "ptr " :: reg i x) = argument (prefixReg i) := by
    funext x; simp [regEq,argument,String.append_assoc]
  cases s <;> simp [stepLine, Line.text, spelled, rhs,e,regEq, FlowData.join_separated,
    act,argv,Step.literal,constantName,refs,vals,argument, String.intercalate_cons_cons,
    String.append_assoc] <;> rfl

def reserved := ['@','%',' ',';','.','=','(',')',',']
def Safe (s : String) := ∀ c ∈ reserved, c ∉ s.toList
instance (s : String) : Decidable (Safe s) := by unfold Safe; infer_instance

theorem callee_safe (s : Step) : Safe s.callee := by
  cases s with
  | compare sort op _ _ => cases sort <;> cases op <;> simp only [Step.callee] <;> decide +kernel
  | apply op _ =>
    cases op with
    | nat a | int a => cases a <;> simp only [Step.callee] <;> decide +kernel
    | pair e => cases e <;> simp only [Step.callee] <;> decide +kernel
    | project e b => cases e <;> cases b <;> simp only [Step.callee] <;> decide +kernel
    | fault tag => cases tag <;> simp only [Step.callee] <;> decide +kernel
    | faultPart part => cases part <;> simp only [Step.callee] <;> decide +kernel
    | _ => simp only [Step.callee] <;> decide +kernel
  | _ => simp only [Step.callee] <;> decide +kernel

theorem symbol_safe (s : Step) (c : Char) (h : c ∈ ['%',' ',';','.','=','(',')',',']) :
    c ∉ (symbol s.callee).toList := by
  simp only [symbol,String.toList_append,List.mem_append,not_or]
  have mem : c ∈ reserved := .tail _ h
  refine ⟨⟨?_,callee_safe s _ mem⟩,?_⟩ <;>
    simp at h <;> rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem digits {c : Char} (h : c ∈ reserved) (i : Nat) : c ∉ (toString i).toList := by
  apply FlowData.decimal_safe
  simp [reserved] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem vals_safe {c : Char} (h : c ∈ ['@',';','.','=','(',')']) (p : String) (hp : c ∉ p.toList)
    (xs : List Nat) : c ∉ (vals p xs).toList := by
  have small : c ∈ reserved ∧ c ∉ "ptr ".toList ∧ c ∉ ", ".toList := by
    simp at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  apply FlowData.intercalate_safe small.2.2
  intro y hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  simp only [argument,String.toList_append,List.mem_append,not_or]
  exact ⟨⟨small.2.1,hp⟩, digits small.1 x⟩

theorem literal_safe {c : Char} (h : c ∈ ['%',';','.','=','(',')','q']) (fn i dst : Nat) :
    c ∉ ("ptr @c" ++ (constantScope fn i).text ++ toString dst).toList := by
  have small : c.isDigit = false ∧ c ∉ "ptr @c".toList ∧ c ∉ "_".toList := by
    simp at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have d := FlowData.decimal_safe small.1
  simp only [constantScope,Line.text,String.join_cons,String.join_nil,String.append_empty,
    String.toList_append,List.mem_append,not_or]
  exact ⟨⟨small.2.1,d fn,small.2.2,d i,small.2.2⟩,d dst⟩

theorem argv_safe {c : Char} (h : c ∈ [';','.','=','(',')']) (p : String) (hp : c ∉ p.toList)
    (fn i dst : Nat) (s : Step) : c ∉ (argv p fn i dst s).toList := by
  unfold argv; split
  · exact literal_safe (.tail _ (List.mem_append_left ['q'] h)) _ _ _
  · exact vals_safe (.tail _ h) p hp _

theorem rhs_safe {c : Char} (h : c ∈ [';','.','=']) (fn i dst : Nat) (s : Step) :
    c ∉ (rhs (prefixReg i) fn i dst s).toList := by
  have sm : c ∉ "call ".toList ∧ c ∉ " ".toList ∧ c ∉ "(".toList ∧ c ∉ ")".toList ∧
      c.isDigit = false ∧ c ∉ "%b".toList ∧ c ∉ "v".toList ∧
      c ∈ ['%',' ',';','.','=','(',')',','] ∧ c ∈ [';','.','=','(',')'] := by
    simp at h; rcases h with rfl|rfl|rfl <;> decide
  obtain ⟨ha,hb,hc,hd,d,he,hf,hg,hh⟩ := sm
  have ty : c ∉ s.abi.toList := by
    unfold Step.abi
    simp at h; rcases h with rfl|rfl|rfl <;> split <;> decide
  have hp : c ∉ (prefixReg i).toList := by
    simp only [prefixReg,String.toList_append,List.mem_append,not_or]
    exact ⟨⟨he,FlowData.decimal_safe d i⟩,hf⟩
  simp only [rhs,String.toList_append,List.mem_append,not_or]
  exact ⟨⟨⟨ha,ty⟩,hb⟩,⟨symbol_safe s c hg,hc⟩,argv_safe hh _ hp _ _ _ _,hd⟩

private def pieces (x : String) : List Nat → List String
  | [] => [x ++ ")"]
  | [a] => [x ++ "ptr ", toString a ++ ")"]
  | a::b::xs => (x ++ "ptr ") :: pieces (toString a ++ ", ") (b::xs)

private theorem args_join (p x : String) (xs : List Nat) :
    String.intercalate p (pieces x xs) = x ++ vals p xs ++ ")" := by
  induction xs generalizing x with
  | nil => simp [pieces,vals]
  | cons a xs ih =>
    cases xs with
    | nil => simp [pieces,vals,argument,String.intercalate_cons_cons,String.append_assoc]
    | cons b xs =>
      have neq : pieces (toString a ++ ", ") (b::xs) ≠ [] := by cases xs <;> simp [pieces]
      rw [pieces,show ∀ t ys, ys ≠ [] → String.intercalate p (t::ys) = t ++ p ++ String.intercalate p ys
          from fun t ys h => by cases ys with
            | nil => contradiction
            | cons => rw [String.intercalate_cons_cons],ih]
      · simp [vals,argument,String.intercalate_cons_cons,String.append_assoc]
      · exact neq

private theorem pieces_safe (x : String) (xs : List Nat) (h : '%' ∉ x.toList) :
    ∀ s ∈ pieces x xs, '%' ∉ s.toList := by
  have d := FlowData.decimal_safe (c := '%') (by decide)
  simp at d
  induction xs generalizing x with
  | nil => simp [pieces,h]
  | cons a xs ih =>
    cases xs with
    | nil => simp [pieces,h,d]
    | cons b bs =>
      intro s hs
      rw [pieces] at hs
      rcases List.mem_cons.mp hs with rfl|ht
      · simp [h]
      · exact ih _ (by simp [d]) _ ht

def stem (dst : Nat) (s : Step) :=
  toString dst ++ " = " ++ "call " ++ s.abi ++ " " ++ symbol s.callee ++ "("

theorem replaced (fn i dst : Nat) (s : Step) :
    (spelled (prefixReg i) fn i dst s).replace (s!"%b{i}v") "%v" = spelled "%v" fn i dst s := by
  let q := if s.literal.isSome then
    [stem dst s ++ ("ptr @c" ++ (constantScope fn i).text ++ toString dst) ++ ")"]
    else pieces (stem dst s) (refs s)
  have printed (p : String) : spelled p fn i dst s = String.intercalate p ("  "::q) := by
    have ne : q ≠ [] := by
      unfold q; split
      · simp
      · generalize refs s = xs
        match xs with | [] | [_] | _::_::_ => simp [pieces]
    generalize hq : q = l at ne
    cases l with
    | nil => contradiction
    | cons a as =>
      rw [String.intercalate_cons_cons,← hq]
      unfold q spelled rhs argv
      split <;> simp [args_join,stem,String.append_assoc] <;> rw [← String.append_assoc] <;> rfl
  have clean : '%' ∉ (stem dst s).toList := by
    have ty : '%' ∉ s.abi.toList := by unfold Step.abi; split <;> decide
    have d := FlowData.decimal_safe (c := '%') (by decide) dst
    have sym := symbol_safe s '%' (by simp)
    simp only [stem,String.toList_append,List.mem_append,not_or]
    exact ⟨⟨⟨⟨⟨⟨d,by decide⟩,by decide⟩,ty⟩,by decide⟩,sym⟩,by decide⟩
  rw [printed,printed]
  change (String.intercalate (prefixReg i) _).replace (prefixReg i) _ = _
  apply FlowReplace.replace _ _ '%' (('b'::(toString i).toList) ++ ['v'])
    (by simp [prefixReg]) _ (by simp)
  intro y hy
  cases List.mem_cons.mp hy with
  | inl he => subst y; decide
  | inr he =>
    unfold q at he
    split at he
    · simp only [List.mem_singleton] at he
      rw [he]
      simp only [String.toList_append,List.mem_append,not_or] at *
      exact ⟨⟨clean,by simpa only [String.toList_append,List.mem_append,not_or] using (literal_safe (c := '%') (by simp) fn i dst)⟩,by decide⟩
    · exact pieces_safe _ _ clean y he

theorem ignore_before {c : Char} {tail xs ys : List Char} (clean : c ∉ xs)
    (h : c :: tail <:+: xs ++ ys) : c :: tail <:+: ys := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    rw [List.cons_append,List.infix_cons_iff] at h
    rcases h with hp|hi
    · exact (clean (by simp [(List.cons_prefix_cons.mp hp).1])).elim
    · exact ih (fun m => clean (.tail _ m)) hi

theorem no_invoke (fn i dst : Nat) (s : Step) :
    ¬ " @vq_f".toList <:+: (rhs (prefixReg i) fn i dst s).toList := by
  intro bad
  have hit : '@' :: "vq_f".toList <:+: _ :=
    (show '@' :: "vq_f".toList <:+: " @vq_f".toList by decide).trans bad
  have ty : '@' ∉ s.abi.toList := by unfold Step.abi; split <;> decide
  have e : '@' ∉ ("call " ++ s.abi ++ " ").toList := by simp [ty]
  unfold rhs at hit
  rw [String.toList_append] at hit
  have tail := ignore_before e hit
  simp only [symbol,String.toList_append,List.append_assoc] at tail
  have hh : "@vastitas_".toList = '@' :: "vastitas_".toList := rfl
  rw [hh,List.cons_append,List.infix_cons_iff] at tail
  cases tail with
  | inl h =>
    have no : ¬ "vq_f".toList <+: "vastitas_".toList ∧ ¬ "vastitas_".toList <+: "vq_f".toList := by decide
    exact (List.prefix_or_prefix_of_prefix (List.cons_prefix_cons.mp h).2 (List.prefix_append ..)).elim no.1 no.2
  | inr h =>
    have a := ignore_before (by decide : '@' ∉ "vastitas_".toList) h
    have b := ignore_before (callee_safe s '@' (by decide)) a
    have d := ignore_before (by decide : '@' ∉ "_v1".toList) b
    have g := ignore_before (by decide : '@' ∉ "(".toList) d
    unfold argv at g; split at g
    · have m := g.subset (by decide : 'q' ∈ '@' :: "vq_f".toList)
      exact (show 'q' ∉ _ from fun h => (List.mem_append.mp h).elim
        (literal_safe (c := 'q') (by decide) fn i dst) (by decide : 'q' ∉ ")".toList)) m
    · have m := g.subset (by decide : '@' ∈ '@' :: "vq_f".toList)
      exact (List.mem_append.mp m).elim
        (vals_safe (by decide) _ (by have := FlowData.decimal_safe (c := '@') (by decide) i; simp at this; simp [prefixReg,this]) _)
        (by decide : '@' ∉ ")".toList)

theorem ordinary (fn i dst : Nat) (s : Step) :
    (rhs (prefixReg i) fn i dst s).startsWith "call i32 @vq_t" = false := by
  have e : rhs (prefixReg i) fn i dst s =
      ("call " ++ s.abi ++ " @vastitas_") ++
        (s.callee ++ "_v1" ++ "(" ++ (argv (prefixReg i) fn i dst s ++ ")")) := by
    simp only [rhs,symbol,String.append_assoc]
    have cat (x : String) : " " ++ ("@vastitas_" ++ x) = " @vastitas_" ++ x := by rw [←String.append_assoc]; rfl
    rw [cat]
  rw [e]
  apply disjoint
  unfold Step.abi; split <;> decide

end VastitasOracle.FlowExact
