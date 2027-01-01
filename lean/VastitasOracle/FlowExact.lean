import VastitasOracle.FlowExactText
import VastitasOracle.FlowExactValid
set_option autoImplicit false

namespace VastitasOracle.FlowExact
open VastitasKernel LLVM ExactLibrary ExactFlow FlowMachine FlowWires FlowCalls MidIR
open FlowSplit

def leftSlot (dst : Nat) := "  " ++ slot dst
def payload (fn i dst : Nat) (s : Step) := symbol s.callee ++ "(" ++ (argv "%v" fn i dst s ++ ")")

theorem lhs_safe (dst : Nat) : '=' ∉ (leftSlot dst).toList := by
  change '=' ∉ ("  " ++ ("%v" ++ toString dst)).toList
  simp only [String.toList_append,List.mem_append,not_or]
  exact ⟨by decide,by decide,FlowData.decimal_safe rfl _⟩

theorem body_safe (fn i dst : Nat) (s : Step) : '=' ∉ (payload fn i dst s).toList := by
  simp only [payload,String.toList_append,List.mem_append,not_or]
  exact ⟨⟨symbol_safe s _ (by simp),by decide⟩,argv_safe (by simp) _ (by decide) _ _ _ _,by decide⟩

theorem split_body (fn i dst : Nat) (s : Step) :
    (payload fn i dst s).splitOn "(" = [symbol s.callee,argv "%v" fn i dst s ++ ")"] := by
  apply splitOn_simple _ _ _ '(' [] rfl (symbol_safe s _ (by simp))
  rw [String.toList_append,List.mem_append,not_or]
  exact ⟨argv_safe (by simp) _ (by decide) _ _ _ _,by decide⟩

theorem split_call (fn i dst : Nat) (s : Step) :
    (spelled "%v" fn i dst s).splitOn (" = call " ++ s.abi ++ " ") = [leftSlot dst,payload fn i dst s] := by
  have e : spelled "%v" fn i dst s = leftSlot dst ++ (" = call " ++ s.abi ++ " ") ++ payload fn i dst s := by
    unfold spelled rhs payload leftSlot
    change "  " ++ ("%v" ++ toString dst) ++ _ ++ _ = "  " ++ ("%v" ++ toString dst) ++ _ ++ _
    simp only [String.append_assoc]
    have cat (x : String) : " = " ++ ("call " ++ x) = " = call " ++ x := by rw [← String.append_assoc]; rfl
    rw [cat]
  rw [e]
  exact FlowData.split_second _ _ _ ' ' '=' (" call " ++ s.abi ++ " ").toList
    (by simp only [String.toList_append];rfl) (by decide) (lhs_safe _) (body_safe _ _ _ _)

theorem skip_cmp (fn i dst : Nat) (s : Step) (ty : s.abi = "ptr") :
    (spelled "%v" fn i dst s).splitOn " = call i32 " = [spelled "%v" fn i dst s] := by
  refine splitOn_single (spelled "%v" fn i dst s) " = call i32 " (by decide) ?_
  intro bad
  have hit : "= call i32 ".toList <:+: (spelled "%v" fn i dst s).toList := (show "= call i32 ".toList <:+: " = call i32 ".toList from List.infix_cons (List.infix_refl _)).trans bad
  have e : spelled "%v" fn i dst s = (leftSlot dst ++ " ") ++ ("= call ptr " ++ payload fn i dst s) := by
    unfold spelled rhs payload leftSlot
    rw [ty,show slot dst = "%v" ++ toString dst by rfl]
    have cat (x : String) : " = " ++ ("call " ++ ("ptr" ++ (" " ++ x))) = " " ++ ("= call ptr " ++ x) := by
      simp only [← String.append_assoc]; rfl
    simp only [String.append_assoc,cat]
  rw [e,String.toList_append] at hit
  have clean : '=' ∉ (leftSlot dst ++ " ").toList := by simp [lhs_safe]
  have h := ignore_before (tail := " call i32 ".toList) clean hit
  rw [String.toList_append, show "= call ptr ".toList = '=' :: " call ptr ".toList by rfl,
    List.cons_append,List.infix_cons_iff] at h
  cases h with
  | inl hp =>
    have no : ¬ " call i32 ".toList <+: " call ptr ".toList ∧
        ¬ " call ptr ".toList <+: " call i32 ".toList := by decide
    exact (List.prefix_or_prefix_of_prefix (List.cons_prefix_cons.mp hp).2 (List.prefix_append ..)).elim no.1 no.2
  | inr h =>
    exact body_safe fn i dst s ((ignore_before (by decide : '=' ∉ " call ptr ".toList) h).subset (.head ..))

def comparisons := [PairElem.nat,.int].flatMap fun sort =>
      [Comparison.eq,.ne,.lt,.le,.gt,.ge].map fun cmp => (sort, cmp)

def operations : List ExactOp :=
  let arith : List Arithmetic := [.add,.sub,.mul,.div]
  arith.map .nat ++ arith.map .int ++ [.natIntDiv,.intNatDiv,.neg,.natToInt] ++
    ([PairElem.nat,.int].flatMap fun e => [.pair e,.project e true,.project e false]) ++
    IOFault.all.map .fault ++ [.faultTag] ++ IOPart.all.map .faultPart

def pointer (k : Std.HashMap Nat String) (i : Nat) (scope name args : String) : Option Step := do
  if name == symbol "int_decimal" || name == symbol "nat_decimal" then
    guard (args == s!"ptr @c{scope}{i}")
    let value ← k[i]?
    if name == symbol "int_decimal" then return .int (← value.toInt?)
    else return .nat (← value.toNat?)
  let op ← operations.find? (fun op => symbol op.name == name)
  let operands := fields args
  guard (operands.length == op.operands.length)
  return .apply op (← operands.mapM (indexOf · "ptr %v"))

theorem ptr (k : Std.HashMap Nat String) (fn i dst : Nat) (s : Step) (ty : s.abi = "ptr") :
    readCall k dst (spelled "%v" fn i dst s) (constantScope fn i).text =
      pointer k dst (constantScope fn i).text (symbol s.callee) (argv "%v" fn i dst s) := by
  have h := split_call fn i dst s
  rw [ty,show " = call " ++ "ptr" ++ " " = " = call ptr " by rfl] at h
  have t := FlowData.strip "" (argv "%v" fn i dst s) ")"
  rw [String.empty_append] at t
  simp only [readCall, skip_cmp fn i dst s ty,h,leftSlot,beq_self_eq_true,guard,↓reduceIte,bind,pure,
    Option.bind_some,split_body,t]
  rfl

theorem refs_fields (xs : List Nat) : fields (vals "%v" xs) = xs.map (argument "%v") := by
  apply fields_join
  intro x hx
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hx
  have d := FlowData.decimal_safe (c := ',') rfl n
  simp at d
  simp [argument,d]

theorem ref_idx (n : Nat) (h : n < 100000) : indexOf (argument "%v" n) "ptr %v" = some n :=
  FlowData.indexOf "ptr %v" n h

theorem compare_find (sort : PairElem) (op : Comparison) :
    comparisons.find? (fun (s,c) => symbol (predicateName s c) == symbol (predicateName sort op)) = some (sort,op) := by
  cases sort <;> cases op <;> decide +kernel

theorem oper_find (op : ExactOp) :
    (symbol op.name == symbol "int_decimal" || symbol op.name == symbol "nat_decimal") = false ∧
    operations.find? (fun o => symbol o.name == symbol op.name) = some op := by
  cases op with
  | nat a | int a => cases a <;> decide +kernel
  | pair e => cases e <;> decide +kernel
  | project e b => cases e <;> cases b <;> decide +kernel
  | fault tag => cases tag <;> decide +kernel
  | faultPart part => cases part <;> decide +kernel
  | _ => decide +kernel

theorem cmp (k : Std.HashMap Nat String) (fn i dst : Nat) (sort : PairElem)
    (op : Comparison) (a b : Nat) (ha : a < 100000) (hb : b < 100000) :
    readCall k dst (spelled "%v" fn i dst (.compare sort op a b)) (constantScope fn i).text =
      some (.compare sort op a b) := by
  let s := Step.compare sort op a b
  have h : (spelled "%v" fn i dst s).splitOn " = call i32 " = [leftSlot dst, payload fn i dst s] :=
    split_call fn i dst s
  have t := FlowData.strip "" (argv "%v" fn i dst s) ")"
  rw [String.empty_append] at t
  change readCall _ _ (spelled _ _ _ _ s) _ = _
  simp only [readCall,h,leftSlot,beq_self_eq_true,guard,↓reduceIte,bind,pure,Option.bind_some,split_body,t]
  have valsEq : argv "%v" fn i dst s = vals "%v" [a,b] := rfl
  rw [valsEq,refs_fields]
  change Option.bind (comparisons.find? (fun (u,v) => symbol (predicateName u v) == symbol (predicateName sort op))) _ = _
  rw [compare_find]
  simp only [Option.bind_some,ref_idx a ha,ref_idx b hb]

theorem read_step (k : Std.HashMap Nat String) (fn i dst : Nat) (s : Step)
    {fs : Array Signature} {slots : Array Kind} (typed : OpTyped fs slots (.exact s,dst))
    (bound : dst < 4096) (lit : ∀ v, s.literal = some v → k[dst]? = some v) :
    readCall k dst (spelled "%v" fn i dst s) (constantScope fn i).text = some s := by
  have ht := valid typed bound
  cases s with
  | compare sort op a b => exact cmp k fn i dst sort op a b ht.1 ht.2
  | nat n =>
    rw [ptr _ _ _ _ _ rfl]
    have v := lit (toString n) rfl
    simp only [pointer,Step.callee,argv,Step.literal,Option.isSome_some,↓reduceIte,beq_self_eq_true,
      Bool.or_true, show (symbol "nat_decimal" == symbol "int_decimal") = false by decide +kernel,
      Bool.false_eq_true,guard,bind,Option.bind_some,pure,v,FlowData.decimal_toNat]
    simp only [show ∀ x : String, toString x = x from fun _ => rfl,beq_self_eq_true,↓reduceIte,Option.bind_some]
  | int n =>
    rw [ptr _ _ _ _ _ rfl]
    have v := lit (toString n) rfl
    have num : (toString n).toInt? = some n := Int.toInt?_repr n
    simp only [pointer,Step.callee,argv,Step.literal,Option.isSome_some,↓reduceIte,beq_self_eq_true,
      Bool.true_or,guard,bind,Option.bind_some,pure,v,num]
    simp only [show ∀ x : String, toString x = x from fun _ => rfl,beq_self_eq_true,↓reduceIte,Option.bind_some]
  | apply op xs =>
    rw [ptr _ _ _ _ _ rfl]
    have mappedArgs : (xs.map (argument "%v")).mapM (indexOf · "ptr %v") = some xs :=
      mapped _ _ _ (fun a h => ref_idx a (ht.2 _ h))
    simp only [pointer,Step.callee,argv,Step.literal,Option.isSome_none,Bool.false_eq_true,
      ↓reduceIte,refs,(oper_find op).1,(oper_find op).2,bind,Option.bind_some,refs_fields,
      List.length_map,ht.1,beq_self_eq_true,guard,pure,mappedArgs]

theorem exact_steps (k : Scanned) (fn i dst : Nat) (params : List Kind) (w : PhiInputs)
    (ops : Array ExactFlow.Op) (hd : dst = params.length + ops.size) (bound : dst < 4096)
    (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable) (slots : Array Kind)
    (s : Step) (typed : OpTyped fs slots (.exact s,dst))
    (lit : ∀ v, s.literal = some v → (k.1.getD i {})[dst]? = some v) :
    Framing.Steps (row k fn i params) ((opLines narrow fs tables slots fn i dst (.exact s)).map Line.text)
      (running w ops) (running w (ops.push (.exact s))) := by
  let r := rhs (prefixReg i) fn i dst s
  have h : ∃ u, r = "call " ++ u := by simp only [r,rhs,String.append_assoc]; exact ⟨_,rfl⟩
  refine .cons (assign_step k fn i dst params w ops (.exact s) _ r hd bound ?_
    (rhs_safe (by simp) _ _ _ _) (normal h (ordinary ..)) ?_) .nil
  · rw [step_eq]
    simp [spelled,prefixReg,reg,Line.text,String.append_assoc,r]
  · rw [step_eq, dispatch_call _ _ _ _ _ _ h (rhs_safe (by simp) _ _ _ _) (rhs_safe (by simp) _ _ _ _)]
    have skip := splitOn_single r " @vq_f" (by decide) (no_invoke _ _ _ _)
    simp only [invokeOrExact,skip,replaced,read_step _ _ _ _ _ typed bound lit,bind,pure,Option.bind_some]

end VastitasOracle.FlowExact
