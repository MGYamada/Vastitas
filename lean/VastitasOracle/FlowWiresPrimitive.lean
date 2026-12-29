import VastitasOracle.FlowWiresReal
set_option autoImplicit false
namespace VastitasOracle.FlowWires
open VastitasKernel LLVM ExactFlow Framing ExactLibrary FlowMachine MidIR

def operand (i : Nat) (x : Kind × Nat) :=
  ["i32 " ++ toString (kindTag x.1), x.1.abi ++ " " ++ (reg i x.2).text]
def operandLine (i : Nat) (x : Kind × Nat) : Line :=
  [", i32 ",toString (kindTag x.1),", ",x.1.abi," "] ++ reg i x.2

def words (i idx n : Nat) (args : List (Kind × Nat)) :=
  toString idx :: ("i32 " ++ toString n) :: args.flatMap (operand i)
def argText (i idx n : Nat) (args : List (Kind × Nat)) :=
  String.intercalate ", " (words i idx n args) ++ ")"
def resultName (k : Kind) := (primitiveResults.lookup k).getD ""
def primCall (i idx n : Nat) (r : Kind) (xs : List (Kind × Nat)) :=
  resultName r ++ "_v1(ptr @p" ++ argText i idx n xs
def primSep := " (ptr, i32, ...) @vastitas_primitive_"
def primRhs (i idx n : Nat) (r : Kind) (xs : List (Kind × Nat)) :=
  "call " ++ r.abi ++ primSep ++ primCall i idx n r xs

def operandOK (x : Kind × Nat) := x.1 ∈ [Kind.nat,.int,.indexed] ∧ x.2 < 100000

theorem operands_back (i : Nat) (xs : List (Kind × Nat)) (ok : ∀ x ∈ xs, operandOK x) :
    readOperands i (xs.flatMap (operand i)) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,h⟩ := ok x (.head _)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at k
    have find : [Kind.nat,.int,.indexed].find? (kindTag · == kindTag x.1) = some x.1 := by
      rcases k with e|e|e <;> rw [e] <;> decide
    have idx := FlowData.indexOf "i32 " (kindTag x.1) (by rcases k with e|e|e <;> rw [e] <;> decide)
    simp only [List.flatMap_cons,operand,List.cons_append,List.nil_append,readOperands,idx,
      find,FlowControl.read_arg _ _ _ h,ih (fun _ m => ok _ (.tail _ m)),
      bind,Option.bind_some,pure]

theorem word_safe (i idx n : Nat) (args : List (Kind × Nat))
    (ch : Char) (hc : ch ∈ ['=', ';', '_', ',', 's']) :
    ∀ x ∈ words i idx n args, ch ∉ x.toList := by
  simp at hc
  have digit := FlowData.decimal_safe (c := ch) (by rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide)
  have safe := reg_safe (c := ch) (by rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide)
    (by rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide)
  have ty (k : Kind) : ch ∉ k.abi.toList := by
    have mem := reg_type k
    generalize k.abi = a at *
    simp only [registerTypes,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide
  have head : ch ∉ "i32 ".toList := by rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide
  have space : ch ∉ " ".toList := by rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide
  intro x hx
  simp only [words,List.mem_cons,List.mem_flatMap,operand,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|⟨u,_,rfl|rfl⟩ <;>
    simp only [String.toList_append,List.mem_append,safe,ty,head,space,digit,or_false,not_false_eq_true]

theorem args_safe (i idx n : Nat) (args : List (Kind × Nat))
    (ch : Char) (hc : ch ∈ ['=', ';', '_', 's']) : ch ∉ (argText i idx n args).toList := by
  have e : ch ∉ ")".toList ∧ ch ∉ ", ".toList ∧ ch ∈ ['=', ';', '_', ',', 's'] := by
    simp at hc
    rcases hc with rfl|rfl|rfl|rfl <;> decide
  rw [argText,String.toList_append,List.mem_append]
  exact not_or.mpr ⟨FlowData.intercalate_safe e.2.1 (word_safe _ _ _ _ _ e.2.2),e.1⟩

theorem result_back (k : Kind) (ok : (primitiveResults.lookup k).isSome) :
    primitiveResults.find? (·.2 == resultName k) = some (k,resultName k) ∧
      ∀ ch ∈ ['=', ';', '_', 's'], ch ∉ (resultName k).toList := by
  cases k with
  | pair p => cases p <;> revert ok <;> decide
  | real f | complex f => cases f <;> revert ok <;> decide
  | _ => revert ok; decide

theorem primitive_back (i idx n : Nat) (r : Kind) (xs : List (Kind × Nat))
    (ri : (primitiveResults.lookup r).isSome) (ok : ∀ x ∈ xs, operandOK x) (small : idx < 100000) :
    readPrimitive i (primCall i idx n r xs) = some (.primitive idx (xs.map Prod.fst) r (xs.map Prod.snd)) := by
  obtain ⟨found,safe⟩ := result_back r ri
  have spl := FlowSplit.splitOn_simple (resultName r) "_v1(ptr @p" (argText i idx n xs) '_'
    "v1(ptr @p".toList rfl (safe _ (by simp)) (args_safe _ _ _ _ _ (by simp))
  have fields := FlowSplit.splitOn_intercalate ", " (words i idx n xs)
    (by simp [words]) ⟨',',[' '],rfl,by decide⟩ (fun x hx bad =>
      word_safe _ _ _ _ ',' (by simp) x hx (bad.subset (by decide)))
  have stripped := FlowData.strip "" (String.intercalate ", " (words i idx n xs)) ")"
  rw [String.empty_append] at stripped
  change strip (argText i idx n xs) "" ")" = _ at stripped
  have id_ := FlowData.indexOf "" idx small
  rw [String.empty_append] at id_
  simp only [readPrimitive,primCall,spl,found,stripped,fields,bind,Option.bind_some]
  simp only [words,operands_back i xs ok,id_,Option.bind_some,pure]

theorem prim_safe (i idx n : Nat) (r : Kind) (xs : List (Kind × Nat))
    (ok : (primitiveResults.lookup r).isSome) (ch : Char) (hc : ch ∈ ['=',';','s']) :
    ch ∉ (primCall i idx n r xs).toList := by
  have h : ch ∈ ['=', ';', '_', 's'] ∧ ch ∉ "_v1(ptr @p".toList := by
    simp at hc
    rcases hc with rfl|rfl|rfl <;> decide
  simp only [primCall,String.toList_append,List.mem_append,(result_back r ok).2 ch h.1,
    h.2,args_safe _ _ _ _ ch h.1,or_false,not_false_eq_true]

theorem prim_split (r : Kind) (tail : String) (h : 's' ∉ tail.toList) :
    ("call " ++ r.abi ++ primSep ++ tail).splitOn primSep = ["call " ++ r.abi,tail] := by
  have left : '(' ∉ ("call " ++ r.abi).toList := by
    have mem := reg_type r
    generalize r.abi = a at *
    simp only [registerTypes,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  apply FlowSplit.splitOn_pair _ _ _ (by decide)
  · intro x y split ne pref
    have hm : primSep.toList = ' ' :: '(' :: "ptr, i32, ...) @vastitas_primitive_".toList := rfl
    rw [hm] at pref
    cases y with
    | nil => contradiction
    | cons e y =>
      cases y with
      | nil =>
        have eq := (List.cons_prefix_cons.mp (List.cons_prefix_cons.mp pref).2).1
        contradiction
      | cons f y =>
        have eq := (List.cons_prefix_cons.mp (List.cons_prefix_cons.mp pref).2).1
        exact left (split ▸ List.mem_append_right _ (List.Mem.tail e (eq ▸ List.Mem.head _)))
  · exact fun bad => h (bad.subset (by decide))

theorem simple_prim (i idx n : Nat) (r : Kind) (xs : List (Kind × Nat))
    (ri : (primitiveResults.lookup r).isSome) (ok : ∀ x ∈ xs, operandOK x) (small : idx < 100000) :
    Simple i (.primitive idx (xs.map Prod.fst) r (xs.map Prod.snd)) (primRhs i idx n r xs) := by
  have start : (primRhs i idx n r xs).startsWith "call " := by simp [primRhs]
  have reserved_ := not_reserved start (by decide)
  have notTable : (primRhs i idx n r xs).startsWith "call i32 @vq_t" = false := by
    have head : (primRhs i idx n r xs).startsWith ("call " ++ r.abi ++ " (") := by
      apply String.startsWith_string_iff.mpr
      simp [primRhs,primSep,List.append_assoc]
    apply FlowData.apart head
    have mem := reg_type r
    generalize r.abi = a at *
    simp only [registerTypes,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have other : ordinary (primRhs i idx n r xs) := by
    intro p hp
    simp at hp
    rcases hp with rfl|rfl|rfl|rfl <;> first | exact notTable | exact FlowData.apart start _ (by decide)
  have safe (ch : Char) (h : ch ∈ ['=', ';']) : ch ∉ (primRhs i idx n r xs).toList := by
    have head : ch ∉ ("call " ++ r.abi ++ primSep).toList := by
      have mem := reg_type r
      generalize r.abi = a at *
      simp only [registerTypes,List.mem_cons,List.not_mem_nil,or_false] at mem h
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases h with rfl|rfl <;> decide
    rw [primRhs,String.toList_append,List.mem_append]
    exact not_or.mpr ⟨head,prim_safe _ _ _ _ _ ri _ (by simp at h; rcases h with rfl|rfl <;> simp)⟩
  refine ⟨safe _ (by simp),other,?_⟩
  intros
  have clean := noStatus (safe ';' (by simp))
  have spl : (primRhs i idx n r xs).splitOn " (ptr, i32, ...) @vastitas_primitive_" =
      ["call " ++ r.abi,primCall i idx n r xs] :=
    prim_split r _ (prim_safe i idx n r xs ri _ (by simp))
  simp only [readOp,neqUnit start (by decide),Bool.false_eq_true,↓reduceIte,clean,spl,
    reserved_ "sub i32 " (by simp [reserved]),reserved_ "bitcast ptr " (by simp [reserved]),
    reserved_ "or i32 0, " (by simp [reserved]),reserved_ "xor i32 " (by simp [reserved]),
    reserved_ "and i32 " (by simp [reserved]),reserved_ "or i32 " (by simp [reserved]),
    Bool.false_or,primitive_back i idx n r xs ri ok small]
end VastitasOracle.FlowWires
