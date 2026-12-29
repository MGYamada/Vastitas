import VastitasOracle.FlowWiresOps
import VastitasOracle.FlowReplace
set_option autoImplicit false
namespace VastitasOracle.FlowCalls
open VastitasKernel LLVM ExactLibrary ExactFlow Framing FlowMachine FlowWires
open FlowSplit

theorem disjoint {p q t : String} (h : ¬ p.toList <+: q.toList ∧ ¬ q.toList <+: p.toList) :
    (p ++ t).startsWith q = false := by
  rw [String.startsWith_string_eq_false_iff,String.toList_append]
  exact fun bad => (List.prefix_or_prefix_of_prefix (List.prefix_append ..) bad).elim h.1 h.2

private theorem call_skip {p : String} (s : String)
    (h : p ∈ ["sub i32 ", "bitcast ptr ", "or i32 0, ", "xor i32 ", "and i32 ", "or i32 ",
      "bitcast ", "fadd ", "fsub ", "fmul ", "phi ","select ","load i32", "add i32 0, 0"]) :
    ("call " ++ s).startsWith p = false := by
  apply disjoint
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem clear {a m : String} {c : Char} (left : c ∈ m.toList) (right : c ∉ a.toList) :
    ¬ m.toList <:+: a.toList := fun h => right (h.subset left)

def invokeOrExact (k : Std.HashMap Nat String) (fn i dst : Nat) (l r : String) : Option ExactFlow.Op := do
  if let [ty,tail] := r.splitOn " @vq_f" then
    guard (registerTypes.any ("call " ++ · == ty))
    let [id,args] := tail.splitOn "(" | none
    return .invoke (← indexOf id "") (← (fields (← strip args "" ")")).mapM (readArg i))
  return .exact (← readCall k dst (l.replace (s!"%b{i}v") "%v") (constantScope fn i).text)

theorem dispatch_call (k : Std.HashMap Nat String) (fn i dst : Nat) (l r : String)
    (e : ∃ s, r = "call " ++ s) (status : ';' ∉ r.toList) (prim : '.' ∉ r.toList) :
    readOp k fn i dst l r = invokeOrExact k fn i dst l r := by
  rcases e with ⟨s,rfl⟩
  have neq : ("call " ++ s == "add i32 0, 0") = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have no := call_skip (p := "add i32 0, 0") s (by simp)
    rw [h] at no
    simp at no
  have hs := splitOn_single _ " ; " (by decide) (clear (by decide) status)
  have hp := splitOn_single _ " (ptr, i32, ...) @vastitas_primitive_" (by decide) (clear (by decide) prim)
  have no : ["bitcast ", "fadd ", "fsub ", "fmul "].any (("call " ++ s).startsWith ·) = false :=
    List.any_eq_false.mpr (fun p h => Bool.eq_false_iff.mp (call_skip (p := p) s (by simp at h ⊢; grind)))
  simp only [readOp,invokeOrExact,neq,hs,hp,no,
    call_skip (p := "sub i32 ") s (by simp),call_skip (p := "bitcast ptr ") s (by simp),
    call_skip (p := "or i32 0, ") s (by simp),call_skip (p := "xor i32 ") s (by simp),
    call_skip (p := "and i32 ") s (by simp),call_skip (p := "or i32 ") s (by simp),
    Bool.or_self,Bool.false_eq_true,↓reduceIte]
  rfl

theorem normal {r : String} (e : ∃ s, r = "call " ++ s)
    (ht : r.startsWith "call i32 @vq_t" = false) :
    ∀ p ∈ ["phi ","select ","load i32","call i32 @vq_t"], r.startsWith p = false := by
  rcases e with ⟨s,rfl⟩
  intro p hp
  simp at hp
  rcases hp with rfl|rfl|rfl|rfl <;> first | exact ht | exact call_skip _ (by simp)

theorem fields_join (xs : List String)
    (good : ∀ x ∈ xs, x ≠ "" ∧ ',' ∉ x.toList) : fields (String.intercalate ", " xs) = xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    have hn : (String.intercalate ", " (a::xs)).isEmpty = false := by
      have ne := (good a (.head ..)).1
      cases xs <;> simp [String.intercalate_cons_cons, ne]
    simp only [fields,hn,Bool.false_eq_true,↓reduceIte]
    apply splitOn_intercalate _ _ (by simp) ⟨',',[' '],rfl,by decide⟩
    exact fun _ h => clear (by decide) (good _ h).2

theorem mapped {α : Type} (xs : List α) (enc : α → String) (dec : String → Option α)
    (h : ∀ x ∈ xs, dec (enc x) = some x) : (xs.map enc).mapM dec = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.mapM_cons,h _ (.head ..),ih (fun x hx => h x (.tail _ hx))]
    rfl

def arg (slots : Array Kind) (i a : Nat) := (slots[a]?.getD .int).abi ++ " " ++ (reg i a).text
def argsText (slots : Array Kind) (i : Nat) (args : List Nat) :=
  String.intercalate ", " (args.map (arg slots i))

theorem abi_safe {c : Char} (h : c ∉ "ptri32floatdube%z64".toList) (k : Kind) : c ∉ k.abi.toList := by
  have mem := reg_type k
  generalize k.abi = a at *
  simp [registerTypes] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> exact fun hx => h ((by decide +kernel : _ ⊆ "ptri32floatdube%z64".toList) hx)

theorem arg_safe {c : Char} (d : c.isDigit = false) (h : c ∉ "ptri32floatdube%z64".toList)
    (hv : c ∉ ['%','b','v']) (space : c ≠ ' ') (slots : Array Kind) (i a : Nat) :
    c ∉ (arg slots i a).toList := by
  simp only [arg,String.toList_append,List.mem_append,not_or]
  exact ⟨⟨abi_safe h _,by simpa using space⟩,reg_safe d hv i a⟩

theorem args_safe {c : Char} (d : c.isDigit = false) (h : c ∉ "ptri32floatdube%z64".toList)
    (hv : c ∉ ['%','b','v']) (sep : c ∉ ", ".toList) (slots : Array Kind) (i : Nat) (args : List Nat) :
    c ∉ (argsText slots i args).toList := by
  apply FlowData.intercalate_safe sep
  intro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact arg_safe d h hv (fun eq => sep (by rw [eq]; decide)) _ _ _

theorem read_args (slots : Array Kind) (i : Nat) (args : List Nat) (bound : ∀ a ∈ args, a < 100000) :
    (fields (argsText slots i args)).mapM (readArg i) = some args := by
  unfold argsText
  rw [fields_join]
  · apply mapped
    intro a ha
    have split := splitOn_simple (slots[a]?.getD .int).abi " " (reg i a).text ' ' [] rfl
      (abi_safe (by decide) _) (reg_safe rfl (by decide) _ _)
    have ty := List.contains_iff_mem.mpr (reg_type (slots[a]?.getD .int))
    simp only [readArg,arg,split,ty,guard,↓reduceIte,pure,bind,Option.bind_some,read_slot i a (bound _ ha)]
  · intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨by simp [arg],arg_safe rfl (by decide) (by decide) (by decide) _ _ _⟩

def invokeRhs (k : Kind) (id : Nat) (args : String) :=
  "call " ++ k.abi ++ " @vq_f" ++ (toString id ++ "(" ++ (args ++ ")"))

private theorem inv_safe {c : Char} (d : c.isDigit = false) (h : c ∉ "ptri32floatdube%z64".toList)
    (hv : c ∉ ['%','b','v']) (sep : c ∉ ", ".toList) (rest : c ∉ "call  @vq_f()".toList)
    (k : Kind) (id : Nat) (slots : Array Kind) (i : Nat) (args : List Nat) :
    c ∉ (invokeRhs k id (argsText slots i args)).toList := by
  change c ∉ ("call " ++ " @vq_f" ++ "(" ++ ")").toList at rest
  simp only [invokeRhs,String.toList_append,List.mem_append,not_or] at rest ⊢
  exact ⟨⟨⟨rest.1.1.1,abi_safe h _⟩,rest.1.1.2⟩,
    ⟨⟨FlowData.decimal_safe d _,rest.1.2⟩,args_safe d h hv sep _ _ _,rest.2⟩⟩

private theorem inv_read (c : Scanned) (fn i dst : Nat) (line : String) (k : Kind)
    (id : Nat) (slots : Array Kind) (args : List Nat)
    (hi : id < 100000) (bound : ∀ a ∈ args, a < 100000) :
    readOp (c.1.getD i {}) fn i dst line (invokeRhs k id (argsText slots i args)) =
      some (.invoke id args) := by
  let a := argsText slots i args
  have clean : ∀ x : Char, x ∈ ['@','('] → x ∉ (toString id ++ "(" ++ (a ++ ")")).toList ∨ x = '(' := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · left
      have h := args_safe (c := '@') rfl (by decide) (by decide) (by decide) slots i args
      have d := FlowData.decimal_safe (c := '@') rfl id
      simp only [String.toList_append,List.mem_append,not_or]
      exact ⟨⟨d,by decide⟩,h,by decide⟩
    · exact .inr rfl
  have s₁ := splitOn_pair ("call " ++ k.abi) " @vq_f" (toString id ++ "(" ++ (a ++ ")")) (by decide)
    (clear_of_unbordered _ ⟨' ',"@vq_f".toList,rfl,by decide⟩ (clear (c := '@') (by decide)
      (by rw [String.toList_append,List.mem_append,not_or]; exact ⟨by decide,abi_safe (by decide) k⟩)))
    (clear (c := '@') (by decide) ((clean '@' (by simp)).resolve_right (by decide)))
  have s₂ := splitOn_simple (toString id) "(" (a ++ ")") '(' [] rfl (FlowData.decimal_safe rfl _)
    (by rw [String.toList_append,List.mem_append,not_or]
        exact ⟨args_safe rfl (by decide) (by decide) (by decide) _ _ _,by decide⟩)
  have ty : (registerTypes.any ("call " ++ · == "call " ++ k.abi)) = true :=
    List.any_eq_true.mpr ⟨_,reg_type k,by simp⟩
  have idx := FlowData.indexOf "" id hi
  have strip := FlowData.strip "" a ")"
  rw [String.empty_append] at strip idx
  rw [dispatch_call _ _ _ _ _ _ (by simp only [invokeRhs,String.append_assoc]; exact ⟨_,rfl⟩)
    (inv_safe rfl (by decide) (by decide) (by decide) (by decide) _ _ _ _ _)
    (inv_safe rfl (by decide) (by decide) (by decide) (by decide) _ _ _ _ _)]
  dsimp [a] at s₁ s₂ strip
  simp only [invokeOrExact,invokeRhs,s₁,s₂,ty,guard,↓reduceIte,bind,pure,Option.bind_some,idx,strip]
  rw [show (fields a).mapM (readArg i) = some args from read_args slots i args bound]
  rfl

theorem invoke (c : Scanned) (fn i dst : Nat) (params : List Kind) (w : PhiInputs)
    (ops : Array ExactFlow.Op) (hd : dst = params.length + ops.size) (bound : dst < 4096)
    (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable) (slots : Array Kind)
    (id : Nat) (args : List Nat) (hf : fs.size ≤ 4096) (typed : OpTyped fs slots (.invoke id args,dst)) :
    Steps (row c fn i params) ((opLines narrow fs tables slots fn i dst (.invoke id args)).map Line.text)
      (running w ops) (running w (ops.push (.invoke id args))) := by
  let k := (fs[id]?.map Signature.result).getD .int
  obtain ⟨as,ps,h,small,_⟩ := typed
  simp only [ExactFlow.Op.inputs,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
  obtain ⟨_,hit,he⟩ := h
  have lt := (Array.getElem?_eq_some_iff.mp hit).choose
  refine .cons (assign_step c fn i dst params w ops (.invoke id args) _ (invokeRhs k id (argsText slots i args))
    hd bound ?_ (inv_safe rfl (by decide) (by decide) (by decide) (by decide) _ _ _ _ _)
    (normal (by simp only [invokeRhs,String.append_assoc]; exact ⟨_,rfl⟩) ?_)
    (inv_read c fn i dst _ _ _ _ _ (by omega) ?_)) .nil
  · simp [Line.text,fnName,k,typedArg,FlowData.join_separated,invokeRhs,
      argsText,show arg slots i = fun a => (slots[a]?.getD .int).abi ++ " " ++ String.join (reg i a) by rfl,Function.comp_def,String.append_assoc]
    rw [← String.append_assoc]
    rfl
  · unfold invokeRhs
    generalize k = t
    have mem := reg_type t
    generalize t.abi = ty at *
    simp [registerTypes] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> apply disjoint <;> decide
  · intro a ha
    cases he
    exact Nat.lt_trans (small a ha) (by omega)
end VastitasOracle.FlowCalls
