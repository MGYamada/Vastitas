import VastitasOracle.FlowWiresPrimitive
import VastitasOracle.FlowWiresCell
set_option autoImplicit false
namespace VastitasOracle.FlowWires
open VastitasKernel LLVM ExactFlow Framing ExactLibrary FlowMachine MidIR

theorem operands_text (i : Nat) (xs : List (Kind × Nat)) (p : String) :
    String.intercalate ", " (p :: xs.flatMap (operand i)) = p ++ String.join (xs.flatMap (operandLine i)) := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    have tag (s : String) : ", " ++ ("i32 " ++ s) = ", i32 " ++ s := by rw [←String.append_assoc]; rfl
    rw [List.flatMap_cons,List.flatMap_cons,operand]
    simp only [List.cons_append,List.nil_append,String.intercalate_cons_cons,ih,
      operandLine,String.join_append,String.join_cons,
      Line.text,String.append_assoc,tag]

theorem args_text (i idx n : Nat) (xs : List (Kind × Nat)) :
    argText i idx n xs =
      toString idx ++ ", i32 " ++ toString n ++ String.join (xs.flatMap (operandLine i)) ++ ")" := by
  rw [argText,words,String.intercalate_cons_cons,operands_text]
  simp only [String.append_assoc]
  have tag (s : String) : ", " ++ ("i32 " ++ s) = ", i32 " ++ s := by rw [←String.append_assoc]; rfl
  rw [tag]

theorem prim_text (i dst idx n : Nat) (r : Kind) (xs : List (Kind × Nat)) :
    Line.text (assign i dst ++ ["call ",r.abi," (ptr, i32, ...) "] ++ primitiveSymbol r ++
      ["(ptr @p",toString idx,", i32 ",toString n] ++ xs.flatMap (operandLine i) ++ [")"]) =
      "  " ++ (reg i dst).text ++ " = " ++ primRhs i idx n r xs := by
  have sep (s : String) : " (ptr, i32, ...) " ++ ("@vastitas_primitive_" ++ s) = primSep ++ s := by
    rw [←String.append_assoc]; rfl
  have suffix_ (s : String) : "_v1" ++ ("(ptr @p" ++ s) = "_v1(ptr @p" ++ s := by
    rw [←String.append_assoc]; rfl
  simp only [Line.text,assign,primitiveSymbol,primRhs,primCall,args_text,resultName,
    String.join_cons,String.join_append,String.join_nil,String.append_empty,String.append_assoc,sep,suffix_]


variable (c : Scanned) (fn i dst : Nat) (params : List Kind) (w : PhiInputs) (ops : Array Op)
    (hd : dst = params.length + ops.size) (bound : dst < 4096)
    (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable)
    (slots : Array Kind) (count : Nat)

include hd bound in
theorem primitive_steps (idx : Nat) (ks : List Kind) (r : Kind) (args : List Nat)
    (valid : Op.validPrimitive count tables (.primitive idx ks r args) = true) (hc : count ≤ 4096)
    (typed : OpTyped fs slots (.primitive idx ks r args,dst)) :
    Steps (row c fn i params) ((opLines narrow fs tables slots fn i dst (.primitive idx ks r args)).map Line.text)
      (running w ops) (running w (ops.push (.primitive idx ks r args))) := by
  obtain ⟨xs,ps,inputs,lt,matched⟩ := typed
  simp only [Op.inputs,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at inputs
  rcases inputs with ⟨rfl,rfl⟩
  simp only [Op.validPrimitive,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
  have len := (Support.mapM_some_index matched).1
  have k := List.map_fst_zip (Nat.le_of_eq len)
  have a := List.map_snd_zip (Nat.le_of_eq len.symm)
  have ok : ∀ x ∈ ks.zip args, operandOK x := by
    intro x hx
    have km : x.1 ∈ ks := by rw [← k]; exact List.mem_map_of_mem hx
    have am : x.2 ∈ args := by rw [← a]; exact List.mem_map_of_mem hx
    have h := lt _ am
    exact ⟨valid.1.2 _ km,by omega⟩
  have simple := simple_prim i idx args.length r _ valid.2 ok (by have m := valid.1.1; omega)
  rw [k,a] at simple
  exact .cons (one _ _ _ _ _ _ _ hd bound simple _ (prim_text i dst idx _ _ _)) .nil

include hd bound in
/-- Single- and multi-line instructions independent of globals and other functions. -/
theorem local_steps (op : Op) (valid : Op.validPrimitive count tables op = true) (hc : count ≤ 4096)
    (typed : OpTyped fs slots (op,dst))
    (localOp : match op with | .exact .. | .invoke .. | .lookup .. => False | _ => True) :
    Steps (row c fn i params) ((opLines narrow fs tables slots fn i dst op).map Line.text)
      (running w ops) (running w (ops.push op)) := by
  cases op <;> simp only at localOp <;> try contradiction
  case boolEq a b => exact cmp_steps _ _ _ _ _ _ _ hd bound _ _ _ _ false false a b typed
  case boolNe a b => exact cmp_steps _ _ _ _ _ _ _ hd bound _ _ _ _ false true a b typed
  case finiteEq a b => exact cmp_steps _ _ _ _ _ _ _ hd bound _ _ _ _ true false a b typed
  case finiteNe a b => exact cmp_steps _ _ _ _ _ _ _ hd bound _ _ _ _ true true a b typed
  case primitive idx ks r args => exact primitive_steps _ _ _ _ _ _ _ hd bound _ _ _ _ _ idx ks r args valid hc typed
  case transfer s n src =>
    exact transfer_steps _ _ _ _ _ _ _ hd bound _ _ _ _ s n src (of_decide_eq_true valid) typed
  case real f bits =>
    have small : bits < 2 ^ f.width := of_decide_eq_true valid
    refine .cons (one _ _ _ _ _ _ _ hd bound (simple_bits i f bits small) _ ?_) .nil
    simp [Line.text,bitsText,String.append_assoc]
  case realOp f ar args => exact real_steps _ _ _ _ _ _ _ hd bound _ _ _ _ f ar args typed
  case option payload step a => exact option_steps _ _ _ _ _ _ _ hd bound _ _ _ _ payload step a valid typed
  case vec element step args => exact vec_steps _ _ _ _ _ _ _ hd bound _ _ _ _ element step args typed
  case string value => exact string_steps _ _ _ _ _ _ _ hd bound _ _ _ _ value
  case text step args => exact text_steps _ _ _ _ _ _ _ hd bound _ _ _ _ step args typed
  case outcome value error step a =>
    have boxed : value.boxed = true ∧ error.boxed = true := by simpa [Op.validPrimitive] using valid
    exact result_steps _ _ _ _ _ _ _ hd bound _ _ _ _ value error step a boxed.1 boxed.2 typed
  case realCompare f k a b => exact real_compare_steps _ _ _ _ _ _ _ hd bound _ _ _ _ f k a b typed
  all_goals exact basic_steps _ _ _ _ _ _ _ hd bound _ _ _ _ _ _ valid typed (by trivial)
end VastitasOracle.FlowWires
