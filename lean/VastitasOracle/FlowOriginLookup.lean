import VastitasOracle.FlowOriginLookupAddress

set_option autoImplicit false

namespace VastitasOracle.FlowWires
open VastitasKernel LLVM ExactFlow Framing ExactLibrary FlowMachine MidIR Lookup

theorem lookup_roundtrip (c : Constants) (fn i dst : Nat) (params : List Kind) (w : PhiInputs)
    (ops : Array Op) (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable)
    (slots : Array Kind) (table : Nat) (args : List Nat) (count : Nat)
    (hd : dst = params.length + ops.size) (bound : dst < 4096)
    (valid : Op.validPrimitive count tables (.lookup table args) = true) (size : tables.size ≤ 4096)
    (typed : OpTyped fs slots (.lookup table args,dst)) :
    Steps (FlowMachine.row c fn i params) ((opLines narrow fs tables slots fn i dst (.lookup table args)).map Line.text)
      (running w ops) (running w (ops.push (.lookup table args))) := by
  simp only [Op.validPrimitive,Option.any_eq_true] at valid
  obtain ⟨t,found,len⟩ := valid
  have ht : table < 100000 := Nat.lt_trans (Array.getElem?_eq_some_iff.mp found).choose (by omega)
  obtain ⟨refs,kinds,hit,less,_⟩ := typed
  have eq : (args,args.map fun _ => Kind.finite) = (refs,kinds) := Option.some.inj hit
  have safe : ∀ x ∈ args, x < 100000 := by
    intro x hx
    exact Nat.lt_trans (less x (by rw [← (Prod.mk.inj eq).1]; exact hx)) (by change dst < 100000; omega)
  simp only [opLines,found,Option.map_some,Option.getD_some]
  unfold lookupLines
  extract_lets place register operand binary instr
  have h : Printed i dst args instr := by
    constructor
    · intro a d
      simp [instr,binary,operand,register,place,Line.text,Lookup.compare,okHead,String.append_assoc]
      rw
        [show "  %ok" = "  " ++ "%ok" from rfl,
        show " = icmp ult i32 " = " = " ++ "icmp ult i32" ++ " " from rfl]
      simp only [String.append_assoc]
    all_goals intros; rw [String.startsWith_string_iff]
    all_goals simp [instr,binary,register,place,Line.text,
      show "  %in" = "  " ++ "%in" from rfl, show "  %base" = "  " ++ "%base" from rfl,
      show "  %row" = "  " ++ "%row" from rfl, show "%index" = "%in" ++ "dex" from rfl]
  rw [List.map_append]
  refine FlowData.steps_append (address_rows c fn i dst params w ops args safe instr h _ (eq_of_beq len)) ?_
  let addr := (operand (TableLoad.address t.dims).2).text
  have ok : addressSafe addr := by
    have d := FlowData.decimal_safe (c := '=') (by decide)
    have comma := FlowData.decimal_safe (c := ',') (by decide)
    simp at d comma
    unfold addr
    cases t.dims <;> simp [TableLoad.address,operand,register,place,addressSafe,Line.text,d,comma]
  split
  · simp only [List.map_cons,List.map_nil]
    refine Steps.cons ?_ Steps.nil
    have hit := read_call c fn i dst params w ops hd bound args table ht addr ok
    simp [addr,Line.text,tableName,Lookup.call,String.append_assoc] at hit ⊢
    exact hit
  · simp only [List.map_cons,List.map_nil]
    have first := read_cell c fn i dst params w ops args.toArray table ht addr ok
    have last := read_load c fn i dst params w ops hd bound args table
    simp [addr,Line.text,tableName,cellText,cellHead,place,Lookup.load,String.append_assoc] at first last ⊢
    exact .cons first (.cons last .nil)

end VastitasOracle.FlowWires
