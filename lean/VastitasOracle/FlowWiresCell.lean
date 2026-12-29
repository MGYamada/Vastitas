import VastitasOracle.FlowWiresReal

set_option autoImplicit false

/-! A scalar transfer is printed as one load or as a store followed by
a Unit result. The annotation recovers its typed slot. Exact reprinting
additionally checks the operand of the store and the address and alignment. -/
namespace VastitasOracle.FlowWires
open VastitasKernel LLVM ExactFlow Framing ExactLibrary FlowMachine MidIR

private theorem transfer_simple (i : Nat) (op : Op) (code tag : String)
    (clean : ';' ∉ code.toList) (body : '=' ∉ code.toList)
    (note : ';' ∉ tag.toList ∧ '=' ∉ tag.toList)
    (normal : ordinary (code ++ " ; " ++ tag))
    (parsed : readAnnotation tag = some op) : Simple i op (code ++ " ; " ++ tag) := by
  have nonunit : (code ++ " ; " ++ tag == "add i32 0, 0") = false := by
    refine beq_eq_false_iff_ne.mpr fun bad => ?_
    have contains : ';' ∈ (code ++ " ; " ++ tag).toList := by simp
    rw [bad] at contains
    contradiction
  have sep := FlowData.split_second code " ; " tag ' ' ';' [' '] rfl (by decide) clean note.1
  refine ⟨by simp [body,note.2],normal,?_⟩
  intros
  simp only [readOp,nonunit,Bool.false_eq_true,↓reduceIte,sep,parsed]

private def readText (s : Storage.Scalar) := "load " ++ (cellKind s).abi ++ ", ptr %xfer, align 16"
private def readTag (s : Storage.Scalar) (n : Nat) := "transfer.read " ++ cellName s ++ " " ++ toString n
private def writeTag (s : Storage.Scalar) (n src : Nat) :=
  "transfer.write " ++ cellName s ++ " " ++ toString n ++ " " ++ toString src

private theorem read_simple (i : Nat) (s : Storage.Scalar) (n : Nat) (small : n < 100000) :
    Simple i (.transfer s n none) (readText s ++ " ; " ++ readTag s n) := by
  apply transfer_simple
  · cases s <;> decide
  · cases s <;> decide
  · have semi := FlowData.decimal_safe (c := ';') rfl n
    have eq := FlowData.decimal_safe (c := '=') rfl n
    cases s <;> simp_all [readTag,cellName]
  · apply ordinary_of (p := readText s) (by simp [String.startsWith_string_iff])
    cases s <;> decide
  · have noSpace := FlowData.decimal_safe (c := ' ') rfl n
    have words := spaces ["transfer.read",cellName s,toString n] (by simp) (by cases s <;> simp_all [cellName])
    simp only [String.intercalate_cons_cons,String.intercalate_singleton,←String.append_assoc] at words
    have parsed := FlowData.indexOf "" n small
    rw [String.empty_append] at parsed
    have same : cellNames.lookup (cellName s) = some s := by cases s <;> decide
    change (readTag s n).splitOn " " = _ at words
    simp only [readAnnotation,words,same,parsed,bind,Option.bind_some,pure]

private theorem write_simple (i : Nat) (s : Storage.Scalar) (n src : Nat)
    (small : n < 100000) (hs : src < 100000) :
    Simple i (.transfer s n (some src)) ("add i32 0, 0" ++ " ; " ++ writeTag s n src) := by
  apply transfer_simple
  · decide
  · decide
  · have semi := FlowData.decimal_safe (c := ';') rfl
    have eq := FlowData.decimal_safe (c := '=') rfl
    cases s <;> simp_all [writeTag,cellName]
  · apply ordinary_of (p := "add ") _ (by decide)
    simp [String.startsWith_string_iff]
  · have noSpace := FlowData.decimal_safe (c := ' ') rfl
    have words := spaces ["transfer.write",cellName s,toString n,toString src] (by simp) (by cases s <;> simp_all [cellName])
    simp only [String.intercalate_cons_cons,String.intercalate_singleton,←String.append_assoc] at words
    have parsed := FlowData.indexOf "" n small
    have ref := FlowData.indexOf "" src hs
    rw [String.empty_append] at parsed ref
    have same : cellNames.lookup (cellName s) = some s := by cases s <;> decide
    change (writeTag s n src).splitOn " " = _ at words
    simp only [readAnnotation,words,same,parsed,ref,bind,Option.bind_some,pure]

variable (c : Scanned) (fn i dst : Nat) (params : List Kind) (w : PhiInputs) (ops : Array Op)
    (hd : dst = params.length + ops.size) (bound : dst < 4096)

private theorem store_ignored (line : String) (hit : line.startsWith "  store ") :
    row c fn i params line (running w ops) = some (.yield (running w ops)) := by
  have pre := FlowData.apart hit
  have other : line.startsWith (s!"  %b{i}v") = false := by
    apply pre
    change FlowData.Distinct _ ("  %b" ++ toString i ++ "v")
    simp [FlowData.Distinct]
  have ret := pre "  ret " (by decide)
  have ne : (line == "  ret ptr null") = false ∧ (line == "  ret i32 1") = false := by
    constructor <;> refine beq_eq_false_iff_ne.mpr fun bad => ?_ <;> rw [bad, String.startsWith_string_eq_false_iff] at ret <;> exact ret (by decide)
  simp only [row,running,pre "  %cmp" (by decide),pre "  %ok" (by decide),
    pre "  %cell" (by decide),List.any_cons,pre "  %in" (by decide),pre "  %base" (by decide),
    pre "  %row" (by decide),List.any_nil,pre "  %zero" (by decide),pre "  %product" (by decide),
    pre "  %quotient" (by decide),other,pre "  %cond" (by decide),pre "  %status" (by decide),
    pre "  %done" (by decide),pre "  %extent" (by decide),pre "  call void @vq_storage_refuse(" (by decide),
    pre "  br i1 %done" (by decide),ne.1,ne.2,pre "  br label " (by decide),pre "  br i1 " (by decide),
    ret,Bool.false_or,Bool.false_eq_true,↓reduceIte]
  rfl

include hd bound in
theorem transfer_steps (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable)
    (slots : Array Kind) (s : Storage.Scalar) (n : Nat) (src : Option Nat) (small : n < 100000)
    (typed : OpTyped fs slots (.transfer s n src,dst)) :
    Steps (row c fn i params) ((opLines narrow fs tables slots fn i dst (.transfer s n src)).map Line.text)
      (running w ops) (running w (ops.push (.transfer s n src))) := by
  cases src with
  | none =>
    refine .cons (one _ _ _ _ _ _ _ hd bound (read_simple i s n small) _ ?_) .nil
    simp [Line.text,readText,readTag,String.append_assoc]
    rfl
  | some a =>
    have ha := one_arg typed (a := a) (ps := [cellKind s]) rfl bound
    refine .cons (store_ignored _ _ _ _ _ _ _ ?_)
      (.cons (one _ _ _ _ _ _ _ hd bound (write_simple i s n a small ha) _ ?_) .nil)
    · simp [String.startsWith_string_iff,Line.text]
    · simp [Line.text,writeTag,String.append_assoc]
      rfl
end VastitasOracle.FlowWires
