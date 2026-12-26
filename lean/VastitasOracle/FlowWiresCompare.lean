import VastitasOracle.FlowWiresSimple
import VastitasOracle.FlowReplace
set_option autoImplicit false

namespace VastitasOracle.FlowWires
open VastitasKernel LLVM ExactFlow Framing ExactLibrary FlowMachine MidIR

def realArgs (name : String) (f : BinaryFloat.Format) (i a b : Nat) :=
  name ++ " " ++ realType f ++ " " ++ regs i a b

theorem read_format (f : BinaryFloat.Format) : readFormat (realType f) = some f := by
  cases f <;> decide

theorem reals (name : String) (f : BinaryFloat.Format) (i a b : Nat)
    (ha : a < 100000) (hb : b < 100000) (space : ' ' ∉ name.toList) (comma : ',' ∉ name.toList) :
    readReals i (realArgs name f i a b) = some (name,f,a,b) := by
  let lhs := name ++ " " ++ realType f ++ " " ++ (reg i a).text
  let rhs := (reg i b).text
  have decimal := reg_safe (c := ',') (by decide) (by decide)
  have noc : ',' ∉ (realType f).toList := by cases f <;> decide
  have nos : ' ' ∉ (realType f).toList := by cases f <;> decide
  have sep := FlowReplace.replace ", " " " ',' [' '] rfl [lhs,rhs] (by simp)
    (by simp [lhs,rhs,decimal,comma,noc])
  have eq : realArgs name f i a b = String.intercalate ", " [lhs,rhs] := by
    simp [lhs,rhs,realArgs,regs,String.append_assoc]
  have join : String.intercalate " " [lhs,rhs] =
      String.intercalate " " [name,realType f,(reg i a).text,(reg i b).text] := by
    simp [lhs,rhs,String.append_assoc]
  have spl := FlowSplit.splitOn_intercalate " " [name,realType f,(reg i a).text,(reg i b).text]
    (by simp) ⟨' ',[],rfl,by simp⟩ (by
      intro x hx bad
      have m := bad.subset (by decide : ' ' ∈ " ".toList)
      have sp := reg_safe (c := ' ') (by decide) (by decide)
      simp at hx
      rcases hx with rfl|rfl|rfl|rfl <;> simp [space,nos,sp] at m)
  simp only [readReals,eq,sep,join,spl,read_format,read_slot _ _ ha,read_slot _ _ hb,
    bind,Option.bind_some,pure]

def comparing (w : PhiInputs) (ops : Array Op) (op : Op) : Frame :=
  (none,ops,some op,none,#[],none,none,none,none,w)

variable (c : Constants) (fn i dst : Nat) (params : List Kind) (w : PhiInputs) (ops : Array Op)
    (hd : dst = params.length + ops.size) (bound : dst < 4096)

include hd in
theorem compare_end (op : Op) :
    row c fn i params (Line.text (assign i dst ++ "zext i1 " :: cmpReg i dst ++ [" to i32"]))
      (comparing w ops op) = some (.yield (running w (ops.push op))) := by
  have eq : Line.text (assign i dst ++ "zext i1 " :: cmpReg i dst ++ [" to i32"]) =
      s!"  {(reg i (params.length + ops.size)).text} = zext i1 {(cmpReg i (params.length + ops.size)).text} to i32" := by
    rw [hd]
    change _ = "  " ++ (reg i _).text ++ " = zext i1 " ++ (cmpReg i _).text ++ " to i32"
    simp [Line.text, assign, String.append_assoc]
    rw [←String.append_assoc]; rfl
  simp only [row,comparing,eq,beq_self_eq_true,guard,↓reduceIte]
  rfl

include hd bound in
theorem real_compare (f : BinaryFloat.Format) (k : Comparison) (a b : Nat)
    (ha : a < 100000) (hb : b < 100000) :
    row c fn i params ("  " ++ (cmpReg i dst).text ++ " = fcmp " ++ realArgs (realPredicate k) f i a b)
      (running w ops) = some (.yield (comparing w ops (.realCompare f k a b))) := by
  let p := "  " ++ (cmpReg i dst).text ++ " = fcmp "
  let rhs := realArgs (realPredicate k) f i a b
  have start : (p ++ rhs).startsWith "  %cmp" := by
    apply String.startsWith_string_iff.mpr
    simp [p,cmpReg,Line.text]
  have stripped : strip (p ++ rhs) (s!"  {(cmpReg i dst).text} = fcmp ") "" = some rhs :=
    strip_end p rhs
  have hit : Registry.comparisons.find? (realPredicate · == realPredicate k) = some k := by
    cases k <;> decide
  have read := reals (realPredicate k) f i a b ha hb (by cases k <;> decide) (by cases k <;> decide)
  change row _ _ _ _ (p ++ rhs) _ = _
  change readReals i rhs = _ at read
  simp only [row,running,start,←hd,bound,guard,↓reduceIte,stripped,read,hit,
    bind,Option.bind_some,pure]
  rfl

def testOp (ord unequal : Bool) (a b : Nat) : Op :=
  if unequal then (if ord then .finiteNe a b else .boolNe a b)
  else (if ord then .finiteEq a b else .boolEq a b)
def testPred (unequal : Bool) := if unequal then "ne" else "eq"
def testArgs (unequal : Bool) (i a b : Nat) := testPred unequal ++ " i32 " ++ regs i a b
def note (ord : Bool) := if ord then " ; finite" else ""
def testText (ord unequal : Bool) (i a b : Nat) := testArgs unequal i a b ++ note ord

theorem test_note (ord unequal : Bool) (i a b : Nat) :
    (if (testText ord unequal i a b).endsWith " ; finite" then
      (((testText ord unequal i a b).dropEnd 9).toString,true)
     else (testText ord unequal i a b,false)) = (testArgs unequal i a b,ord) := by
  cases ord with
  | false =>
    have h : ';' ∉ (testArgs unequal i a b).toList := by
      cases unequal <;> simp [testArgs,testPred,regs,safe_status]
    have end_ : ¬ (testArgs unequal i a b).endsWith " ; finite" := by
      change ¬ (testArgs unequal i a b).toSlice.endsWith " ; finite"
      rw [String.Slice.endsWith_string_iff,String.copy_toSlice]
      exact fun bad => h (bad.subset (by decide))
    simp [testText,note,end_]
  | true =>
    have end_ : (testText true unequal i a b).endsWith " ; finite" := by
      change (testText true unequal i a b).toSlice.endsWith " ; finite"
      rw [String.Slice.endsWith_string_iff,String.copy_toSlice,testText,String.toList_append]
      exact ⟨_,rfl⟩
    rw [ite_eq_left end_]
    rw [Prod.mk.injEq]
    refine ⟨?_, rfl⟩
    change _root_.String.Slice.copy _ = _
    apply String.toList_inj.mp
    rw [String.dropEnd,String.Slice.toList_copy_dropEnd,String.copy_toSlice,testText,String.toList_append,List.length_append,
      show (note true).toList.length = 9 from rfl,Nat.add_sub_cancel,List.take_left]

theorem cmp_miss (p rhs : String) :
    strip (p ++ " = icmp " ++ rhs) (p ++ " = fcmp ") "" = none := by
  have no : (p ++ " = icmp " ++ rhs).startsWith (p ++ " = fcmp ") = false := by
    apply String.startsWith_string_eq_false_iff.mpr
    simp [List.append_assoc]
  simp [strip,no,guard]

include hd bound in
theorem int_compare (ord unequal : Bool) (a b : Nat)
    (ha : a < 100000) (hb : b < 100000) :
    row c fn i params ("  " ++ (cmpReg i dst).text ++ " = icmp " ++ testText ord unequal i a b)
      (running w ops) = some (.yield (comparing w ops (testOp ord unequal a b))) := by
  let p := "  " ++ (cmpReg i dst).text
  let rhs := testText ord unequal i a b
  have start : (p ++ " = icmp " ++ rhs).startsWith "  %cmp" := by
    apply String.startsWith_string_iff.mpr
    simp [p,cmpReg,Line.text]
  have miss : strip (p ++ " = icmp " ++ rhs) (s!"  {(cmpReg i dst).text} = fcmp ") "" = none :=
    cmp_miss p rhs
  have stripped : strip (p ++ " = icmp " ++ rhs) (s!"  {(cmpReg i dst).text} = icmp ") "" = some rhs :=
    strip_end _ rhs
  have args : (testArgs unequal i a b).splitOn " i32 " = [testPred unequal,regs i a b] := by
    apply FlowData.split_second _ _ _ ' ' 'i' ['3','2',' '] rfl (by decide)
    · cases unequal <;> decide
    · simp [regs,reg_safe (c := 'i') (by decide) (by decide)]
  change row _ _ _ _ (p ++ " = icmp " ++ rhs) _ = _
  unfold rhs at *
  simp only [row,running,start,←hd,bound,guard,↓reduceIte,miss,stripped,test_note,
    args,regs_split,read_slot _ _ ha,read_slot _ _ hb,bind,Option.bind_some,pure]
  cases unequal <;> rfl

include hd bound in
theorem real_compare_steps (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable)
    (slots : Array Kind) (f : BinaryFloat.Format) (k : Comparison) (a b : Nat)
    (typed : OpTyped fs slots (.realCompare f k a b,dst)) :
    Steps (row c fn i params) ((opLines narrow fs tables slots fn i dst (.realCompare f k a b)).map Line.text)
      (running w ops) (running w (ops.push (.realCompare f k a b))) := by
  obtain ⟨ha,hb⟩ := two_args typed (a := a) (b := b) (ps := [.real f,.real f]) rfl bound
  refine .cons ?_ (.cons (compare_end c fn i dst params w ops hd _) .nil)
  have first := real_compare c fn i dst params w ops hd bound f k a b ha hb
  simpa [realArgs,regs,Line.text,String.append_assoc] using first

include hd bound in
theorem cmp_steps (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable)
    (slots : Array Kind) (ord unequal : Bool) (a b : Nat)
    (typed : OpTyped fs slots (testOp ord unequal a b,dst)) :
    Steps (row c fn i params) ((opLines narrow fs tables slots fn i dst (testOp ord unequal a b)).map Line.text)
      (running w ops) (running w (ops.push (testOp ord unequal a b))) := by
  let k : Kind := if ord then .finite else .bool
  obtain ⟨ha,hb⟩ := two_args typed (a := a) (b := b) (ps := [k,k])
    (by cases ord <;> cases unequal <;> rfl) bound
  have first := int_compare c fn i dst params w ops hd bound ord unequal a b ha hb
  cases ord <;> cases unequal <;>
    refine .cons ?_ (.cons (compare_end c fn i dst params w ops hd _) .nil)
  all_goals simpa only [testText,testArgs,testPred,note,testOp,regs,Line.text,String.append_assoc,
    String.join_append,String.join_cons,String.join_nil,String.append_empty,List.cons_append,
    List.nil_append,Bool.false_eq_true,↓reduceIte] using first
end VastitasOracle.FlowWires
