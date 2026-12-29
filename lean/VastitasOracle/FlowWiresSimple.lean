import VastitasOracle.FlowWiresOps
import VastitasOracle.FlowControl
set_option autoImplicit false

namespace VastitasOracle.FlowWires
open VastitasKernel LLVM ExactFlow Framing ExactLibrary FlowMachine MidIR

def ordinary (rhs : String) :=
  ∀ p ∈ ["phi ","select ","load i32","call i32 @vq_t"], rhs.startsWith p = false

theorem ordinary_of {rhs p : String} (start : rhs.startsWith p)
    (ok : (["phi ","select ","load i32","call i32 @vq_t"].all (fun a => decide (FlowData.Distinct p a)))) :
    ordinary rhs :=
  fun a ha => FlowData.apart start a (of_decide_eq_true (List.all_eq_true.mp ok _ ha))

theorem neqUnit {rhs p : String} (start : rhs.startsWith p)
    (ok : FlowData.Distinct p "add i32 0, 0") : (rhs == "add i32 0, 0") = false := by
  have h := FlowData.apart start _ ok
  exact beq_eq_false_iff_ne.mpr (fun e => by simp [e] at h)

theorem noStatus {rhs : String} (h : ';' ∉ rhs.toList) : rhs.splitOn " ; " = [rhs] :=
  FlowSplit.splitOn_single _ _ (by decide) (fun bad => h (bad.subset (by decide)))

theorem strip_end (p s : String) : strip (p ++ s) p "" = some s := by
  simpa using FlowData.strip p s ""

theorem safe_eq (i s : Nat) : '=' ∉ (reg i s).text.toList := reg_safe (by decide) (by decide) _ _
theorem safe_status (i s : Nat) : ';' ∉ (reg i s).text.toList := reg_safe (by decide) (by decide) _ _

variable (c : Scanned) (fn i dst : Nat) (params : List Kind) (w : PhiInputs) (ops : Array Op)
    (hd : dst = params.length + ops.size) (bound : dst < 4096)

def assign (i dst : Nat) := "  " :: reg i dst ++ [" = "]

include hd bound in
theorem assign_lines (op : Op) (ls : Line) (rhs : String)
    (eq : ls.text = "  " ++ (reg i dst).text ++ " = " ++ rhs) (safe : '=' ∉ rhs.toList)
    (normal : ordinary rhs)
    (read : readOp (c.1.getD i {}) fn i dst ls.text rhs = some op) :
    Steps (row c fn i params) [ls.text] (running w ops) (running w (ops.push op)) :=
  .cons (assign_step _ _ _ _ _ _ _ _ _ _ hd bound eq safe normal read) .nil

def Simple (i : Nat) (op : Op) (rhs : String) :=
  '=' ∉ rhs.toList ∧ ordinary rhs ∧
    ∀ (consts : Std.HashMap Nat String) (fn dst : Nat) (line : String), readOp consts fn i dst line rhs = some op

theorem simple_unit (i : Nat) : Simple i .unit "add i32 0, 0" := by
  refine ⟨by decide, ordinary_of (p := "add ") (String.startsWith_string_iff.mpr (by decide)) (by decide),?_⟩
  intros
  rfl

theorem simple_boolean (i : Nat) (bit : Bool) :
    Simple i (.boolean bit) ("or i32 0, " ++ if bit then "1" else "0") := by
  let rhs := "or i32 0, " ++ if bit then "1" else "0"
  have start : rhs.startsWith "or i32 0, " := by simp [rhs]
  have clean := noStatus (rhs := rhs) (by unfold rhs; cases bit <;> decide)
  refine ⟨by cases bit <;> decide,ordinary_of start (by decide),?_⟩
  intros
  have pre := FlowData.apart start
  unfold rhs at start pre clean
  simp only [readOp,neqUnit start (by decide),Bool.false_eq_true,↓reduceIte,clean,start,
    pre "sub i32 " (by decide),pre "bitcast ptr " (by decide),strip_end,bind,Option.bind_some]
  cases bit <;> rfl

theorem simple_finite (i n : Nat) (hn : n < 4096) :
    Simple i (.finite n) ("sub i32 " ++ toString n ++ ", 0") := by
  have start : ("sub i32 " ++ toString n ++ ", 0").startsWith "sub i32 " := by simp
  have semi := FlowData.decimal_safe (c := ';') (by decide) n
  have eq := FlowData.decimal_safe (c := '=') (by decide) n
  simp at semi eq
  refine ⟨by simp [eq],ordinary_of start (by decide),?_⟩
  intros
  have idx := FlowData.indexOf "" n (by omega)
  rw [String.empty_append] at idx
  have clean := noStatus (rhs := "sub i32 " ++ toString n ++ ", 0") (by simp [semi])
  simp only [readOp,neqUnit start (by decide),Bool.false_eq_true,↓reduceIte,clean,start,
    FlowData.strip,idx,bind,Option.bind_some,pure]

theorem simple_status (i : Nat) (x : Int) :
    Simple i (.status x) ("sub i32 " ++ toString (exitStatus x).toNat ++ ", 0" ++ " ; status " ++ toString x) := by
  let left := "sub i32 " ++ toString (exitStatus x).toNat ++ ", 0"
  have start : (left ++ " ; status " ++ toString x).startsWith "sub i32 " := by simp [left]
  have semi := FlowData.decimal_safe (c := ';') (by decide) (exitStatus x).toNat
  have eq := FlowData.decimal_safe (c := '=') (by decide) (exitStatus x).toNat
  have right := FlowData.int_safe (c := '=') (by decide) (by decide) x
  simp at semi eq right
  have spl := FlowData.split_second left " ; " ("status" ++ " " ++ toString x) ' ' ';' [' ']
    rfl (by decide) (by simp [left,semi]) (by
      rw [String.toList_append]
      exact fun h => (List.mem_append.mp h).elim (by decide) (FlowData.int_safe (by decide) (by decide) _))
  have words := FlowSplit.splitOn_simple "status" " " (toString x) ' ' [] rfl
    (by decide) (FlowData.int_safe (by decide) (by decide) _)
  have join : left ++ " ; status " ++ toString x = left ++ " ; " ++ ("status" ++ " " ++ toString x) := by
    change left ++ (" ; " ++ ("status" ++ " ")) ++ toString x = _
    simp only [String.append_assoc]
  rw [← join] at spl
  unfold left at spl start
  refine ⟨by simp [eq,right],ordinary_of start (by decide),?_⟩
  intros
  have back : (toString x).toInt? = some x := Int.toInt?_repr x
  simp only [readOp,neqUnit start (by decide),Bool.false_eq_true,↓reduceIte,spl,readAnnotation,
    words,beq_self_eq_true,back,bind,Option.bind_some,pure]

theorem simple_view (i a : Nat) (ha : a < 100000) :
    Simple i (.view a) ("bitcast ptr " ++ (reg i a).text ++ " to ptr") := by
  have start : ("bitcast ptr " ++ (reg i a).text ++ " to ptr").startsWith "bitcast ptr " := by simp
  have clean := noStatus (rhs := "bitcast ptr " ++ (reg i a).text ++ " to ptr") (by simp [safe_status])
  refine ⟨by simp [safe_eq],ordinary_of start (by decide),?_⟩
  intros
  simp only [readOp,neqUnit start (by decide),Bool.false_eq_true,↓reduceIte,clean,start,
    FlowData.apart start "sub i32 " (by decide),FlowData.strip,read_slot i a ha,bind,Option.bind_some,pure]

theorem simple_not (i a : Nat) (ha : a < 100000) :
    Simple i (.boolNot a) ("xor i32 " ++ (reg i a).text ++ ", 1") := by
  have start : ("xor i32 " ++ (reg i a).text ++ ", 1").startsWith "xor i32 " := by simp
  have clean := noStatus (rhs := "xor i32 " ++ (reg i a).text ++ ", 1") (by simp [safe_status])
  have pre := FlowData.apart start
  refine ⟨by simp [safe_eq],ordinary_of start (by decide),?_⟩
  intros
  simp only [readOp,neqUnit start (by decide),Bool.false_eq_true,↓reduceIte,clean,start,
    pre "sub i32 " (by decide),pre "bitcast ptr " (by decide),pre "or i32 0, " (by decide),
    FlowData.strip,read_slot i a ha,bind,Option.bind_some,pure]

def regs (i a b : Nat) := (reg i a).text ++ ", " ++ (reg i b).text

theorem regs_split (i a b : Nat) : (regs i a b).splitOn ", " = [(reg i a).text,(reg i b).text] :=
  FlowSplit.splitOn_simple _ _ _ ',' [' '] rfl (reg_safe (by decide) (by decide) _ _)
    (reg_safe (by decide) (by decide) _ _)

theorem simple_and (i a b : Nat) (ha : a < 100000) (hb : b < 100000) :
    Simple i (.boolAnd a b) ("and i32 " ++ regs i a b) := by
  have start : ("and i32 " ++ regs i a b).startsWith "and i32 " := by simp
  have also : ("and i32 " ++ regs i a b).startsWith "and " := by
    apply String.startsWith_string_iff.mpr; simp
  have clean := noStatus (rhs := "and i32 " ++ regs i a b) (by simp [regs,safe_status])
  have pre := FlowData.apart start
  refine ⟨by simp [regs,safe_eq],ordinary_of start (by decide),?_⟩
  intros
  simp only [readOp,neqUnit start (by decide),Bool.false_eq_true,↓reduceIte,clean,start,also,
    pre "sub i32 " (by decide),pre "bitcast ptr " (by decide),pre "or i32 0, " (by decide),
    pre "xor i32 " (by decide),Bool.true_or,strip_end,regs_split,read_slot _ _ ha,read_slot _ _ hb,
    bind,Option.bind_some,pure]

theorem simple_or (i a b : Nat) (ha : a < 100000) (hb : b < 100000) :
    Simple i (.boolOr a b) ("or i32 " ++ regs i a b) := by
  have start : ("or i32 " ++ regs i a b).startsWith "or i32 %" := by
    apply String.startsWith_string_iff.mpr; simp [regs,reg,Line.text]
  have also : ("or i32 " ++ regs i a b).startsWith "or i32 " := by simp
  have clean := noStatus (rhs := "or i32 " ++ regs i a b) (by simp [regs,safe_status])
  have pre := FlowData.apart start
  refine ⟨by simp [regs,safe_eq],ordinary_of start (by decide),?_⟩
  intros
  simp only [readOp,neqUnit start (by decide),Bool.false_eq_true,↓reduceIte,clean,also,
    pre "sub i32 " (by decide),pre "bitcast ptr " (by decide),pre "or i32 0, " (by decide),
    pre "xor i32 " (by decide),pre "and i32 " (by decide),pre "and " (by decide),Bool.false_or,
    strip_end,regs_split,read_slot _ _ ha,read_slot _ _ hb,bind,Option.bind_some,pure]

include hd bound in
theorem one {op : Op} {rhs : String} (simple : Simple i op rhs) (ls : Line)
    (eq : ls.text = "  " ++ (reg i dst).text ++ " = " ++ rhs) :
    row c fn i params ls.text (running w ops) = some (.yield (running w (ops.push op))) :=
  assign_step _ _ _ _ _ _ _ _ _ _ hd bound eq simple.1 simple.2.1 (simple.2.2 ..)

theorem one_arg {fs : Array Signature} {slots : Array Kind} {dst : Nat} {op : Op}
    (h : OpTyped fs slots (op,dst)) {a : Nat} {ps : List Kind}
    (e : op.inputs fs = some ([a],ps)) (le : dst < 4096) : a < 100000 := by
  obtain ⟨args,p,hit,lt,_⟩ := h
  simp only [e,Option.some.injEq,Prod.mk.injEq] at hit
  rw [←hit.1] at lt
  have k := lt a (by simp)
  omega

theorem two_args {fs : Array Signature} {slots : Array Kind} {dst : Nat} {op : Op}
    (h : OpTyped fs slots (op,dst)) {a b : Nat} {ps : List Kind}
    (e : op.inputs fs = some ([a,b],ps)) (le : dst < 4096) : a < 100000 ∧ b < 100000 := by
  obtain ⟨args,p,hit,lt,_⟩ := h
  simp only [e,Option.some.injEq,Prod.mk.injEq] at hit
  rw [←hit.1] at lt
  have x := lt a (by simp)
  have y := lt b (by simp)
  omega

def basic : Op → Prop
  | .unit | .boolean _ | .boolNot _ | .boolAnd .. | .boolOr .. | .finite _ | .view _ | .status _ => True
  | _ => False

include hd bound in
theorem basic_steps (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable)
    (slots : Array Kind) (count : Nat) (op : Op) (valid : Op.validPrimitive count tables op = true)
    (typed : OpTyped fs slots (op,dst)) (ok : basic op) :
    Steps (row c fn i params) ((opLines narrow fs tables slots fn i dst op).map Line.text)
      (running w ops) (running w (ops.push op)) := by
  cases op <;> simp only [basic] at ok <;> try contradiction
  case unit =>
    refine .cons (one _ _ _ _ _ _ _ hd bound (simple_unit i) _ ?_) .nil
    simp [Line.text,String.append_assoc]
  case boolean bit =>
    refine .cons (one _ _ _ _ _ _ _ hd bound (simple_boolean i bit) _ ?_) .nil
    simp [Line.text,String.append_assoc]
  case boolNot a =>
    have ha := one_arg typed (a := a) (ps := [.bool]) rfl bound
    refine .cons (one _ _ _ _ _ _ _ hd bound (simple_not i a ha) _ ?_) .nil
    simp [Line.text,String.append_assoc]
  case boolAnd a b =>
    obtain ⟨ha,hb⟩ := two_args typed (a := a) (b := b) (ps := [.bool,.bool]) rfl bound
    refine .cons (one _ _ _ _ _ _ _ hd bound (simple_and i a b ha hb) _ ?_) .nil
    simp [Line.text,regs,String.append_assoc]
  case boolOr a b =>
    obtain ⟨ha,hb⟩ := two_args typed (a := a) (b := b) (ps := [.bool,.bool]) rfl bound
    refine .cons (one _ _ _ _ _ _ _ hd bound (simple_or i a b ha hb) _ ?_) .nil
    simp [Line.text,regs,String.append_assoc]
  case finite n =>
    have hn : n < 4096 := of_decide_eq_true valid
    refine .cons (one _ _ _ _ _ _ _ hd bound (simple_finite i n hn) _ ?_) .nil
    simp [Line.text,String.append_assoc]
  case view a =>
    have ha := one_arg typed (a := a) (ps := [.indexed]) rfl bound
    refine .cons (one _ _ _ _ _ _ _ hd bound (simple_view i a ha) _ ?_)
      (.cons (FlowControl.rc_skip "retain" dst) .nil)
    simp [Line.text,String.append_assoc]
  case status x =>
    refine .cons (one _ _ _ _ _ _ _ hd bound (simple_status i x) _ ?_) .nil
    simp [Line.text,String.append_assoc]
end VastitasOracle.FlowWires
