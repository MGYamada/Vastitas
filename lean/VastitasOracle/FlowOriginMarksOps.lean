import VastitasOracle.FlowOriginMarks

set_option autoImplicit false
namespace VastitasOracle.FlowOriginMarks
open VastitasKernel LLVM LLVM.ExactFlow Framing FlowData

macro "safeParts" : tactic =>
  `(tactic| repeat' first
    | with_reducible assumption
    | with_reducible apply L.nil
    | with_reducible apply L.cons
    | with_reducible apply L.app
    | with_reducible apply L.sep
    | with_reducible apply L.rep
    | with_reducible apply LS.nil
    | with_reducible apply LS.cons
    | with_reducible apply LS.app
    | with_reducible apply LS.rep
    | with_reducible apply OK.append
    | with_reducible apply number
    | with_reducible apply numeric
    | with_reducible apply integer
    | with_reducible apply kind
    | with_reducible apply abi
    | with_reducible apply fmt
    | with_reducible apply pred
    | with_reducible apply callee
    | with_reducible apply lookup
    | with_reducible apply primitive
    | with_reducible apply realOp
    | with_reducible apply stepAbi
    | with_reducible apply step_name
    | with_reducible apply escaped
    | (with_reducible apply LS.map; intro)
    | (with_reducible apply LS.flatMap; intro)
    | (with_reducible apply L.flatMap; intro)
    | decide +kernel)

theorem step (s : ExactLibrary.Step) (f b dst : Nat) : L (stepLine s f b dst) := by
  simp only [stepLine,reg,stepSymbol]
  safeParts
  split
  all_goals try simp only [constantName,constantScope]
  all_goals safeParts

private theorem scalarLabel (assign rhs : Line) (f : BinaryFloat.Format) (op : MidIR.RealOp)
    (slots : String) (a : L assign) (r : L rhs) (h : OK slots) : L (scalarLine assign rhs f op slots) := by
  have tag : OK (op.name f) := by
    cases f <;> cases op with
    | binary k => cases k <;> decide +kernel
    | scalar k =>
      cases k with
      | component im => cases im <;> decide +kernel
      | _ => decide +kernel
    | _ => decide +kernel
  unfold scalarLine
  safeParts

private theorem scalarRhs_ok (fmt : BinaryFloat.Format) (b d : Nat) (r : Line)
    (k : ScalarMap) (hr : L r) : L (scalarRhs fmt b d r k) := by
  have agg : OK (complexType fmt) := abi (.complex fmt)
  cases k with
  | component im => cases im <;> simp only [scalarRhs] <;> safeParts
  | _ => simp only [scalarRhs]; safeParts

private theorem scalarTemps_ok (fmt : BinaryFloat.Format) (b d : Nat) (r : Line)
    (k : ScalarMap) (hr : L r) : LS (scalarTemps fmt b d r k) := by
  cases k <;> simp only [scalarTemps] <;> safeParts

theorem real (fmt : BinaryFloat.Format) (assign : Line) (b d : Nat) (r : Nat → Line)
    (op : MidIR.RealOp) (args : List Nat) (ha : L assign) (hr : ∀ a, L (r a)) :
    LS (realLines fmt assign b d r op args) := by
  unfold realLines
  split
  · exact LS.app (scalarTemps_ok _ _ _ _ _ (hr _)) (LS.cons
      (scalarLabel _ _ _ _ _ ha (scalarRhs_ok _ _ _ _ _ (hr _)) (number _)) LS.nil)
  · have agg : OK (complexType fmt) := abi (.complex fmt)
    refine LS.cons ?_ (LS.cons (scalarLabel _ _ _ _ _ ha ?_ ?_) LS.nil)
    · unfold insertReal
      safeParts
      apply hr
    · unfold insertImag
      safeParts
      apply hr
    · safeParts
  all_goals safeParts
  all_goals apply hr

theorem lookupLines_ok (narrow : Bool) (assign : Line) (b dst : Nat) (r : Nat → Line)
    (table : Nat) (dims args : List Nat) (ha : L assign) (hr : ∀ a, L (r a)) :
    LS (lookupLines narrow assign b dst r table dims args) := by
  unfold lookupLines
  extract_lets place register operand binary instr
  have hr' : ∀ r, L (register r) := by
    intro reg
    cases reg <;> dsimp only [register,place] <;> safeParts
  have ho : ∀ x, L (operand x) := by
    intro x
    cases x <;> dsimp only [operand] <;> first | with_reducible apply hr | with_reducible apply hr' | safeParts
  have hb : ∀ d name x y, OK name → L (binary d name x y) := by
    intro d name x y hn
    dsimp only [binary]
    safeParts
    all_goals first | with_reducible apply hr' | with_reducible apply ho
  have hi : ∀ i, L (instr i) := by
    intro i
    cases i <;> dsimp only [instr]
    all_goals try with_reducible apply hb; decide +kernel
    safeParts
    all_goals first | with_reducible apply hr' | with_reducible apply ho
  dsimp only [tableName,place]
  apply LS.app (LS.map hi)
  split <;> safeParts
  all_goals apply ho

private theorem optionLabel (assign : Line) (b : Nat) (payload : ExactLibrary.Kind) (step : MidIR.OptionOp)
    (a : Nat) (h : L assign) : L (optionLine assign b payload step a) := by
  have name : OK step.name := by cases step <;> decide +kernel
  have tag : OK (optionTag payload step) := by unfold optionTag; safeParts
  have last : OK (optionDefault payload step) := by
    cases step <;> cases payload <;> first
      | exact (by decide +kernel : OK "")
      | exact (by decide +kernel : OK ", i32 1")
      | exact (by decide +kernel : OK ", i32 0")
  unfold optionLine optionRhs reg
  safeParts

private theorem resultLabel (assign : Line) (b : Nat) (value error : ExactLibrary.Kind) (step : MidIR.ResultOp)
    (a : Nat) (h : L assign) : L (resultLine assign b value error step a) := by
  have name : OK step.name := by cases step <;> decide +kernel
  have tag : OK (resultTag value error step) := by unfold resultTag; safeParts
  have part : ∀ kind : ExactLibrary.Kind, OK (optionDefault kind .get) := by
    intro kind
    have texts : optionDefault kind .get = ", i32 0" ∨ optionDefault kind .get = ", i32 1" ∨
        optionDefault kind .get = ", i32 2" ∨ optionDefault kind .get = ", i32 3" := by
      cases kind <;> simp [optionDefault]
    rcases texts with same | same | same | same <;> rw [same] <;> decide +kernel
  have last : OK (resultDefault value error step) := by
    cases step
    case getOk => exact part value
    case getErr => exact part error
    all_goals exact (by decide +kernel : OK "")
  unfold resultLine resultRhs reg
  safeParts

private theorem vecLabel (assign : Line) (b : Nat) (element : VecElem) (step : MidIR.VecOp)
    (args : List Nat) (h : L assign) : L (vecLine assign b element step args) := by
  have name : OK (step.name element) := by cases element <;> cases step <;> decide +kernel
  unfold vecLine vecRhs typedOperands reg
  safeParts

/-- The line of a string literal: the bytes of the literal are digits after
backslashes, in the tag as in the constant. -/
private theorem textLabel (assign : Line) (f b dst : Nat) (value : String) (h : L assign) :
    L (textLine assign f b dst value) := by
  have bytes : OK (escapedText value) := by rw [FlowData.escaped_text]; exact escaped _
  unfold textLine textName constantScope
  safeParts

private theorem textStepLabel (assign : Line) (b : Nat) (step : TextStep) (args : List Nat) (h : L assign) :
    L (textStepLine assign b step args) := by
  have name : OK step.name := by cases step <;> decide +kernel
  unfold textStepLine textRhs typedOperands reg
  safeParts

theorem ops (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable)
    (kinds : Array ExactLibrary.Kind) (f b dst : Nat) (op : Op) :
    LS (opLines narrow fs tables kinds f b dst op) := by
  cases op <;> simp only [opLines,cmpReg,fnName,primitiveSymbol,runtime]
  case option payload step a => exact LS.cons (optionLabel _ _ _ _ _ (by simp only [reg]; safeParts)) LS.nil
  case vec element step args => exact LS.cons (vecLabel _ _ _ _ _ (by simp only [reg]; safeParts)) LS.nil
  case string value => exact LS.cons (textLabel _ _ _ _ _ (by simp only [reg]; safeParts)) LS.nil
  case text step args => exact LS.cons (textStepLabel _ _ _ _ (by simp only [reg]; safeParts)) LS.nil
  case outcome value error step a =>
    exact LS.cons (resultLabel _ _ _ _ _ _ (by simp only [reg]; safeParts)) LS.nil
  case transfer s slot src => cases src <;> cases s <;> simp only [reg] <;> safeParts
  all_goals try with_reducible apply real <;> first | intro a; unfold reg; safeParts | unfold reg; safeParts
  all_goals try with_reducible apply lookupLines_ok <;> first | intro a; unfold reg; safeParts | unfold reg; safeParts
  all_goals try simp only [reg]
  all_goals safeParts
  all_goals first | with_reducible apply step | (unfold typedArg reg; safeParts) | (split <;> decide +kernel)

theorem stored (ds : Array (List UInt64)) (i : Nat) (call : StorageCall) :
    L (storageLine ds i call) := by
  simp only [storageLine,storageSymbol]
  apply L.app
  · apply L.app
    · apply L.app
      · apply L.app
        · safeParts
          split
          all_goals try simp only [extentReg]
          all_goals safeParts
        · generalize call.diagonals = diags
          induction diags with
          | nil => exact L.nil
          | cons d ds ih =>
            simp only [List.flatMap_cons,List.cons_append,List.nil_append,DiagonalConstant.operands,DiagonalConstant.name] at ih ⊢
            safeParts
      · split <;> safeParts
    · split
      · exact L.nil
      · unfold reportName
        split <;> safeParts
  · safeParts

theorem output (i : Nat) (k : ExactLibrary.Kind) (label : Option String) : L (outputCall i k label) := by
  cases k <;> cases label <;> simp only [outputCall,reg] <;> safeParts
  all_goals try split <;> safeParts

set_option maxHeartbeats 450000 in
theorem block_tail (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable)
    (diagonals : Array (List UInt64)) (fn i : Nat) (result : ExactLibrary.Kind)
    (b : Block) (incoming : List (Nat × Array Nat)) (output : Option (Option String)) :
    LS (blockLines narrow fs tables diagonals fn i result b incoming output).tail := by
  simp only [blockLines,Id.run,pure,List.cons_append,List.tail_cons,reg,edgeLabel]
  safeParts
  all_goals first
    | (with_reducible apply ops)
    | (split <;> safeParts)
    | skip
  all_goals try with_reducible apply FlowOriginMarks.output
  all_goals try with_reducible apply stored
  all_goals try simp only [rc,refusalLine,typedArg,extentLines,runtime,extentReg,reg]
  all_goals safeParts
  all_goals split <;> safeParts
end VastitasOracle.FlowOriginMarks
