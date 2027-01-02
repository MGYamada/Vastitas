import VastitasOracle.FlowWiresCompare
set_option autoImplicit false
namespace VastitasOracle.FlowWires
open VastitasKernel LLVM ExactFlow Framing ExactLibrary FlowMachine MidIR

def reserved : List String :=
  ["add i32 0, 0","sub i32 ","bitcast ptr ","or i32 0, ","xor i32 ","and i32 ","or i32 "]

theorem simple_real (i : Nat) (op : Op) (rhs : String)
    (normal : ordinary rhs)
    (safe : ∀ ch ∈ ['=',';','@'], ch ∉ rhs.toList)
    (notOther : ∀ p ∈ reserved, rhs.startsWith p = false)
    (accept : ["bitcast ", "fadd ", "fsub ", "fmul "].any (rhs.startsWith ·))
    (read : readReal i rhs = some op) : Simple i op rhs := by
  refine ⟨safe _ (by simp),normal,?_⟩
  intros
  have ne : (rhs == "add i32 0, 0") = false :=
    beq_eq_false_iff_ne.mpr (fun eq => by
      have h := notOther "add i32 0, 0" (by simp [reserved]); simp [eq] at h)
  have clean := noStatus (safe ';' (by simp))
  have at_ := safe '@' (by simp)
  have prim : rhs.splitOn " (ptr, i32, ...) @vastitas_primitive_" = [rhs] :=
    FlowSplit.splitOn_single _ _ (by decide) (fun bad => at_ (bad.subset (by decide)))
  have fun_ : rhs.splitOn " @vq_f" = [rhs] :=
    FlowSplit.splitOn_single _ _ (by decide) (fun bad => at_ (bad.subset (by decide)))
  simp only [readOp,ne,Bool.false_eq_true,↓reduceIte,clean,prim,fun_,accept,read,
    notOther "sub i32 " (by simp [reserved]),notOther "bitcast ptr " (by simp [reserved]),
    notOther "or i32 0, " (by simp [reserved]),notOther "xor i32 " (by simp [reserved]),
    notOther "and i32 " (by simp [reserved]),notOther "or i32 " (by simp [reserved]),
    Bool.false_or]

theorem not_reserved {rhs p : String} (start : rhs.startsWith p)
    (ok : reserved.all (fun a => decide (FlowData.Distinct p a))) :
    ∀ q ∈ reserved, rhs.startsWith q = false :=
  fun a ha => FlowData.apart start a (of_decide_eq_true (List.all_eq_true.mp ok _ ha))

theorem spaces (xs : List String) (ne : xs ≠ []) (h : ∀ x ∈ xs, ' ' ∉ x.toList) :
    (String.intercalate " " xs).splitOn " " = xs :=
  FlowSplit.splitOn_intercalate _ _ ne ⟨' ',[],rfl,by simp⟩
    (fun x hx bad => h x hx (bad.subset (by decide)))

def bitsText (f : BinaryFloat.Format) (bits : Nat) :=
  "bitcast i" ++ toString f.width ++ " " ++ toString bits ++ " to " ++ realType f

theorem simple_bits (i : Nat) (f : BinaryFloat.Format) (bits : Nat)
    (len : bits < 2 ^ f.width) : Simple i (.real f bits) (bitsText f bits) := by
  let words := ["bitcast","i" ++ toString f.width,toString bits,"to",realType f]
  have start : (bitsText f bits).startsWith "bitcast i" := by simp [bitsText]
  have hit : (bitsText f bits).startsWith "bitcast " := by
    apply String.startsWith_string_iff.mpr; simp [bitsText]
  have d := FlowData.decimal_safe (c := ' ') (by decide)
  simp at d
  have fmt : ' ' ∉ (realType f).toList := by cases f <;> decide
  have spl := spaces words (by simp [words]) (by simp [words,d,fmt])
  have eq : String.intercalate " " words = bitsText f bits := by
    simp only [words,bitsText,String.intercalate_cons_cons,String.intercalate_singleton]
    simp [← String.append_assoc]
    rw [String.append_assoc]; rfl
  rw [eq] at spl
  unfold words at spl
  refine simple_real i _ _ (ordinary_of start (by decide)) ?_ (not_reserved start (by decide))
    (by simp [hit]) ?_
  · intro ch hc
    have num := FlowData.decimal_safe (c := ch) (by simp at hc; rcases hc with rfl|rfl|rfl <;> decide)
    simp at hc num
    rcases hc with rfl|rfl|rfl <;> cases f <;> simp [bitsText,realType,Kind.abi,num]
  · have small : (toString bits).length ≤ 20 :=
      (Nat.length_repr_le_iff (by decide : 0 < 20)).mpr (Nat.lt_of_lt_of_le len (by cases f <;> decide))
    simp only [readReal,hit,↓reduceIte,spl,read_format,small,guard,FlowData.decimal_toNat,bind,Option.bind_some,pure]

theorem simple_neg (i : Nat) (f : BinaryFloat.Format) (a : Nat) (ha : a < 100000) :
    Simple i (.realOp f .neg [a]) ("fsub " ++ realType f ++ " -0.0, " ++ (reg i a).text) := by
  have start : ("fsub " ++ realType f ++ " -0.0, " ++ (reg i a).text).startsWith "fsub " := by simp
  refine simple_real i _ _ (ordinary_of start (by decide)) ?_ (not_reserved start (by decide))
    (by simp [start]) ?_
  · intro ch hc
    simp at hc
    have safe := reg_safe (c := ch) (by rcases hc with rfl|rfl|rfl <;> decide)
      (by rcases hc with rfl|rfl|rfl <;> decide)
    rcases hc with rfl|rfl|rfl <;> cases f <;> simp [realType,Kind.abi,safe]
  · have spl := FlowData.split_second ("fsub " ++ realType f) " -0.0, " (reg i a).text
      ' ' '-' "0.0, ".toList rfl (by decide) (by cases f <;> decide) (reg_safe (by decide) (by decide) _ _)
    simp only [readReal,FlowData.apart start "bitcast " (by decide),Bool.false_eq_true,
      ↓reduceIte,spl,strip_end,read_format,read_slot i a ha,bind,Option.bind_some,pure]

theorem reals_safe {ch : Char} (hc : ch ∈ ['=',';','@','-']) (ar : Arithmetic)
    (f : BinaryFloat.Format) (i a b : Nat) :
    ch ∉ (realArgs ("f" ++ ar.name) f i a b).toList := by
  simp at hc
  have safe := reg_safe (c := ch) (by rcases hc with rfl|rfl|rfl|rfl <;> decide)
    (by rcases hc with rfl|rfl|rfl|rfl <;> decide)
  have nm : ch ∉ ar.name.toList := by
    rcases hc with rfl|rfl|rfl|rfl <;> cases ar <;> decide
  have ty : ch ∉ (realType f).toList := by
    rcases hc with rfl|rfl|rfl|rfl <;> cases f <;> decide
  rcases hc with rfl|rfl|rfl|rfl <;> simp [realArgs,regs,nm,ty,safe]

theorem simple_binary (i : Nat) (f : BinaryFloat.Format) (ar : Arithmetic) (a b : Nat)
    (ha : a < 100000) (hb : b < 100000) (nd : ar ≠ .div) :
    Simple i (.realOp f (.binary ar) [a,b]) (realArgs ("f" ++ ar.name) f i a b) := by
  have start : (realArgs ("f" ++ ar.name) f i a b).startsWith ("f" ++ ar.name ++ " ") := by
    unfold realArgs; simp
  refine simple_real i _ _ (ordinary_of start (by cases ar <;> decide))
    (fun x hx => reals_safe (by simp at hx; rcases hx with rfl | rfl | rfl <;> simp) _ _ _ _ _) (not_reserved start (by cases ar <;> decide)) ?_ ?_
  · exact List.any_eq_true.mpr ⟨"f" ++ ar.name ++ " ", by cases ar <;> first | contradiction | decide, start⟩
  · have dash := reals_safe (ch := '-') (by simp) ar f i a b
    have spl := FlowSplit.splitOn_single (realArgs ("f" ++ ar.name) f i a b)
      " -0.0, " (by decide) (fun bad => dash (bad.subset (by decide)))
    have find : [Arithmetic.add,.sub,.mul].find? ("f" ++ ·.name == "f" ++ ar.name) = some ar := by
      cases ar <;> first | contradiction | decide
    have read := reals ("f" ++ ar.name) f i a b ha hb (by cases ar <;> decide) (by cases ar <;> decide)
    simp only [readReal,FlowData.apart start "bitcast " (by cases ar <;> decide),Bool.false_eq_true,
      ↓reduceIte,spl,read,find,bind,Option.bind_some,pure]

variable (c : Scanned) (fn i dst : Nat) (params : List Kind) (w : PhiInputs) (ops : Array Op)
    (hd : dst = params.length + ops.size) (bound : dst < 4096)

theorem div_ignored (line : String) (hit : line.startsWith "  %zero" || line.startsWith "  %product") :
    row c fn i params line (running w ops) = some (.yield (running w ops)) := by
  have pre (p : String) (z : FlowData.Distinct "  %zero" p) (q : FlowData.Distinct "  %product" p) :
      line.startsWith p = false := by
    rcases Bool.or_eq_true_iff.mp hit with h|h
    · exact FlowData.apart h _ z
    · exact FlowData.apart h _ q
  simp only [row,running,pre "  %cmp" (by decide) (by decide),
    pre "  %ok" (by decide) (by decide),pre "  %cell" (by decide) (by decide),
    pre "  %in" (by decide) (by decide),pre "  %base" (by decide) (by decide),
    pre "  %row" (by decide) (by decide),List.any_cons,List.any_nil,Bool.false_or,
    hit,Bool.false_eq_true,↓reduceIte]
  rfl

theorem quotient (f : BinaryFloat.Format) (a b : Nat) (ha : a < 100000) (hb : b < 100000) :
    row c fn i params ("  %quotient" ++ toString i ++ "_" ++ toString dst ++ " = " ++ realArgs "fdiv" f i a b)
      (running w ops) = some (.yield (writing w ops (some (.realOp f (.binary .div) [a,b])) #[] none)) := by
  have start : ("  %quotient" ++ toString i ++ "_" ++ toString dst ++ " = " ++ realArgs "fdiv" f i a b).startsWith
      "  %quotient" := by simp
  have pre := FlowData.apart start
  have eq := FlowData.decimal_safe (c := '=') (by decide)
  simp at eq
  have spl := FlowData.split_second ("  %quotient" ++ toString i ++ "_" ++ toString dst)
    " = " (realArgs "fdiv" f i a b) ' ' '=' [' '] rfl (by decide) (by simp [eq])
    (reals_safe (by simp) .div f i a b)
  have read := reals "fdiv" f i a b ha hb (by decide) (by decide)
  simp only [row,running,pre "  %cmp" (by decide),pre "  %ok" (by decide),
    pre "  %cell" (by decide),pre "  %in" (by decide),pre "  %base" (by decide),
    pre "  %row" (by decide),pre "  %zero" (by decide),pre "  %product" (by decide),
    List.any_cons,List.any_nil,Bool.false_or,Bool.false_eq_true,↓reduceIte,start,spl,read,
    bind,Option.bind_some]
  rfl

include hd bound in
theorem div_steps (f : BinaryFloat.Format) (a b : Nat) (ha : a < 100000) (hb : b < 100000) :
    Steps (row c fn i params) ((realLines f (assign i dst) i dst (reg i) (.binary .div) [a,b]).map Line.text)
      (running w ops) (running w (ops.push (.realOp f (.binary .div) [a,b]))) := by
  refine .cons (div_ignored _ _ _ _ _ _ _ ?_) (.cons (div_ignored _ _ _ _ _ _ _ ?_) (.cons ?_
    (.cons (s := writing w ops (some (.realOp f (.binary .div) [a,b])) #[] none) ?_ .nil)))
  · simp [Line.text]
  · simp [Line.text]
  · have merge (x : String) : " = " ++ ("fdiv " ++ x) = " = fdiv " ++ x := by rw [←String.append_assoc]; rfl
    simpa [Line.text,realArgs,regs,String.append_assoc,merge] using quotient c fn i dst params w ops f a b ha hb
  · let place := toString i ++ "_" ++ toString dst
    let rhs := "select i1 %zero" ++ place ++ ", " ++ realType f ++ " %product" ++ place ++ ", " ++
      realType f ++ " %quotient" ++ place
    have start : rhs.startsWith "select " := by
      apply String.startsWith_string_iff.mpr; simp [rhs]
    have safe : '=' ∉ rhs.toList := by
      have eq := FlowData.decimal_safe (c := '=') (by decide)
      simp at eq
      have fm : '=' ∉ (realType f).toList := by cases f <;> decide
      simp [rhs,place,eq,fm]
    rw [assign_row _ _ _ _ _ _ _ _ _ _ _ rhs hd bound
      (by simp [Line.text,assign,rhs,place,String.append_assoc]) safe (FlowData.apart start _ (by decide))]
    simp only [dispatch,start,↓reduceIte]
    rfl

/-- Every tag is unambiguous across both widths. No type or argument is
inferred from the signature of the consuming instruction. -/
private theorem annotated_name (f : BinaryFloat.Format) (op : RealOp) :
    ("scalar." ++ op.name f == "status") = false ∧ ' ' ∉ ("scalar." ++ op.name f).toList ∧
    ';' ∉ ("scalar." ++ op.name f).toList ∧ '=' ∉ ("scalar." ++ op.name f).toList ∧
    (Registry.realOps.find? fun (g,k) => "scalar." ++ k.name g == "scalar." ++ op.name f) = some (f,op) := by
  cases f <;> cases op with
  | binary k => cases k <;> decide +kernel
  | scalar k =>
    cases k with
    | component im => cases im <;> decide +kernel
    | _ => decide +kernel
  | _ => decide +kernel

private def ClearSlots (slots : String) (args : List Nat) :=
  (' ' ∉ slots.toList ∧ ';' ∉ slots.toList ∧ '=' ∉ slots.toList) ∧
  (slots.splitOn ",").mapM (indexOf · "") = some args

private theorem slot1 (n : Nat) (small : n < 100000) : ClearSlots (toString n) [n] := by
  have parsed := FlowData.indexOf "" n small
  rw [String.empty_append] at parsed
  have spl := FlowSplit.splitOn_single (toString n) "," (by decide)
    (fun bad => FlowData.decimal_safe (c := ',') rfl n (bad.subset (by decide)))
  refine ⟨⟨FlowData.decimal_safe rfl _, FlowData.decimal_safe rfl _, FlowData.decimal_safe rfl _⟩, ?_⟩
  rw [spl]
  simp only [List.mapM_cons,List.mapM_nil,parsed,bind,Option.bind_some,pure]

private theorem slot2 (a b : Nat) (ha : a < 100000) (hb : b < 100000) :
    ClearSlots (toString a ++ "," ++ toString b) [a,b] := by
  have pa := FlowData.indexOf "" a ha
  have pb := FlowData.indexOf "" b hb
  rw [String.empty_append] at pa pb
  have spl := FlowSplit.splitOn_simple (toString a) "," (toString b) ',' [] rfl
    (FlowData.decimal_safe rfl _) (FlowData.decimal_safe rfl _)
  constructor
  · have aa := (slot1 a ha).1
    have bb := (slot1 b hb).1
    simp_all
  · rw [spl]
    simp only [List.mapM_cons,List.mapM_nil,pa,pb,bind,Option.bind_some,pure]

private def ScalarText (rhs : Line) :=
  (∀ ch ∈ ['=',';'], ch ∉ rhs.text.toList) ∧
    ∃ p ∈ ["call float", "call double", "call ptr", "bitcast i", "extractvalue ", "insertvalue "],
      rhs.text.startsWith p

private theorem scalar_text (f : BinaryFloat.Format) (i dst a : Nat) (k : ScalarMap) :
    ScalarText (scalarRhs f i dst (reg i a) k) := by
  constructor
  · intro ch hc
    have num := FlowData.decimal_safe (c := ch) (by simp at hc; rcases hc with rfl|rfl <;> decide)
    simp at hc num
    rcases hc with rfl|rfl <;> cases k <;> cases f <;>
      simp [scalarRhs,realType,complexType,Kind.abi,Line.text,reg,num,BinaryFloat.Format.width] <;>
      split <;> decide
  · cases k with
    | ofInt =>
      cases f
      · refine ⟨"call float",by simp,?_⟩
        apply String.startsWith_string_iff.mpr
        simp [Line.text,scalarRhs,realType,Kind.abi]
      · refine ⟨"call double",by simp,?_⟩
        apply String.startsWith_string_iff.mpr
        simp [Line.text,scalarRhs,realType,Kind.abi]
    | floor => exact ⟨"call ptr",by simp,by apply String.startsWith_string_iff.mpr; simp [scalarRhs,Line.text]⟩
    | abs => exact ⟨"bitcast i",by simp,by simp [scalarRhs,Line.text]⟩
    | component _ => exact ⟨"extractvalue ",by simp,by simp [scalarRhs,Line.text]⟩

private theorem insert_text (f : BinaryFloat.Format) (i dst a : Nat) :
    ScalarText (insertImag f i dst (reg i a)) := by
  refine ⟨?_, "insertvalue ", by simp, by simp [insertImag, Line.text]⟩
  intro ch hc
  have num := FlowData.decimal_safe (c := ch) (by simp at hc; rcases hc with rfl|rfl <;> decide)
  simp at hc num
  rcases hc with rfl|rfl <;> cases f <;>
    simp [insertImag,complexType,realType,Kind.abi,Line.text,reg,num]

private theorem scalar_ignored (line : String) (hit : line.startsWith "  %in") :
    row c fn i params line (running w ops) = some (.yield (running w ops)) := by
  have pre := FlowData.apart hit
  simp only [row,running,pre "  %cmp" (by decide),pre "  %ok" (by decide),
    pre "  %cell" (by decide),List.any_cons,hit,Bool.true_or,Bool.false_eq_true,↓reduceIte]
  rfl

include hd bound in
private theorem tagged (f : BinaryFloat.Format) (op : RealOp) (args : List Nat)
    (rhs : Line) (slots : String) (clear : ScalarText rhs) (valid : ClearSlots slots args) :
    row c fn i params (scalarLine (assign i dst) rhs f op slots).text (running w ops) =
      some (.yield (running w (ops.push (.realOp f op args)))) := by
  obtain ⟨hname,space,semi,eq,back⟩ := annotated_name f op
  simp at semi eq
  obtain ⟨⟨ns,nt,ne⟩,refs⟩ := valid
  obtain ⟨safe,p,hp,start⟩ := clear
  let tag := ("scalar." ++ op.name f) ++ " " ++ slots
  let text := rhs.text ++ " ; " ++ tag
  have hit : text.startsWith p := by
    apply String.startsWith_string_iff.mpr
    simp only [text,String.toList_append]
    exact (String.startsWith_string_iff.mp start).trans ((List.prefix_append ..).trans (List.prefix_append ..))
  have ordinary' : ordinary text := by
    apply ordinary_of hit
    simp at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have notUnit := neqUnit hit (by
    simp at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have first : text.splitOn " ; " = [rhs.text,tag] := FlowData.split_second _ _ _ ' ' ';' [' ']
    rfl (by decide) (safe _ (by simp)) (by simp [tag,semi,nt])
  have second : tag.splitOn " " = ["scalar." ++ op.name f,slots] :=
    FlowSplit.splitOn_simple _ _ _ ' ' [] rfl space ns
  have ok : Simple i (.realOp f op args) text := by
    refine ⟨by simp [text,tag,safe '=' (by simp),eq,ne], ordinary',?_⟩
    intros
    simp only [readOp,notUnit,Bool.false_eq_true,↓reduceIte,first,readAnnotation,second,hname,back,
      refs,bind,Option.bind_some,pure]
  apply one c fn i dst params w ops hd bound ok
  simp [scalarLine,assign,text,tag,Line.text,String.append_assoc]
  exact String.append_assoc (s₁ := " ; ") (s₂ := "scalar.")

/-- The tag of a step on an option holds no separator of a line, is no tag
of a scalar step, and names its step and the kind of its payload. -/
private theorem option_name (payload : Kind) (step : OptionOp) (boxed : payload.boxed = true) :
    ("step." ++ optionTag payload step == "status") = false ∧ ' ' ∉ ("step." ++ optionTag payload step).toList ∧
    ';' ∉ ("step." ++ optionTag payload step).toList ∧ '=' ∉ ("step." ++ optionTag payload step).toList ∧
    (Registry.realOps.find? fun (g,k) => "scalar." ++ k.name g == "step." ++ optionTag payload step) = none ∧
    ':' ∉ ("step." ++ step.name).toList ∧ ':' ∉ payload.name.toList ∧
    readKind payload.name = some payload ∧
    Registry.optionOps.find? ("step." ++ ·.name == "step." ++ step.name) = some step ∧
    (Registry.vecOps.find? fun (e,op) => "step." ++ op.name e == "step." ++ optionTag payload step) = none := by
  cases payload with
  | nat | int | option | vec | fault | text => cases step <;> decide +kernel
  | pair e => cases e <;> cases step <;> decide +kernel
  | _ => cases boxed

/-- The call of a step on an option holds no separator of a line and begins as
a call of the exact runtime. -/
private theorem option_rhs (i : Nat) (payload : Kind) (step : OptionOp) (a : Nat) (boxed : payload.boxed = true) :
    (∀ ch ∈ ['=',';'], ch ∉ (optionRhs i payload step a).text.toList) ∧
    ∃ p ∈ ["call ptr", "call i32 @va"], (optionRhs i payload step a).text.startsWith p := by
  constructor
  · intro ch hc
    have num := FlowData.decimal_safe (c := ch) (by simp at hc; rcases hc with rfl|rfl <;> decide)
    simp at hc num
    cases payload with
    | nat | int | option | vec | fault | text =>
      rcases hc with rfl|rfl <;> cases step <;>
        simp [optionRhs,optionResult,optionInput,optionDefault,OptionOp.name,Kind.abi,Line.text,reg,num]
    | pair e =>
      rcases hc with rfl|rfl <;> cases step <;>
        simp [optionRhs,optionResult,optionInput,optionDefault,OptionOp.name,Kind.abi,Line.text,reg,num]
    | _ => cases boxed
  · cases payload with
    | nat | int | option | vec | fault | text | pair e =>
      cases step
      case isSome =>
        exact ⟨"call i32 @va",by simp,by
          apply String.startsWith_string_iff.mpr
          simp [optionRhs,optionResult,optionInput,optionDefault,OptionOp.name,Kind.abi,Line.text]⟩
      all_goals
        exact ⟨"call ptr",by simp,by
          apply String.startsWith_string_iff.mpr
          simp [optionRhs,optionResult,optionInput,optionDefault,OptionOp.name,Kind.abi,Line.text]⟩
    | _ => cases boxed

/-- The line of a step on an option reads as that step. -/
theorem simple_option (i : Nat) (payload : Kind) (step : OptionOp) (a : Nat) (ha : a < 100000)
    (boxed : payload.boxed = true) :
    Simple i (.option payload step a)
      ((optionRhs i payload step a).text ++ " ; " ++ ("step." ++ optionTag payload step ++ " " ++ toString a)) := by
  obtain ⟨hname,space,semi,eq,notReal,colonStep,colonKind,kind,found,notVec⟩ := option_name payload step boxed
  obtain ⟨safe,p,hp,start⟩ := option_rhs i payload step a boxed
  simp at semi eq
  let tag := "step." ++ optionTag payload step ++ " " ++ toString a
  let text := (optionRhs i payload step a).text ++ " ; " ++ tag
  have blank := FlowData.decimal_safe (c := ' ') rfl a
  have digitSemi := FlowData.decimal_safe (c := ';') rfl a
  have digitEq := FlowData.decimal_safe (c := '=') rfl a
  simp at digitSemi digitEq
  have hit : text.startsWith p := by
    apply String.startsWith_string_iff.mpr
    simp only [text,String.toList_append]
    exact (String.startsWith_string_iff.mp start).trans ((List.prefix_append ..).trans (List.prefix_append ..))
  have ordinary' : ordinary text := by
    apply ordinary_of hit
    simp at hp
    rcases hp with rfl|rfl <;> decide
  have notUnit := neqUnit hit (by
    simp at hp
    rcases hp with rfl|rfl <;> decide)
  have first : text.splitOn " ; " = [(optionRhs i payload step a).text,tag] :=
    FlowData.split_second _ _ _ ' ' ';' [' '] rfl (by decide) (safe _ (by simp))
      (by simp [tag,semi,digitSemi])
  have second : tag.splitOn " " = ["step." ++ optionTag payload step,toString a] :=
    FlowSplit.splitOn_simple _ _ _ ' ' [] rfl space blank
  have third : ("step." ++ optionTag payload step).splitOn ":" = ["step." ++ step.name,payload.name] := by
    have same : "step." ++ optionTag payload step = "step." ++ step.name ++ ":" ++ payload.name := by
      simp [optionTag, String.append_assoc]
    rw [same]
    exact FlowSplit.splitOn_simple ("step." ++ step.name) ":" payload.name ':' [] rfl colonStep colonKind
  have slot := FlowData.indexOf "" a ha
  rw [String.empty_append] at slot
  have ok : Simple i (.option payload step a) text := by
    refine ⟨by simp [text,tag,safe '=' (by simp),eq,digitEq], ordinary',?_⟩
    intros
    simp only [readOp,notUnit,Bool.false_eq_true,↓reduceIte,first,readAnnotation,second,hname,notReal,notVec,third,
      kind,found,slot,bind,Option.bind_some,pure]
  exact ok

include hd bound in
/-- A step on an option is one line. -/
theorem option_steps (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable)
    (slots : Array Kind) (payload : Kind) (step : OptionOp) (a : Nat) (boxed : payload.boxed = true)
    (typed : OpTyped fs slots (.option payload step a,dst)) :
    Steps (row c fn i params) ((opLines narrow fs tables slots fn i dst (.option payload step a)).map Line.text)
      (running w ops) (running w (ops.push (.option payload step a))) := by
  have ha := one_arg typed (a := a) (ps := [optionInput payload step]) rfl bound
  refine .cons (one _ _ _ _ _ _ _ hd bound (simple_option i payload step a ha boxed) _ ?_) .nil
  simp [optionLine,Line.text,String.append_assoc]
  exact String.append_assoc (s₁ := " ; ") (s₂ := "step.")

/-- The kinds of the value and of the error of a result. -/
private theorem boxed_kinds {kind : Kind} (boxed : kind.boxed = true) :
    kind = .nat ∨ kind = .int ∨ kind = .pair .nat ∨ kind = .pair .int ∨ kind = .option ∨ kind = .vec ∨
      kind = .fault ∨ kind = .text := by
  cases kind with
  | pair e => cases e <;> simp
  | nat | int | option | vec | fault | text => simp
  | _ => cases boxed

/-- The tag of a step on a result holds no separator of a line, is no tag of
a scalar step or of a step on a vector, and names its step and the kinds of
its two parts. The colons of the tag keep it apart from every tag without one. -/
private theorem result_name (value error : Kind) (step : ResultOp)
    (boxedValue : value.boxed = true) (boxedError : error.boxed = true) :
    ("step." ++ resultTag value error step == "status") = false ∧
    ' ' ∉ ("step." ++ resultTag value error step).toList ∧
    ';' ∉ ("step." ++ resultTag value error step).toList ∧ '=' ∉ ("step." ++ resultTag value error step).toList ∧
    (Registry.realOps.find? fun (g,k) => "scalar." ++ k.name g == "step." ++ resultTag value error step) = none ∧
    ':' ∉ ("step." ++ step.name).toList ∧ ':' ∉ value.name.toList ∧ ':' ∉ error.name.toList ∧
    readKind value.name = some value ∧ readKind error.name = some error ∧
    Registry.resultOps.find? ("step." ++ ·.name == "step." ++ step.name) = some step ∧
    (Registry.vecOps.find? fun (e,op) => "step." ++ op.name e == "step." ++ resultTag value error step) = none := by
  have named : (∀ ch ∈ [':', ' ', ';', '='], ch ∉ ("step." ++ step.name).toList) ∧
      Registry.resultOps.find? ("step." ++ ·.name == "step." ++ step.name) = some step := by
    cases step <;> decide +kernel
  have kinds : ∀ kind : Kind, kind.boxed = true →
      (∀ ch ∈ [':', ' ', ';', '='], ch ∉ kind.name.toList) ∧ readKind kind.name = some kind := by
    intro kind boxed
    rcases boxed_kinds boxed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨stepClear, found⟩ := named
  obtain ⟨valueClear, kindValue⟩ := kinds value boxedValue
  obtain ⟨errorClear, kindError⟩ := kinds error boxedError
  have colon : ":".toList = [':'] := by decide
  have whole : ("step." ++ resultTag value error step).toList =
      ("step." ++ step.name).toList ++ (":".toList ++ (value.name.toList ++ (":".toList ++ error.name.toList))) := by
    simp only [resultTag, String.toList_append, List.append_assoc]
  have inside : ':' ∈ ("step." ++ resultTag value error step).toList := by
    rw [whole, colon]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have clear : ∀ ch ∈ [' ', ';', '='], ch ∉ ("step." ++ resultTag value error step).toList := by
    intro ch member
    have listed : ch ∈ [':', ' ', ';', '='] := List.mem_cons_of_mem _ member
    have other : ch ≠ ':' := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> decide
    rw [whole, colon]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨stepClear ch listed, other, valueClear ch listed, other, errorClear ch listed⟩
  have apart : ∀ other : String, ':' ∉ other.toList → (other == "step." ++ resultTag value error step) = false := by
    intro other outside
    rw [beq_eq_false_iff_ne]
    rintro rfl
    exact outside inside
  have reals : ∀ x ∈ Registry.realOps, ':' ∉ ("scalar." ++ x.2.name x.1).toList := by decide +kernel
  have vecs : ∀ x ∈ Registry.vecOps, ':' ∉ ("step." ++ x.2.name x.1).toList := by decide +kernel
  refine ⟨?_, clear _ (by simp), clear _ (by simp), clear _ (by simp), ?_, stepClear _ (by simp),
    valueClear _ (by simp), errorClear _ (by simp), kindValue, kindError, found, ?_⟩
  · rw [beq_eq_false_iff_ne]
    intro same
    rw [same] at inside
    exact absurd inside (by decide)
  · refine List.find?_eq_none.mpr ?_
    rintro ⟨g, k⟩ member matched
    exact Bool.false_ne_true ((apart _ (reals _ member)).symm.trans matched)
  · refine List.find?_eq_none.mpr ?_
    rintro ⟨e, op⟩ member matched
    exact Bool.false_ne_true ((apart _ (vecs _ member)).symm.trans matched)

/-- The kind of a part of a result is a pointer in the text. -/
private theorem boxed_abi {kind : Kind} (boxed : kind.boxed = true) : kind.abi = "ptr" := by
  cases kind <;> first | rfl | cases boxed

/-- The second argument of a read is one of four texts. -/
private theorem default_text (kind : Kind) :
    optionDefault kind .get = ", i32 0" ∨ optionDefault kind .get = ", i32 1" ∨
      optionDefault kind .get = ", i32 2" ∨ optionDefault kind .get = ", i32 3" := by
  cases kind <;> simp [optionDefault]

/-- The default value of a read holds no separator of a line. -/
private theorem default_clear (kind : Kind) (ch : Char) (hc : ch = '=' ∨ ch = ';') :
    ch ∉ (optionDefault kind .get).toList := by
  rcases default_text kind with h | h | h | h <;> rw [h] <;> rcases hc with rfl | rfl <;> decide

/-- The call of a step on a result holds no separator of a line and begins as
a call of the exact runtime. -/
private theorem result_rhs (i : Nat) (value error : Kind) (step : ResultOp) (a : Nat)
    (boxedValue : value.boxed = true) (boxedError : error.boxed = true) :
    (∀ ch ∈ ['=',';'], ch ∉ (resultRhs i value error step a).text.toList) ∧
    ∃ p ∈ ["call ptr", "call i32 @va"], (resultRhs i value error step a).text.startsWith p := by
  have abiValue := boxed_abi boxedValue
  have abiError := boxed_abi boxedError
  have abiResult : Kind.outcome.abi = "ptr" := rfl
  have abiBool : Kind.bool.abi = "i32" := rfl
  constructor
  · intro ch hc
    have num := FlowData.decimal_safe (c := ch) (by simp at hc; rcases hc with rfl|rfl <;> decide)
    simp at hc num
    have lastValue := default_clear value ch hc
    have lastError := default_clear error ch hc
    rcases hc with rfl|rfl <;> cases step <;>
      simp [resultRhs,resultOutput,resultInput,resultDefault,ResultOp.name,abiValue,abiError,abiResult,abiBool,
        Line.text,reg,num,lastValue,lastError]
  · cases step
    case isOk =>
      exact ⟨"call i32 @va",by simp,by
        apply String.startsWith_string_iff.mpr
        simp [resultRhs,resultOutput,resultInput,resultDefault,ResultOp.name,abiResult,abiBool,Line.text]⟩
    all_goals
      exact ⟨"call ptr",by simp,by
        apply String.startsWith_string_iff.mpr
        simp [resultRhs,resultOutput,resultInput,resultDefault,ResultOp.name,abiValue,abiError,abiResult,Line.text]⟩

/-- The line of a step on a result reads as that step. -/
theorem simple_result (i : Nat) (value error : Kind) (step : ResultOp) (a : Nat) (ha : a < 100000)
    (boxedValue : value.boxed = true) (boxedError : error.boxed = true) :
    Simple i (.outcome value error step a)
      ((resultRhs i value error step a).text ++ " ; " ++
        ("step." ++ resultTag value error step ++ " " ++ toString a)) := by
  obtain ⟨hname,space,semi,eq,notReal,colonStep,colonValue,colonError,kindValue,kindError,found,notVec⟩ :=
    result_name value error step boxedValue boxedError
  obtain ⟨safe,p,hp,start⟩ := result_rhs i value error step a boxedValue boxedError
  simp at semi eq
  let tag := "step." ++ resultTag value error step ++ " " ++ toString a
  let text := (resultRhs i value error step a).text ++ " ; " ++ tag
  have blank := FlowData.decimal_safe (c := ' ') rfl a
  have digitSemi := FlowData.decimal_safe (c := ';') rfl a
  have digitEq := FlowData.decimal_safe (c := '=') rfl a
  simp at digitSemi digitEq
  have hit : text.startsWith p := by
    apply String.startsWith_string_iff.mpr
    simp only [text,String.toList_append]
    exact (String.startsWith_string_iff.mp start).trans ((List.prefix_append ..).trans (List.prefix_append ..))
  have ordinary' : ordinary text := by
    apply ordinary_of hit
    simp at hp
    rcases hp with rfl|rfl <;> decide
  have notUnit := neqUnit hit (by
    simp at hp
    rcases hp with rfl|rfl <;> decide)
  have first : text.splitOn " ; " = [(resultRhs i value error step a).text,tag] :=
    FlowData.split_second _ _ _ ' ' ';' [' '] rfl (by decide) (safe _ (by simp))
      (by simp [tag,semi,digitSemi])
  have second : tag.splitOn " " = ["step." ++ resultTag value error step,toString a] :=
    FlowSplit.splitOn_simple _ _ _ ' ' [] rfl space blank
  have third : ("step." ++ resultTag value error step).splitOn ":" =
      ["step." ++ step.name,value.name,error.name] := by
    have same : "step." ++ resultTag value error step =
        String.intercalate ":" ["step." ++ step.name,value.name,error.name] := by
      show _ = "step." ++ step.name ++ ":" ++ value.name ++ ":" ++ error.name
      simp [resultTag, String.append_assoc]
    rw [same]
    refine FlowSplit.splitOn_intercalate_fresh ":" _ (by simp) ':' [] rfl ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact colonStep
    · exact colonValue
    · exact colonError
  have slot := FlowData.indexOf "" a ha
  rw [String.empty_append] at slot
  have ok : Simple i (.outcome value error step a) text := by
    refine ⟨by simp [text,tag,safe '=' (by simp),eq,digitEq], ordinary',?_⟩
    intros
    simp only [readOp,notUnit,Bool.false_eq_true,↓reduceIte,first,readAnnotation,second,hname,notReal,notVec,third,
      kindValue,kindError,found,slot,bind,Option.bind_some,pure]
  exact ok

include hd bound in
/-- A step on a result is one line. -/
theorem result_steps (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable)
    (slots : Array Kind) (value error : Kind) (step : ResultOp) (a : Nat)
    (boxedValue : value.boxed = true) (boxedError : error.boxed = true)
    (typed : OpTyped fs slots (.outcome value error step a,dst)) :
    Steps (row c fn i params)
      ((opLines narrow fs tables slots fn i dst (.outcome value error step a)).map Line.text)
      (running w ops) (running w (ops.push (.outcome value error step a))) := by
  have ha := one_arg typed (a := a) (ps := [resultInput value error step]) rfl bound
  refine .cons (one _ _ _ _ _ _ _ hd bound (simple_result i value error step a ha boxedValue boxedError) _ ?_) .nil
  simp [resultLine,Line.text,String.append_assoc]
  exact String.append_assoc (s₁ := " ; ") (s₂ := "step.")

include hd bound in
private theorem scalar_steps (f : BinaryFloat.Format) (k : ScalarMap) (a : Nat) (ha : a < 100000) :
    Steps (row c fn i params) ((realLines f (assign i dst) i dst (reg i) (.scalar k) [a]).map Line.text)
      (running w ops) (running w (ops.push (.realOp f (.scalar k) [a]))) := by
  have last := tagged c fn i dst params w ops hd bound f (.scalar k) _ _ _
    (scalar_text f i dst a k) (slot1 a ha)
  simp only [realLines,List.map_append,List.map_cons,List.map_nil]
  refine FlowData.steps_append ?_ (.cons last .nil)
  cases k with
  | abs =>
    refine .cons (scalar_ignored _ _ _ _ _ _ _ ?_) (.cons (scalar_ignored _ _ _ _ _ _ _ ?_) .nil)
    all_goals apply String.startsWith_string_iff.mpr; simp [Line.text]
  | _ => exact .nil

include hd bound in
private theorem complex_steps (f : BinaryFloat.Format) (a b : Nat) (ha : a < 100000) (hb : b < 100000) :
    Steps (row c fn i params) ((realLines f (assign i dst) i dst (reg i) .complex [a,b]).map Line.text)
      (running w ops) (running w (ops.push (.realOp f .complex [a,b]))) := by
  refine .cons (scalar_ignored _ _ _ _ _ _ _ ?_)
    (.cons (tagged c fn i dst params w ops hd bound f .complex _ _ _
      (insert_text f i dst b) (slot2 a b ha hb)) .nil)
  apply String.startsWith_string_iff.mpr
  simp [Line.text,insertReal]

include hd bound in
theorem real_steps (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable)
    (slots : Array Kind) (f : BinaryFloat.Format) (ar : RealOp) (args : List Nat)
    (typed : OpTyped fs slots (.realOp f ar args,dst)) :
    Steps (row c fn i params) ((opLines narrow fs tables slots fn i dst (.realOp f ar args)).map Line.text)
      (running w ops) (running w (ops.push (.realOp f ar args))) := by
  obtain ⟨xs,ps,inputs,lt,matched⟩ := typed
  simp [Op.inputs] at inputs
  rcases inputs with ⟨rfl,rfl⟩
  have len := (Support.mapM_some_index matched).1
  rw [realInputs_length] at len
  cases ar with
  | scalar k =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp len.symm
    exact scalar_steps c fn i dst params w ops hd bound f k a (by have h := lt a (by simp); omega)
  | complex =>
    have two : ∀ ys : List Nat, 2 = ys.length → ∃ a b, ys = [a,b] := by
      rintro (_|⟨a,_|⟨b,_|⟨c,rest⟩⟩⟩) <;> simp
    obtain ⟨a,b,rfl⟩ := two _ len
    exact complex_steps c fn i dst params w ops hd bound f a b
      (by have h := lt a (by simp); omega) (by have h := lt b (by simp); omega)
  | neg =>
    change 1 = _ at len
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp len.symm
    have ha : a < 100000 := by have h := lt a (by simp); omega
    refine .cons (one _ _ _ _ _ _ _ hd bound (simple_neg i f a ha) _ ?_) .nil
    simp [Line.text,String.append_assoc]
  | binary op =>
    change 2 = _ at len
    have two : ∀ ys : List Nat, 2 = ys.length → ∃ a b, ys = [a,b] := by
      rintro (_|⟨a,_|⟨b,_|⟨c,rest⟩⟩⟩) <;> simp
    obtain ⟨a,b,rfl⟩ := two _ len
    have ha : a < 100000 := by have h := lt a (by simp); omega
    have hb : b < 100000 := by have h := lt b (by simp); omega
    by_cases div : op = .div
    · subst op
      exact div_steps c fn i dst params w ops hd bound f a b ha hb
    have ok := simple_binary i f op a b ha hb div
    cases op <;> try contradiction
    all_goals
      refine .cons (one _ _ _ _ _ _ _ hd bound ok _ ?_) .nil
      simp only [Line.text,realArgs,regs,String.append_assoc,String.join_cons,String.join_append,
        String.join_nil,String.append_empty,List.cons_append]
/-- The tag of a step on a vector holds no separator of a line, is no tag of a
scalar step, and names its step and the type of its items. -/
private theorem vec_name (element : VecElem) (step : VecOp) :
    ("step." ++ step.name element == "status") = false ∧ ' ' ∉ ("step." ++ step.name element).toList ∧
    ';' ∉ ("step." ++ step.name element).toList ∧ '=' ∉ ("step." ++ step.name element).toList ∧
    (Registry.realOps.find? fun (g,k) => "scalar." ++ k.name g == "step." ++ step.name element) = none ∧
    (Registry.vecOps.find? fun (e,op) => "step." ++ op.name e == "step." ++ step.name element) =
      some (element,step) := by
  cases element <;> cases step <;> decide +kernel

/-- The call of a step on a vector holds no separator of a line and begins as
a call of the exact runtime. -/
private def VecText (rhs : Line) :=
  (∀ ch ∈ ['=',';'], ch ∉ rhs.text.toList) ∧ rhs.text.startsWith "call ptr"

private theorem vec_text1 (i : Nat) (element : VecElem) (step : VecOp) (a : Nat)
    (unary : step = .new ∨ step = .len) : VecText (vecRhs i element step [a]) := by
  constructor
  · intro ch hc
    have num := FlowData.decimal_safe (c := ch) (by simp at hc; rcases hc with rfl|rfl <;> decide)
    simp at hc num
    cases element
    rcases unary with rfl|rfl <;> rcases hc with rfl|rfl <;>
      simp [vecRhs,vecResult,vecInputs,typedOperands,separated,VecOp.name,Kind.abi,Line.text,reg,num]
  · cases element
    rcases unary with rfl|rfl <;>
      (apply String.startsWith_string_iff.mpr
       simp [vecRhs,vecResult,vecInputs,typedOperands,separated,VecOp.name,Kind.abi,Line.text])

private theorem vec_text2 (i : Nat) (element : VecElem) (step : VecOp) (a b : Nat)
    (binary : step = .push ∨ step = .get) : VecText (vecRhs i element step [a,b]) := by
  constructor
  · intro ch hc
    have num := FlowData.decimal_safe (c := ch) (by simp at hc; rcases hc with rfl|rfl <;> decide)
    simp at hc num
    cases element
    rcases binary with rfl|rfl <;> rcases hc with rfl|rfl <;>
      simp [vecRhs,vecResult,vecInputs,typedOperands,separated,VecOp.name,Kind.abi,Kind.ofElement,Line.text,reg,num]
  · cases element
    rcases binary with rfl|rfl <;>
      (apply String.startsWith_string_iff.mpr
       simp [vecRhs,vecResult,vecInputs,typedOperands,separated,VecOp.name,Kind.abi,Kind.ofElement,Line.text])

/-- The line of a step on a vector reads as that step. -/
private theorem simple_vec (i : Nat) (element : VecElem) (step : VecOp) (args : List Nat) (slots : String)
    (rhs : Line) (clear : VecText rhs) (valid : ClearSlots slots args) :
    Simple i (.vec element step args) (rhs.text ++ " ; " ++ ("step." ++ step.name element ++ " " ++ slots)) := by
  obtain ⟨hname,space,semi,eq,notReal,found⟩ := vec_name element step
  simp at semi eq
  obtain ⟨⟨ns,nt,ne⟩,refs⟩ := valid
  obtain ⟨safe,start⟩ := clear
  let tag := "step." ++ step.name element ++ " " ++ slots
  let text := rhs.text ++ " ; " ++ tag
  have hit : text.startsWith "call ptr" := by
    apply String.startsWith_string_iff.mpr
    simp only [text,String.toList_append]
    exact (String.startsWith_string_iff.mp start).trans ((List.prefix_append ..).trans (List.prefix_append ..))
  have ordinary' : ordinary text := ordinary_of hit (by decide)
  have notUnit := neqUnit hit (by decide)
  have first : text.splitOn " ; " = [rhs.text,tag] := FlowData.split_second _ _ _ ' ' ';' [' ']
    rfl (by decide) (safe _ (by simp)) (by simp [tag,semi,nt])
  have second : tag.splitOn " " = ["step." ++ step.name element,slots] :=
    FlowSplit.splitOn_simple _ _ _ ' ' [] rfl space ns
  have ok : Simple i (.vec element step args) text := by
    refine ⟨by simp [text,tag,safe '=' (by simp),eq,ne], ordinary',?_⟩
    intros
    simp only [readOp,notUnit,Bool.false_eq_true,↓reduceIte,first,readAnnotation,second,hname,notReal,found,
      refs,bind,Option.bind_some,pure]
  exact ok

private theorem read_length {α β : Type} (f : α → Option β) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → xs.length = ys.length
  | [], ys, h => by cases Option.some.inj h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨y, _, rest, tail, rfl⟩ := h
    simp [read_length f tail]

include hd bound in
/-- A step on a vector is one line. -/
theorem vec_steps (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable)
    (slots : Array Kind) (element : VecElem) (step : VecOp) (args : List Nat)
    (typed : OpTyped fs slots (.vec element step args,dst)) :
    Steps (row c fn i params) ((opLines narrow fs tables slots fn i dst (.vec element step args)).map Line.text)
      (running w ops) (running w (ops.push (.vec element step args))) := by
  have size : args.length = (vecInputs element step).length := by
    obtain ⟨xs,ps,hit,_,read⟩ := typed
    cases Option.some.inj hit
    exact read_length _ read
  cases step
  case new =>
    obtain ⟨a,rfl⟩ : ∃ a, args = [a] := by
      match args, size with
      | [a], _ => exact ⟨a,rfl⟩
    have ha := one_arg typed (a := a) (ps := vecInputs element .new) rfl bound
    refine .cons (one _ _ _ _ _ _ _ hd bound
      (simple_vec i element .new [a] _ _ (vec_text1 i element .new a (.inl rfl)) (slot1 a ha)) _ ?_) .nil
    simp [vecLine,separated,Line.text,String.append_assoc]
    exact String.append_assoc (s₁ := " ; ") (s₂ := "step.")
  case push =>
    obtain ⟨a,b,rfl⟩ : ∃ a b, args = [a,b] := by
      match args, size with
      | [a,b], _ => exact ⟨a,b,rfl⟩
    obtain ⟨ha,hb⟩ := two_args typed (a := a) (b := b) (ps := vecInputs element .push) rfl bound
    refine .cons (one _ _ _ _ _ _ _ hd bound
      (simple_vec i element .push [a,b] _ _ (vec_text2 i element .push a b (.inl rfl)) (slot2 a b ha hb)) _ ?_) .nil
    simp [vecLine,separated,Line.text,String.append_assoc]
    exact String.append_assoc (s₁ := " ; ") (s₂ := "step.")
  case len =>
    obtain ⟨a,rfl⟩ : ∃ a, args = [a] := by
      match args, size with
      | [a], _ => exact ⟨a,rfl⟩
    have ha := one_arg typed (a := a) (ps := vecInputs element .len) rfl bound
    refine .cons (one _ _ _ _ _ _ _ hd bound
      (simple_vec i element .len [a] _ _ (vec_text1 i element .len a (.inr rfl)) (slot1 a ha)) _ ?_) .nil
    simp [vecLine,separated,Line.text,String.append_assoc]
    exact String.append_assoc (s₁ := " ; ") (s₂ := "step.")
  case get =>
    obtain ⟨a,b,rfl⟩ : ∃ a b, args = [a,b] := by
      match args, size with
      | [a,b], _ => exact ⟨a,b,rfl⟩
    obtain ⟨ha,hb⟩ := two_args typed (a := a) (b := b) (ps := vecInputs element .get) rfl bound
    refine .cons (one _ _ _ _ _ _ _ hd bound
      (simple_vec i element .get [a,b] _ _ (vec_text2 i element .get a b (.inr rfl)) (slot2 a b ha hb)) _ ?_) .nil
    simp [vecLine,separated,Line.text,String.append_assoc]
    exact String.append_assoc (s₁ := " ; ") (s₂ := "step.")

/-- The tag of a step on a string holds no separator of a line and no colon,
is no tag of a scalar step or of a step on a vector, and names its step. -/
private theorem text_name (step : TextStep) :
    ("step." ++ step.name == "status") = false ∧ ' ' ∉ ("step." ++ step.name).toList ∧
    ';' ∉ ("step." ++ step.name).toList ∧ '=' ∉ ("step." ++ step.name).toList ∧
    (Registry.realOps.find? fun (g,k) => "scalar." ++ k.name g == "step." ++ step.name) = none ∧
    (Registry.vecOps.find? fun (e,op) => "step." ++ op.name e == "step." ++ step.name) = none ∧
    ':' ∉ ("step." ++ step.name).toList ∧ ("step." ++ step.name == "text") = false ∧
    (textSteps.find? fun other => "step." ++ other.name == "step." ++ step.name) = some step := by
  cases step <;> decide +kernel

/-- The call of a step on a string holds no separator of a line and begins as
a call of the exact runtime. -/
private def TextCall (rhs : Line) :=
  (∀ ch ∈ ['=',';'], ch ∉ rhs.text.toList) ∧ ∃ p ∈ ["call ptr", "call i32 @va"], rhs.text.startsWith p

private theorem text_call1 (i : Nat) (step : TextStep) (a : Nat) (unary : step = .bytes ∨ step = .scalars) :
    TextCall (textRhs i step [a]) := by
  constructor
  · intro ch hc
    have num := FlowData.decimal_safe (c := ch) (by simp at hc; rcases hc with rfl|rfl <;> decide)
    simp at hc num
    rcases unary with rfl|rfl <;> rcases hc with rfl|rfl <;>
      simp [textRhs,textResult,textInputs,typedOperands,separated,TextStep.name,Kind.abi,Line.text,reg,num]
  · refine ⟨"call ptr", by simp, ?_⟩
    rcases unary with rfl|rfl <;>
      (apply String.startsWith_string_iff.mpr
       simp [textRhs,textResult,textInputs,typedOperands,separated,TextStep.name,Kind.abi,Line.text])

private theorem text_call2 (i : Nat) (step : TextStep) (a b : Nat)
    (binary : step = .boundary ∨ step = .equal ∨ step = .differ) : TextCall (textRhs i step [a,b]) := by
  constructor
  · intro ch hc
    have num := FlowData.decimal_safe (c := ch) (by simp at hc; rcases hc with rfl|rfl <;> decide)
    simp at hc num
    rcases binary with rfl|rfl|rfl <;> rcases hc with rfl|rfl <;>
      simp [textRhs,textResult,textInputs,typedOperands,separated,TextStep.name,Kind.abi,Line.text,reg,num]
  · refine ⟨"call i32 @va", by simp, ?_⟩
    rcases binary with rfl|rfl|rfl <;>
      (apply String.startsWith_string_iff.mpr
       simp [textRhs,textResult,textInputs,typedOperands,separated,TextStep.name,Kind.abi,Line.text])

/-- The line of a step on a string reads as that step. -/
private theorem simple_text (i : Nat) (step : TextStep) (args : List Nat) (slots : String)
    (rhs : Line) (clear : TextCall rhs) (valid : ClearSlots slots args) :
    Simple i (.text step args) (rhs.text ++ " ; " ++ ("step." ++ step.name ++ " " ++ slots)) := by
  obtain ⟨hname,space,semi,eq,notReal,notVec,colon,notLiteral,found⟩ := text_name step
  simp at semi eq
  obtain ⟨⟨ns,nt,ne⟩,refs⟩ := valid
  obtain ⟨safe,p,hp,start⟩ := clear
  let tag := "step." ++ step.name ++ " " ++ slots
  let text := rhs.text ++ " ; " ++ tag
  have hit : text.startsWith p := by
    apply String.startsWith_string_iff.mpr
    simp only [text,String.toList_append]
    exact (String.startsWith_string_iff.mp start).trans ((List.prefix_append ..).trans (List.prefix_append ..))
  have ordinary' : ordinary text := by
    apply ordinary_of hit
    simp at hp
    rcases hp with rfl|rfl <;> decide
  have notUnit := neqUnit hit (by
    simp at hp
    rcases hp with rfl|rfl <;> decide)
  have first : text.splitOn " ; " = [rhs.text,tag] := FlowData.split_second _ _ _ ' ' ';' [' ']
    rfl (by decide) (safe _ (by simp)) (by simp [tag,semi,nt])
  have second : tag.splitOn " " = ["step." ++ step.name,slots] :=
    FlowSplit.splitOn_simple _ _ _ ' ' [] rfl space ns
  have third : ("step." ++ step.name).splitOn ":" = ["step." ++ step.name] :=
    FlowSplit.splitOn_single _ _ (by decide) (fun bad => colon (bad.subset (by decide)))
  have ok : Simple i (.text step args) text := by
    refine ⟨by simp [text,tag,safe '=' (by simp),eq,ne], ordinary',?_⟩
    intros
    simp only [readOp,notUnit,Bool.false_eq_true,↓reduceIte,first,readAnnotation,second,hname,notReal,notVec,third,
      notLiteral,found,refs,bind,Option.bind_some,pure]
  exact ok

include hd bound in
/-- A step on a string is one line. -/
theorem text_steps (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable)
    (slots : Array Kind) (step : TextStep) (args : List Nat)
    (typed : OpTyped fs slots (.text step args,dst)) :
    Steps (row c fn i params) ((opLines narrow fs tables slots fn i dst (.text step args)).map Line.text)
      (running w ops) (running w (ops.push (.text step args))) := by
  have size : args.length = (textInputs step).length := by
    obtain ⟨xs,ps,hit,_,read⟩ := typed
    cases Option.some.inj hit
    exact read_length _ read
  have unary : ∀ step : TextStep, step = .bytes ∨ step = .scalars → args.length = (textInputs step).length →
      OpTyped fs slots (.text step args,dst) →
      Steps (row c fn i params) ((opLines narrow fs tables slots fn i dst (.text step args)).map Line.text)
        (running w ops) (running w (ops.push (.text step args))) := by
    intro step single size typed
    obtain ⟨a,rfl⟩ : ∃ a, args = [a] := by
      rcases single with rfl|rfl <;>
        match args, size with
        | [a], _ => exact ⟨a,rfl⟩
    have ha := one_arg typed (a := a) (ps := textInputs step) rfl bound
    refine .cons (one _ _ _ _ _ _ _ hd bound
      (simple_text i step [a] _ _ (text_call1 i step a single) (slot1 a ha)) _ ?_) .nil
    simp [textStepLine,separated,Line.text,String.append_assoc]
    exact String.append_assoc (s₁ := " ; ") (s₂ := "step.")
  have binary : ∀ step : TextStep, step = .boundary ∨ step = .equal ∨ step = .differ →
      args.length = (textInputs step).length → OpTyped fs slots (.text step args,dst) →
      Steps (row c fn i params) ((opLines narrow fs tables slots fn i dst (.text step args)).map Line.text)
        (running w ops) (running w (ops.push (.text step args))) := by
    intro step double size typed
    obtain ⟨a,b,rfl⟩ : ∃ a b, args = [a,b] := by
      rcases double with rfl|rfl|rfl <;>
        match args, size with
        | [a,b], _ => exact ⟨a,b,rfl⟩
    obtain ⟨ha,hb⟩ := two_args typed (a := a) (b := b) (ps := textInputs step) rfl bound
    refine .cons (one _ _ _ _ _ _ _ hd bound
      (simple_text i step [a,b] _ _ (text_call2 i step a b double) (slot2 a b ha hb)) _ ?_) .nil
    simp [textStepLine,separated,Line.text,String.append_assoc]
    exact String.append_assoc (s₁ := " ; ") (s₂ := "step.")
  cases step
  case bytes => exact unary _ (.inl rfl) size typed
  case scalars => exact unary _ (.inr rfl) size typed
  case boundary => exact binary _ (.inl rfl) size typed
  case equal => exact binary _ (.inr (.inl rfl)) size typed
  case differ => exact binary _ (.inr (.inr rfl)) size typed

/-- The call of a string literal without its tag. -/
def textCall (fn i dst : Nat) (value : String) : String :=
  "call ptr @vastitas_text_v1(ptr " ++ (textName fn i dst).text ++ ", i64 " ++ toString value.utf8ByteSize ++
    ", i64 " ++ toString value.length ++ ")"

/-- The line of a string literal reads as that literal: the tag holds the
bytes of the literal, also a quote, a NUL and a line break. -/
theorem simple_string (fn i dst : Nat) (value : String) :
    Simple i (.string value) (textCall fn i dst value ++ " ; " ++ ("text" ++ " " ++ ("x" ++ escapedText value))) := by
  let payload := "x" ++ escapedText value
  let tag := "text" ++ " " ++ payload
  let text := textCall fn i dst value ++ " ; " ++ tag
  have outside : ∀ ch ∈ [' ', ';', '='], ch ∉ (escapedText value).toList := by
    intro ch hc
    rw [FlowData.escaped_text]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl|rfl|rfl <;> exact FlowData.escape_clean (by decide) (by decide +kernel) _
  have safe : ∀ ch ∈ ['=',';'], ch ∉ (textCall fn i dst value).toList := by
    intro ch hc
    have num := FlowData.decimal_safe (c := ch) (by simp at hc; rcases hc with rfl|rfl <;> decide)
    simp at hc num
    rcases hc with rfl|rfl <;> simp [textCall,textName,constantScope,Line.text,num]
  have start : (textCall fn i dst value).startsWith "call ptr" := by
    apply String.startsWith_string_iff.mpr
    simp [textCall]
  have hit : text.startsWith "call ptr" := by
    apply String.startsWith_string_iff.mpr
    simp only [text,String.toList_append]
    exact (String.startsWith_string_iff.mp start).trans ((List.prefix_append ..).trans (List.prefix_append ..))
  have ordinary' : ordinary text := ordinary_of hit (by decide)
  have notUnit := neqUnit hit (by decide)
  have first : text.splitOn " ; " = [textCall fn i dst value,tag] := FlowData.split_second _ _ _ ' ' ';' [' ']
    rfl (by decide) (safe _ (by simp)) (by simp [tag,payload,outside ';' (by simp)])
  have second : tag.splitOn " " = ["text",payload] :=
    FlowSplit.splitOn_simple _ _ _ ' ' [] rfl (by decide) (by simp [payload,outside ' ' (by simp)])
  have third : "text".splitOn ":" = ["text"] :=
    FlowSplit.splitOn_single _ _ (by decide) (fun bad => (by decide : ':' ∉ "text".toList) (bad.subset (by decide)))
  have hname : ("text" == "status") = false := by decide
  have notReal : (Registry.realOps.find? fun (g,k) => "scalar." ++ k.name g == "text") = none := by decide +kernel
  have notVec : (Registry.vecOps.find? fun (e,op) => "step." ++ op.name e == "text") = none := by decide +kernel
  have read : readText payload = some value := FlowData.read_text value
  have ok : Simple i (.string value) text := by
    refine ⟨by simp [text,tag,payload,safe '=' (by simp),outside '=' (by simp)], ordinary',?_⟩
    intros
    simp only [readOp,notUnit,Bool.false_eq_true,↓reduceIte,first,readAnnotation,second,hname,notReal,notVec,third,
      read,bind,Option.bind_some,pure]
    rfl
  exact ok

include hd bound in
/-- A string literal is one line. -/
theorem string_steps (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable)
    (slots : Array Kind) (value : String) :
    Steps (row c fn i params) ((opLines narrow fs tables slots fn i dst (.string value)).map Line.text)
      (running w ops) (running w (ops.push (.string value))) := by
  refine .cons (one _ _ _ _ _ _ _ hd bound (simple_string fn i dst value) _ ?_) .nil
  simp [textLine,textCall,Line.text,String.append_assoc]
  have joined : ") ; text x" = ") ; " ++ ("text " ++ "x") := by decide
  rw [joined, String.append_assoc, String.append_assoc]

end VastitasOracle.FlowWires
