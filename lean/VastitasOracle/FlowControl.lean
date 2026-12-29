import VastitasOracle.FlowControlStorage

set_option autoImplicit false

namespace VastitasOracle.FlowControl
open VastitasKernel LLVM ExactFlow Framing FlowMachine FlowData
open ExactLibrary (Kind)
open VastitasKernel.MidIR (Refusal)

/-! The end of a physical block. FlowAssembly.following_eq checks these
line definitions against blockLines. The reader stops at the terminator
before the edge stubs, whose exact bytes are checked by parse. -/
def transfer (i arity : Nat) (kinds : Array Kind) (args : List Nat) :=
  let (retained, released) := exitSlots i arity kinds args
  retained.map (rc "retain" i) ++ released.map (rc "release" i)

def gotoEdge (i : Nat) (e : Edge) : Line := "label %" :: edgeLabel i e.dest

def control (diagonals : Array (List UInt64)) (i : Nat) (result : Kind) (b : Block) (kinds : Array Kind) :
    List Line :=
  match b.exit with
  | .ret r => transfer i b.params.length kinds [r] ++ ["  ret " :: typedArg kinds i r]
  | .jump e => ["  br " :: gotoEdge i e]
  | .branch cond yes no =>
    [["  %cond", toString i, " = icmp ne i32 "] ++ reg i cond ++ [", 0"],
     ["  br i1 %cond", toString i, ", "] ++ gotoEdge i yes ++ ", " :: gotoEdge i no]
  | .invoke call normal failed =>
    extentLines i call ++ [storageLine diagonals i call,
     ["  %done", toString i, " = icmp eq i32 %status", toString i, ", 0"],
     ["  br i1 %done", toString i, ", "] ++ gotoEdge i normal ++ ", " :: gotoEdge i failed]
  | .fail refusal => refusal.toList.map refusalLine ++
    [["  ret ", if result.abi == "ptr" then "ptr null" else "i32 1"]]

private def active (w : PhiInputs) (ops : Array Op) (cond : Option Nat := none)
    (call : Option StorageCall := none) (refusal : Option Refusal := none) : Frame :=
  (none,ops,none,none,#[],none,cond,call,refusal,w)

/-- The suffix of the row reader after the operation tests. The equality
in row_late checks the step against the original transition. -/
private def late (rs : Reports) (i : Nat) (ps : List Kind) (line : String) (w : PhiInputs) (ops : Array Op)
    (cond : Option Nat) (call : Option StorageCall) (refusal : Option Refusal) :
    Option (ForInStep Frame) := do
  let dest := fun str => ExactLibrary.indexOf str (s!"label %e{i}_")
  let stop (x : Exit) : ForInStep Frame :=
    .done (some (⟨ps,ops.toList,x⟩,w),ops,none,none,#[],none,cond,call,refusal,w)
  if line.startsWith "  %cond" then
    return .yield (active w ops (some (← readSlot i
      (← ExactLibrary.strip line (s!"  %cond{i} = icmp ne i32 ") ", 0"))) call refusal)
  else if line.startsWith "  %status" then
    return .yield (active w ops cond (some (← readStorageCall i rs line)) refusal)
  else if line.startsWith "  %done" || line.startsWith "  %extent" then
    return .yield (active w ops cond call refusal)
  else if line.startsWith "  call void @vq_storage_refuse(" then
    return .yield (active w ops cond call (some (← [Refusal.extent, .guard].find?
       fun r => (refusalLine r).text == line)))
  else if line.startsWith "  br i1 %done" then
    let [yes,no] := (← ExactLibrary.strip line (s!"  br i1 %done{i}, ") "").splitOn ", " | none
    return stop (.invoke (← call) ⟨← dest yes,[]⟩ ⟨← dest no,[]⟩)
  else if line == "  ret ptr null" || line == "  ret i32 1" then
    return stop (.fail refusal)
  else if line.startsWith "  br label " then
    return stop (.jump ⟨← dest (← ExactLibrary.strip line "  br " ""),[]⟩)
  else if line.startsWith "  br i1 " then
    let [yes,no] := (← ExactLibrary.strip line (s!"  br i1 %cond{i}, ") "").splitOn ", " | none
    return stop (.branch (← cond) ⟨← dest yes,[]⟩ ⟨← dest no,[]⟩)
  else if line.startsWith "  ret " then
    return stop (.ret (← readArg i (← ExactLibrary.strip line "  ret " "")))
  return .yield (active w ops cond call refusal)

private def Late (p : String) : Prop :=
  Distinct p "  %cmp" ∧ Distinct p "  %ok" ∧ Distinct p "  %cell" ∧ Distinct p "  %in" ∧
  Distinct p "  %base" ∧ Distinct p "  %row" ∧ Distinct p "  %zero" ∧ Distinct p "  %product" ∧
  Distinct p "  %quotient" ∧ Distinct p "  %b"
private instance (p : String) : Decidable (Late p) := by unfold Late; infer_instance

variable {c : Scanned} {fn i : Nat} {ps : List Kind} {line tag : String} {w : PhiInputs}
    {ops : Array Op}

private theorem row_late (h : line.startsWith tag) (ok : Late tag)
    {cond : Option Nat} {call : Option StorageCall} {refusal : Option Refusal} :
    row c fn i ps line (active w ops cond call refusal) = late c.2 i ps line w ops cond call refusal := by
  obtain ⟨cmp,ok,cell,inn,base,rr,zero,prod,quot,b⟩ := ok
  have no : line.startsWith (s!"  %b{i}v") = false := by
    rw [String.startsWith_string_eq_false_iff]
    intro hit
    have p : "  %b".toList <+: (s!"  %b{i}v").toList := by
      change _ <+: ("  %b" ++ toString i ++ "v").toList
      simp
    exact String.startsWith_string_eq_false_iff.mp (apart h _ b) (p.trans hit)
  simp only [row,active,apart h _ cmp,apart h _ ok,apart h _ cell,apart h _ inn,apart h _ base,
    apart h _ rr,apart h _ zero,apart h _ prod,apart h _ quot,List.any_cons,List.any_nil,Bool.false_or,
    no,Bool.false_eq_true,↓reduceIte]
  rfl

private theorem not_line (h : line.startsWith tag) (b : String) (d : Distinct tag b) :
    (line == b) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro e
  subst b
  exact d (.inl (String.startsWith_string_iff.mp h))

private theorem ordinary (h : line.startsWith "  call void @vastitas_") :
    row c fn i ps line (running w ops) = some (.yield (running w ops)) := by
  change row _ _ _ _ _ (active w ops) = _
  rw [row_late h (by decide)]
  simp only [late,apart h "  %cond" (by decide),apart h "  %status" (by decide),
    apart h "  %done" (by decide),apart h "  %extent" (by decide),
    apart h "  call void @vq_storage_refuse(" (by decide),apart h "  br i1 %done" (by decide),
    not_line h "  ret ptr null" (by decide),not_line h "  ret i32 1" (by decide),
    apart h "  br label " (by decide),apart h "  br i1 " (by decide),apart h "  ret " (by decide),
    Bool.false_or,Bool.false_eq_true,↓reduceIte]
  rfl

theorem output_skip (c : Scanned) (fn i : Nat) (ps : List Kind) (w : PhiInputs)
    (l : Option String) (k : Kind) :
    row c fn i ps (outputCall i k l).text (initial w) = some (.yield (initial w)) := by
  change row _ _ _ _ _ (running w #[]) = some (.yield (running w #[]))
  apply ordinary
  apply String.startsWith_string_iff.mpr
  simp only [outputCall,Line.text,List.cons_append,String.join_cons,String.toList_append,List.append_assoc]
  exact List.IsPrefix.trans (l₂ := "  call void @vastitas_print".toList) (by decide) (List.prefix_append ..)

theorem rc_skip (name : String) (slot : Nat) :
    row c fn i ps (rc name i slot).text (running w ops) = some (.yield (running w ops)) := by
  apply ordinary
  apply String.startsWith_string_iff.mpr
  simp only [rc,runtime,Line.text,List.cons_append,String.join_cons,String.toList_append]
  rw [← List.append_assoc]
  exact List.prefix_append ..

theorem transfer_skip (arity : Nat) (kinds : Array Kind) (args : List Nat) :
    Steps (row c fn i ps) ((transfer i arity kinds args).map Line.text) (running w ops) (running w ops) := by
  apply steps_skip
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  simp only [transfer,List.mem_append,List.mem_map] at ha
  rcases ha with ⟨s,_,rfl⟩ | ⟨s,_,rfl⟩ <;> exact rc_skip _ _

theorem read_arg (k : Kind) (i s : Nat) (hs : s < 100000) :
    readArg i (k.abi ++ " " ++ (reg i s).text) = some s := by
  have mem := FlowWires.reg_type k
  have split := FlowSplit.splitOn_simple k.abi " " (reg i s).text ' ' [] rfl (by
    generalize k.abi = a at *
    simp only [registerTypes,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by
    have d := decimal_safe (c := ' ') rfl
    simp at d
    simp [Line.text,reg,d])
  have ty := List.contains_iff_mem.mpr mem
  simp only [readArg,split,guard,ty,↓reduceIte,bind,Option.bind_some,pure,FlowWires.read_slot _ _ hs]

private theorem ret_line (k : Kind) (s : Nat) (hs : s < 100000) (tail : List String) :
    Lines (row c fn i ps) (("  ret " ++ (k.abi ++ " " ++ (reg i s).text)) :: tail)
      (running w ops) (⟨ps,ops.toList,.ret s⟩,w) := by
  let l := "  ret " ++ (k.abi ++ " " ++ (reg i s).text)
  have h : l.startsWith "  ret " := by simp [l]
  have no : (l == "  ret ptr null") = false ∧ (l == "  ret i32 1") = false := by
    have hit : '%' ∈ l.toList := by simp [l,reg,Line.text]
    constructor <;> apply beq_eq_false_iff_ne.mpr <;> intro e <;> rw [e] at hit <;> revert hit <;> decide
  have back : ExactLibrary.strip l "  ret " "" = some (k.abi ++ " " ++ (reg i s).text) := by
    simpa only [String.append_empty] using strip "  ret " (k.abi ++ " " ++ (reg i s).text) ""
  change Lines _ (l :: tail) (active w ops) _
  refine .stop (t := (some (⟨ps,ops.toList,.ret s⟩,w),ops,none,none,#[],none,none,none,none,w)) ?_ rfl
  rw [row_late h (by decide)]
  simp only [late,apart h "  %cond" (by decide),apart h "  %status" (by decide),
    apart h "  %done" (by decide),apart h "  %extent" (by decide),
    apart h "  call void @vq_storage_refuse(" (by decide),apart h "  br i1 %done" (by decide),
    no.1,no.2,apart h "  br label " (by decide),apart h "  br i1 " (by decide),h,
    Bool.false_or,Bool.false_eq_true,↓reduceIte,back,bind,Option.bind_some,pure,read_arg _ _ _ hs]

theorem goto_read (i : Nat) (e : Edge) (he : e.dest < 100000) :
    ExactLibrary.indexOf (gotoEdge i e).text (s!"label %e{i}_") = some e.dest := by
  have eq : (gotoEdge i e).text = (s!"label %e{i}_") ++ toString e.dest := by
    simp [gotoEdge,edgeLabel,Line.text,String.append_assoc]
    rfl
  rw [eq,indexOf _ _ he]

theorem goto_split (i : Nat) (y n : Edge) :
    ((gotoEdge i y).text ++ ", " ++ (gotoEdge i n).text).splitOn ", " =
      [(gotoEdge i y).text,(gotoEdge i n).text] := by
  have d := decimal_safe (c := ',') rfl
  simp at d
  apply FlowSplit.splitOn_simple _ _ _ ',' [' '] rfl <;> simp [gotoEdge,edgeLabel,Line.text,d]

private theorem jump_line (e : Edge) (he : e.dest < 100000) (tail : List String) :
    Lines (row c fn i ps) (("  br " ++ (gotoEdge i e).text) :: tail)
      (running w ops) (⟨ps,ops.toList,.jump ⟨e.dest,[]⟩⟩,w) := by
  let l := "  br " ++ (gotoEdge i e).text
  have h : l.startsWith "  br label " := by simp [l,gotoEdge,Line.text]
  have back : ExactLibrary.strip l "  br " "" = some (gotoEdge i e).text := by
    simpa only [String.append_empty] using strip "  br " (gotoEdge i e).text ""
  change Lines _ (l :: tail) (active w ops) _
  refine .stop (t := (some (⟨ps,ops.toList,.jump ⟨e.dest,[]⟩⟩,w),ops,none,none,#[],none,none,none,none,w)) ?_ rfl
  rw [row_late h (by decide)]
  simp only [late,apart h "  %cond" (by decide),apart h "  %status" (by decide),
    apart h "  %done" (by decide),apart h "  %extent" (by decide),
    apart h "  call void @vq_storage_refuse(" (by decide),apart h "  br i1 %done" (by decide),
    not_line h "  ret ptr null" (by decide),not_line h "  ret i32 1" (by decide),h,
    Bool.false_or,Bool.false_eq_true,↓reduceIte,back,bind,Option.bind_some,pure,goto_read _ _ he]

private theorem branch_line (s : Nat) (y n : Edge) (hs : s < 100000) (hy : y.dest < 100000)
    (hn : n.dest < 100000) (tail : List String) :
    Lines (row c fn i ps)
      ((s!"  %cond{i} = icmp ne i32 " ++ (reg i s).text ++ ", 0") ::
       (s!"  br i1 %cond{i}, " ++ ((gotoEdge i y).text ++ ", " ++ (gotoEdge i n).text)) :: tail)
      (running w ops) (⟨ps,ops.toList,.branch s ⟨y.dest,[]⟩ ⟨n.dest,[]⟩⟩,w) := by
  let l := s!"  %cond{i} = icmp ne i32 " ++ (reg i s).text ++ ", 0"
  let b := s!"  br i1 %cond{i}, " ++ ((gotoEdge i y).text ++ ", " ++ (gotoEdge i n).text)
  change Lines _ (l :: b :: tail) (active w ops) _
  refine .more (t := active w ops (some s)) ?_ ?_
  · have h : l.startsWith "  %cond" := by simp [l,show ∀ s : String, toString s = s from fun _ => rfl]
    have back : ExactLibrary.strip l (s!"  %cond{i} = icmp ne i32 ") ", 0" = some (reg i s).text :=
      strip _ _ _
    rw [row_late h (by decide)]
    simp only [late,h,↓reduceIte,back,FlowWires.read_slot _ _ hs,pure,bind,Option.bind_some]
  · have h : b.startsWith "  br i1 %cond" := by simp [b,show ∀ s : String, toString s = s from fun _ => rfl]
    have br : b.startsWith "  br i1 " := by simp [b,show ∀ s : String, toString s = s from fun _ => rfl]
    have back : ExactLibrary.strip b (s!"  br i1 %cond{i}, ") "" =
        some ((gotoEdge i y).text ++ ", " ++ (gotoEdge i n).text) := by
      simpa only [String.append_empty] using
        strip (s!"  br i1 %cond{i}, ") ((gotoEdge i y).text ++ ", " ++ (gotoEdge i n).text) ""
    refine .stop (t := (some (⟨ps,ops.toList,.branch s ⟨y.dest,[]⟩ ⟨n.dest,[]⟩⟩,w),
      ops,none,none,#[],none,some s,none,none,w)) ?_ rfl
    rw [row_late h (by decide)]
    simp only [late,apart h "  %cond" (by decide),apart h "  %status" (by decide),
      apart h "  %done" (by decide),apart h "  %extent" (by decide),
      apart h "  call void @vq_storage_refuse(" (by decide),apart h "  br i1 %done" (by decide),
      not_line h "  ret ptr null" (by decide),not_line h "  ret i32 1" (by decide),
      apart h "  br label " (by decide),br,Bool.false_or,Bool.false_eq_true,↓reduceIte,back,
      bind,Option.bind_some,pure,goto_split,goto_read _ _ hy,goto_read _ _ hn]

private theorem extent_skip (call : StorageCall) :
    Steps (row c fn i ps) ((extentLines i call).map Line.text) (running w ops) (running w ops) := by
  apply steps_skip
  intro x hx
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
  obtain ⟨slot,_,rfl⟩ := List.mem_map.mp hl
  have h : (Line.text ("  " :: extentReg i slot ++ " = call i64 " ::
      runtime "extent" ++ "(ptr " :: reg i slot ++ [")"])).startsWith "  %extent" := by
    simp [Line.text,extentReg]
  change row _ _ _ _ _ (active w ops) = _
  rw [row_late h (by decide)]
  simp only [late,apart h "  %cond" (by decide),apart h "  %status" (by decide),h,
    Bool.or_true,Bool.false_eq_true,↓reduceIte]
  rfl

private theorem invoke_lines (ds : Pool) (call : StorageCall) (y n : Edge) (ok : Readable call)
    (reported : c.2.getD i [] = call.places)
    (hy : y.dest < 100000) (hn : n.dest < 100000) (tail : List String) :
    Lines (row c fn i ps)
      (((extentLines i call).map Line.text) ++ (storageLine ds i call).text ::
       (Line.text ["  %done",toString i," = icmp eq i32 %status",toString i,", 0"]) ::
       (s!"  br i1 %done{i}, " ++ ((gotoEdge i y).text ++ ", " ++ (gotoEdge i n).text)) :: tail)
      (running w ops) (⟨ps,ops.toList,.invoke call ⟨y.dest,[]⟩ ⟨n.dest,[]⟩⟩,w) := by
  refine prefix_lines (extent_skip call) ?_
  refine .more (t := active w ops none (some call)) ?_ ?_
  · have h : (storageLine ds i call).text.startsWith "  %status" := by rw [storage_text]; simp
    change row _ _ _ _ _ (active w ops) = _
    rw [row_late h (by decide)]
    simp only [late,apart h "  %cond" (by decide),h,Bool.false_eq_true,↓reduceIte,storage_read _ _ _ ok _ reported,
      bind,Option.bind_some,pure]
  refine .more (t := active w ops none (some call)) ?_ ?_
  · have h := text_prefix "  %done" [toString i," = icmp eq i32 %status",toString i,", 0"]
    rw [row_late h (by decide)]
    simp only [late,apart h "  %cond" (by decide),apart h "  %status" (by decide),h,
      Bool.true_or,Bool.false_eq_true,↓reduceIte]
    rfl
  let b := s!"  br i1 %done{i}, " ++ ((gotoEdge i y).text ++ ", " ++ (gotoEdge i n).text)
  have h : b.startsWith "  br i1 %done" := by simp [b,show ∀ s : String, toString s = s from fun _ => rfl]
  have back : ExactLibrary.strip b (s!"  br i1 %done{i}, ") "" =
      some ((gotoEdge i y).text ++ ", " ++ (gotoEdge i n).text) := by
    simpa only [String.append_empty] using
      strip (s!"  br i1 %done{i}, ") ((gotoEdge i y).text ++ ", " ++ (gotoEdge i n).text) ""
  change Lines _ (b :: tail) _ _
  refine .stop (t := (some (⟨ps,ops.toList,.invoke call ⟨y.dest,[]⟩ ⟨n.dest,[]⟩⟩,w),
      ops,none,none,#[],none,none,some call,none,w)) ?_ rfl
  rw [row_late h (by decide)]
  simp only [late,apart h "  %cond" (by decide),apart h "  %status" (by decide),
    apart h "  %done" (by decide),apart h "  %extent" (by decide),
    apart h "  call void @vq_storage_refuse(" (by decide),h,Bool.false_or,Bool.false_eq_true,↓reduceIte,
    back,bind,Option.bind_some,pure,goto_split,goto_read _ _ hy,goto_read _ _ hn]

private theorem refusal (r : Refusal) :
    row c fn i ps (refusalLine r).text (running w ops) = some (.yield (active w ops none none (some r))) := by
  have h : (refusalLine r).text.startsWith "  call void @vq_storage_refuse(" := by simp [refusalLine,Line.text]
  have e : [Refusal.extent,.guard].find? (fun a => (refusalLine a).text == (refusalLine r).text) = some r := by
    cases r <;> decide +kernel
  change row _ _ _ _ _ (active w ops) = _
  rw [row_late h (by decide)]
  simp only [late,apart h "  %cond" (by decide),apart h "  %status" (by decide),
    apart h "  %done" (by decide),apart h "  %extent" (by decide),
    h,Bool.false_or,Bool.false_eq_true,↓reduceIte,e,bind,Option.bind_some,pure]

private theorem fail_lines (r : Option Refusal) (k : Kind) (tail : List String) :
    Lines (row c fn i ps) (((r.toList.map refusalLine).map Line.text) ++
      (Line.text ["  ret ",if k.abi == "ptr" then "ptr null" else "i32 1"]) :: tail)
      (running w ops) (⟨ps,ops.toList,.fail r⟩,w) := by
  have rs : Steps (row c fn i ps) ((r.toList.map refusalLine).map Line.text)
      (running w ops) (active w ops none none r) := by
    cases r with
    | none => exact .nil
    | some r => exact .cons (refusal r) .nil
  refine prefix_lines rs ?_
  let line := Line.text ["  ret ",if k.abi == "ptr" then "ptr null" else "i32 1"]
  have h : line.startsWith "  ret " := text_prefix _ _
  have e : (line == "  ret ptr null" || line == "  ret i32 1") = true := by
    unfold line
    split <;> decide +kernel
  change Lines _ (line :: tail) _ _
  refine .stop (t := (some (⟨ps,ops.toList,.fail r⟩,w),ops,none,none,#[],none,none,none,r,w)) ?_ rfl
  rw [row_late h (by decide)]
  simp only [late,apart h "  %cond" (by decide),apart h "  %status" (by decide),
    apart h "  %done" (by decide),apart h "  %extent" (by decide),
    apart h "  call void @vq_storage_refuse(" (by decide),apart h "  br i1 %done" (by decide),
    Bool.false_or,Bool.false_eq_true,↓reduceIte,e]
  rfl

theorem slots_small {b : Block} {fs : Array Signature} {slots : Array Kind}
    (small : b.params.length + b.ops.length ≤ maxSlots) (eq : b.slotKinds fs = some slots) :
    slots.size ≤ 4096 := by
  unfold Block.slotKinds at eq
  obtain ⟨ks,h,e⟩ := Option.bind_eq_some_iff.mp eq
  have es : (b.params ++ ks).toArray = slots := Option.some.inj e
  rw [← es,List.size_toArray,List.length_append,← (map_info h).1]
  exact small

/-- Recover every exit with empty edge arguments. The subsequent
reconnection pass supplies those arguments from the phi instructions. -/
theorem control_lines (c : Scanned) (fn i : Nat) (w : PhiInputs) (tail : List String)
    (f : Func) (b : Block) (fs : Array Signature) (diagonals : Array (List UInt64))
    {count : Nat} {tables : Array FiniteTable}
    (vf : validFn fs f = true) (vd : f.validData count tables diagonals = true)
    (hb : f.blocks[i]? = some b) (hd : diagonals.size < 100000000)
    (reported : ∀ call, b.exit.call? = some call → c.2.getD i [] = call.places) :
    Lines (row c fn i b.params)
      ((control diagonals i f.result b ((b.slotKinds fs).getD #[])).map Line.text ++ tail)
      (running w b.ops.toArray) (FlowWires.loose b,w) := by
  obtain ⟨_,nb,typed⟩ := FlowWires.typed vf
  obtain ⟨small,slots,eq,_,exit,edges⟩ := typed i b hb
  have slot {n : Nat} {k : Kind} (h : slots[n]? = some k) : n < 100000 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp h).choose (slots_small small eq)) (by decide)
  have edge (e : Edge) (h : e ∈ b.exit.edges) : e.dest < 100000 := by
    obtain ⟨_,_,ha,_⟩ := edges e h
    exact Nat.lt_trans (Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp ha).choose nb) (by decide)
  have data := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp vd b
    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)))).2
  rw [eq,Option.getD_some]
  have result : b.ops.toArray.toList = b.ops := List.toList_toArray
  unfold control FlowWires.loose connect
  cases e : b.exit <;> rw [e] at exit edge data reported
  · rename_i r
    have end_ := ret_line (c := c) (fn := fn) (i := i) (w := w) (ps := b.params) (ops := b.ops.toArray)
      (slots[r]?.getD .int) r (slot exit) tail
    rw [result] at end_
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
    refine prefix_lines (transfer_skip _ _ _) ?_
    rw [Line.text,String.join_cons,typedArg,String.join_cons,String.join_cons]
    rw [String.append_assoc] at end_
    exact end_
  · rename_i a
    have end_ := jump_line (c := c) (fn := fn) (i := i) (w := w) (ps := b.params) (ops := b.ops.toArray)
      a (edge a (.head _)) tail
    rw [result] at end_
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,Line.text,String.join_cons,
      Std.HashMap.getD_empty, Array.toList_empty]
    exact end_
  · rename_i s y n
    have end_ := branch_line (c := c) (fn := fn) (i := i) (w := w) (ps := b.params) (ops := b.ops.toArray)
      s y n (slot exit.1) (edge y (.head _)) (edge n (.tail _ (.head _))) tail
    rw [result] at end_
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,Line.text,String.join_append,
      String.join_cons,String.join_nil,String.append_empty,String.append_assoc,
      Std.HashMap.getD_empty,Array.toList_empty] at end_ ⊢
    exact end_
  · rename_i call y n
    have valid := storage_valid (call := call) (Bool.and_eq_true_iff.mp data).1
      (fun x hx => slot (exit.2 x hx)) hd
    have end_ := invoke_lines (c := c) (fn := fn) (i := i) (w := w) (ps := b.params) (ops := b.ops.toArray)
      diagonals call y n valid (reported _ rfl) (edge y (.head _)) (edge n (.tail _ (.head _))) tail
    rw [result] at end_
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,
      Line.text,String.join_append,String.join_cons,String.join_nil,String.append_empty,String.append_assoc,
      Std.HashMap.getD_empty,Array.toList_empty] at end_ ⊢
    exact end_
  · rename_i r
    have end_ := fail_lines (c := c) (fn := fn) (i := i) (w := w) (ps := b.params) (ops := b.ops.toArray)
      r f.result tail
    rw [result] at end_
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
    exact end_

end VastitasOracle.FlowControl
