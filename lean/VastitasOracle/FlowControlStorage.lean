import VastitasOracle.FlowTrace
import VastitasOracle.FlowOriginBounds

set_option autoImplicit false

namespace VastitasOracle.FlowControl
open VastitasKernel LLVM ExactFlow Framing FlowMachine FlowWires MidIR.StorageEffects
open FlowData

/-! Read the LLVM storage call, including all constant and extent arguments,
the triples of operands that identify coefficient tables and the report of an
`expect`. -/
abbrev Pool := Array (List UInt64)
abbrev Arg := Argument Nat

theorem map_info {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) :
    xs.length = ys.length ∧ ∀ x ∈ xs, ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => cases Option.some.inj h; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys',hys,h⟩ := Option.bind_eq_some_iff.mp h
    have eq : y :: ys' = ys := Option.some.inj h
    subst ys
    obtain ⟨len,mem⟩ := ih hys
    refine ⟨by simp [len],?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨y,.head _,hy⟩
    obtain ⟨t,ht,e⟩ := mem _ hz
    exact ⟨t,.tail _ ht,e⟩

theorem zip_bound {os : List Operand} {ns : List Nat} (len : ns.length = os.length)
    (h : (os.zip ns).all (fun (ty,n) => ty.accepts n) = true) :
    ∀ n ∈ ns, n < 10^20 := by
  induction os generalizing ns with
  | nil => simp at len; subst ns; simp
  | cons op os ih =>
    cases ns with
    | nil => simp
    | cons n ns =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at h
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · have ok := h.1
        cases op <;>
          simp only [Operand.accepts,decide_eq_true_eq,Storage.byteLimit,Storage.dimensionLimit] at ok <;> try omega
        all_goals exact Nat.lt_of_le_of_lt (of_decide_eq_true ok) (by decide)
      · exact ih len h.2 _ ha

def readable : Arg → Prop
  | .constant n => n < 10^20
  | .extent slot => slot < 100000

def argText (i : Nat) : Arg → String
  | .constant n => "i64 " ++ toString n
  | .extent slot => "i64 " ++ ("%extent" ++ toString i ++ "_" ++ toString slot)

def diagText (ds : Pool) (d : Nat × Bool) :=
  DiagonalConstant.operands d.1 ((ds[d.1]?.getD []).length) d.2

def argRead (i : Nat) (arg : String) : Option Arg := do
  let word ← ExactLibrary.strip arg "i64 " ""
  if word.startsWith "%extent" then return .extent (← ExactLibrary.indexOf word s!"%extent{i}_")
  guard (word.utf8ByteSize ≤ 20)
  return .constant (← word.toNat?)

theorem arg_read (i : Nat) (a : Arg) (ok : readable a) : argRead i (argText i a) = some a := by
  cases a with
  | constant n =>
    have bound : (toString n).utf8ByteSize ≤ 20 := by
      rw [decimal_size]
      exact (Nat.length_repr_le_iff (by decide : 0 < 20)).mpr ok
    have no : (toString n).startsWith "%extent" = false := by
      rw [String.startsWith_string_eq_false_iff]
      exact fun h => decimal_safe (c := '%') rfl n (h.subset (by decide))
    have back := strip "i64 " (toString n) ""
    rw [String.append_empty] at back
    simp only [argRead,argText,back,bind,Option.bind_some,no,Bool.false_eq_true,↓reduceIte,
      guard,bound,pure,decimal_toNat]
  | extent s =>
    have back := strip "i64 " ("%extent" ++ toString i ++ "_" ++ toString s) ""
    rw [String.append_empty] at back
    have start : ("%extent" ++ toString i ++ "_" ++ toString s).startsWith "%extent" := by simp
    simp only [argRead,argText,back,bind,Option.bind_some,start,↓reduceIte,pure]
    have idx : ExactLibrary.indexOf ("%extent" ++ toString i ++ "_" ++ toString s) s!"%extent{i}_" = some s :=
      indexOf _ _ ok
    rw [idx]
    rfl

theorem args_read (i : Nat) (args : List Arg) (ok : ∀ a ∈ args, readable a) :
    (args.map (argText i)).mapM (argRead i) = some args := by
  induction args with
  | nil => rfl
  | cons a args ih =>
    rw [List.map_cons,List.mapM_cons,arg_read _ _ (ok _ (.head _)),ih (fun x hx => ok x (.tail _ hx))]
    rfl

theorem operand (id : Nat) (flag : Bool) (ok : id < 100000000) :
    DiagonalConstant.readOperand ("ptr " ++ DiagonalConstant.name id) ("i64 " ++ toString flag.toNat) =
      some (id,flag) := by
  obtain ⟨r,h,e⟩ := dropPrefix "ptr @vq_diag" (toString id)
  have bound : (toString id).utf8ByteSize ≤ 8 := by
    rw [decimal_size]
    exact (Nat.length_repr_le_iff (by decide : 0 < 8)).mpr ok
  rw [DiagonalConstant.name,← String.append_assoc]
  change DiagonalConstant.readOperand ("ptr @vq_diag" ++ toString id) _ = _
  simp only [DiagonalConstant.readOperand,h,bind,Option.bind_some,e,guard,bound,↓reduceIte,pure]
  rw [decimal_toNat]
  cases flag <;> rfl

abbrev DiagState := List String × List (Nat × Bool)

def diagStep (_ : Nat) (s : DiagState) : Option (ForInStep DiagState) := do
  let pointer :: _ :: uniform :: tail := s.1 | none
  return .yield (tail, (← DiagonalConstant.readOperand pointer uniform) :: s.2)

theorem diag_loop (ds : Pool) (items : List (Nat × Bool)) (left : List String)
    (ok : ∀ d ∈ items, d.1 < 100000000) :
    forIn [:items.length] (items.flatMap (diagText ds) ++ left,[]) diagStep = some (left,items.reverse) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  suffices ∀ (j : Nat) (acc : List (Nat × Bool)),
      forIn (List.range' j items.length) (items.flatMap (diagText ds) ++ left,acc) diagStep =
        some (left,items.reverse ++ acc) by simpa using this 0 []
  induction items with
  | nil => intros; rfl
  | cons d items ih =>
    intro j acc
    have step : diagStep j ((d :: items).flatMap (diagText ds) ++ left,acc) =
        some (.yield (items.flatMap (diagText ds) ++ left,d :: acc)) := by
      simp only [List.flatMap_cons,diagText,DiagonalConstant.operands,List.cons_append,List.nil_append,
        diagStep,operand _ _ (ok d (.head _))]
      rfl
    rw [List.length_cons,List.range'_succ,List.forIn_cons,step,List.reverse_cons,List.append_assoc]
    exact ih (fun x hx => ok _ (.tail _ hx)) (j+1) (d::acc)

theorem diagonalCount {c : Call} (h : c.valid = true) :
    c.diagonals.length = c.target.diagonalCount := by
  simp only [Call.valid,Bool.and_eq_true] at h
  have ok : FlowOriginBounds.validDiagonals c = true := h.1.1.2
  unfold FlowOriginBounds.validDiagonals at ok
  dsimp only [Id.run,pure,bind] at ok
  split at ok
  · rename_i n
    have no : c.diagonals = [] := by simpa using ok
    rw [no,eq_of_beq n]
    rfl
  repeat' first | contradiction | split at ok
  all_goals simp_all [Callee.diagonalCount]

structure Readable (call : StorageCall) : Prop where
  arity : call.arguments.length = call.target.arity
  count : call.diagonals.length = call.target.diagonalCount
  args : ∀ a ∈ call.arguments, readable a
  ids : ∀ d ∈ call.diagonals, d.1 < 100000000
  silent : (call.target == .expect) = false → call.places = []

/-- The storage ABI validator supplies the two field counts and the
20-digit word bound. Slot and table bounds come from the enclosing code. -/
theorem storage_valid {call : StorageCall} {ds : Pool}
    (v : (call.site ds).any (·.valid) = true)
    (reads : ∀ x ∈ call.reads, x < 100000) (bound : ds.size < 100000000) : Readable call := by
  simp only [Option.any_eq_true,StorageCall.site,Site.valid,Site.call,bind,Option.bind_eq_some_iff,
    pure,Option.some.injEq,Bool.and_eq_true] at v
  obtain ⟨_,⟨diag,hd,rfl⟩,⟨⟨⟨⟨_,⟨words,hw,rfl⟩,ok⟩,silent⟩,_⟩,_⟩,_⟩ := v
  have count := diagonalCount ok
  simp only [Call.valid,Bool.and_eq_true] at ok
  have arity : words.length = call.target.arity := eq_of_beq ok.1.1.1
  have numbers := zip_bound arity ok.1.2
  obtain ⟨argLen,argument⟩ := map_info hw
  obtain ⟨diagLen,diagonal⟩ := map_info hd
  refine ⟨argLen.trans arity,diagLen.trans count,?_,?_,?_⟩
  · intro a ha
    cases a with
    | constant n =>
      obtain ⟨y,hy,eq⟩ := argument _ ha
      have e : n = y := Option.some.inj eq
      exact numbers n (e ▸ hy)
    | extent slot =>
      exact reads slot (List.mem_filterMap.mpr ⟨_,ha,rfl⟩)
  · rintro ⟨j,flag⟩ h
    obtain ⟨_,_,eq⟩ := diagonal _ h
    simp only [Option.map_eq_some_iff] at eq
    obtain ⟨_,at_,_⟩ := eq
    exact Nat.lt_trans (Array.getElem?_eq_some_iff.mp at_).choose bound
  · intro other
    simpa [other] using silent

/-- The private exchange pointer or the source report of an expectation. -/
def source (i : Nat) (call : StorageCall) : List String :=
  if call.target == .exchange then ["ptr %xfer"] else
  if call.target != .expect then [] else
    [if call.places.isEmpty then "ptr null" else "ptr @vq_at" ++ toString i]

def tokens (ds : Pool) (i : Nat) (call : StorageCall) : List String :=
  call.arguments.map (argText i) ++ (call.diagonals.flatMap (diagText ds) ++ source i call)

def fields (ds : Pool) (i : Nat) (call : StorageCall) : String :=
  String.intercalate ", " ("" :: tokens ds i call)

theorem token_join (xs : List String) :
    String.join (xs.flatMap (fun s => [", ",s])) = String.intercalate ", " ("" :: xs) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,String.join_append,ih]
    cases xs <;> simp [String.intercalate_cons_cons,String.append_assoc]

def formatArg (i : Nat) : Arg → Line
  | .constant n => [", i64 ", toString n]
  | .extent slot => ", i64 " :: extentReg i slot

theorem arg_join (i : Nat) (xs : List Arg) :
    String.join (xs.flatMap (formatArg i)) =
      String.join ((xs.map (argText i)).flatMap fun s => [", ",s]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_cons,List.flatMap_cons,String.join_append,String.join_append,ih]
    cases x <;> simp [formatArg,argText,extentReg,String.append_assoc] <;> rfl

theorem storage_text (ds : Pool) (i : Nat) (call : StorageCall) :
    (storageLine ds i call).text = "  %status" ++ toString i ++ " = call i32 @vq_storage_" ++
      (call.target.name ++ "(ptr %arena" ++ (fields ds i call ++ ")")) := by
  rw [fields,← token_join,tokens,List.flatMap_append,List.flatMap_append,String.join_append,
    String.join_append,← arg_join]
  have last : String.join (if call.target == .exchange then [", ptr %xfer"] else []) ++
      String.join (if call.target != .expect then [] else
      if call.places.isEmpty then [", ptr null"] else ", ptr " :: reportName i) =
      String.join ((source i call).flatMap fun s => [", ",s]) := by
    cases h : call.target <;> simp only [source,h] <;> try rfl
    simp only [show (Callee.expect == .exchange) = false from rfl, show (Callee.expect != .expect) = false from rfl,
      Bool.false_eq_true,↓reduceIte]
    split
    · decide +kernel
    · simp [reportName,← String.append_assoc]
  rw [← last]
  change String.join (["  %status", toString i, " = call i32 "] ++ storageSymbol call.target ++
    "(ptr %arena" :: call.arguments.flatMap (formatArg i) ++
    (call.diagonals.flatMap (diagText ds)).flatMap (fun s => [", ",s]) ++
    (if call.target == .exchange then [", ptr %xfer"] else []) ++
    (if call.target != .expect then [] else
      if call.places.isEmpty then [", ptr null"] else ", ptr " :: reportName i) ++ [")"]) = _
  generalize (if call.target == .exchange then [", ptr %xfer"] else [] : Line) = buffer
  generalize (if call.target != .expect then [] else
    if call.places.isEmpty then [", ptr null"] else ", ptr " :: reportName i : Line) = last
  simp [storageSymbol,String.append_assoc]
  rfl

private theorem callee_name (x : Callee) :
    Callee.all.find? (·.name == x.name) = some x ∧
    '=' ∉ x.name.toList ∧ '(' ∉ x.name.toList := by cases x <;> decide +kernel

private theorem token_safe (ds : Pool) (i : Nat) (call : StorageCall) {c : Char}
    (hc : c = '=' ∨ c = '(' ∨ c = ',') :
    ∀ x ∈ tokens ds i call, c ∉ x.toList := by
  have d : c.isDigit = false := by rcases hc with rfl | rfl | rfl <;> decide
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    cases a <;> simp only [argText,String.toList_append,List.mem_append,decimal_safe d,or_false]
    all_goals rcases hc with rfl | rfl | rfl <;> decide
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d',_,hx⟩ := List.mem_flatMap.mp hx
    simp only [diagText,DiagonalConstant.operands,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp only [DiagonalConstant.name,String.toList_append,List.mem_append,decimal_safe d,or_false]
    all_goals rcases hc with rfl | rfl | rfl <;> decide
  · unfold source at hx
    split at hx
    · rw [List.mem_singleton.mp hx]
      rcases hc with rfl | rfl | rfl <;> decide
    split at hx
    · contradiction
    · rw [List.mem_singleton.mp hx]
      split
      · rcases hc with rfl | rfl | rfl <;> decide
      · simp only [String.toList_append,List.mem_append,decimal_safe d,or_false]
        rcases hc with rfl | rfl | rfl <;> decide

theorem fields_safe (ds : Pool) (i : Nat) (call : StorageCall) {c : Char}
    (hc : c = '=' ∨ c = '(') : c ∉ (fields ds i call).toList := by
  apply intercalate_safe
  · rcases hc with rfl | rfl <;> decide
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · exact token_safe ds i call (hc.imp_right Or.inl) x hx

theorem split_fields (ds : Pool) (i : Nat) (call : StorageCall) :
    (fields ds i call).splitOn ", " = "" :: tokens ds i call := by
  apply FlowSplit.splitOn_intercalate _ _ (by simp) ⟨',',[' '],rfl,by decide⟩
  intro x hx infix_
  have mem := infix_.subset (show ',' ∈ ", ".toList by decide)
  rcases List.mem_cons.mp hx with rfl | hx
  · simp at mem
  · exact token_safe ds i call (.inr (.inr rfl)) x hx mem

theorem diag_length (ds : Pool) (items : List (Nat × Bool)) :
    (items.flatMap (diagText ds)).length = 3 * items.length := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    rfl

theorem source_length (i : Nat) (call : StorageCall) :
    (source i call).length = (call.target == .expect || call.target == .exchange).toNat := by
  unfold source
  cases call.target <;> rfl

/-- The printer and the reader agree on the complete line of the call. The
heading of the function supplies the report of its block. -/
theorem storage_read (ds : Pool) (i : Nat) (call : StorageCall) (ok : Readable call) (rs : Reports)
    (reported : rs.getD i [] = call.places) :
    readStorageCall i rs (storageLine ds i call).text = some call := by
  obtain ⟨name,eq,paren⟩ := callee_name call.target
  have split := split_second ("  %status" ++ toString i) " = call i32 @vq_storage_"
    (call.target.name ++ "(ptr %arena" ++ (fields ds i call ++ ")")) ' ' '='
    " call i32 @vq_storage_".toList rfl (by decide) (by
      simp only [String.toList_append,List.mem_append,decimal_safe (c := '=') rfl,or_false]
      decide) (by
      simp only [String.toList_append,List.mem_append,eq,fields_safe ds i call (.inl rfl),false_or]
      decide)
  have second := FlowSplit.splitOn_simple call.target.name "(ptr %arena" (fields ds i call ++ ")")
    '(' "ptr %arena".toList rfl paren (by
      simp only [String.toList_append,List.mem_append,fields_safe ds i call (.inr rfl),false_or]
      decide)
  have back := strip "" (fields ds i call) ")"
  rw [String.empty_append] at back
  have size : (tokens ds i call).length =
      call.target.arity + 3 * call.target.diagonalCount + (call.target == .expect || call.target == .exchange).toNat := by
    rw [tokens,List.length_append,List.length_append,List.length_map,diag_length,source_length,ok.arity,
      ok.count,Nat.add_assoc]
  have left : (tokens ds i call).take call.target.arity = call.arguments.map (argText i) := by
    rw [tokens,← ok.arity,← List.length_map (f := argText i), List.take_left]
  have right : (tokens ds i call).drop call.target.arity =
      call.diagonals.flatMap (diagText ds) ++ source i call := by
    rw [tokens,← ok.arity,← List.length_map (f := argText i), List.drop_left]
  have buffer : (call.target == .exchange) = true →
      ((tokens ds i call).getLast? == some "ptr %xfer") = true := by
    intro hit
    simp [tokens,source,hit]
  rw [storage_text]
  simp only [readStorageCall,split,second,name,bind,Option.bind_some,back,split_fields,size,
    beq_self_eq_true,guard,↓reduceIte,pure,left,right]
  split <;> try (rename_i active; simp only [buffer active,↓reduceIte,Option.bind_some])
  all_goals
    change Option.bind ((call.arguments.map (argText i)).mapM (argRead i)) _ = _
    rw [args_read _ _ ok.args]
    change Option.bind (forIn [:call.target.diagonalCount]
      (call.diagonals.flatMap (diagText ds) ++ source i call,[]) diagStep) _ = _
    have places : (if call.target == .expect then rs.getD i [] else []) = call.places := by
      split
      · exact reported
      · rename_i other
        exact (ok.silent (Bool.eq_false_iff.mpr other)).symm
    rw [← ok.count,diag_loop _ _ _ ok.ids]
    simp only [Option.bind_some,List.reverse_reverse,places]

end VastitasOracle.FlowControl
