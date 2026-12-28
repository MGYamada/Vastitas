import VastitasOracle.FlowReadback
set_option autoImplicit false
namespace VastitasOracle.FlowMachine
open VastitasKernel LLVM ExactFlow ExactLibrary MidIR

abbrev Result := Block × PhiInputs
abbrev Frame := Option Result × Array Op × Option Op × Option Op × Array Nat × Option Nat ×
  Option Nat × Option StorageCall × Option Refusal × PhiInputs

def initial (w : PhiInputs) : Frame := (none, #[], none, none, #[], none, none, none, none, w)

def next (ops : Array Op) (comparison quotient : Option Op) (read : Array Nat)
    (table cond : Option Nat) (call : Option StorageCall) (refusal : Option Refusal)
    (inputs : PhiInputs) : ForInStep Frame :=
  .yield (none,ops,comparison,quotient,read,table,cond,call,refusal,inputs)

/-- One physical line. A terminator commits its result before the edge stubs.
The equality below checks the entire step against the implementation. -/
def row (c : Scanned) (fn i : Nat) (params : List Kind) (line : String) (t : Frame) :
    Option (ForInStep Frame) := do
  let dest := fun str => indexOf str (s!"label %e{i}_")
  let mut ops := t.2.1
  let mut comparison := t.2.2.1
  let mut quotient := t.2.2.2.1
  let mut read := t.2.2.2.2.1
  let mut table := t.2.2.2.2.2.1
  let mut cond := t.2.2.2.2.2.2.1
  let mut call := t.2.2.2.2.2.2.2.1
  let mut refusal := t.2.2.2.2.2.2.2.2.1
  let mut inputs := t.2.2.2.2.2.2.2.2.2
  if let some op := comparison then
    let dst := params.length + ops.size
    guard (line == s!"  {(reg i dst).text} = zext i1 {(cmpReg i dst).text} to i32")
    ops := ops.push op
    comparison := none
  else if line.startsWith "  %cmp" then
    let dst := params.length + ops.size
    guard (dst < 4096)
    if let some expr := strip line (s!"  {(cmpReg i dst).text} = fcmp ") "" then
      let (predicate,f,a,b) ← readReals i expr
      let kind ← Registry.comparisons.find? (realPredicate · == predicate)
      comparison := some (.realCompare f kind a b)
      return next ops comparison quotient read table cond call refusal inputs
    let expr ← strip line (s!"  {(cmpReg i dst).text} = icmp ") ""
    let (expr,ordinals) := if expr.endsWith " ; finite" then ((expr.dropEnd 9).toString,true) else (expr,false)
    let [predicate,args] := expr.splitOn " i32 " | none
    let [left,right] := args.splitOn ", " | none
    let a ← readSlot i left
    let b ← readSlot i right
    match predicate with
    | "eq" => comparison := some (if ordinals then .finiteEq a b else .boolEq a b)
    | "ne" => comparison := some (if ordinals then .finiteNe a b else .boolNe a b)
    | _ => return ← none
  else if line.startsWith "  %ok" then
    let [_,bound] := line.splitOn " = icmp ult i32 " | none
    let [arg,_] := bound.splitOn ", " | none
    read := read.push (← readSlot i arg)
  else if line.startsWith "  %cell" then
    let [_,cell] := line.splitOn " = getelementptr i32, ptr @vq_t" | none
    let [id,_] := cell.splitOn ", i32 " | none
    table := some (← indexOf id "")
  else if ["  %in", "  %base", "  %row"].any (line.startsWith ·) then
    -- The canonical text of the read decides these lines.
    return next ops comparison quotient read table cond call refusal inputs
  else if line.startsWith "  %zero" || line.startsWith "  %product" then
    -- The canonical text of the division decides these two lines.
    return next ops comparison quotient read table cond call refusal inputs
  else if line.startsWith "  %quotient" then
    let [_,rhs] := line.splitOn " = " | none
    let ("fdiv",f,a,b) ← readReals i rhs | none
    quotient := some (.realOp f (.binary .div) [a,b])
  else if line.startsWith (s!"  %b{i}v") then
    let [lhs,rhs] := line.splitOn " = " | none
    let slot ← readSlot i (← strip lhs "  " "")
    if rhs.startsWith "phi " then
      guard (i != 0 && slot < params.length)
      inputs ← readPhi i inputs (← strip rhs "phi " "")
    else
      guard (slot == params.length + ops.size && slot < 4096)
      if rhs.startsWith "select " then
        ops := ops.push (← quotient)
        quotient := none
      else if rhs.startsWith "load i32" then
        ops := ops.push (.lookup (← table) read.toList)
        table := none
        read := #[]
      else if rhs.startsWith "call i32 @vq_t" then
        let id :: _ := (← strip rhs "call i32 @vq_t" "").splitOn "(" | none
        ops := ops.push (.lookup (← indexOf id "") read.toList)
        read := #[]
      else ops := ops.push (← readOp (c.1.getD i {}) fn i slot line rhs)
  else if line.startsWith "  %cond" then
    cond := some (← readSlot i (← strip line (s!"  %cond{i} = icmp ne i32 ") ", 0"))
  else if line.startsWith "  %status" then
    call := some (← readStorageCall i c.2 line)
  else if line.startsWith "  %done" || line.startsWith "  %extent" then
    -- The canonical text of the call decides these lines.
    return next ops comparison quotient read table cond call refusal inputs
  else if line.startsWith "  call void @vq_storage_refuse(" then
    refusal := some (← [Refusal.extent, .guard].find? fun r => (refusalLine r).text == line)
  else if line.startsWith "  br i1 %done" then
    let [yes,no] := (← strip line (s!"  br i1 %done{i}, ") "").splitOn ", " | none
    return .done (some (⟨params,ops.toList,.invoke (← call) ⟨← dest yes,[]⟩ ⟨← dest no,[]⟩⟩, inputs), ops, comparison, quotient, read, table, cond, call, refusal, inputs)
  else if line == "  ret ptr null" || line == "  ret i32 1" then
    return .done (some (⟨params,ops.toList,.fail refusal⟩, inputs), ops, comparison, quotient, read, table, cond, call, refusal, inputs)
  else if line.startsWith "  br label " then
    return .done (some (⟨params,ops.toList,.jump ⟨← dest (← strip line "  br " ""),[]⟩⟩, inputs), ops, comparison, quotient, read, table, cond, call, refusal, inputs)
  else if line.startsWith "  br i1 " then
    let [yes,no] := (← strip line (s!"  br i1 %cond{i}, ") "").splitOn ", " | none
    return .done (some (⟨params,ops.toList,.branch (← cond) ⟨← dest yes,[]⟩ ⟨← dest no,[]⟩⟩, inputs), ops, comparison, quotient, read, table, cond, call, refusal, inputs)
  else if line.startsWith "  ret " then
    return .done (some (⟨params,ops.toList,.ret (← readArg i (← strip line "  ret " ""))⟩, inputs), ops, comparison, quotient, read, table, cond, call, refusal, inputs)
  return next ops comparison quotient read table cond call refusal inputs

def finish (step : String → Frame → Option (ForInStep Frame))
    (ls : List String) (t : Frame) : Option Result := do
  let out ← forIn ls t step
  match out.1 with
  | some r => return r
  | none => none

private theorem chain {α β : Type} {x : Option α} {f g : α → Option β} (eq : ∀ z, f z = g z) :
    (x >>= f) = (x >>= g) := congrArg (fun k => x >>= k) (funext eq)

set_option maxHeartbeats 1000000 in
theorem readBlock_eq (c : Scanned) (fn i : Nat) (s : String) (w : PhiInputs) :
    readBlock c.1 c.2 fn i s w = (do
      let signature :: label :: lines := s.splitOn "\n" | none
      let params ← (fields (← strip signature "" ")")).mapM readKind
      guard (label == s!"b{i}:")
      finish (row c fn i params) lines (initial w)) := by
  unfold readBlock finish
  cases s.splitOn "\n" with
  | nil => rfl
  | cons a ls =>
    cases ls with
    | nil => rfl
    | cons b lines =>
      apply chain
      intro sig
      apply chain
      intro ps
      apply chain
      intro u
      apply chain
      intro t
      cases t.1 <;> rfl

end VastitasOracle.FlowMachine
