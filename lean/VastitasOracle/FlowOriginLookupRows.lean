import VastitasOracle.FlowWiresOps
set_option autoImplicit false

namespace VastitasOracle.FlowWires.Lookup
open VastitasKernel LLVM ExactFlow Framing ExactLibrary FlowMachine MidIR FlowData

variable (c : Scanned) (fn i dst : Nat) (params : List Kind) (w : PhiInputs) (ops : Array Op)

theorem idle (r : Array Nat) (s : String)
    (hs : s.startsWith "  %in" ∨ s.startsWith "  %base" ∨ s.startsWith "  %row") :
    row c fn i params s (writing w ops none r none) = some (.yield (writing w ops none r none)) := by
  rcases hs with hs|hs|hs
  all_goals
    have pre := FlowData.apart hs
    simp only [writing,row,pre "  %cmp" (by decide),pre "  %ok" (by decide),
      pre "  %cell" (by decide),Bool.false_eq_true,↓reduceIte]
    simp [List.any_cons,hs]
    <;> rfl

def okHead (i dst axis : Nat) := "  %ok" ++ toString i ++ "_" ++ toString dst ++ "_" ++ toString axis
def compare (i dst axis arg width : Nat) :=
  okHead i dst axis ++ " = icmp ult i32 " ++ ((reg i arg).text ++ ", " ++ toString width)

theorem read_compare (r : Array Nat) (axis arg width : Nat) (ha : arg < 100000) :
    row c fn i params (compare i dst axis arg width) (writing w ops none r none) =
      some (.yield (writing w ops none (r.push arg) none)) := by
  have start : (compare i dst axis arg width).startsWith "  %ok" := by
    rw [String.startsWith_string_iff]
    simp [compare,okHead]
  have sep : (compare i dst axis arg width).splitOn " = icmp ult i32 " =
      [okHead i dst axis,(reg i arg).text ++ ", " ++ toString width] := by
    have d := decimal_safe (c := '=') (by decide)
    have rg := reg_safe (c := '=') (by decide) (by decide)
    simp at d
    apply split_second _ _ _ ' ' '=' " icmp ult i32 ".toList rfl (by decide)
    · simp [okHead,d]
    · simp [d,rg]
  have split : ((reg i arg).text ++ ", " ++ toString width).splitOn ", " =
      [(reg i arg).text,toString width] :=
    FlowSplit.splitOn_simple _ _ _ ',' [' '] rfl (reg_safe (by decide) (by decide) _ _)
      (decimal_safe (by decide) _)
  simp only [writing,row,apart start "  %cmp" (by decide),start,sep,split,
    Bool.false_eq_true,↓reduceIte,read_slot _ _ ha,Option.bind_eq_bind,Option.bind_some]
  rfl

def cellHead (i dst : Nat) := "  %cell" ++ toString i ++ "_" ++ toString dst

def cellText (i dst table : Nat) (row : String) :=
  cellHead i dst ++ " = getelementptr i32, ptr @vq_t" ++ (toString table ++ ", i32 " ++ row)

def addressSafe (s : String) := '=' ∉ s.toList ∧ ',' ∉ s.toList

theorem read_cell (args : Array Nat) (table : Nat) (ht : table < 100000)
    (address : String) (safe : addressSafe address) :
    row c fn i params (cellText i dst table address) (writing w ops none args none) =
      some (.yield (writing w ops none args (some table))) := by
  have start : (cellText i dst table address).startsWith "  %cell" := by
    rw [String.startsWith_string_iff]
    simp [cellText,cellHead]
  have sep : (cellText i dst table address).splitOn " = getelementptr i32, ptr @vq_t" =
      [cellHead i dst,toString table ++ ", i32 " ++ address] := by
    have d := decimal_safe (c := '=') (by decide)
    simp at d
    apply split_second _ _ _ ' ' '=' " getelementptr i32, ptr @vq_t".toList rfl (by decide)
    · simp [cellHead,d]
    · simp [d,safe.1]
  have split : (toString table ++ ", i32 " ++ address).splitOn ", i32 " =
      [toString table,address] :=
    FlowSplit.splitOn_simple _ _ _ ',' " i32 ".toList rfl (decimal_safe (by decide) _) safe.2
  have hit : ExactLibrary.indexOf (toString table) "" = some table := by
    simpa using FlowData.indexOf "" table ht
  simp only [writing,row,apart start "  %cmp" (by decide),apart start "  %ok" (by decide),start,sep,
    split,Bool.false_eq_true,↓reduceIte,hit,Option.bind_eq_bind,Option.bind_some]
  rfl

def load (i dst : Nat) := "load i32, ptr %cell" ++ toString i ++ "_" ++ toString dst
def call (table : Nat) (address : String) := "call i32 @vq_t" ++ (toString table ++ "(" ++ ("i32 " ++ address ++ ")"))

variable (hd : dst = params.length + ops.size) (bound : dst < 4096)

include hd bound in
theorem read_load (args : List Nat) (table : Nat) :
    row c fn i params ("  " ++ (reg i dst).text ++ " = " ++ load i dst)
        (writing w ops none args.toArray (some table)) =
      some (.yield (running w (ops.push (.lookup table args)))) := by
  have start : (load i dst).startsWith "load i32" := by
    rw [String.startsWith_string_iff]
    simp [load]
  have safe : '=' ∉ (load i dst).toList := by
    have d := decimal_safe (c := '=') (by decide)
    simp at d
    simp [load,d]
  rw [assign_row _ _ _ _ _ _ _ _ _ _ _ _ hd bound rfl safe (apart start _ (by decide))]
  simp only [dispatch,apart start "select " (by decide),start,Bool.false_eq_true,↓reduceIte,
    Option.bind_eq_bind,Option.bind_some]
  rfl

include hd bound in
theorem read_call (args : List Nat) (table : Nat) (ht : table < 100000) (address : String)
    (safe : addressSafe address) :
    row c fn i params ("  " ++ (reg i dst).text ++ " = " ++ call table address)
        (writing w ops none args.toArray none) =
      some (.yield (running w (ops.push (.lookup table args)))) := by
  have start : (call table address).startsWith "call i32 @vq_t" := by
    rw [String.startsWith_string_iff]
    simp [call]
  have eq : '=' ∉ (call table address).toList := by
    have d := decimal_safe (c := '=') (by decide)
    simp at d
    simp [call,d,safe.1]
  have cut : ExactLibrary.strip (call table address) "call i32 @vq_t" "" =
      some (toString table ++ "(" ++ ("i32 " ++ address ++ ")")) := by
    simpa [call] using FlowData.strip "call i32 @vq_t"
      (toString table ++ "(" ++ ("i32 " ++ address ++ ")")) ""
  obtain ⟨rest,p⟩ := FlowSplit.splitOn_first (toString table) "(" ("i32 " ++ address ++ ")")
    ⟨'(',[],rfl,by decide⟩ (fun h => decimal_safe (c := '(') (by decide) table (h.subset (by decide)))
  have hit : ExactLibrary.indexOf (toString table) "" = some table := by
    simpa using FlowData.indexOf "" table ht
  rw [assign_row _ _ _ _ _ _ _ _ _ _ _ _ hd bound rfl eq (apart start _ (by decide))]
  simp only [dispatch,apart start "select " (by decide),apart start "load i32" (by decide),
    start,Bool.false_eq_true,↓reduceIte,cut,Option.bind_eq_bind,Option.bind_some,p,hit]
  rfl

end VastitasOracle.FlowWires.Lookup
