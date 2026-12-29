import VastitasOracle.FlowTrace
set_option autoImplicit false

namespace VastitasOracle.FlowWires
open VastitasKernel LLVM ExactFlow Framing ExactLibrary FlowMachine MidIR

def writing (w : PhiInputs) (ops : Array Op) (quotient : Option Op) (read : Array Nat)
    (table : Option Nat) : Frame := (none,ops,none,quotient,read,table,none,none,none,w)

def dispatch (c : Scanned) (fn i dst : Nat) (w : PhiInputs) (ops : Array Op)
    (quotient : Option Op) (read : Array Nat) (table : Option Nat) (line rhs : String) :
    Option (ForInStep Frame) := do
  if rhs.startsWith "select " then
    return next (ops.push (← quotient)) none none read table none none none w
  if rhs.startsWith "load i32" then
    return next (ops.push (.lookup (← table) read.toList)) none quotient #[] none none none none w
  if rhs.startsWith "call i32 @vq_t" then
    let id :: _ := (← strip rhs "call i32 @vq_t" "").splitOn "(" | none
    return next (ops.push (.lookup (← indexOf id "") read.toList)) none quotient #[] table none none none w
  return next (ops.push (← readOp (c.1.getD i {}) fn i dst line rhs)) none quotient read table none none none w

theorem reg_safe {c : Char} (d : c.isDigit = false) (m : c ∉ ['%','b','v']) (i s : Nat) :
    c ∉ (reg i s).text.toList := by
  have z := FlowData.decimal_safe d
  simp at z m
  simp [reg,Line.text,z,m]

theorem write_start {i : Nat} {line : String} (matchi : line.startsWith (s!"  %b{i}v")) :
    line.startsWith "  %base" = false := by
  rw [String.startsWith_string_eq_false_iff]
  intro bad
  have d := FlowData.decimal_safe (c := 'a') (by decide) i
  have p := List.prefix_or_prefix_of_prefix (String.startsWith_string_iff.mp matchi) bad
  change ("  %b" ++ toString i ++ "v").toList <+: _ ∨ _ <+: ("  %b" ++ toString i ++ "v").toList at p
  exact p.elim (fun h => (show 'v' ∉ "  %base".toList by decide) (h.subset (by simp)))
    (fun h => (show 'a' ∉ ("  %b" ++ toString i ++ "v").toList by simp at d; simp [d]) (h.subset (by decide)))

theorem assign_row (c : Scanned) (fn i dst : Nat) (params : List Kind) (w : PhiInputs)
    (ops : Array Op) (q : Option Op) (r : Array Nat) (t : Option Nat) (line rhs : String)
    (hd : dst = params.length + ops.size) (bound : dst < 4096)
    (eq : line = "  " ++ (reg i dst).text ++ " = " ++ rhs) (safe : '=' ∉ rhs.toList)
    (notPhi : rhs.startsWith "phi " = false) :
    row c fn i params line (writing w ops q r t) = dispatch c fn i dst w ops q r t line rhs := by
  have matchi : line.startsWith (s!"  %b{i}v") := by
    rw [eq]
    change _root_.String.startsWith _ ("  %b" ++ toString i ++ "v") = true
    apply String.startsWith_string_iff.mpr
    simp [Line.text,reg]
  have start : line.startsWith "  %b" := by
    rw [eq]
    apply String.startsWith_string_iff.mpr
    simp [Line.text,reg]
  have pre := FlowData.apart start
  have lhs := FlowData.strip "  " (reg i dst).text ""
  rw [String.append_empty] at lhs
  have split : line.splitOn " = " = ["  " ++ (reg i dst).text,rhs] := by
    rw [eq]
    apply FlowData.split_second _ _ _ ' ' '=' [' '] rfl (by decide) _ safe
    simp [reg_safe (c := '=') (by decide) (by decide)]
  have b : (dst == params.length + ops.size) = true := beq_iff_eq.mpr hd
  simp only [writing,row,pre "  %cmp" (by decide),
    pre "  %ok" (by decide),pre "  %cell" (by decide),pre "  %in" (by decide),
    write_start matchi,pre "  %row" (by decide),pre "  %zero" (by decide),
    pre "  %product" (by decide),pre "  %quotient" (by decide),List.any_cons,List.any_nil,
    Bool.false_or,Bool.false_eq_true,↓reduceIte,matchi,split,lhs,notPhi,
    Option.bind_eq_bind,Option.bind_some,read_slot _ _ (show dst < 100000 by omega),
    guard,b,bound,decide_true,Bool.and_self,Option.pure_def]
  rfl

theorem assign_step (c : Scanned) (fn i dst : Nat) (params : List Kind) (w : PhiInputs)
    (ops : Array Op) (op : Op) (line rhs : String)
    (hd : dst = params.length + ops.size) (bound : dst < 4096)
    (eq : line = "  " ++ (reg i dst).text ++ " = " ++ rhs) (safe : '=' ∉ rhs.toList)
    (normal : ∀ p ∈ ["phi ","select ","load i32","call i32 @vq_t"], rhs.startsWith p = false)
    (read : readOp (c.1.getD i {}) fn i dst line rhs = some op) :
    row c fn i params line (running w ops) = some (.yield (running w (ops.push op))) := by
  change row c fn i params line (writing w ops none #[] none) = _
  rw [assign_row _ _ _ _ _ _ _ _ _ _ _ _ hd bound eq safe (normal _ (by simp))]
  simp only [dispatch,normal "select " (by simp),normal "load i32" (by simp),
    normal "call i32 @vq_t" (by simp),Bool.false_eq_true,↓reduceIte,read]
  rfl
end VastitasOracle.FlowWires
