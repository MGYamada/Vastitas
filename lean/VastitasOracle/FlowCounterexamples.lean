import VastitasOracle.FlowReadback
set_option autoImplicit false

namespace VastitasOracle.FlowCounterexamples
open VastitasKernel.LLVM ExactFlow Framing ExactLibrary

def target : TargetHeader := ⟨⟨[65],by decide⟩,⟨[65],by decide⟩⟩
def dormant : Code :=
  {header := target, functions := #[], entry := none, outputs := #[], diagonals := #[[]]}
def named (s : String) : Code :=
  {header := target, functions := #[⟨.unit, #[⟨[], [.unit],.ret 0⟩],some s⟩], entry := none, outputs := #[]}

theorem named_valid (s : String) (h : validName s = true) : (named s).valid = true := by
  change (_ && (true && (validName s && true)) && _ && _ && _ && _) = true
  rw [h]
  rfl

theorem named_lines (s : String) : (named s).bodyLines.map Line.text =
    ["; flow -> Unit", "; public " ++ s, "define i32 @vq_f0() {", "; block ()", "b0:",
      "  %b0v0 = add i32 0, 0", "  ret i32 %b0v0", "}"] := by
  cbv

theorem named_size (s : String) : (named s).print.length = 152 + s.utf8ByteSize := by
  change (target.print ++ body (named s)).length = _
  rw [List.length_append, body, named_lines]
  simp only [utf, Array.length_toList, ByteArray.size_data]
  change target.print.length + String.utf8ByteSize _ = _
  simp only [String.intercalate_cons_cons, String.intercalate_singleton, String.utf8ByteSize_append]
  rw [show target.print.length = 48 by decide +kernel]
  change 48 + (1 + (14 + 1 + (9 + s.utf8ByteSize + 1 + (21 + 1 + (10 + 1 + (3 + 1 +
    (22 + 1 + (15 + 1 + 1))))))) + 1) = _
  omega

def letters (n : Nat) := String.ofList (List.replicate n 'a')

theorem letters_size (n : Nat) : (letters n).utf8ByteSize = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold letters at *
    rw [List.replicate_succ, String.ofList_cons, String.utf8ByteSize_append, ih]
    exact Nat.add_comm 1 n

theorem unbounded (n : Nat) : (named (letters n)).valid = true ∧ n < (named (letters n)).print.length := by
  constructor
  · apply named_valid
    simp [validName,letters,List.all_replicate]
  · rw [named_size,letters_size]
    omega

theorem oversize : (named (letters maxBytes)).valid = true ∧
    parse (named (letters maxBytes)).print = none :=
  ⟨(unbounded _).1,reject_oversize (c := named (letters maxBytes)) (unbounded maxBytes).2⟩

private theorem guardOption (p : Prop) [inst : Decidable p] :
    guard (f := Option) p = (match decide p with | true => some () | false => none) := by
  cases inst <;> rfl
attribute [local cbv_opaque] guard
attribute [local cbv_eval] guardOption
set_option cbv.maxSteps 20000000
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem dormant_loss : dormant.valid = true ∧ dormant.print.length ≤ maxBytes ∧
    readModule dormant.print = some {dormant with diagonals := #[]} ∧
    parse dormant.print ≠ some dormant := by
  have loss : readModule dormant.print = some {dormant with diagonals := #[]} := by cbv
  refine ⟨by decide +kernel, by cbv, loss, fun hp => ?_⟩
  obtain ⟨v,_,size,parts⟩ := (parse_iff_components ..).mp hp
  have same := Option.some.inj (loss.symm.trans (readModule_of_components v size parts))
  have : (#[] : Diagonals) = #[[]] := congrArg Code.diagonals same
  contradiction

def Collision (s : String) : Prop :=
  (named s).valid = true ∧ (named s).print.length ≤ maxBytes ∧
  readModule (named s).print = none ∧ parse (named s).print = none

private theorem collision (s : String) (ok : validName s = true)
    (short : 152 + s.utf8ByteSize ≤ maxBytes) (fails : readModule (named s).print = none) :
    Collision s :=
  ⟨named_valid s ok, by rwa [named_size], fails, by simp [parse,fails]⟩

theorem flow_collision : Collision "; flow -> " :=
  collision _ (by decide) (by decide) (by cbv)

theorem block_collision : Collision "; block (" :=
  collision _ (by decide) (by decide) (by cbv)

theorem main_collision : Collision "define i32 @main() {" :=
  collision _ (by decide) (by decide) (by cbv)

end VastitasOracle.FlowCounterexamples
