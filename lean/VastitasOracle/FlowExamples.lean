import VastitasOracle.FlowCompleteness
import VastitasOracle.FlowCounterexamples

set_option autoImplicit false
namespace VastitasOracle.FlowExamples
open VastitasKernel.LLVM ExactFlow Framing FlowPieces ExactLibrary

def libraryCode (h : TargetHeader) : Code :=
  { header := h, functions := #[⟨.unit, #[⟨[], [.unit],.ret 0⟩],some "u"⟩],
    entry := none, outputs := #[] }

def programCode (h : TargetHeader) : Code :=
  { header := h, functions := #[⟨.status, #[⟨[], [.status (-1)],.ret 0⟩],none⟩],
    entry := some 0, outputs := #[] }

private theorem guardOption (p : Prop) [inst : Decidable p] :
    guard (f := Option) p = (match decide p with | true => some () | false => none) := by
  cases inst <;> rfl
attribute [local cbv_opaque] guard
attribute [local cbv_eval] guardOption
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 10000000

theorem library_print (h : TargetHeader) : parse (libraryCode h).print = some (libraryCode h) := by
  refine parse_print (by rfl) ⟨?_,by exact (by decide : 0 ≤ 4096),?_,fun _ => rfl⟩ ?_
  · intro f hf s name
    simp [libraryCode] at hf
    subst f
    cases name
    exact FlowOriginMarks.identifier_spelling (by decide +kernel)
  · simp [libraryCode]
  change (h.print ++ body (libraryCode h)).length ≤ maxBytes
  have len : (body (libraryCode h)).length = 105 := by cbv
  rw [List.length_append,len]
  exact Nat.le_trans (Nat.add_le_add_right h.print_length_le _) (by decide)

theorem program_print (h : TargetHeader) : parse (programCode h).print = some (programCode h) := by
  refine parse_print (by rfl) ⟨?_,by exact (by decide : 0 ≤ 4096),?_,fun _ => rfl⟩ ?_
  · simp [FlowOriginMarks.Named,programCode]
  · simp [programCode]
  change (h.print ++ body (programCode h)).length ≤ maxBytes
  have len : (body (programCode h)).length ≤ 256 := by cbv
  rw [List.length_append]
  exact Nat.le_trans (Nat.add_le_add h.print_length_le len) (by decide)

open FlowCounterexamples

/-- The byte limit is inclusive. Its two sides can be tested symbolically
without constructing a 16 MiB term in the kernel. -/
theorem length_boundary (n : Nat) (positive : 0 < n) :
    let c := named (letters n)
    c.valid = true ∧ c.Representable ∧
      (readModule c.print = some c ↔ 152 + n ≤ maxBytes) ∧
      (parse c.print = some c ↔ 152 + n ≤ maxBytes) := by
  have ident : VastitasKernel.Checker.Internal.validName (letters n) = true := by
    cases n with
    | zero => contradiction
    | succ n =>
      simp [VastitasKernel.Checker.Internal.validName,letters,List.replicate_succ,List.all_replicate,
        Char.isAlpha,Char.isAlphanum,Char.isLower,Char.isUpper]
  have rep : (named (letters n)).Representable := by
    refine ⟨?_,(by decide : 0 ≤ 4096),by simp [named],fun _ => rfl⟩
    intro f hf s eq
    simp [named] at hf
    subst f
    cases eq
    exact FlowOriginMarks.identifier_spelling ident
  have v := (unbounded n).1
  refine ⟨v,rep,?_,?_⟩
  · rw [readModule_print_iff v,named_size,letters_size]
    exact and_iff_left rep
  · rw [parse_iff,named_size,letters_size]
    exact ⟨fun h => h.2.2.1,fun h => ⟨v,rfl,h,rep⟩⟩

end VastitasOracle.FlowExamples
