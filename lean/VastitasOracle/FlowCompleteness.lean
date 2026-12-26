import VastitasOracle.FlowAssembly
import VastitasOracle.FlowExact
import VastitasOracle.FlowWiresSequence
import VastitasOracle.FlowOriginBoundsOutputs
import VastitasOracle.FlowOriginEmpty
import VastitasOracle.FlowNecessary
import VastitasOracle.FlowDormant

set_option autoImplicit false

/-! ExactFlow's static representation conditions and the completeness theorem.
The proof is in the oracle so the normal compiler never builds the printer
proofs. The imported reader, printer and validator are the executable ones. -/

namespace VastitasKernel.LLVM.ExactFlow
open VastitasOracle ExactLibrary Framing

/-- These four properties refer exclusively to the model and the literal
comment spelling. The independent whole-print limit includes the header. -/
structure Code.Representable (c : Code) : Prop where
  names : FlowOriginMarks.Named c
  outputs : c.outputs.size ≤ 4096
  diagonals : ∀ words ∈ c.diagonals, words.length ≤ 4096
  live : c.effects = false → c.diagonals = #[]

variable {c : Code}

theorem Code.components (v : c.valid = true) (rep : c.Representable)
    (size : c.print.length ≤ maxBytes) : Components c := by
  by_cases empty : c.bodyLines = []
  · exact FlowOriginBounds.empty_components c rep.live v empty
  have pre := FlowData.printed_prelude v rep.outputs (FlowWires.output_indices v) rep.diagonals
    rep.live (FlowMachine.front_split c (FlowOriginMarks.no_lf v))
  refine FlowPieces.of_pieces c empty (FlowOriginMarks.outer (FlowReports.all_placed v) rep.names)
    (FlowOriginMarks.inner (FlowReports.all_placed v) rep.names) pre (FlowEntry.main_entry c v) ?_
  rintro ⟨f,fn⟩ mem
  have hf := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp mem)
  obtain ⟨frame,functions⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨vd,vf⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp functions f hf)
  exact FlowAssembly.section_read c fn f vf vd (FlowOriginBounds.diagonal_count c rep.live size)
    (rep.names f hf) (FlowWires.allOps FlowExact.exact_steps c fn f frame vf vd)

/-- The printer is a section of the actual reader under model-side conditions.
No parsing, publication or local decoder success is a hypothesis. -/
theorem readModule_print (v : c.valid = true) (rep : c.Representable)
    (size : c.print.length ≤ maxBytes) : readModule c.print = some c :=
  readModule_of_components v size (Code.components v rep size)

theorem parse_print (v : c.valid = true) (rep : c.Representable)
    (size : c.print.length ≤ maxBytes) : parse c.print = some c := by
  unfold parse
  rw [readModule_print v rep size]
  exact ite_eq_left ⟨v,rfl⟩

theorem representable_of_parse {bytes : List UInt8} (h : parse bytes = some c) : c.Representable := by
  obtain ⟨v,_,_,parts⟩ := (parse_iff_components ..).mp h
  have names := FlowOriginMarks.necessary parts
  exact ⟨names,parts.outputs_bound,FlowData.parsed_diagonal_bound h,FlowDormant.necessary v parts names⟩

/-- Both directions apply to arbitrary candidate bytes and arbitrary models,
including empty libraries. -/
theorem parse_iff (bytes : List UInt8) (c : Code) :
    parse bytes = some c ↔
      c.valid = true ∧ bytes = c.print ∧ c.print.length ≤ maxBytes ∧ c.Representable := by
  constructor
  · intro h
    obtain ⟨v,eq⟩ := parse_sound h
    exact ⟨v,eq,((parse_iff_components ..).mp h).2.2.1,representable_of_parse h⟩
  · rintro ⟨v,rfl,size,rep⟩
    exact parse_print v rep size

theorem readModule_print_iff (v : c.valid = true) :
    readModule c.print = some c ↔ c.print.length ≤ maxBytes ∧ c.Representable := by
  constructor
  · intro h
    have p : parse c.print = some c := by unfold parse; rw [h]; exact ite_eq_left ⟨v,rfl⟩
    exact ⟨readModule_size h,representable_of_parse p⟩
  · rintro ⟨size,rep⟩
    exact readModule_print v rep size

end VastitasKernel.LLVM.ExactFlow

namespace VastitasOracle.FlowCompleteness
open VastitasKernel LLVM ExactFlow ExactLibrary Framing ResourceSource

/-- The statement pin records the complete list of additional obligations.
Two separators are byte searches, the third and LF are character searches. -/
theorem parse_iff (bytes : List UInt8) (c : Code) :
    parse bytes = some c ↔ c.valid = true ∧ bytes = c.print ∧
      c.print.length ≤ maxBytes ∧ c.outputs.size ≤ 4096 ∧
      (∀ words ∈ c.diagonals, words.length ≤ 4096) ∧
      (c.effects = false → c.diagonals = #[]) ∧
      ∀ f ∈ c.functions.toList, ∀ s, f.exported = some s →
        (¬ mainMark <:+: utf ("; public " ++ s)) ∧
        (¬ flowMark <:+: utf ("; public " ++ s)) ∧
        (¬ "; block (".toList <:+: ("; public " ++ s).toList) ∧
        '\n' ∉ ("; public " ++ s).toList := by
  rw [ExactFlow.parse_iff]
  constructor
  · rintro ⟨v,e,h,r⟩
    exact ⟨v,e,h,r.outputs,r.diagonals,r.live,r.names⟩
  · rintro ⟨v,e,h,o,d,l,n⟩
    exact ⟨v,e,h,n,o,d,l⟩

theorem readModule_print (c : Code) (v : c.valid = true) (rep : c.Representable)
    (size : c.print.length ≤ maxBytes) : readModule c.print = some c :=
  ExactFlow.readModule_print v rep size

theorem parse_print (c : Code) (v : c.valid = true) (rep : c.Representable)
    (size : c.print.length ≤ maxBytes) : parse c.print = some c :=
  ExactFlow.parse_print v rep size

variable {json : Lean.Json} {main : Bool} {header : TargetHeader} {req : Wire.CheckedInput json main}

/-- Proven from the linked request and lowering, before checkedText runs. -/
theorem artifact (a : Artifact req header) : a.model.valid = true ∧ a.model.Representable :=
  ⟨(FlowPublication.before_read a).1, FlowOriginMarks.artifact_names a,
    Nat.le_of_lt (FlowOriginBounds.artifact_output_limit a),
    FlowOriginBounds.artifact_diagonal_limit a, FlowPublication.no_dormant a⟩

theorem reader_iff (a : Artifact req header) :
    readModule a.model.print = some a.model ↔ a.model.print.length ≤ maxBytes := by
  obtain ⟨v,r⟩ := artifact a
  exact ⟨readModule_size,readModule_print _ v r⟩

theorem artifact_parse_iff (a : Artifact req header) (bytes : List UInt8) :
    parse bytes = some a.model ↔ bytes = a.model.print ∧ a.model.print.length ≤ maxBytes := by
  obtain ⟨v,r⟩ := artifact a
  rw [ExactFlow.parse_iff]
  exact ⟨fun h => ⟨h.2.1,h.2.2.1⟩, fun h => ⟨v,h.1,h.2,r⟩⟩

theorem published (o : Emission.Output json header) :
    let c := FlowPublication.model o
    c.valid = true ∧ c.Representable ∧ c.print.length ≤ maxBytes ∧
    utf o.text = c.print ∧ readModule c.print = some c := by
  have h := FlowPublication.published o
  have r : (FlowPublication.model o).Representable := by
    cases o with
    | program a _ _ | library a _ _ => exact (artifact a.toArtifact).2
  exact ⟨h.1,r,h.2.2.1,h.2.1,readModule_print _ h.1 r h.2.2.1⟩

theorem program_iff {r : Wire.CheckedInput json true} {requireExecutable : Bool}
    (accepted : Wire.check json true = .ok r) (declared : Emission.declaresEntry r.input = true)
    (a : Program r header) (compiled : compile r header = some a) :
    (∃ o, Emission.check json header requireExecutable = .ok o ∧ FlowPublication.model o = a.model ∧
      utf o.text = a.model.print) ↔ a.model.print.length ≤ maxBytes := by
  constructor
  · rintro ⟨o,_,eq,_⟩
    rw [← eq]
    exact (published o).2.2.1
  · intro size
    obtain ⟨s,hs⟩ := FlowPublication.print_text a.model
    have p := (artifact_parse_iff a.toArtifact (utf s)).mpr ⟨hs,size⟩
    exact ⟨_,Emission.check_program accepted declared a compiled s p,rfl,hs⟩

theorem library_iff {r : Wire.CheckedInput json false}
    (accepted : Wire.check json false = .ok r) (declared : Emission.declaresEntry r.input = false)
    (a : Library r header) (compiled : library r header = some a) :
    (∃ o, Emission.check json header false = .ok o ∧ FlowPublication.model o = a.model ∧
      utf o.text = a.model.print) ↔ a.model.print.length ≤ maxBytes := by
  constructor
  · rintro ⟨o,_,eq,_⟩
    rw [← eq]
    exact (published o).2.2.1
  · intro size
    obtain ⟨s,hs⟩ := FlowPublication.print_text a.model
    have p := (artifact_parse_iff a.toArtifact (utf s)).mpr ⟨hs,size⟩
    exact ⟨_,Emission.check_library accepted declared a compiled s p,rfl,hs⟩

end VastitasOracle.FlowCompleteness
