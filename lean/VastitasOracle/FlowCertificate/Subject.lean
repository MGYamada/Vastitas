import VastitasOracle.CertificatePackages
import VastitasKernel.LLVM.ExactFlowExecution
import VastitasOracle.FlowLines
import VastitasKernel.PhysicalSources

set_option autoImplicit false

/-! The concrete proof subject for the boxed execution-to-bytes stage. Its
wire, revision, target, complete module and mathematical value are explicit
data. The compiled checker supplies the linked source artifact separately. -/
namespace VastitasOracle.FlowCertificate
open VastitasKernel VastitasKernel.LLVM

/-- The checked scalar observations of a resource entry, identified by
source slot. No caller of the program can provide or change this list. -/
abbrev Transfers := List (Nat × Storage.Literal)

def readCell (xs : Transfers) : MidIR.Evaluation.Cells := fun n => xs.lookup n

structure Subject where
  wire : Lean.Json
  revision : Lean.Json
  sources : PhysicalSources.Layout
  packages : CertificatePackages.Graph
  header : TargetHeader
  code : ExactFlow.Code
  bytes : List UInt8
  /-- The integer that the entry returns. A library has no entry. -/
  value : Option Int
  transfers : Option Transfers

/-- A program without scalar transfers keeps the original evaluation path. -/
def Subject.modelValue (s : Subject) : Option Int :=
  match s.transfers with
  | none => s.code.entryValue
  | some xs => (s.code.evaluateCells (readCell xs)).toOption

/-- The module returns the integer of the subject from its entry, or has no
entry when the subject has no integer. -/
def Subject.Evaluated (s : Subject) : Prop :=
  match s.value with
  | some n => s.modelValue = some n
  | none => s.code.entry = none

/-- A stage certificate never turns an unchecked wire into an accepted program. -/
structure Valid (s : Subject) : Prop where
  input : s.revision.getObjVal? "input" = .ok s.wire
  physical : PhysicalSources.layout s.wire = .ok s.sources
  owners : CertificatePackages.read s.wire = .ok s.packages
  decoded : (ResourceSource.Wire.sourceCandidate s.wire).isOk = true
  target : s.code.header = s.header
  typed : s.code.valid = true
  evaluated : s.Evaluated
  printed : s.code.print = s.bytes

/-- Check the two printed header lines and the remaining text separately,
then recover equality of every octet, including both terminal newlines. -/
theorem printedLines (c : LLVM.ExactFlow.Code) (header : List UInt8) (lines : List LLVM.ExactFlow.Line)
    (h : c.header.print = header) (l : c.bodyLines = lines) : c.print = LLVM.ExactFlow.assemble header lines := by
  unfold LLVM.ExactFlow.Code.print
  rw [h, l]

end VastitasOracle.FlowCertificate
