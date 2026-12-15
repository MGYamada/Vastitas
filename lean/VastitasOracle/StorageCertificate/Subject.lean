import VastitasOracle.CertificatePackages
import VastitasKernel.LLVM.StorageModule
import VastitasKernel.LLVM.ExitMain
import VastitasKernel.PhysicalSources

set_option autoImplicit false

/-! The concrete proof subject for a storage LLVM program. Its wire, revision,
target, complete module, printed bytes and integer result are explicit data.
The kernel checks the step graph and the printed module, so each field of
`Valid` about the module is decided by evaluation. The hosted storage runtime
executes the calls; the certificate binds the module that makes them. -/
namespace VastitasOracle.StorageCertificate
open VastitasKernel VastitasKernel.LLVM VastitasKernel.MidIR.StorageEffects

structure Subject where
  wire : Lean.Json
  revision : Lean.Json
  sources : PhysicalSources.Layout
  packages : CertificatePackages.Graph
  header : TargetHeader
  code : StorageModule.Code
  bytes : List UInt8
  value : Int

/-- A stage certificate never turns an unchecked wire into an accepted program.
The exit status of the module determines the value only modulo 256; the
publication binds the full integer. -/
structure Valid (s : Subject) : Prop where
  input : s.revision.getObjVal? "input" = .ok s.wire
  physical : PhysicalSources.layout s.wire = .ok s.sources
  owners : CertificatePackages.read s.wire = .ok s.packages
  decoded : (ResourceSource.Wire.sourceCandidate s.wire).isOk = true
  target : s.code.header = s.header
  graph : validGraph s.code.steps = true
  status : s.code.status = ExitMain.statusOf s.value
  printed : s.code.print = s.bytes

/-- Check the two printed header lines and the remaining text separately,
then recover equality of every octet, including both terminal newlines. -/
theorem printedLines (c : StorageModule.Code) (header : List UInt8) (lines : List String)
    (h : c.header.print = header) (l : c.bodyLines = lines) :
    c.print = header ++ ("\n" ++ String.intercalate "\n" lines ++ "\n").toUTF8.data.toList := by
  unfold StorageModule.Code.print StorageModule.Code.bodyText
  rw [h, l]

/-- The body lines of a module with steps whose prelude, steps and exits print
as `prelude`, `body` and `closing` in other declarations. -/
theorem bodyLines_of_parts {c : StorageModule.Code} {ops : List Op} {pool : DiagonalConstant.Pool}
    {prelude body closing : List String} (steps : c.steps = ops) (nonempty : ops.isEmpty = false)
    (constants : c.constants = pool) (first : c.preludeLines pool = prelude)
    (printed : StorageModule.stepLines pool 0 ops = body) (last : c.closingLines = closing) :
    c.bodyLines = prelude ++ body ++ closing := by
  unfold StorageModule.Code.bodyLines
  rw [constants, first, steps, printed, last, nonempty]
  rfl

/-- Steps printed in two separate declarations print their concatenation. -/
theorem lines_append {pool : DiagonalConstant.Pool} {xs ys : List Op} {start next : Nat}
    {firstLines restLines : List String}
    (first : StorageModule.stepLines pool start xs = firstLines) (count : start + xs.length = next)
    (rest : StorageModule.stepLines pool next ys = restLines) :
    StorageModule.stepLines pool start (xs ++ ys) = firstLines ++ restLines := by
  rw [StorageModule.stepLines_append, first, count, rest]

end VastitasOracle.StorageCertificate
