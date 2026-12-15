import VastitasOracle.CertificatePackages
import VastitasKernel.LLVM.ExitMain
import VastitasKernel.PhysicalSources

set_option autoImplicit false

/-! The concrete proof subject for an entry whose LLVM module returns one
constant exit status. Its wire, revision, target, module, printed bytes and
mathematical value are explicit data. The kernel compares the status with the
value and prints the module, so each field of `Valid` about the module is
decided by evaluation. The compiled checker supplies the linked source
artifact separately. -/
namespace VastitasOracle.EntryCertificate
open VastitasKernel VastitasKernel.LLVM

structure Subject where
  wire : Lean.Json
  revision : Lean.Json
  sources : PhysicalSources.Layout
  packages : CertificatePackages.Graph
  header : TargetHeader
  code : ExitMain.Module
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
  evaluated : s.code.status = ExitMain.statusOf s.value
  printed : ExitMain.print s.code = s.bytes

end VastitasOracle.EntryCertificate
