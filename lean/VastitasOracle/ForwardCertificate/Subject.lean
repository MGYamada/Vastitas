import VastitasOracle.CertificatePackages
import VastitasKernel.LLVM.ForwardCall
import VastitasKernel.PhysicalSources

set_option autoImplicit false

/-! The concrete proof subject for a library without `main` whose caller
forwards its argument to a unary table lookup. Its wire, revision, target,
module and printed bytes are explicit data; a library has no integer result.
The kernel prints the module, so the field of `Valid` about the module is
decided by evaluation. The compiled checker supplies the linked source
artifact separately. -/
namespace VastitasOracle.ForwardCertificate
open VastitasKernel VastitasKernel.LLVM

structure Subject where
  wire : Lean.Json
  revision : Lean.Json
  sources : PhysicalSources.Layout
  packages : CertificatePackages.Graph
  header : TargetHeader
  code : ForwardCall.Module
  bytes : List UInt8

/-- A stage certificate never turns an unchecked wire into an accepted program. -/
structure Valid (s : Subject) : Prop where
  input : s.revision.getObjVal? "input" = .ok s.wire
  physical : PhysicalSources.layout s.wire = .ok s.sources
  owners : CertificatePackages.read s.wire = .ok s.packages
  decoded : (ResourceSource.Wire.sourceCandidate s.wire).isOk = true
  target : s.code.lookup.header = s.header
  printed : ForwardCall.print s.code = s.bytes

end VastitasOracle.ForwardCertificate
