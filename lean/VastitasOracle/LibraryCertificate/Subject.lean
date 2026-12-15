import VastitasOracle.CertificatePackages
import VastitasKernel.LLVM.ExactLibrary
import VastitasKernel.PhysicalSources

set_option autoImplicit false

/-! The concrete proof subject for a library of one boxed exact function and
no `main`. Its wire, revision, target, module and printed bytes are explicit
data; a library has no integer result. The kernel prints the body lines of the
module and compares them with the lines of the bytes, which is far cheaper
than comparing every octet. The compiled checker supplies the linked source
artifact separately. -/
namespace VastitasOracle.LibraryCertificate
open VastitasKernel VastitasKernel.LLVM

structure Subject where
  wire : Lean.Json
  revision : Lean.Json
  sources : PhysicalSources.Layout
  packages : CertificatePackages.Graph
  header : TargetHeader
  code : ExactLibrary.Code
  bytes : List UInt8

/-- A stage certificate never turns an unchecked wire into an accepted program. -/
structure Valid (s : Subject) : Prop where
  input : s.revision.getObjVal? "input" = .ok s.wire
  physical : PhysicalSources.layout s.wire = .ok s.sources
  owners : CertificatePackages.read s.wire = .ok s.packages
  decoded : (ResourceSource.Wire.sourceCandidate s.wire).isOk = true
  target : s.code.header = s.header
  printed : s.code.print = s.bytes

/-- The lines of the module after its target header, as `Code.print` joins
them. `print_lines` checks that they are the printer's own. -/
def libraryLines (c : ExactLibrary.Code) : List String := Id.run do
  let operations := c.steps.zipIdx c.arity
  let globals := operations.filterMap fun (s,i) => s.literal.map (fun v => ExactLibrary.global v i)
  let declarations := (c.steps.map ExactLibrary.Step.declaration).eraseDups
  let keep := c.result < c.arity && c.resultType != .bool
  let drops := c.releases
  let rc := (if keep then ["retain"] else []) ++ (if drops.isEmpty then [] else ["release"])
  let params := c.params.zipIdx.map fun (k,i) => k.abi ++ " " ++ ExactLibrary.slot i
  let signature := "define " ++ c.resultType.abi ++ " @vq_exact(" ++ String.intercalate ", " params ++ ") {"
  let contract := "; boxed (" ++ String.intercalate ", " (c.params.map ExactLibrary.Kind.name) ++ ") -> " ++
    c.resultType.name
  return [contract] ++ globals ++ declarations ++
    rc.map (fun n => "declare void " ++ ExactLibrary.symbol n ++ "(ptr)") ++
    [signature,"entry:"] ++ operations.map (fun (s,i) => ExactLibrary.call s i) ++
    (if keep then [ExactLibrary.rcCall "retain" c.result] else []) ++
    drops.map (ExactLibrary.rcCall "release") ++
    ["  ret " ++ c.resultType.abi ++ " " ++ ExactLibrary.slot c.result,"}"]

theorem print_lines (c : ExactLibrary.Code) :
    c.print = c.header.print ++ ("\n" ++ String.intercalate "\n" (libraryLines c) ++ "\n").toUTF8.data.toList :=
  rfl

/-- Check the two printed header lines and the remaining lines separately,
then recover equality of every octet, including both terminal newlines. -/
theorem printedLines (c : ExactLibrary.Code) (header : List UInt8) (lines : List String)
    (h : c.header.print = header) (l : libraryLines c = lines) :
    c.print = header ++ ("\n" ++ String.intercalate "\n" lines ++ "\n").toUTF8.data.toList := by
  rw [print_lines, h, l]

end VastitasOracle.LibraryCertificate
