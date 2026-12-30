import cli.Runtime.Gemm
import cli.Runtime.Streams
import cli.Runtime.Conversion
import cli.Runtime.Primitive

/-! The separate runtime object of a native program. Select only the
components requested by the checked module. The OpenBLAS archive is a separate link input. -/
namespace Vastitas.Runtime
open IR

structure Parts where
  exact : Bool := false
  storage : Bool := false
  output : Bool := false
  primitive : Bool := false
  gemm : Bool := false
  scalar : Bool := false
  stdio : Bool := false
  deriving Inhabited

def Parts.names (p : Parts) : List String :=
  [(p.exact,"exact"),(p.exact && p.storage,"extent"),(p.output,"output"),
    (p.primitive,"primitive"),(p.storage,"storage"),(p.gemm,"gemm"),
    (p.scalar,"scalar"),(p.stdio,"stdio")].filterMap fun (use,name) => if use then some name else none

def Parts.definitions (p : Parts) : List Function :=
  (if p.exact then Exact.functions p.storage ++ Conversion.functions else []) ++
  (if p.stdio then Streams.functions else []) ++
  (if p.output then Output.functions else []) ++
  (if p.primitive then Primitive.functions else []) ++
  (if p.storage then Storage.functions else []) ++
  (if p.gemm then Gemm.functions else []) ++
  (if p.scalar then Scalar.functions else [])

def Parts.imports (p : Parts) (host : Host) : List Sig :=
  libc ++ (if p.exact then Exact.imports ++ Conversion.imports else []) ++
  (if p.stdio then Streams.imports host else []) ++
  (if p.output then Output.imports host else []) ++
  (if p.primitive then Primitive.imports else []) ++
  (if p.storage then Storage.imports host else []) ++
  (if p.gemm then OpenBLAS.imports else [])

def hostOf (triple : String) : Except String Host := do
  if triple.startsWith "x86_64-" && triple.contains "-linux" then return .linux
  if triple.startsWith "arm64-apple-" || triple.startsWith "aarch64-apple-" then return .darwin
  throw s!"no runtime ABI for {triple}"

def Parts.compile (parts : Parts) (triple layout : String) : Except String ByteArray := do
  let host ← hostOf triple
  let valid := fun (s : String) => !s.isEmpty &&
    s.toList.all (fun c => c.isAlphanum || "_:+.-".toList.contains c)
  unless valid triple && valid layout && layout.startsWith "e-" do throw "invalid runtime target"
  unless (!parts.gemm || parts.storage) &&
      (!parts.stdio || (parts.exact && !parts.output && !parts.storage && !parts.primitive)) &&
      (parts.exact || ((parts.storage || parts.scalar) && !parts.output && !parts.primitive)) do
    throw "invalid runtime parts"
  let header := s!"target datalayout = \"{layout}\"\ntarget triple = \"{triple}\"\n"
  let ir ← emit host (parts.imports host) parts.definitions header
  return ir.toUTF8

end Vastitas.Runtime
