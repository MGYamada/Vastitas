import cli.Runtime.Storage
import cli.Runtime.Output
import cli.Runtime.Conversion
import cli.Runtime.Primitive

/-! The separate runtime object of a native program. Select only the
components requested by the checked module. The host's stdio and the
optional GEMM adapter are separate link inputs. -/
namespace Vastitas.Runtime
open IR

structure Parts where
  exact : Bool := false
  storage : Bool := false
  output : Bool := false
  primitive : Bool := false
  deriving Inhabited

def Parts.names (p : Parts) : List String :=
  [(p.exact,"exact"),(p.exact && p.storage,"extent"),(p.output,"output"),
    (p.primitive,"primitive"),(p.storage,"storage")].filterMap fun (use,name) => if use then some name else none

def Parts.definitions (p : Parts) : List Function :=
  (if p.exact then Exact.functions p.storage ++ Conversion.functions else []) ++
  (if p.output then Output.functions else []) ++
  (if p.primitive then Primitive.functions else []) ++
  (if p.storage then Storage.functions else [])

def Parts.imports (p : Parts) (host : Host) : List Sig :=
  libc ++ (if p.exact then Exact.imports ++ Conversion.imports else []) ++
  (if p.output then Output.imports host else []) ++
  (if p.primitive then Primitive.imports else []) ++
  (if p.storage then Storage.imports host else [])

def hostOf (triple : String) : Except String Host := do
  if triple.startsWith "x86_64-" && triple.contains "-linux" then return .linux
  if triple.startsWith "arm64-apple-" || triple.startsWith "aarch64-apple-" then return .darwin
  throw s!"no runtime ABI for {triple}"

def Parts.compile (parts : Parts) (triple layout : String) : Except String ByteArray := do
  let host ← hostOf triple
  let valid := fun (s : String) => !s.isEmpty &&
    s.toList.all (fun c => c.isAlphanum || "_:+.-".toList.contains c)
  unless valid triple && valid layout && layout.startsWith "e-" do throw "invalid runtime target"
  unless parts.exact || (parts.storage && !parts.output && !parts.primitive) do throw "invalid runtime parts"
  let header := s!"target datalayout = \"{layout}\"\ntarget triple = \"{triple}\"\n"
  let ir ← emit host (parts.imports host) parts.definitions header
  return ir.toUTF8

end Vastitas.Runtime
