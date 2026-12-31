import cli.Json
import cli.Runtime
import cli.Platform

/-! The checked LLVM module in an answer of the kernel. A build consumes
nothing else of the answer. -/
namespace Vastitas.Host

/-- The parts of the runtime whose symbols the checked module calls. -/
structure Runtime where
  /-- Lean's boxed integers, and the printer and the primitives over them. -/
  exact : Bool
  output : Bool
  stdio : Bool
  primitive : Bool
  /-- Checked storage calls, and the generated GEMM calls over them. With boxed
  integers, a call can take an extent that the run computed. -/
  storage : Bool
  gemm : Bool

def Runtime.parts (r : Runtime) : Vastitas.Runtime.Parts :=
  ⟨r.exact, r.storage, r.output, r.primitive, r.gemm, false, r.stdio⟩

/-- Read the names that the checker publishes. An unknown name, a repeated name
or a part without the part under it is an incompatible answer. -/
private def Runtime.read (names : Json) : Option Runtime := do
  let .arr names := names | none
  let names ← names.mapM Json.str?
  guard <| names.all ["exact", "output", "stdio", "primitive", "storage", "gemm"].contains
  let has := fun name => names.contains name
  let r : Runtime := ⟨has "exact", has "output", has "stdio", has "primitive", has "storage", has "gemm"⟩
  guard <| [r.exact, r.output, r.stdio, r.primitive, r.storage, r.gemm].count true == names.size
  guard <| (r.exact || !(r.output || r.stdio || r.primitive)) && (r.storage || !r.gemm) &&
    (!r.stdio || !(r.output || r.storage))
  return r

structure Target where
  triple : String
  layout : String
  deriving BEq

structure Artifact where
  kind : String
  target : Target
  /-- The text of the module, in ASCII. -/
  ir : ByteArray
  /-- The module of the functions of ordinary modules that a program with
  macros or IO calls, in ASCII. The program module declares these functions. -/
  callees : Option ByteArray := none
  runtime : Runtime
  /-- The public functions of a library that have no symbol. -/
  omitted : Array String
  /-- Checked families omitted from a program and the dense Core symbol map. -/
  unreachable : Array String
  originals : Array Nat

private def Artifact.read (answer : Json) (target : Target) (executable : Bool) : Option Artifact := do
  let module := answer.get "llvm"
  let kind ← (module.get "kind").str?
  guard <| kind == "program" || (kind == "library" && !executable)
  let runtime ← Runtime.read (module.get "runtime")
  let .arr omitted := module.get "omitted" | none
  let omitted ← omitted.mapM Json.str?
  guard <| omitted.isEmpty || (kind == "library" && !omitted.contains "")
  let .arr absent := module.get "unreachable" | none
  let unreachable ← absent.mapM Json.str?
  guard <| unreachable.isEmpty || (kind == "program" && !unreachable.contains "")
  let .arr ids := module.get "originals" | none
  let originals ← ids.mapM fun id => match id with | .nat n => some n | _ => none
  for flag in ["loops", "stops", "external_cells"] do
    let .bool _ := module.get flag | none
  let expected : List (String × Json) := [("triple", .str target.triple), ("layout", .str target.layout),
    ("verification_endpoint", .str "modeled-llvm-bytes"), ("verifier", .str "compiled-lean-checker"),
    ("official_kernel_checked", .bool false), ("native_generated", .bool false)]
  guard <| expected.all fun (key,value) => module.get? key == some value
  guard <| ["lean_source", "storage_runtime", "numerical_runtime"].all (answer.get? · |>.isNone)
  -- Only a program with macros or IO has a second module, and only such a
  -- program links the stream runtime with the runtime of the primitives.
  let callees ← match module.get? "callees" with
    | none => pure none
    | some (.str text) => if kind == "program" && runtime.stdio then pure (some text.toUTF8) else none
    | some _ => none
  guard <| !(runtime.stdio && runtime.primitive) || callees.isSome
  let ir := ((module.get "ir").str?.getD "").toUTF8
  return { kind, target, ir, callees, runtime, omitted, unreachable, originals }

/-- The module of an answer for this target. An executable is made from a
program only. -/
def Artifact.checked (answer : Json) (target : Target) (executable : Bool) : IO Artifact := do
  let some artifact := Artifact.read answer target executable
    | fail "E_PROTOCOL: incompatible LLVM checker response"
  for text in #[artifact.ir] ++ artifact.callees.toArray do
    if text.isEmpty || text.foldl (fun bad b => bad || b == 0 || b ≥ 128) false then
      fail "E_PROTOCOL: missing or invalid complete LLVM text"
  return artifact

/-- Report each public function of a library that has no symbol. -/
def Artifact.reportOmitted (a : Artifact) : IO Unit :=
  for name in a.omitted do
    IO.eprintln s!"note: the library has no symbol for the public function `{name}`: it takes static arguments, and each call selects an instance"

end Vastitas.Host
