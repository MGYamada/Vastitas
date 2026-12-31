import cli.Build
import cli.Checker
import cli.Revision
import cli.Verification

/-! The commands `check` and `build`. Semantic acceptance always comes from the
kernel. -/
namespace Vastitas.CLI

open Vastitas.Host

inductive Program where
  | package (manifest : Path)
  | files (input : Path) (libraries : Array Path)
  deriving BEq

structure Request where
  /-- The kernel's mode, or `native-check`. -/
  mode : String
  program : Program
  dependencies : Array Path := #[]
  output : Option Path := none
  openblas : Option Path := none
  nativeCC : Option Path := none
  expectedRevision : Option Path := none
  verification : Option Verification.Mode := none
  target : Option Target := none
  deriving BEq

/-- Write to the standard output. -/
def say (text : ByteArray) (failure : String) (cancel := true) : IO Unit :=
  context (Files.writeAll 1 text cancel) fun _ => s!"E_OUTPUT: {failure}"

/-- Prove the publication of an emission and print the receipt. `head` and
`tail` are its text around the request. -/
private def verify (c : Checker.Checker) (program : Program) (target : Target) (mode : Verification.Mode)
    (proof : Checker.Response) : IO Unit := do
  let (head,tail) ← Revision.proofInput (proof.fields.get "llvm") proof.revision
  let id := c.identity
  Verification.verify {
    mode, request := c.request, head, tail, triple := target.triple, layout := target.layout
    manifest := if let .package manifest := program then some manifest else none
    paths := if let .files input libraries := program then #[input] ++ libraries else #[]
    oracle := ⟨join id.directory "lean", id.oracleSources, id.kernelFiles, id.kernelSources⟩ }

def run (r : Request) : IO Unit := do
  if let some output := r.output then Files.probe output
  let (compiled,shownInput) ← match r.program with
    | .package manifest => pure (← Frontend.compilePackages manifest r.output, manifest)
    | .files input libraries => pure (← Frontend.compileFlat (#[input] ++ libraries) r.output r.dependencies, input)
  let mut inputs := (compiled.inputs.files.filter (!·.synthetic)).map (·.protected)
  let mut request := compiled.request
  if let some path := r.expectedRevision then
    let (joined,file) ← Revision.attach request path
    request := joined
    inputs := #[file] ++ inputs
    if let some output := r.output then Files.checkOutput output inputs
  let identity ← Embedded.identity
  let (executable,root) ← Kernel.locate (join identity.directory "lean-kernel")
  let checker : Checker.Checker := {
    executable, root, identity, request, inputs := compiled.inputs, observed := compiled.observed
    flat := if let .files .. := r.program then true else false }
  -- `check --native` takes the target of `build` and ends with the checked
  -- module, which it does not print.
  let native := r.mode == "native-check"
  let mode := if native then "llvm-check" else r.mode
  let mut target := r.target
  if native || mode == "llvm-build" then
    unless ← LLVM.available do
      fail s!"E_BUILD: LLVM native generation requires LLVM {LLVM.version} and a compiler built with lake build"
    target := some (← context LLVM.hostTarget fun _ => "E_BUILD: cannot select LLVM target")
  let ask := fun mode => checker.run mode (target.elim #[] fun t => #[t.triple, t.layout])
  let answer ← ask mode
  if mode == "function-revision" then
    return ← say (← Revision.printed answer.revision) "cannot write function revision"
  if r.expectedRevision.isSome && answer.fields.get "function_revision_matched" != .bool true then
    fail "E_PROTOCOL: kernel did not confirm the expected function revision"
  let some selected := target
    | say s!"checked {shown shownInput}\n".toUTF8 "cannot report the check"
  let artifact ← Artifact.checked answer.fields selected r.output.isSome
  artifact.reportOmitted
  if native then
    return ← say s!"checked {shown shownInput} for {selected.triple}\n".toUTF8 "cannot report the check"
  if mode == "llvm-proof-input" then
    if let some prover := r.verification then
      return ← verify checker r.program selected prover answer
    let (head,tail) ← Revision.proofInput (answer.fields.get "llvm") answer.revision
    for part in [head, request, tail] do say part "cannot write LLVM proof input"
    return
  let some output := r.output | do
    say artifact.ir "cannot write LLVM bytes"
    -- A program with macros or IO can have a second module. Two modules are
    -- no single assembly, so the preview prints the module of the entry and
    -- says where the other one is.
    if artifact.callees.isSome then
      IO.eprintln ("note: the program calls functions of ordinary modules, which are in a second LLVM module; " ++
        "`build` compiles it, and the build record holds its text in `llvm.callees`")
  -- No executable is installed unless its LLVM bytes are proved. The proof
  -- input of the same request and target carries the module that `llvm-build`
  -- emitted, with the function revision.
  if let some prover := r.verification then
    let proof ← ask "llvm-proof-input"
    unless proof.fields.get "llvm" == answer.fields.get "llvm" do
      fail "E_PROTOCOL: the proof input does not carry the built LLVM module"
    verify checker r.program selected prover proof
  Build.build artifact output inputs r.nativeCC r.openblas
  -- The program is installed, so a signal no longer interrupts the build.
  say s!"built {shown output}\n".toUTF8 s!"installed {shown output}, cannot report the build" (cancel := false)

end Vastitas.CLI
