import cli.Artifact
import cli.Checker
import cli.Driver
import cli.Verification
import cli.VDTSTemplate

/-! VDTS proof experiment. Reparse the projection with the ordinary
frontend. The Lean checker rechecks its wire request and matches the returned
executable Core against the theorem's exact syntactic premise. -/
namespace Vastitas.VDTS
open Frontend Frontend.Parser

private structure Goal where
  name : String
  pre : String
  post : String
  sign : String
  n : Nat
  start : Nat
  body : Span

private def number (e : Expr) : Parser Nat := do
  if let .integer digits := e.kind then
    if digits.length ≤ 32 then
      if let some n := digits.toNat? then return n
  throw ⟨"E_TYPE", "expected a decimal Int literal (up to 32 digits)", e.span⟩

private def operand (x : String) (post : Bool) (e : Expr) : Parser String := do
  if let .variable v := e.kind then
    if v == x then return "x"
    if post && v == "result" then return "result"
    throw ⟨"E_NAME", "only the parameter and (in ensures) result are in scope", e.span⟩
  return s!"({← number e} : Int)"

private partial def predicate (x : String) (post : Bool) (e : Expr) : Parser String := do
  match e.kind with
  | .boolean b => return if b then "True" else "False"
  | .binary "&&" a b => return s!"({← predicate x post a} ∧ {← predicate x post b})"
  | .binary op a b =>
    let op ← match op with
      | "<" => pure "<"
      | "<=" => pure "≤"
      | ">" => pure ">"
      | ">=" => pure "≥"
      | "==" => pure "="
      | _ => throw ⟨"E_TYPE", "expected an Int comparison", e.span⟩
    return s!"({← operand x post a} {op} {← operand x post b})"
  | _ => throw ⟨"E_TYPE", "expected a Bool predicate", e.span⟩

private def clause (x : String) (post : Bool) : Parser String := do
  discard (expect "{")
  let p ← predicate x post (← expressionFragment)
  discard (expect "}")
  return p

private def goal : Parser Goal := do
  discard (expect "fn")
  let name ← bindingName
  discard (expect "(")
  let param ← bindingName
  let x := param.value
  if x == "result" || name.value == x || name.value == "main" then
    throw ⟨"E_NAME", "expected a unary helper with a fresh parameter", param.span⟩
  for t in [":", "Int", ")", "->", "Int"] do discard (expect t)
  let start := (← previous).stop
  let pre ← if ← consume "requires" then clause x false else pure "True"
  discard (expect "ensures")
  let post ← clause x true
  let b ← block
  let bad : Diagnostic := ⟨"E_UNSUPPORTED", "expected parameter + literal or parameter - literal", b.span⟩
  unless b.statements.isEmpty do throw bad
  let .binary sign left right := b.result.kind | throw bad
  let .variable v := left.kind | throw bad
  unless v == x && (sign == "+" || sign == "-") do throw bad
  let n ← number right
  discard (expect "by")
  discard (expect "grind")
  unless (← peek).kind == .eof do throw ⟨"E_PARSE", "only by grind is supported", (← peek).span⟩
  return ⟨name.value, pre, post, sign, n, start, b.span⟩

private def project (inputs : Inputs) (g : Goal) : IO Compiled := do
  let file := inputs.files[0]!
  let bytes := file.text.toUTF8
  let raw := bytes.extract 0 g.start ++ " ".toUTF8 ++ bytes.extract g.body.start g.body.stop
  let some text := String.fromUTF8? raw | Host.fail "E_INPUT: invalid projection"
  let entry := { file with text, path := "vdts.vast".toUTF8 }
  Frontend.compileFlatInputs { files := #[entry], bytes := raw.size } (allowSurface := false)

private def generate (g : Goal) (request source : ByteArray) (kernelSources : String) : String :=
  let op := if g.sign == "+" then "add" else "sub"
  let substitutions := [("@commit@", Host.Toolchain.commit), ("@release@", Host.Toolchain.release),
    ("@op@", op), ("@sign@", g.sign), ("@n@", toString g.n), ("@name@", reprStr g.name),
    ("@pre@", g.pre), ("@post@", g.post)]
  let program := substitutions.foldl (fun (code : String) pair => code.replace pair.1 pair.2) template
  -- Insert the wire last. Source comments can contain template markers.
  "-- source SHA256 " ++ Host.Sha256.digest source ++ "\n-- kernel sources " ++ kernelSources ++
    "\n" ++ program.replace "@request@" (reprStr (Host.lossy request))

def acceptedReport (report : String) : Bool :=
  match report.trimAsciiEnd.toString.splitOn "\n" with
  | [axioms, "VDTS_CORE_OK"] => Host.Verification.axiomsFor "VDTS.certified" axioms
  | _ => false

private def compileLibrary (checker : Host.Checker.Checker) (target : Host.Target) (program : String) :
    IO (String × Host.Path × ByteArray) := do
  let answer ← checker.run "llvm-check" #[target.triple, target.layout]
  let artifact ← Host.Artifact.checked answer.fields target false
  unless artifact.kind == "library" && artifact.omitted.isEmpty do
    Host.fail "E_UNSUPPORTED: VDTS needs a library with its function exported"
  let id := checker.identity
  let oracle ← Host.Verification.locatedOracle
    ⟨Host.join id.directory "lean", id.oracleSources, id.kernelFiles, id.kernelSources⟩
  let proof := (((llvmTemplate.replace "@oracle@" id.oracleSources).replace "@triple@"
    (reprStr target.triple)).replace "@layout@" (reprStr target.layout)).replace "@ir@"
      (reprStr (Host.lossy artifact.ir))
  let modules := oracle.library ++ ":".toUTF8 ++ oracle.kernel
  return ("import VastitasOracle.Capture\n" ++ program ++ proof, modules, artifact.ir)

def acceptedLLVMReport (report : String) : Bool :=
  match report.trimAsciiEnd.toString.splitOn "\n" with
  | [core, "VDTS_CORE_OK", llvm, "VDTS_LLVM_OK"] =>
    Host.Verification.axiomsFor "VDTS.certified" core &&
    Host.Verification.axiomsFor "VDTS.llvmCertified" llvm
  | _ => false

def run (path : Host.Path) (replay : Option Host.Path) (target : Option Host.Target := none)
    (emitProof := false) : IO Unit := do
  let inputs ← Inputs.add {} none path (← Inputs.canonical path)
  if inputs.bytes > 4096 then Host.fail "E_LIMIT: VDTS input exceeds 4096 bytes"
  let src := inputs.files[0]!.toSource
  let g ← inputs.accept (whole limits src false goal)
  let compiled ← project inputs g
  let id ← Host.Embedded.identity
  let program := generate g compiled.request src.text.toUTF8 id.kernelSources
  if let some file := replay then
    let saved ← Inputs.add {} none file (← Inputs.canonical file)
    unless saved.files[0]!.text == program do Host.fail "E_REPLAY: proof differs from regenerated proof"
  -- Require the same acceptance envelope as check, including protocol and build identity.
  let root := Host.join id.directory "lean-kernel"
  let (executable, kernelRoot) ← Host.Kernel.locate root
  let checker : Host.Checker.Checker := {
    executable, root := kernelRoot, identity := id, request := compiled.request,
    inputs := compiled.inputs, flat := true, observed := compiled.observed }
  discard (checker.run "check")
  -- Lean imports from the checkout even when the public executable is overridden.
  let digest ← (Host.Verification.sourceDigest root id.kernelFiles).toBaseIO
  unless digest.toOption == some id.kernelSources do
    Host.fail "E_BACKEND: VDTS kernel sources differ from the compiler build"
  let (checkedProgram, modules, output) ← match target with
    | none => pure (program, Host.join root ".lake/build/lib/lean", program.toUTF8)
    | some t => compileLibrary checker t program
  let env := #["LEAN_PATH=".toUTF8 ++ modules, "LEAN_NUM_THREADS=1".toUTF8]
  let args := #["lean", "-M", toString Host.Verification.memoryMiB, "-DwarningAsError=true", "--stdin"].map String.toUTF8
  let .ok out ← (Host.Process.capture args (.complete 65536) env root checkedProgram.toUTF8 (some 30000)).toBaseIO
    | Host.fail "E_UNPROVED: Lean unavailable or exceeded resource limit"
  let report := Host.lossy out.stdout
  let confirmed := if target.isSome then acceptedLLVMReport report else acceptedReport report
  unless out.status == 0 && confirmed do
    Host.fail s!"E_UNPROVED: Lean did not confirm the proof\n{report}{Host.lossy out.stderr}"
  if replay.isNone then
    CLI.say (if emitProof then checkedProgram.toUTF8 else output) "cannot write the VDTS output"
  IO.eprintln (if target.isSome then "VDTS accepted (Core and modeled LLVM IR, by grind)"
    else "VDTS accepted (Core, by grind)")

end Vastitas.VDTS
