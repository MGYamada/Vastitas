import cli.Frontend
import cli.Verification.Coverage
import cli.Verification.Modules
import cli.Verification.Oracle
import cli.Verification.Replay

/-! The stages of `--mode=fast` and `--mode=official` (#282). A mode proves the
protocol-10 input, the function revision, the checked model, its result and
every LLVM byte of one program. Fast replays the sealed proof with the
toolchain's `nanoda_bin`, Official with its `leanchecker`. A program outside the
certified fragment is an error, and no mode falls back to the other. The
verifier under `experiments/compiler_validation` is the reference. -/
namespace Vastitas.Host.Verification

/-- One verification, with the paths as the user gave them. -/
structure Invocation where
  mode : Mode
  /-- The manifest of a package program. -/
  manifest : Option Path
  /-- The input file and its libraries, without a manifest. -/
  paths : Array Path
  /-- The request of the program that these files gave. -/
  request : ByteArray
  /-- The publication of its LLVM module, before and after that request. -/
  head : ByteArray
  tail : ByteArray
  triple : String
  layout : String
  oracle : Expected

/-- The Lean memory limit (`-M`) of each capture or elaboration worker. The
Linux qualification jobs run the reference verifier with the same limit; a
source package module exceeds 1536 MiB there. -/
def memoryMiB := 6144

/-- The files that one worker traces, and their bytes in all. A larger file has
a worker of its own. The command names each file relative to the proof
directory, so its length stays bounded. -/
def tracesPerWorker := 1024
def traceBytesPerWorker := 1024 * 1024

/-- Groups the traced files, given by their sizes, for the workers that trace
them; a group holds positions in `sizes`. The first group, which may be empty,
goes with the capture. Files share a worker up to both limits, so each worker
traces a bounded input or a single one. -/
def traceGroups (sizes : Array Nat) : Array (Array Nat) := Id.run do
  let mut groups := #[#[]]
  let mut current := 0
  let mut used := 0
  for (size,i) in sizes.zipIdx do
    if size > traceBytesPerWorker then
      groups := groups.push #[i]
      continue
    if used + size > traceBytesPerWorker || groups[current]!.size == tracesPerWorker then
      current := groups.size
      groups := groups.push #[]
      used := 0
    groups := groups.modify current (·.push i)
    used := used + size
  return groups

/-- Whether the `#print axioms` report of the certificate names only standard
axioms. -/
def axiomsFor (declName output : String) : Bool :=
  let report := output.trimAsciiEnd.toString
  let subject := s!"'{declName}' "
  report == subject ++ "does not depend on any axioms" ||
    ((report.dropPrefix? (subject ++ "depends on axioms: [")).bind (·.dropSuffix? "]")).any
      fun names => (names.toString.splitOn ", ").all fun name =>
        Toolchain.axioms.contains name

def certifiedAxioms (output : String) : Bool := axiomsFor theorem_ output

/-- The endpoint of a certificate and the runtime interface that it assumes. A
module without a boxed value or a storage call calls no runtime. -/
def Kind.claims (runtime : Array Json) (kind : Kind) : String × String :=
  let parts := ([("exact", "boxed integer shim v1"), ("storage", "hosted storage runtime calls")].filter
    fun (part,_) => runtime.contains (.str part)).map Prod.snd
  ("execution model and complete LLVM bytes",
    if !parts.isEmpty then " and ".intercalate parts else
    match kind with
    | .program => "hosted i32 exit status"
    | .library => "no runtime calls")

/-- The model kind of a publication for this target. A program outside the
certified fragment stops here, before any proof. -/
def certifiedKind (llvm : Json) (triple layout : String) : Gen Kind := do
  let publication ← llvm.strField "kind"
  if llvm.get "loops" == .bool true then
    throw <| "the program is outside the certified fragment: no certificate covers a module with a " ++
      "backward edge, which a loop makes (issue 1200)"
  if llvm.get "external_cells" == .bool true then
    throw <| "the program is outside the certified fragment: no certificate covers a cell read " ++
      "whose value depends on an external numerical operation"
  if llvm.get "stops" == .bool true then
    throw <| "the program is outside the certified fragment: no certificate covers a run that stops at a guard " ++
      "of storage with run-time extents"
  let some kind := Kind.published publication
    | throw s!"the program is outside the certified fragment (LLVM publication {publication})"
  let expected : List (String × Json) := [("triple", .str triple), ("layout", .str layout),
    ("verification_endpoint", .str "modeled-llvm-bytes"),
    ("verifier", .str "compiled-lean-checker"),
    ("official_kernel_checked", .bool false), ("native_generated", .bool false), ("loops", .bool false),
    ("stops", .bool false), ("external_cells", .bool false)]
  unless expected.all fun (key,value) => llvm.get? key == some value do
    throw "expected the compiled checker's LLVM publication for this target"
  -- The caller initializes the primitives of a library. Only the checked
  -- runtime list identifies the calls in both kinds of publication.
  if (← llvm.arrField "runtime").contains (.str "primitive") then
    throw <| "the program is outside the certified fragment: no certificate covers the runtime " ++
      "calls of indexed primitives"
  return kind

private abbrev Stages := StateT Report IO

private def record (fields : Array (String × Json)) : Stages Unit :=
  modify fun r => { r with fields := r.fields ++ fields }

/-- The pinned Lean with its memory limit. -/
private def lean (s : Session) (arguments : Array String) : Array ByteArray :=
  #[join s.toolchain "bin/lean"] ++ (#["-M", toString memoryMiB] ++ arguments).map String.toUTF8

/-- Run Lean as one worker and return its output. -/
private def worker (s : Session) (name : String) (arguments : Array String) : Stages String := do
  let (phase,output) ← s.phase name (lean s arguments)
  modify fun r => { r with phases := r.phases.push phase.record }
  return lossy output

/-- Elaborate a generated module into its `.olean`. -/
private def elaborate (s : Session) (name module : String) : Stages String :=
  worker s name #["-DwarningAsError=true", "-o", s!"{module}.olean", s!"{module}.lean"]

/-- The capture worker runs the compiled module of the oracle. -/
private def captureScript := s!"import {captureModule}

def main : List String → IO Unit := {captureModule}.run
"

/-- Recover the checked model with the oracle and compare every LLVM byte. The
same worker traces the first group of files. The traces propose the cursor of
each manifest and the segments of each scanned text, or the whole package walk
of a program with a request. The proofs check them. -/
private def capture (v : Invocation) (oracle : Oracle) (s : Session) (kind : Kind) (ir : String)
    (inputs : ProofInputs) : Stages Json := do
  let script := "Capture.lean"
  context (Files.writeNew (join s.work script) captureScript.toUTF8) fun _ =>
    "cannot write the capture script"
  let traces := fun (group : Array Nat) => group.flatMap (inputs.traced[·]!.arguments)
  let groups := traceGroups (inputs.traced.map (·.size))
  let requests := if inputs.request then #["requests", "requests.jsonl"] else #[]
  let output ← worker s "capture" <| #["--run", script, "capture", "proof-input.json", v.triple,
    v.layout, kind.name] ++ requests ++ traces groups[0]!
  let model ← IO.ofExcept (Json.parse output)
  oracle.check v.oracle model
  unless model.get "kind" == .str kind.name && model.get "ir" == .str ir do
    fail "captured model and public LLVM bytes differ"
  for group in groups.drop 1 do
    discard <| worker s s!"sourcetrace{inputs.traced[group[0]!]!.number}"
      (#["--run", script, "trace"] ++ traces group)
  return model

/-- The request of the program that the files give now. -/
private def requestNow (v : Invocation) : IO ByteArray :=
  return (← match v.manifest with
    | some manifest => Frontend.compilePackages manifest none
    | none => Frontend.compileFlat v.paths none).request

private def stages (v : Invocation) (work : Path) : Stages Unit := do
  context (Files.handoff (join work "proof-input.json") #[v.head, v.request, v.tail]) fun _ =>
    "cannot create the proof input"
  let publication ← publication work
  let revision ← IO.ofExcept (publication.field "revision")
  let llvm ← IO.ofExcept (publication.field "llvm")
  unless (← IO.ofExcept (revision.field "input")).get "version" == .nat 10 do
    fail "expected wire 10"
  let kind ← IO.ofExcept (certifiedKind llvm v.triple v.layout)
  let ir ← IO.ofExcept (llvm.strField "ir")
  -- Both modes record the version of the Fast coverage ledger, which must
  -- cover this publication with this certificate.
  let coverage ← IO.ofExcept <| Coverage.entry Coverage.ledger
    (← IO.ofExcept (llvm.strField "kind")) s!"VastitasOracle.{certificateNamespace}"
  let package := v.manifest.isSome
  let inputs ← proofInputs work publication package
  -- The certificate binds the files as they are now.
  unless v.request == (← requestNow v) do
    fail "source bytes changed during certificate preparation"
  let oracle ← locatedOracle v.oracle
  let toolchain ← pinned v.mode
  let session : Session := ⟨work, toolchain, #[work, oracle.library, oracle.kernel, join toolchain "lib/lean"]⟩
  let model ← capture v oracle session kind ir inputs
  let functions ← IO.ofExcept (model.arrField "functions")
  -- A library has no integer result. The generator checks the numeral.
  let result ← IO.ofExcept (model.field "value")
  let (endpoint,runtime) := kind.claims (← IO.ofExcept (llvm.arrField "runtime"))
  record #[
    ("fast_coverage", coverage),
    ("endpoint", .str endpoint),
    ("runtime_abi", .str runtime),
    ("physical_inputs", .nat inputs.physical),
    ("bytes", .nat ir.utf8ByteSize),
    ("llvm_sha256", .str (Sha256.digest ir.toUTF8)),
    ("revision_sha256", .str (Sha256.digest revision.bytes)),
    ("functions", .nat functions.size),
    ("integer_result", result)]
  let input ← IO.ofExcept (revision.field "input")
  if let some table := input.get? "effects" then
    let files ← IO.ofExcept (table.arrField "files")
    let source ← IO.ofExcept (sourceRevision revision)
    record #[("replayed_dependency_files", .nat files.size),
      ("source_revision_sha256", .str (Sha256.digest source.bytes))]
  -- The declarations, the authority and the public source program, in batches
  -- that one worker each elaborates.
  let proof ← proofModules work publication model v.triple v.layout package
  for batch in proof.batches do discard <| elaborate session batch.toLower batch
  unless certifiedAxioms (← elaborate session "proof" "Certificate") do
    fail "unexpected proof axioms"
  let replay ← audit v.mode session proof.module proof.roots goal theorem_
  modify fun r => ⟨r.fields ++ replay.fields, r.phases ++ replay.phases⟩
  record #[("public_source_program_checked", .bool true)]

def Mode.name : Mode → String
  | .fast => "fast"
  | .official => "official"

private def Mode.verifier : Mode → String
  | .fast => "nanoda 0.4.19"
  | .official => s!"Lean {Toolchain.release} leanchecker"

/-- The receipt of a verification that passed every stage. -/
private def receipt (v : Invocation) (r : Report) : Json :=
  .obj <| #[
    ("status", .str "passed"),
    ("mode", .str v.mode.name),
    ("verifier", .str v.mode.verifier),
    ("official_kernel_checked", .bool (v.mode == .official)),
    ("target_triple", .str v.triple),
    ("data_layout", .str v.layout),
    ("lean_memory_limit_mib", .nat memoryMiB),
    ("native_generated", .bool false)] ++
    (if v.mode == .fast then #[("official_replay", .bool false)] else #[]) ++
    r.fields.push ("phases", .arr r.phases)

/-- Verify a program and print the receipt. Each worker is dead and reaped, and
the private directory is gone, before this returns. After a signal the error is
that signal's. -/
def verify (v : Invocation) : IO Unit := do
  let work ← context temporary fun _ => "E_VERIFY: cannot create proof directory"
  let result ← ((stages v work).run {}).toBaseIO
  discard (removeTree work).toBaseIO
  match result with
  | .error e =>
    checkInterrupt
    fail s!"E_VERIFY: {e}"
  | .ok (_,report) =>
    context (do
      let out ← IO.getStdout
      out.putStrLn (receipt v report).pretty
      out.flush) fun _ => "E_OUTPUT: cannot write the verification receipt"

end Vastitas.Host.Verification
