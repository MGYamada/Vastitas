import cli.Process

/-! Kernel selection, launch and response envelope. The transitional parser
decodes JSON and the original bytes of the revision. Only an accepted envelope
can reach the result-specific decoders or the object emitter. -/
namespace Vastitas.Host.Kernel

private def root (defaultRoot : Path) : IO Path := do
  let dir := (← env "VASTITAS_KERNEL_ROOT").getD defaultRoot
  context (realpath dir) fun _ => s!"E_BACKEND: cannot locate {shown dir}"

def locate (defaultRoot : Path) : IO (Path × Path) := do
  if let some path ← env "VASTITAS_KERNEL" then return (path, .empty)
  let dir ← root defaultRoot
  let exe := join dir ".lake/build/bin/vastitas-kernel"
  if let .ok item ← (stat exe).toBaseIO then
    if item.regular then return (exe,dir)
  let advice := if (← env "VASTITAS_KERNEL_ROOT").isSome then
      s!"Build it with: lake -d {shown dir} build vastitas-kernel"
    else
      "VASTITAS_KERNEL_ROOT is not set; the default is this compiler's build-time source directory.\nRun lake build at the root of the matching Vastitas sources, or set VASTITAS_KERNEL_ROOT to their absolute lean-kernel path (docs/guide/installation.md)."
  fail s!"E_BACKEND: kernel executable {shown exe} is not built\n{advice}"

private def outputLimit (n : Nat) : String :=
  if n > 0 && n % (1024 * 1024) == 0 then s!"{n / (1024 * 1024)} MiB"
  else if n > 0 && n % 1024 == 0 then s!"{n / 1024} KiB"
  else s!"{n} bytes"

def subprocessError (program : String) (backend : Bool) (e : Process.Failure) : String :=
  let code := if backend then "E_BACKEND" else "E_BUILD"
  match e with
  | .interrupted => interruptMessage
  | .spawn err =>
    let hint := if backend then "\nBuild it with: lake -d lean-kernel build vastitas-kernel" else ""
    s!"{code}: cannot start {program}: {err}{hint}"
  | .wait err => s!"{code}: waiting for {program} failed: {err}"
  | .io err => s!"{code}: {program} I/O failed: {err}"
  | .limit n => s!"{code}: {program} wrote more than {outputLimit n} to standard output"
  | .timeout => s!"{code}: {program} timed out"

def invoke (exe mode : Path) (target : Array ByteArray) (request : Process.Input) :
    IO Process.Output := do
  unless target.isEmpty || target.size == 2 do fail "E_BACKEND: invalid target"
  let args := #[exe,mode] ++ target
  match ← (Process.capture args (.complete Process.kernelLimit) #[] .empty request).toBaseIO with
  | .ok output => return output
  | .error e => fail (subprocessError (shown exe) true e)

private def advice (dir : Path) : String :=
  let base := if dir.isEmpty then "<kernel root>" else shown dir
  s!"Rebuild the kernel from the same Vastitas sources as this compiler: lake -d {base} build vastitas-kernel\nVASTITAS_KERNEL_ROOT and VASTITAS_KERNEL must name a kernel of this compiler's version."

structure Identity where
  sources : ByteArray
  lean : ByteArray
  deriving BEq

-- Compare the complete identity. Bound rendering even for a malformed response.
private def display (field : ByteArray) : String :=
  if field.size > 160 then shown (field.extract 0 160) ++ "…" else shown field

def identityProblem (expected : Identity) (actual : Option Identity) : Option String := do
  let some id := actual
    | return "the backend did not report a Vastitas kernel build identity"
  if id == expected then none else
    return s!"the kernel was built from kernel sources {display id.sources} with Lean {display id.lean}, but this compiler requires kernel sources {shown expected.sources} with Lean {shown expected.lean}"

inductive Verdict where
  | accepted
  | diagnostics (note : String)
  | rejected (message : String)

/-- Preserve the diagnostic spans of a failure, even if a stale kernel
returned it. A failure never authorizes a build. A missing ok field, bad
status or unknown identity must not turn into successful acceptance. -/
def verdict (exe dir : Path) (expected : Identity) (actual : Option Identity)
    (protocol version : UInt64) (ok : Option Bool) (status : UInt64) (stderr : ByteArray) : Verdict := Id.run do
  let problem := identityProblem expected actual
  if ok == some false then
    let note := if version != protocol then
        "\nnote: incompatible backend protocol version in failure response"
      else ""
    if let some why := problem then
      return .diagnostics (note ++ s!"\nnote: these diagnostics may come from a stale or foreign kernel: {why}\n{advice dir}")
    return .diagnostics note
  if version != protocol then return .rejected "E_PROTOCOL: incompatible backend protocol version"
  if ok != some true || status != 0 then
    let note := (problem.map (fun why => s!"\nnote: {why}\n{advice dir}")).getD ""
    let failure := Process.status status.toUInt32
    return .rejected s!"E_BACKEND: backend failed ({failure})\n{lossy stderr}{note}"
  if let some why := problem then
    return .rejected s!"E_BACKEND: incompatible kernel {shown exe}: {why}\n{advice dir}"
  return .accepted

end Vastitas.Host.Kernel
