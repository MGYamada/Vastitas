import cli.Sha256
import cli.Toolchain
import cli.Verification.Worker

/-! The pinned toolchain of the verification modes. The trusted elan
installation locates it, never `PATH` or anything that an export names. -/
namespace Vastitas.Host.Verification

open Toolchain (release commit checker axioms)

inductive Mode where
  | fast
  | official
  deriving BEq

def Mode.ofName : ByteArray → Except String Mode := fun name =>
  if name == "fast".toUTF8 then .ok .fast
  else if name == "official".toUTF8 then .ok .official
  else .error "unknown verification mode"

/-- The checker that the mode replays with. -/
def Mode.binary : Mode → String
  | .fast => "nanoda_bin"
  | .official => "leanchecker"

/-- The pinned export of the standard axioms and their closure in `Init`.
Every audited export starts with exactly these bytes. -/
def standard := (include_str "../../config/lean-4.35.0-standard-axioms.ndjson").toUTF8

private def probeLimit := 1024 * 1024

/-- A short command with a deadline. Output beyond the limit has no use here,
so `changed` reports it like any other unexpected output. -/
private def capture (label changed : String) (argv : Array ByteArray) (limitMs limit : Nat)
    (updates : Array ByteArray := #[]) (dir : Path := .empty) : IO Process.Output := do
  match ← (Process.capture argv (.complete limit) updates dir (timeoutMs := some limitMs)).toBaseIO with
  | .ok out => return out
  | .error .interrupted => fail interruptMessage
  | .error (.spawn e) => fail s!"cannot start {label}: {e}"
  | .error (.wait e) => fail s!"cannot wait for {label}: {e}"
  | .error (.io e) => fail s!"cannot read the output of {label}: {e}"
  | .error (.limit _) => fail changed
  | .error .timeout => fail s!"{label} timed out after {limitMs / 1000} seconds"

/-- Whether `lean --version` names the pinned release and commit. -/
def leanIdentity (version : String) : Bool :=
  version.contains s!"version {release}," && version.contains s!"commit {commit}, Release)"

private def lineEnd (c : Char) : Bool :=
  ['\n', '\r', '\x0b', '\x0c', '\x1c', '\x1d', '\x1e', '\x85', '\u2028', '\u2029'].contains c

/-- Whether a line of `nanoda_bin --help` is the pinned identity. -/
def checkerIdentity (help : String) : Bool := (help.splitToList lineEnd).contains checker

/-- `$ELAN_HOME`, or `.elan` in `$HOME` or else in the home of the account.
An empty variable counts as unset. -/
private def elanHome : IO Path := do
  let given := fun name => return (← env name).filter (!·.isEmpty)
  if let some home ← given "ELAN_HOME" then return home
  if let some home ← given "HOME" then return join home ".elan"
  let some home := (← Files.accountHome.toBaseIO).toOption.filter (!·.isEmpty)
    | fail "cannot locate the pinned Lean toolchain: neither ELAN_HOME nor a home directory is set"
  return join home ".elan"

/-- The resolved directory of the pinned toolchain, after a check of its
executables and of their identities. -/
def pinned (mode : Mode) : IO Path := do
  let dir ← context (realpath (Toolchain.directory (← elanHome))) fun _ =>
    "cannot resolve the pinned Lean toolchain"
  let bin := join dir "bin"
  for name in ["lean", "leanexport", mode.binary] do
    let path ← context (realpath (join bin name)) fun _ =>
      s!"cannot resolve the pinned toolchain's {name}"
    let item ← stat path
    unless parent path == bin && item.regular && item.mode &&& 0o111 != 0 do
      fail "missing pinned toolchain binary"
  let unexpected := "unexpected Lean identity"
  let version ← capture "lean --version" unexpected #[join bin "lean", "--version".toUTF8]
    10000 probeLimit
  let code := exitCode version.status
  if code != 0 then fail s!"lean --version failed with exit code {code}"
  unless (String.fromUTF8? version.stdout).any leanIdentity do fail unexpected
  if mode == .fast then
    let unexpected := "unexpected nanoda identity"
    let help ← capture "nanoda_bin --help" unexpected #[join bin "nanoda_bin", "--help".toUTF8]
      10000 probeLimit
    -- A longer log begins with a count of the bytes that it omits.
    unless help.status == 0 && help.stderr.size ≤ Process.tailLimit &&
        (String.fromUTF8? (help.stdout ++ help.stderr)).any checkerIdentity do fail unexpected
  return dir

/-- Export the standard axioms from `Init` with only the toolchain's own
library, and require the pinned bytes. -/
def standardEnvironment (work toolchain : Path) : IO Json := do
  let changed := "pinned Init axiom environment changed"
  let session : Session := ⟨work, toolchain, #[join toolchain "lib/lean"]⟩
  let argv := #[join toolchain "bin/leanexport", "Init".toUTF8, "--".toUTF8] ++
    axioms.toArray.map String.toUTF8
  let out ← capture "standard axiom export" changed argv 30000 standard.size
    (← IO.ofExcept session.environment) work
  if out.status != 0 then
    fail s!"standard axiom export failed: {lossy (out.stderr.extract 0 reasonChars)}"
  unless out.stderr.isEmpty && out.stdout == standard do fail changed
  return .obj #[
    ("bytes", .nat standard.size),
    ("records", .nat (standard.foldl (fun n c => if c == 10 then n + 1 else n) 0)),
    ("sha256", .str (Sha256.digest standard))]

end Vastitas.Host.Verification
