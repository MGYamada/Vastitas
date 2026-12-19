import cli.Files

/-! Optional, non-authoritative check of a supplied Lean export (#539).
Neither the compiler nor its kernel consults the result. -/
namespace Vastitas.Host.Audit

def release := "4.35.0"
def toolchain := "leanprover/lean4:v" ++ release
def commit := "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
def checker := "nanoda_bin 0.4.19"

#guard (include_str "../lean-toolchain").trimAscii.toString == toolchain
#guard (include_str "../lean-kernel/lean-toolchain").trimAscii.toString == toolchain

-- Pin the reviewed file at elaboration. Even a misspelled/extra key that
-- nanoda would silently ignore must stop the build, before running a tool.
private def policy := (include_str "../config/nanoda-internal-audit.json").trimAscii.toString
#guard policy == r#"{
  "use_stdin": false,
  "permitted_axioms": [
    "propext",
    "Classical.choice",
    "Quot.sound"
  ],
  "unpermitted_axiom_hard_error": true,
  "unsafe_permit_all_axioms": false,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 1,
  "print_axioms": false,
  "print_success_message": true
}"#

def quotePath (path : String) : String := Id.run do
  let mut out := "\""
  for c in path.toList do
    if c == '"' || c == '\\' then out := (out.push '\\').push c
    else if c.toNat < 32 then
      let hex := String.ofList (Nat.toDigits 16 c.toNat)
      out := out ++ (if hex.length == 1 then "\\u000" else "\\u00") ++ hex
    else out := out.push c
  return out.push '"'

def configuration (p : Path) : IO ByteArray := do
  let some name := String.fromUTF8? p
    | fail "E_USAGE: the export path must be valid UTF-8 to be passed in nanoda's JSON configuration"
  return ((policy.dropEnd 1).toString ++ ",\"export_file_path\":" ++ quotePath name ++ "}").toUTF8

def identity (version platform : String) : Bool := Id.run do
  let line := if version.endsWith "\n" then (version.dropEnd 1).toString else version
  if line.contains '\n' then return false
  let [tag, target, hash, kind] := line.splitOn ", " | return false
  return tag == "Lean (version " ++ release && target.startsWith platform &&
    hash == "commit " ++ commit && kind == "Release)"

def checkedDeclarations (report : ByteArray) : Option Nat := do
  let line ← String.fromUTF8? report
  let digits ← (← line.dropPrefix? "Checked ").dropSuffix? " declarations with no errors\n"
  if digits.isEmpty then none else
    let mut n := 0
    for c in digits.toString.toList do
      if !c.isDigit then return ← none
      n := n * 10 + c.toNat - 48
      if n ≥ 2^64 then return ← none
    return n

def render (text : String) : String := Id.run do
  let mut out := ""
  for c in (text.trimAscii.take 2000).toString.toList do
    let n := c.toNat
    let bidi := n == 0x200e || n == 0x200f || (0x202a ≤ n && n ≤ 0x202e) ||
      (0x2066 ≤ n && n ≤ 0x2069)
    if c == '\n' || c == '\t' || !(n < 32 || (127 ≤ n && n < 160) || bidi) then
      out := out.push c
    else out := out ++ "\\u{" ++ (String.ofList (Nat.toDigits 16 n)).toLower ++ "}"
  return out

private def directory : IO Path := do
  let nonempty := fun p : Path => !p.isEmpty
  let home ← match (← env "ELAN_HOME").filter nonempty with
    | some p => pure p
    | none => do
      let some p := (← env "HOME").filter nonempty
        | fail "E_LEAN_AUDIT_CHECKER: neither ELAN_HOME nor HOME is set, so the pinned Lean toolchain cannot be located"
      pure (join p ".elan")
  let name := (toolchain.replace "/" "--").replace ":" "---"
  let dir := join (join home "toolchains") name
  let path ← try realpath dir catch e =>
    fail s!"E_LEAN_AUDIT_CHECKER: the pinned Lean toolchain {toolchain} is not installed at {shown dir}: {e}\nhelp: elan toolchain install {toolchain}"
  let .ok item ← (stat path).toBaseIO
    | fail s!"E_LEAN_AUDIT_CHECKER: cannot inspect {shown path}"
  unless item.directory do
    fail s!"E_LEAN_AUDIT_CHECKER: {shown path} is not a Lean toolchain directory"
  return path

private def executable (dir : Path) (name : String) : IO Path := do
  let path := join (join dir "bin") name
  let item ← try stat path false catch e =>
    fail s!"E_LEAN_AUDIT_CHECKER: the pinned Lean toolchain {toolchain} at {shown dir} provides no {name}: {e}\nVastitas has no fallback checker; reinstall the official toolchain."
  unless item.regular && item.mode &&& 0o111 != 0 do
    fail s!"E_LEAN_AUDIT_CHECKER: {shown path} is not a regular executable file of the pinned toolchain"
  return path

private def run (program : String) (args : Array ByteArray) (dir : Path := .empty) :
    IO Process.Output := do
  match ← (Process.capture args (.complete Process.toolLimit) #[] dir).toBaseIO with
  | .ok r => return r
  | .error .interrupted => fail "E_LEAN_AUDIT: audit interrupted"
  | .error (.spawn e) => fail s!"E_LEAN_AUDIT_CHECKER: cannot start {program}: {e}"
  | .error (.wait e) => fail s!"E_LEAN_AUDIT: waiting for {program} failed: {e}"
  | .error (.io e) => fail s!"E_LEAN_AUDIT: {program} I/O failed: {e}"
  | .error (.limit n) => fail s!"E_LEAN_AUDIT: {program} wrote more than {n} bytes to standard output"

private def probe (path : Path) (arg : String) : IO String := do
  let name := shown path
  let result ← run name #[path,arg.toUTF8]
  if result.status != 0 then
    fail s!"E_LEAN_AUDIT_CHECKER: {name} {arg} failed ({Process.status result.status})\n{render (lossy result.stderr)}"
  let some text := String.fromUTF8? result.stdout
    | fail s!"E_LEAN_AUDIT_CHECKER: {name} {arg} printed invalid UTF-8"
  return text

private def resolve : IO Path := do
  let platforms := ["arm64-apple-darwin", "x86_64-apple-darwin",
                    "x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu"]
  let some platform := platforms.find? (fun p => System.Platform.target.startsWith p)
    | fail s!"E_LEAN_AUDIT_CHECKER: Lean {release} distributes no nanoda_bin for {System.Platform.target}"
  let dir ← directory
  let lean ← executable dir "lean"
  let version ← probe lean "--version"
  unless identity version platform do
    fail s!"E_LEAN_AUDIT_CHECKER: {shown lean} is not the official Lean {release} release for {platform} (commit {commit}); it reports: {render version}"
  let nanoda ← executable dir "nanoda_bin"
  let help ← probe nanoda "--help"
  let first := ((help.splitOn "\n").headD "").dropSuffix "\r"
  unless first.toString == checker do
    fail s!"E_LEAN_AUDIT_CHECKER: {shown nanoda} does not identify as {checker}, the checker Lean {release} ships; it reports: {render first.toString}"
  return nanoda

def audit (path : Path) : IO Unit := do
  let file ← context (absolute path) fun _ => s!"E_LEAN_AUDIT: cannot resolve {shown path}"
  let config ← configuration file
  -- Inspect without reading. Only the checker may open an export FIFO.
  let item ← context (stat file) fun _ => s!"E_LEAN_AUDIT: cannot read {shown path}"
  if item.directory then fail s!"E_LEAN_AUDIT: {shown path} is a directory, not a Lean export"
  let nanoda ← resolve
  let dir ← context temporary fun _ => "E_LEAN_AUDIT: cannot create configuration directory"
  let configPath := join dir "nanoda-config.json"
  let output ← (do
    context (Files.writeNew configPath config) fun _ => "E_LEAN_AUDIT: cannot write the nanoda configuration"
    run checker #[nanoda,configPath] dir).toBaseIO
  let cleanup ← (removeTree dir).toBaseIO
  let output ← match output with
    | .ok value => pure value
    | .error e => throw e
  if output.status != 0 then
    fail s!"E_LEAN_AUDIT: {checker} rejected {shown path} ({Process.status output.status})\n{render (lossy output.stderr)}"
  let some checked := checkedDeclarations output.stdout
    | fail s!"E_LEAN_AUDIT: unexpected {checker} success report: {render (lossy output.stdout)}"
  if checked == 0 then
    fail "E_LEAN_AUDIT: an export without declarations is not an accepted audit"
  unless output.stderr.isEmpty do
    fail s!"E_LEAN_AUDIT: {checker} reported diagnostics despite success:\n{render (lossy output.stderr)}"
  if let .error e := cleanup then fail s!"E_LEAN_AUDIT: cannot remove configuration directory: {e}"
  context (do
    IO.println s!"internal-only conditional Lean audit completed ({checker} from the Lean {release} toolchain): {checked} declarations in {shown path}\nChecker: {shown nanoda} (toolchain {toolchain}, commit {commit})\nResult is relative to the supplied environment. Axioms named propext, Classical.choice, Quot.sound are admitted by name only; their statements and dependencies are NOT authenticated as the standard Lean axioms.\nnanoda is not the official Lean kernel. This is NOT official Lean-kernel verification and confers no Vastitas Core or constitutional acceptance."
    (← IO.getStdout).flush) fun _ => "E_OUTPUT: cannot write the audit report"

end Vastitas.Host.Audit
