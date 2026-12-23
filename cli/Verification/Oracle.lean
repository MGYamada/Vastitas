import cli.Files
import cli.Json

/-! The proof oracle: the package `lean/` of a full checkout, with the kernel
package `lean-kernel/` beside it. The generated proofs import the compiled
modules of both. An installation of the compiler contains neither. -/
namespace Vastitas.Host.Verification

/-- The module with the capture worker. It imports each module that a proof
imports, so its build is that of the whole oracle. -/
def captureModule := "VastitasOracle.Capture"

/-- What a compiler requires of its oracle: the directory beside its sources,
the digest of the oracle's sources, and the files that its kernel executable is
made from, with their digest. The first digest is empty when the compiler was
built without the sources of the oracle and without their recorded digest. -/
structure Expected where
  directory : Path
  sources : String
  files : Array Path
  digest : String

/-- The selected directory, or else `default`. That one can be a directory of the
machine that built a released compiler, so no message names it. -/
def locateOracle (selected : Option Path) (default : Path) : IO Path := do
  if let some root := selected then
    context (realpath root) fun _ =>
      s!"cannot locate the proof oracle {shown root} of VASTITAS_ORACLE_ROOT"
  else
    try realpath default catch _ =>
      fail <| "the verification modes need the proof oracle, which this installation does not " ++
        "contain; build it in a full checkout of the same version and set " ++
        "VASTITAS_ORACLE_ROOT to its `lean` directory"

private def fnv (hash : UInt64) (b : ByteArray) : UInt64 :=
  b.foldl (fun hash c => (hash ^^^ c.toUInt64) * 1099511628211) hash

private def hex16 (n : UInt64) : String :=
  let digits := Nat.toDigits 16 n.toNat
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

/-- The FNV-1a digest of the named files, in their order, as in
`src/runtime_inputs.rs`. The kernel executable reports the same one. -/
def sourceDigest (root : Path) (files : Array Path) : IO String := do
  let mut hash := 14695981039346656037
  for file in files do
    let bytes ← Files.readHead (join root (lossy file)) Files.maxFileBytes
    hash := fnv (fnv hash (file.push 0)) ((toString bytes.size).toUTF8.push 0)
    hash := fnv hash bytes
  return hex16 hash

private def library (package : Path) : Path := join package ".lake/build/lib/lean"

private def built (package : Path) (module : String) : IO Bool := do
  match ← (stat (join (library package) s!"{module.replace "." "/"}.olean")).toBaseIO with
  | .ok item => return item.regular
  | .error _ => return false

/-- A built oracle: its directory, and those of the compiled modules of the
oracle and of its kernel package. -/
structure Oracle where
  root : Path
  library : Path
  kernel : Path

private def sameVersion := "set VASTITAS_ORACLE_ROOT to the `lean` directory of a full checkout " ++
  "of the same version"

private def buildCommand (root : Path) := s!"`lake -d {shown root} build {captureModule}`"

/-- The located oracle. Its kernel package must have the sources of this
compiler's kernel, because a proof states what those definitions say about the
LLVM bytes. -/
def locatedOracle (expected : Expected) : IO Oracle := do
  let selected := (← env "VASTITAS_ORACLE_ROOT").filter (!·.isEmpty)
  let root ← locateOracle selected expected.directory
  let kernel := join (parent root) "lean-kernel"
  let build := s!"run {buildCommand root}"
  unless ← built root captureModule do
    fail s!"the proof oracle {shown root} is not built; {build}"
  unless ← built kernel "VastitasKernel.ExactModelSource" do
    fail s!"the kernel library {shown kernel} of the proof oracle is not built; {build}"
  let digest ← (sourceDigest kernel expected.files).toBaseIO
  unless digest.toOption == some expected.digest do
    fail <| s!"the kernel library {shown kernel} of the proof oracle belongs to another version " ++
      s!"than this compiler; {sameVersion}"
  if expected.sources.isEmpty then
    fail <| "this compiler was built without the sources of the proof oracle, so it recognizes " ++
      "none; build the compiler from a full checkout or from the source archive"
  return ⟨root, library root, library kernel⟩

/-- The capture worker reports the digest of the sources that its oracle was
compiled from. Only the digest of this compiler's own sources is accepted. -/
def Oracle.check (oracle : Oracle) (expected : Expected) (model : Json) : IO Unit :=
  unless model.get "oracle" == .str expected.sources do
    fail <| s!"the proof oracle {shown oracle.root} was compiled from other sources than those of " ++
      s!"this compiler; run {buildCommand oracle.root} again, or {sameVersion}"

end Vastitas.Host.Verification
