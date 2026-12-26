import Lean.Elab.ParseImportsFast
import cli.Json
import cli.Sha256

/-! The identity of the sources and of the static LLVM archives that a compiler
is built from. Lake computes it with `cli/Identity/Main.lean`, and
`cli/Embedded.lean` and `cli/LLVM.lean` read it. The compiler itself does not
contain this module. -/
namespace Vastitas.Host.Identity

/-- FNV-1a, 64-bit, as in `VastitasKernel/BuildIdentity.lean`. It detects stale
and mixed source trees. It is not collision resistant. -/
def fnv1a (hash : UInt64) (bytes : ByteArray) : UInt64 :=
  bytes.foldl (fun hash byte => (hash ^^^ byte.toUInt64) * 1099511628211) hash

/-- The digest of files in the order of their names, each as
`name NUL size NUL bytes`. The kernel and the proof oracle embed the same. -/
def digest (files : Array (String × ByteArray)) : String :=
  let hash := (files.qsort (·.1 < ·.1)).foldl (init := 14695981039346656037) fun hash (name,bytes) =>
    fnv1a (fnv1a hash (name.toUTF8.push 0 ++ (toString bytes.size).toUTF8.push 0)) bytes
  let digits := Nat.toDigits 16 hash.toNat
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

/-- The files of the kernel's directory, other than Lean sources, that a module
of the kernel executable reads while it is elaborated. The list in
`VastitasKernel/BuildIdentity.lean` is the same. -/
def elaborationInputs := ["compiler-limits.json"]

/-- The files that the kernel executable in `root` is elaborated from:
`Main.lean`, each module of its import closure that has a source there, and
`elaborationInputs`. An import without a source there is a module of Lean. -/
partial def kernelInputs (root : System.FilePath) : IO (Array (String × ByteArray)) := do
  let rec visit (found : Array (String × ByteArray)) (name : String) := do
    if found.any (·.1 == name) then return found
    unless ← (root / name).pathExists do return found
    let bytes ← IO.FS.readBinFile (root / name)
    let some text := String.fromUTF8? bytes | throw <| IO.userError s!"{root / name}: invalid UTF-8"
    let header ← Lean.parseImports' text name
    let mut found := found.push (name,bytes)
    for next in header.imports do
      found ← visit found ("/".intercalate (next.module.components.map toString) ++ ".lean")
    return found
  let mut files ← visit #[] "Main.lean"
  for name in elaborationInputs do files := files.push (name, ← IO.FS.readBinFile (root / name))
  return files.qsort (·.1 < ·.1)

/-- The directories and files whose sources identify the proof oracle.
`lean/VastitasOracle/SourceIdentity.lean` and `scripts/package_source.py` hold
the same lists. -/
def oracleDirectories := ["lean-kernel/VastitasKernel", "lean/VastitasOracle"]
def oracleFiles := ["lean-kernel/compiler-limits.json"]

/-- `oracleFiles` and every Lean file of `oracleDirectories`. -/
def oracleInputs (root : System.FilePath) : IO (Array (String × ByteArray)) := do
  let mut names : Array String := oracleFiles.toArray
  for directory in oracleDirectories do
    let base := root / directory
    for path in ← base.walkDir do
      if path.extension == some "lean" then
        names := names.push (directory ++ (path.toString.drop base.toString.length).toString)
  names.mapM fun (name : String) => return (name, ← IO.FS.readBinFile (root / name))

/-- The digest of the proof oracle of these sources. A source archive has no
directory `lean/`, but a file with the digest. A partial checkout can have
neither, and its compiler starts no proof. -/
def oracleDigest (root : System.FilePath) : IO String := do
  if ← (root / "lean" / "VastitasOracle").isDir then return digest (← oracleInputs root)
  let recorded := root / "config" / "oracle-sources.txt"
  if ← recorded.pathExists then return (← IO.FS.readFile recorded).trimAscii.toString
  return ""

/-- The identity of a compiler that is built in the directory `root`. -/
def sources (root : System.FilePath) (version : String) : IO Json := do
  let kernel ← kernelInputs (root / "lean-kernel")
  return .obj #[("version", .str version), ("directory", .str root.toString),
    ("kernel_files", .arr (kernel.map (.str ·.1))), ("kernel_sources", .str (digest kernel)),
    ("oracle_sources", .str (← oracleDigest root))]

private def word (n : Nat) : ByteArray :=
  (List.range 8).foldl (fun bytes i => bytes.push (n >>> (8 * i)).toUInt8) .empty

/-- The SHA-256 of static archives in the order of the link, each as the length
of its name, its name, its size and its bytes, and their number. -/
def archives (files : List System.FilePath) : IO Json := do
  let mut state : Sha256.State := {}
  for file in files do
    let some name := file.fileName.filter (·.endsWith ".a")
      | throw <| IO.userError s!"unexpected static archive {file}"
    let size := (← file.metadata).byteSize.toNat
    state := state.update (word name.utf8ByteSize ++ name.toUTF8 ++ word size)
    let before := state.size
    let handle ← IO.FS.Handle.mk file .read
    repeat
      let part ← handle.read 1048576
      if part.isEmpty then break
      state := state.update part
    unless state.size == before + size do
      throw <| IO.userError s!"{file} changed its size while it was read"
  if files.isEmpty then throw <| IO.userError "no static archives"
  return .obj #[("sha256", .str state.finish), ("count", .nat files.length)]

end Vastitas.Host.Identity
