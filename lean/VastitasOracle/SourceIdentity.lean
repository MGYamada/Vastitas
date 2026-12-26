import VastitasKernel.BuildIdentity

/-! Build identity of the proof oracle. A certificate states what the definitions
of the oracle and of its kernel package say. The compiler therefore compares
this digest with the one that `cli/Identity.lean` computed from its own sources, and
starts no proof with an oracle of other sources or with one that is not built
again after a change.

The digest covers more than the modules that `Capture` imports: every Lean file
of both directories. The driver and `scripts/package_source.py` can then compute
it without reading an import. `lakefile.toml` names the same files as inputs of
`Capture`, by their bytes, so the embedded digest cannot go stale. -/
namespace VastitasOracle.SourceIdentity

open Lean Elab Term VastitasKernel.BuildIdentity

/-- The digested directories and files, relative to the checkout. The driver
holds the same lists in `cli/Identity.lean`. -/
def directories : List String := ["lean-kernel/VastitasKernel", "lean/VastitasOracle"]
def files : List String := ["lean-kernel/compiler-limits.json"]

/-- Digest of every Lean file of `directories` and of `files`. Each entry is
hashed in path order as `path NUL size NUL bytes`. Use it only in a module of
`lean/VastitasOracle`. -/
elab "oracle_source_digest%" : term => do
  let file := System.FilePath.mk (← readThe Core.Context).fileName
  let some root := do (← (← file.parent).parent).parent
    | throwError "oracle_source_digest% needs the path of a module of the oracle"
  let mut paths := files.toArray
  for directory in directories do
    let base := root / directory
    for path in ← base.walkDir do
      if path.extension == some "lean" then
        paths := paths.push (directory ++ (path.toString.drop base.toString.length).toString)
  let mut hash : UInt64 := 14695981039346656037
  for path in paths.qsort (· < ·) do
    let bytes ← IO.FS.readBinFile (root / path)
    hash := fnv1a hash (path.toUTF8.push 0 ++ (toString bytes.size).toUTF8.push 0)
    hash := fnv1a hash bytes
  return mkStrLit (hex16 hash)

end VastitasOracle.SourceIdentity
