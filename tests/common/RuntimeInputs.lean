import tests.common.Document
import tests.common.Scratch

/-! The identity of the kernel executable, independently of `cli/Identity.lean`.
Only the transitive imports of `Main` and what its elaboration reads
contribute. -/
namespace Vastitas.Test.RuntimeInputs

open System (FilePath)

/-- FNV-1a, 64-bit; `VastitasKernel/BuildIdentity.lean` uses the same function.
It detects stale and mixed source trees; it is not collision resistant. -/
def fnv1a (hash : UInt64) (bytes : ByteArray) : UInt64 :=
  bytes.foldl (init := hash) fun hash byte => (hash ^^^ byte.toUInt64) * 0x100000001b3

/-- Digest of named byte strings in the given order, each hashed as
`name NUL size NUL bytes`. The kernel's build identity uses this encoding. -/
def digest (entries : Array (String × ByteArray)) : String :=
  let hash := entries.foldl (init := (0xcbf29ce484222325 : UInt64)) fun hash (name, bytes) =>
    fnv1a (fnv1a hash s!"{name}\x00{bytes.size}\x00".toUTF8) bytes
  let digits := Nat.toDigits 16 hash.toNat
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

/-- Files of the kernel root, other than Lean sources, that a module of the
kernel executable reads while it is elaborated: `Limits.lean` reads the
compiler limits (`compiler_limit%`). `VastitasKernel/BuildIdentity.lean`
holds the same list. -/
def elaborationInputs : Array String := #["compiler-limits.json"]

/-- The text after a block comment, which nests. -/
private def afterComment (source : List Char) (depth : Nat := 0) : List Char :=
  match source with
  | '/' :: '-' :: rest => afterComment rest (depth + 1)
  | '-' :: '/' :: rest => if depth ≤ 1 then rest else afterComment rest (depth - 1)
  | _ :: rest => afterComment rest depth
  | [] => []

/-- Modules named by a Lean file header (`import`, optionally `public`/`meta`
and `import all`). Lean allows imports only before the first command. -/
partial def headerImports (source : String) : Array String :=
  let rec go (rest : List Char) (importing : Bool) (modules : Array String) : Array String :=
    match rest.dropWhile Char.isWhitespace with
    | '-' :: '-' :: comment => go (comment.dropWhile (· != '\n')) importing modules
    | '/' :: '-' :: comment => go (afterComment ('/' :: '-' :: comment)) importing modules
    | rest =>
      let token := String.ofList (rest.takeWhile (!·.isWhitespace))
      let rest := rest.dropWhile (!·.isWhitespace)
      match importing, token with
      | _, "" => modules
      | true, "all" => go rest true modules
      | true, module' => go rest false (modules.push module')
      | false, "module" | false, "prelude" | false, "public" | false, "meta" | false, "private" =>
        go rest false modules
      | false, "import" => go rest true modules
      | false, _ => modules
  go source.toList false #[]

/-- The source file of a module, relative to its package directory. -/
def moduleFile (module' : String) : String := s!"{module'.replace "." "/"}.lean"

/-- The files that the kernel executable of `kernelRoot` is elaborated from,
by relative path: `Main.lean`, each module of its import closure that has a
source in the root, and `elaborationInputs`. An imported module without a
source there belongs to the toolchain. -/
def executableInputs (kernelRoot : FilePath) : IO (Std.TreeMap String ByteArray) := do
  let mut files := {}
  let mut pending := #["Main.lean"]
  while !pending.isEmpty do
    let relative := pending.back!
    pending := pending.pop
    let path := kernelRoot / relative
    if files.contains relative || !(← path.isFile) then continue
    let bytes ← IO.FS.readBinFile path
    for module' in headerImports (← utf8 bytes) do pending := pending.push (moduleFile module')
    files := files.insert relative bytes
  for name in elaborationInputs do files := files.insert name (← IO.FS.readBinFile (kernelRoot / name))
  return files

/-- The `sources` digest of the kernel's build identity for the files that
`executableInputs` returns. The kernel computes it from the same files while
`Main` is elaborated (`kernel_source_digest%`). -/
def executableDigest (inputs : Std.TreeMap String ByteArray) : String := digest inputs.toArray

end Vastitas.Test.RuntimeInputs
