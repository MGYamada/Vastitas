import tests.common

/-! Every LLVM build owns its temporary files. Concurrent writers install
complete executables, even when the destination name is shared. -/
namespace Vastitas.Test.NativeBuildConcurrency

open Lean (Json toJson)
open System (FilePath)

def runInstalled (path : FilePath) : IO Nat := do
  (← (Command.new path).output).code.must

@[test] def simultaneous_llvm_builds_are_isolated_and_install_complete_files : IO Unit := do
  let s ← Scratch.empty "LLVM parallel"
  let tmp := s.path / "tmp"
  IO.FS.createDir tmp
  let long := "x".times 240
  let sharedTarget := s.path / "shared"
  -- Exercise both first publication and replacement of the shared target.
  for (shared, statuses) in #[(false, #[37, 42]), (true, #[37, 42]), (true, #[43, 44])] do
    let previous ← if ← sharedTarget.pathExists then some <$> runInstalled sharedTarget else pure none
    let builds ← statuses.mapM fun status => do
      let input ← s.write s!"case{status}.vast" s!"fn main() -> Int \{ {status} }"
      let target := if shared then "shared" else s!"{long}{status}"
      let command := (← s.cli).args #["build", input.toString, "-o", target] |>.env "TMPDIR" tmp
      return (command, target, status)
    let children := (← startAll (builds.map (·.1))).zip (builds.map (·.2))
    if let some previous := previous then
      -- Readers racing either rename may run the old program or a new
      -- one. Even a transient exec error is a failed publication.
      for _ in [0:64] do
        if ← children.allM fun (child, _, _) => child.ended then break
        let observed ← runInstalled sharedTarget
        expect! observed == previous || statuses.contains observed
    for (child, target, expected) in children do
      success (← child.finish 120000 s!"the build of {target} did not end")
      let actual ← runInstalled (s.path / target)
      if shared then
        expect! statuses.contains actual
      else
        expect! actual == expected
    expect! (← tmp.readDir).size == 0
    expect! !(← s.path.readDir).any (·.fileName.startsWith ".vastitas-")

end Vastitas.Test.NativeBuildConcurrency
