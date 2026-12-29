import tests.common.Wire

/-! Scratch copies of the repository's packages: the example packages, the
stdlib and the `nature` package. -/
namespace Vastitas.Test

open System (FilePath)

private initialize prepared : Std.Mutex Bool ← Std.Mutex.new false

/-- Generate the `std` entrypoint package (`stdlib/target/package`) once. -/
def prepareStdlibPackage : IO Unit := prepared.atomically do
  unless ← get do
    success (← ((Command.new "python3").arg "scripts/build_stdlib_package.py").output)
    set true

/-- The stdlib directories that an application's copy of the stdlib holds:
the generated `std` entrypoint and its public library packages. -/
def stdlibPackages :=
  #["target/package", "src/algebra", "src/category", "src/geometry", "src/differential", "src/linalg"]

/-- Retain the diagonal adjoint and its cell checks, omitting the later
pairing that would select the GEMM runtime. -/
def adjointOnly (source : String) : IO String := do
  return s!"{(← (source.splitOnce? "    space vc =").must).1}    value \{ () }\n}\n"

namespace Scratch

/-- Copies every `.vast` and `.toml` file under `from'` to the same relative
path under `to` in this directory (`""` for the directory itself). The
directories and files whose path relative to `from'` is in `skip` are left
out. -/
def copySources (s : Scratch) (from' : FilePath) (to : String) (skip : Array String) : IO Unit := do
  let mut stack := #[""]
  repeat
    let some directory := stack.back? | break
    stack := stack.pop
    for entry in ← (from' / directory).readDir do
      let relative := if directory == "" then entry.fileName else s!"{directory}/{entry.fileName}"
      if skip.contains relative then continue
      if ← entry.path.isDir then stack := stack.push relative
      else if entry.path.extension matches some "vast" | some "toml" then
        discard <| s.write (if to == "" then relative else s!"{to}/{relative}") (← read entry.path)

/-- Copies the repository's stdlib to `stdlib/`: its manifest and the sources of
its directories `directories`, without the directories and files whose path
relative to the stdlib is in `skip`. The `std` entrypoint package
(`target/package`) is generated first. -/
def copyStdlib (s : Scratch) (directories skip : Array String) : IO Unit := do
  prepareStdlibPackage
  let stdlib := (← root) / "stdlib"
  discard <| s.write "stdlib/Vastitas.toml" (← read (stdlib / "Vastitas.toml"))
  for directory in directories do
    s.copySources (stdlib / directory) s!"stdlib/{directory}" (skip.filterMap (·.after? s!"{directory}/"))

/-- Copies the repository's `nature` package to `nature/`. -/
def copyNature (s : Scratch) : IO Unit := do s.copySources ((← root) / "nature") "nature" #[]

end Scratch

/-- A scratch directory, named after `name`, that holds a copy of the example
package `example'` (a directory of the repository): its `.vast` and `.toml`
files, with the files `files` (paths and texts) written over them. -/
def examplePackage (name example' : String) (files : Array (String × String)) : IO Scratch := do
  let s ← Scratch.empty name
  s.copySources ((← root) / example') "" #[]
  for (path, text) in files do discard <| s.write path text
  return s

/-- An application in `app/` with the manifest text `manifest` and the root
module `main`, next to a copy of the stdlib in `stdlib/` with all of
`stdlibPackages` but the stdlib paths in `skip`. This is the layout of the
repository, so the manifest names the stdlib `../stdlib`; a test that needs the
nature package adds it with `Scratch.copyNature`. -/
def stdlibApp (name manifest main : String) (skip : Array String) : IO Scratch := do
  let s ← Scratch.empty name
  s.copyStdlib stdlibPackages skip
  discard <| s.write "app/Vastitas.toml" manifest
  discard <| s.write "app/main.vast" main
  return s

end Vastitas.Test
