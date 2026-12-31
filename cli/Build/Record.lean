import cli.Artifact
import cli.Build.Inputs
import cli.LLVM

/-! The record of a build, which the linker puts in a section of the program.
Installation then still renames one file. -/
namespace Vastitas.Host.Build

/-- The options of a link as the record shows them. A file in the private
directory has its name there. Every other argument is an option, or the library
directory of the selected Lean installation after `-L`. -/
private def recorded (directory : Path) (arguments : Array ByteArray) : Option (Array Json) := do
  let inside := directory.push '/'.toUInt8
  let mut shown := #[]
  for argument in arguments do
    let text ← if argument.extract 0 inside.size == inside then
        String.fromUTF8? (argument.extract inside.size argument.size)
      else if shown.back? == some (.str "-L") then some "$lean/lib"
      else (String.fromUTF8? argument).filter (·.startsWith "-")
    shown := shown.push (.str text)
  return shown

/-- The constructor of an enumeration as LLVM spells it. -/
private def constant [Repr α] (value : α) : Json :=
  .str (((reprStr value).splitOn ".").getLastD "")

/-- Encode data as quoted assembler strings, so that no byte of it, such as a
quote or a line feed in a path, becomes part of the assembly. -/
private def assembly (record : ByteArray) : ByteArray := Id.run do
  -- GNU ld can collect unreferenced input sections when leanc delegates
  -- to a host compiler. Retain the record without mapping it into memory.
  let mut out := ".section .vastitas.build,\"R\",@progbits".toUTF8
  for b in record, i in [0:record.size] do
    if i % 1024 == 0 then out := out ++ (if i == 0 then "\n.ascii \"" else "\"\n.ascii \"").toUTF8
    if b == 34 || b == 92 then out := (out.push 92).push b
    else if 32 ≤ b && b < 127 then out := out.push b
    else
      let digit := fun (n : UInt8) => 48 + (n &&& 7)
      out := (((out.push 92).push (digit (b >>> 6))).push (digit (b >>> 3))).push (digit b)
  return out ++ "\"\n.section .note.GNU-stack,\"\"\n".toUTF8

/-- Write the record of a link with these arguments, and return the arguments
that add it. `toolchain` is the pin of the Lean runtime that the program
links. -/
def record (s : Stage) (a : Artifact) (arguments : Array ByteArray) (toolchain : Option String) :
    IO (Array ByteArray) := do
  let some shown := recorded s.directory arguments | fail "unexpected native linker argument"
  let archives ← LLVM.archives
  let text := (Json.obj #[
    ("schema", .str "vastitas.native-build.v1"),
    ("artifact", .str a.kind),
    ("verification_endpoint", .str "modeled-llvm-bytes"),
    ("llvm", Json.obj <| #[
      ("version", .str LLVM.version), ("bindings", .str "llvm-sys 231.0.1"), ("linkage", .str "static"),
      ("static_archives_sha256", archives.get "sha256"), ("static_archive_count", archives.get "count"),
      ("triple", .str a.target.triple), ("layout", .str a.target.layout),
      ("cpu", .str LLVM.cpu), ("features", .str LLVM.features),
      ("codegen", constant LLVM.optimization), ("relocation", constant LLVM.relocation),
      ("originals", .arr (a.originals.map Json.nat)), ("unreachable", .arr (a.unreachable.map Json.str)),
      ("code_model", constant LLVM.codeModel), ("passes", .arr #[]), ("ir", .str (String.fromUTF8! a.ir))] ++
      -- The second module of a program with macros or IO, when it has one.
      (a.callees.toArray.map fun text => ("callees", Json.str (String.fromUTF8! text)))),
    ("runtime", if a.runtime.parts.names.isEmpty then .null else .obj #[
      ("implementation", .str "vastitas.runtime-ir.v1"),
      ("parts", .arr (a.runtime.parts.names.toArray.map Json.str)),
      ("passes", .arr #[.str LLVM.runtimePipeline]),
      ("ir", .str "runtime.ll"), ("object", .str "runtime.o")]),
    ("driver", .str (if toolchain.isSome then "leanc" else "host-cc")),
    ("link_arguments", .arr shown),
    ("link_inputs", .obj #[
      ("sha256", .obj (s.digests.map fun (name,digest) => (name, .str digest))),
      ("lean_toolchain", (toolchain.map Json.str).getD .null)])]).bytes
  if System.Platform.isOSX then
    let path := s.path "native-build.json"
    Files.writeNew path text
    let options := #["-sectcreate", "__TEXT", "__vastitas"].flatMap (#["-Xlinker", ·])
    return (options.push "-Xlinker").map String.toUTF8 |>.push path
  else
    let path := s.path "native-build.s"
    Files.writeNew path (assembly text)
    return #[path]

end Vastitas.Host.Build
