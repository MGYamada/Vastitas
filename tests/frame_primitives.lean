import tests.common

/-! The frame primitives of Stage 4 (#759) through the public source path,
with the emit corpus program `tests/emit_corpus/frame-primitives`. The
frontend parses each form into the binding that the kernel decodes; these
tests capture the wire and submit it to the kernel, which checks the frame
bindings and runs the program. -/
namespace Vastitas.Test.FramePrimitives

open Lean (Json toJson)
open System (FilePath)

def MANIFEST : IO String := read "tests/emit_corpus/frame-primitives/Vastitas.toml"

def MAIN : IO String := read "tests/emit_corpus/frame-primitives/main.vast"

def package : IO Scratch := do
  let s ← Scratch.empty "frame primitives"
  discard <| s.write "Vastitas.toml" (← MANIFEST)
  discard <| s.write "main.vast" (← MAIN)
  return s

/-- The wire that the frontend sends for the program. -/
def request (s : Scratch) : IO Json := do
  s.captured "Vastitas.toml" currentProtocol

/-- JSON pointer to the binding of the named primitive declaration. -/
def bindingPointer (raw : Json) (name : String) : IO String := do
  let #[module] ← raw["packages"][0]["modules"].items | throw <| IO.userError "one module expected"
  let index ← ((← module["indexed_declarations"].items).findIdx?
      (fun (d : Json) => d["name"] == name)).mustOr s!"no declaration {name}"
  expect! module["indexed_declarations"][index]["kind"] == "primitive", name
  return s!"/packages/0/modules/0/indexed_declarations/{index}/binding"

/-- The program declares every frame primitive, and the kernel accepts it. -/
@[test] def frame_primitives_decode_and_the_kernel_accepts_them : IO Unit := do
  let raw ← request (← package)
  let mut frameOps ← primitiveOperations
  frameOps := frameOps.filter (·.startsWith "frame_")
  let declared :=
      ((← raw["packages"][0]["modules"][0]["indexed_declarations"].items).filter
              (fun (d : Json) => d["kind"] == "primitive")).filterMap (·["binding"]["op"].text?)
  for op in frameOps do
    expect! declared.contains op, s!"the program declares no {op}"
  let response ← kernel raw "check"
  expect! response["ok"] == true, s!"{response.compress}"

/-- A natural field is an unsigned decimal string of at most 64 digits on the
wire, and every field of a frame binding is required: anything else is a
protocol error of the kernel's decoder, whatever the frontend would send. -/
@[test] def raw_wire_rejects_forged_frame_bindings : IO Unit := do
  let raw ← request (← package)
  let first ← bindingPointer raw "first"
  let entry ← bindingPointer raw "entry_01"
  let encode ← bindingPointer raw "enc_b"
  let matrix ← bindingPointer raw "matrix_bl"
  expect! (← raw.pointer s!"{first}/index") == Json.str "0"
  expect! (← raw.pointer s!"{entry}/row") == Json.str "0"
  expect! (← raw.pointer s!"{entry}/column") == Json.str "1"
  let forged := fun (path : String) (value : Json) => do
    let changed ← Place.of raw
    (← changed.pointer path).set value
    return changed
  for value in #[
    json% 0,
    json% "-1",
    json% "x",
    json% "1.5",
    json% "",
    toJson ("9".times 65),
    Json.null] do
    for path in #[s!"{first}/index", s!"{entry}/row", s!"{entry}/column"] do
      assertWireRejected (← kernel (← (← forged path value).get) "check-entry") "E_PROTOCOL"
  for (binding, field) in #[
    (encode, "frame"),
    (matrix, "source"),
    (matrix, "target"),
    (first, "index"),
    (entry, "column")] do
    let missing ← Place.of raw
    discard <| (← (← missing.pointer binding).erase field).mustOr s!"no field {field}"
    assertWireRejected (← kernel (← missing.get) "check-entry") "E_PROTOCOL"

/-- Once the kernel checks the frame bindings, the program checks, builds and
exits with 42 (#836): each observation of `main` adds its own power of two.
The name is cited by docs/spec/std-geometry-frame.toml. -/
@[test] def frame_program_checks_builds_and_exits_with_42 : IO Unit := do
  let s ← package
  success (← (← cli).within s.path |>.args #["check", "--manifest-path", "Vastitas.toml"] |>.output)
  let output := s.path / "program"
  success
      (← (← cli).within s.path
          |>.args #["build", "--manifest-path", "Vastitas.toml", "-o"]
          |>.arg output
          |>.output)
  let result ← (Command.new output).output
  expect! (← ran result) == exits 42

end Vastitas.Test.FramePrimitives
