import tests.common

/-! The spectral primitives of Stage 5 (#806) through the public source path,
with the emit corpus program `tests/emit_corpus/spectral-primitives`: the
invariants `trace_power` and `char_coefficient` as smooth maps, and the
observations `annihilates`, `action_entry`, `on_branch`,
`branch_differential` and `branch_projector`. The frontend parses each form
into the binding that the kernel decodes; these tests capture the wire,
submit it to the kernel, which checks the spectral bindings, and build and
run the program, whose `main` adds its own power of two for each group of
observations that fails. -/
namespace Vastitas.Test.SpectralPrimitives

open Lean (Json toJson)
open System (FilePath)

def MANIFEST : IO String := read "tests/emit_corpus/spectral-primitives/Vastitas.toml"

def MAIN : IO String := read "tests/emit_corpus/spectral-primitives/main.vast"

/-- The five observations of the table. -/
def OBSERVATIONS : Array String :=
  #["annihilates", "action_entry", "on_branch", "branch_differential", "branch_projector"]

def package (main : String) : IO Scratch := do
  let s ← Scratch.empty "spectral primitives"
  discard <| s.write "Vastitas.toml" (← MANIFEST)
  discard <| s.write "main.vast" main
  return s

/-- The wire that the frontend sends for the program, of the current protocol. -/
def request (s : Scratch) : IO Json := do
  s.captured "Vastitas.toml" currentProtocol

/-- `MAIN` with the line `from` replaced by `to`. -/
def replaced (from' : String) (to : String) : IO String := do
  expect! ((← MAIN).textLines.filter (fun line => line == from')).size == 1, from'
  return String.join (((← MAIN).textLines.map (fun line => if line == from' then to else line)).map
          (fun line => s!"{line}\n")).toList

/-- `MAIN` with `extra` before `fn verdict`. -/
def with' (extra : String) : IO String := do
  return (← MAIN).replaceFirst "fn verdict" s!"{extra}\nfn verdict"

/-- JSON pointer to the named declaration. -/
def pointer (raw : Json) (name : String) : IO String := do
  let #[module] ← raw["packages"][0]["modules"].items | throw <| IO.userError "one module expected"
  let index ← ((← module["indexed_declarations"].items).findIdx?
      (fun (d : Json) => d["name"] == name)).mustOr s!"no declaration {name}"
  return s!"/packages/0/modules/0/indexed_declarations/{index}"

/-- `raw` with the field at `path` below the named declaration set to `value`. -/
def forged (raw : Json) (name : String) (path : String) (value : Json) : IO Json := do
  let changed ← Place.of raw
  (← changed.field s!"{(← pointer raw name)}{path}").set value
  changed.get

/-- A path on the wire, as the frontend writes it: its segments. -/
def p (name : String) : Json := json% [$(name)]

/-- The program declares each observation, and the kernel accepts it. -/
@[test] def spectral_primitives_decode_and_check : IO Unit := do
  let raw ← request (← package (← MAIN))
  let declared :=
      ((← raw["packages"][0]["modules"][0]["indexed_declarations"].items).filter
              (fun (d : Json) => d["kind"] == "primitive")).filterMap (·["binding"]["op"].text?)
  let table ← primitiveOperations
  for op in OBSERVATIONS do
    expect! table.any (fun o => o == op), s!"{op} is not in the table"
    expect! declared.contains op, s!"the program declares no {op}"
  let response ← kernel raw "check"
  expect! response["ok"] == true, s!"{response.compress}"

/-- The wire carries no embedded declaration: the kernel fills every
endomorphism, spectrum and branch that a binding names from the
declarations, and recomputes the image of an invariant. A row, a
certificate, a localization or a map on the wire is an unknown field, and
each forgery is a protocol error of the kernel's decoder. -/
@[test] def raw_wire_rejects_embedded_spectral_data : IO Unit := do
  let raw ← request (← package (← MAIN))
  let forgeries := #[
        ("ann_j", "/binding/rows", json% []),
        ("ann_j", "/binding/characteristic", json% []),
        ("act_j", "/binding/adjugate", json% []),
        ("on", "/binding/localize", json% {"op": "natural", "value": "1"}),
        ("dlambda", "/binding/witness", json% {"op": "natural", "value": "1"}),
        ("p12", "/binding/exponent", json% "1"),
        ("p12", "/binding/quotient", json% []),
        ("tr2", "/definition/map", json% []),
        ("tr2", "/definition/image", json% []),
        ("c0", "/definition/characteristic", json% []),
        -- Fields of the wrong kind.
        ("act_j", "/binding/row", json% 0),
        ("p12", "/binding/column", json% 1),
        ("ann_j", "/binding/element", json% "t - 2"),
        ("on", "/binding/branch", json% "B")
      ]
  for (name, path, value) in forgeries do
    let response ← kernel (← forged raw name path value) "check-entry"
    assertWireRejected response "E_PROTOCOL"

/-- A forged reference on the wire decodes, and the kernel judges it: an
observation that names a declaration of the wrong kind is `E_SPECTRAL`,
and a family or a line of the wrong kind is the `E_TYPE` of the
declaration audit, naming the family or the line. -/
@[test] def raw_wire_forgeries_of_references_are_rejected_by_the_kernel : IO Unit := do
  let raw ← request (← package (← MAIN))
  let cases :=
      #[
        ("ann_j", "/binding/spectrum/path", p "B", "E_SPECTRAL", "is not a spectrum declaration"),
        ("on", "/binding/branch/path", p "S", "E_SPECTRAL", "is not a branch declaration"),
        ("tr2",
         "/definition/endomorphism/path",
         p
             "S",
         "E_SPECTRAL",
         "which is not an endomorphism declaration"),
        ("c0",
         "/definition/spectrum/path",
         p
             "H",
         "E_SPECTRAL",
         "which is not a spectrum declaration"),
        ("dlambda",
         "/binding/cotangent/path",
         p
             "Tangent",
         "E_TYPE",
         "the family `spectral_primitives::Tangent` of the `branch_differential` primitive `spectral_primitives::dlambda` must have the representation `cotangent`"),
        ("on",
         "/binding/line/path",
         p
             "Plane",
         "E_TYPE",
         "the line `spectral_primitives::Plane` of the `on_branch` primitive `spectral_primitives::on` must be a smooth object of dimension 1"),
        ("p12",
         "/binding/map_family/path",
         p
             "Cotangent",
         "E_TYPE",
         "the family `spectral_primitives::Cotangent` of the `branch_projector` primitive `spectral_primitives::p12` must have the representation `smooth`")]
  for (name, path, value, code, message) in cases do
    let response ← kernel (← forged raw name path value) "check"
    expect! response["ok"] == false, s!"{name}{path}: {response.compress}"
    expect! response["diagnostics"][0]["code"] == code, s!"{name}{path}: {response.compress}"
    let text ← response["diagnostics"][0]["message"].text
    expect! text.contains message, s!"{name}{path}: {text}"

/-- The static operands of an observation are checked where it is
declared or called: a cotangent family of the wrong variance or a line of
the wrong dimension at the declaration, a point of another object or a
value in another object than the declared line at the call. -/
@[test] def spectral_operands_are_checked_at_their_declaration_and_call : IO Unit := do
  let dlambda :=
      "indexed primitive dlambda = branch_differential(Smooth, Cotangent, Line, branch = B);"
  let on := "indexed primitive on = on_branch(Smooth, Line, branch = B);"
  for (from', to, message) in #[
    (dlambda,
     "indexed primitive dlambda = branch_differential(Smooth, Tangent, Line, branch = B);",
     "must have the representation `cotangent`"),
    (on,
     "indexed primitive on = on_branch(Smooth, Plane, branch = B);",
     "the line `spectral_primitives::Plane` of the `on_branch` primitive `spectral_primitives::on` must be a smooth object of dimension 1")] do
    let stderr ← expectCode (← (← package (← replaced from' to)).checkManifest "Vastitas.toml")
        "E_TYPE"
    expect! stderr.contains message, s!"{to}: {stderr}"
  for (body, message) in #[
    ("ann_zero(plane_at(3, 4))",
     "ann_zero requires a point with target Pt (the spectrum's object), but the supplied point has target Plane"),
    ("on(pt_at(), line_at(5))",
     "on requires a point with target Plane (the branch's object), but the supplied point has target Pt"),
    ("on(plane_at(3, 4), plane_at(5, 0))",
     "on requires a value with target Line (the primitive's declared line), but the supplied value has target Plane")] do
    let stderr ← expectCode
        (← (← package (← with' s!"fn bad() -> Bool \{ {body} }")).checkManifest "Vastitas.toml")
        "E_ENDPOINT"
    expect! stderr.contains message, s!"{body}: {stderr}"

/-- The program checks, builds and shows `failures = 0`: each group of
observations of `main` adds its own power of two to `failures` when it
fails, and `main` exits with status 1 when `failures` is not 0. -/
@[test] def spectral_program_checks_builds_and_shows_no_failure : IO Unit := do
  let s ← package (← MAIN)
  success (← (← cli).within s.path |>.args #["check", "--manifest-path", "Vastitas.toml"] |>.output)
  expect! (← s.buildAndRun "Vastitas.toml") == shows #["failures = 0"]

/-- The exit status of a build of `main`; what `show!` writes is not read. -/
def status (main : String) : IO Int := do
  return (← (← package main).buildAndRun "Vastitas.toml").status

/-- `branch_projector` (#864) and `average_at` (#866) natively: the program
exits with status 0, so each entry on the branch and the average on the
chart read their reduced fractions, and each entry off the branch and the
average off the chart read `(0, 0)`. A wrong expected value on either side
makes it exit with status 1. -/
@[test] def projector_entries_and_averages_decide_the_exit_status : IO Unit := do
  expect! (← status (← MAIN)) == 0
  for (from', to) in #[
    ("reads(p12(p, line_at(5)), 2, 5)", "reads(p12(p, line_at(5)), 2, 1)"),
    ("reads(p12(p, line_at(4)), 0, 0)", "reads(p12(p, line_at(4)), 0, 1)"),
    ("reads(avg(p), 8, 25)", "reads(avg(p), 8, 1)"),
    ("reads(avg(z), 0, 0)", "reads(avg(z), 0, 1)")] do
    expect! (← status (← checkedReplace (← MAIN) from' to)) == 1, to

end Vastitas.Test.SpectralPrimitives
