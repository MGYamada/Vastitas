import tests.common

/-! Stage 4 (#759) frame and `nature::dimension` declarations through the
public source path. The frontend parses each form into the wire record that
the kernel decodes; these tests capture the wire and submit it to the
kernel, which checks them. -/
namespace Vastitas.Test.FrameDimensionDeclarations

open Lean (Json toJson)
open System (FilePath)

def MANIFEST : IO String := read "tests/fixtures/frame-dimension-declarations/Vastitas.toml"

def MAIN : IO String := read "tests/fixtures/frame-dimension-declarations/main.vast"

/-- Each declaration form alone in a package, with the frontend's only other
item `fn main`. Paths are unresolved on the wire; the kernel resolves them. -/
def LONE_FORMS : Array String := #[
    "indexed family Frame(object(CInfAffine)) = frame constraints(canonical(0));",
    "indexed family Coords(frame(Frame)) = frame_vector;",
    "indexed family CoCoords(frame(Frame)) = frame_covector;",
    "indexed family FrameMap(frame(Frame), frame(Frame)) = frame_map;",
    -- A frame parameter alone makes a family a Stage 4 form.
    "indexed family Tokens(frame(Frame)) = token constraints();",
    "indexed family Reading(object(CInfAffine)) = reading constraints(canonical(0));",
    "indexed family PhysicalMetric(object(CInfAffine)) = physical_metric constraints(canonical(0));",
    "indexed frame b: Frame<X> = columns((1, 0), (1, 2));",
    "indexed frame e: Frame<X> = coordinates;",
    "indexed base_dimension L;",
    "indexed quantity Ratio = 1;",
    "indexed reading phys: Reading<C> = (x: Length, t: Time);",
    "indexed scale l0 = 3 of Length;",
    "indexed physical PE: PhysicalMetric<C> = interpret(E, reading = phys, euclidean);"
  ]

def package (main : String) : IO Scratch := do
  let s ← Scratch.empty "frame dimension declarations"
  discard <| s.write "Vastitas.toml" (← MANIFEST)
  discard <| s.write "main.vast" main
  return s

def check (s : Scratch) : IO Output := do
  s.checkManifest "Vastitas.toml"

/-- The wire that the frontend sends for `s`, which must use `version`. -/
def request (s : Scratch) (version : Nat) : IO Json := do
  s.captured "Vastitas.toml" version

/-- The named declaration of the package's only module. -/
def declaration (raw : Json) (name : String) : IO Json := do
  let #[module] ← raw["packages"][0]["modules"].items | throw <| IO.userError "one module expected"
  ((← module["indexed_declarations"].items).find?
      (fun (d : Json) => d["name"] == name)).mustOr s!"no declaration {name}"

def p (name : String) : Json := json% {"path": [$(name)]}

/-- The kernel decodes the whole request and accepts the valid program. -/
def decoded (response : Json) : IO Unit := do
  expect! response["ok"] == true, s!"{response.compress}"

/-- Every frame and nature declaration decodes in the current envelope. -/
@[test] def frame_and_nature_declarations_decode_in_the_current_envelope : IO Unit := do
  for form in LONE_FORMS do
    let raw ← request (← package s!"{form}\nfn main() -> Int \{ 0 }\n") currentProtocol
    -- The record decodes; its unresolved paths are the kernel's next
    -- rejection.
    let response ← kernel raw "check"
    expect! response["diagnostics"][0]["code"] != "E_PROTOCOL", s!"{form}: {response.compress}"

/-- The frontend sends the declarations of the fixture as their documented
wire records, with the common fields of every indexed declaration. -/
@[test] def the_fixture_wire_carries_the_frame_and_nature_records : IO Unit := do
  let raw ← request (← package (← MAIN)) currentProtocol
  let n := fun (value : String) => json% {"op": "natural", "value": $(value)}
  let record := fun (name : String) => do
    let value ← Place.of (← declaration raw name)
    expect! (← value["span"].get).isObject, name
    removeSpans value
    return value
  expect! (← (← record "Coords").get) ==
      json% {"kind": "family",
       "name": "Coords",
       "public": false,
       "parameters": [{"kind": "frame", "family": $(p "Frame")}],
       "constraints": [],
       "representation": "frame_vector"}
  expect! (← (← record "r").get) ==
      json% {"kind": "frame",
       "name": "r",
       "public": false,
       "family": $(p "Frame"),
       "indices": [$(p "Plane")],
       "columns": {"kind": "columns",
        "columns": [[$(n "1"), $(n "0")], [{"op": "coordinate", "name": "x"}, $(n "2")]]},
       "inverse": {"kind": "columns",
        "columns": [[$(n "1"), $(n "0")],
         [{"op": "product",
           "factors": [{"op": "fraction", "numerator": "-1", "denominator": "2"},
            {"op": "coordinate", "name": "x"}]},
          {"op": "fraction", "numerator": "1", "denominator": "2"}]]}}
  expect! (← (← record "z").get) ==
      json% {"kind": "frame",
       "name": "z",
       "public": false,
       "family": $(p "Frame"),
       "indices": [$(p "Pt")],
       "columns": {"kind": "columns", "columns": []},
       "inverse": null}
  expect! (← (← record "e")["columns"].get) == json% {"kind": "coordinates"}
  expect! (← (← record "L").get) == json% {"kind": "base_dimension", "name": "L", "public": false}
  expect! (← (← record "Speed")["dimension"].get) ==
      json% [{"base": $(p "L"), "exponent": "1"}, {"base": $(p "T"), "exponent": "-1"}]
  expect! (← (← record "Ratio")["dimension"].get) == json% []
  expect! (← (← record "phys").get) ==
      json% {"kind": "reading",
       "name": "phys",
       "public": false,
       "family": $(p "Reading"),
       "indices": [$(p "Chart")],
       "quantities": [{"coordinate": "x", "quantity": $(p "Length")},
        {"coordinate": "t", "quantity": $(p "Time")}]}
  expect! (← (← record "h").get) ==
      json% {"kind": "scale",
       "name": "h",
       "public": false,
       "quantity": $(p "Length"),
       "magnitude": {"op": "fraction", "numerator": "1", "denominator": "2"}}
  let one := json% {"coefficient": $(n "1"), "factors": []}
  let zero := json% {"coefficient": $(n "0"), "factors": []}
  expect! (← (← record "PM").get) ==
      json% {"kind": "physical_metric",
       "name": "PM",
       "public": false,
       "family": $(p "PhysicalMetric"),
       "indices": [$(p "Chart")],
       "metric": $(p "M"),
       "reading": $(p "phys"),
       "value": [{"base": $(p "L"), "exponent": "2"}],
       "entries": {"kind": "gram",
        "rows": [[$(one), $(zero)],
         [$(zero),
          {"coefficient": {"op": "neg", "operand": $(n "1")},
           "factors": [{"scale": $(p "c"), "exponent": "2"}]}]]}}
  expect! (← (← record "PN")["value"].get) == json% []
  expect! (← (← record "PN")["entries"].get) ==
      json% {"kind": "normalized",
       "scales": [{"coordinate": "x", "scale": $(p "l0")}, {"coordinate": "t", "scale": $(p "t0")}]}
  expect! (← (← record "PE")["entries"].get) == json% {"kind": "euclidean"}

/-- The kernel decodes and accepts the whole fixture, and also the fixture
without its frames. -/
@[test] def the_kernel_decodes_the_frame_and_nature_records : IO Unit := do
  let raw ← request (← package (← MAIN)) currentProtocol
  decoded (← kernel raw "check")
  let frameless :=
      String.join (((← MAIN).textLines.filter (fun line => !line.startsWith "indexed frame ")).map
          (fun line => s!"{line}\n")).toList
  expect! (← MAIN).textLines.size - frameless.textLines.size == 4
  decoded (← kernel (← request (← package frameless) currentProtocol) "check")

/-- The kernel checks frame and nature declarations, and the fixture is a valid
program. -/
@[test] def the_fixture_checks_once_the_kernel_checks_frames_and_dimensions : IO Unit := do
  success (← check (← package (← MAIN)))

/-- The Stage 4 words are reserved nowhere: programs that use them as names of
functions, parameters and bindings check as before. -/
@[test] def stage4_words_remain_names_through_the_kernel : IO Unit := do
  let WORDS := #[
    "frame",
    "quantity",
    "reading",
    "scale",
    "physical",
    "base_dimension",
    "columns",
    "coordinates",
    "inverse",
    "interpret",
    "normalized",
    "euclidean",
    "of",
    "value"]
  let functions := String.join (WORDS.map (fun w => s!"fn {w}(n: Int) -> Int \{ n }\n")).toList
  let calls := WORDS.map (fun w => s!"{w}(1)")
  let named := s!"{functions}fn main() -> Int \{ {calls.joined " + "} }\n"
  let parameters := WORDS.map (fun w => s!"{w}: Int")
  let lets := String.join (WORDS.map (fun w => s!"let {w} = 1; ")).toList
  let bound :=
      s!"fn all({parameters.joined ", "}) -> Int \{ {WORDS.joined
          " + "} }\nfn main() -> Int \{ {lets}all({WORDS.joined ", "}) }\n"
  for source in #[named, bound] do
    success (← Test.check source "names.vast")

end Vastitas.Test.FrameDimensionDeclarations
