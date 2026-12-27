import tests.common

namespace Vastitas.Test.UsabilityKernel

open Lean (Json toJson)
open System (FilePath)

/-- The frontend's request for the flat unit `source`; its declarations are in
`common::flat_module`. -/
def request (source : String) : IO Json := do
  Test.request source "kernel-usability.vast"

def check (raw : Json) : IO Json := do
  let response ← kernel raw "check"
  expect! response["version"] == raw["version"]
  return response

partial def diagnostic (response : Json) (code : String) : IO Json := do
  expect! response["ok"] == false, s!"{response.compress}"
  let diagnostics ← response["diagnostics"].items
  expect! diagnostics.size == 1, s!"{response.compress}"
  let diagnostic ← diagnostics[0]?.must
  expect! diagnostic["code"] == code, s!"{response.compress}"
  expect! diagnostic["notes"].isArray, s!"{response.compress}"
  return diagnostic

@[test] def checking_budget_diagnostic_does_not_depend_on_an_unrelated_generic : IO Unit := do
  let mut source := "fn main() -> Int {\n"
  for i in [0:4095] do
    source := source ++ s!"let x{i} = 1;\n"
  source := source ++ "0\n}"
  let first ← diagnostic (← check (← request source)) "E_LIMIT"
  source := source ++ "\nfn unrelated() domain();"
  let second ← diagnostic (← check (← request source)) "E_LIMIT"
  expect! first["message"] == second["message"]
  expect! first["span"] == second["span"]
  expect! (← first["message"].text).contains "checking budget of 4096 units"

@[test] def frontend_and_kernel_use_the_same_name_violation_codes : IO Unit := do
  let base := "fn f(x: Int) -> Int { let y = x; y }"
  for (source, field, name, code) in #[
    ("fn f(x: Int) -> Int { let f = x; f }", "binder", "f", "E_SHADOW"),
    ("fn f(x: Int) -> Int { let int = x; x }", "binder", "int", "E_RESERVED"),
    ("fn f(x: Int) -> Int { let y = absent; y }", "value", "absent", "E_NAME")] do
    expect! (← (← flatErrors source "source.vast")[0]?.must).code == code
    let raw ← Place.of (← request base)
    if field == "binder" then
      (flatModule raw)["functions"][0]["body"]["statements"][0]["name"].set (toJson name)
    else
      (flatModule raw)["functions"][0]["body"]["statements"][0]["value"]["name"].set (toJson name)
    discard <| diagnostic (← check (← raw.get)) code
  let raw ← Place.of (← request "fn present(x) domain(); fn present(x: Int) -> Int { x }")
  (flatModule raw)["methods"][0]["name"].set (json% "missing")
  discard <| diagnostic (← check (← raw.get)) "E_NAME"

@[test] def forged_ir_cannot_bypass_the_natural_to_integer_contract : IO Unit := do
  let raw ← Place.of (← request "fn convert(n: Nat) -> Int { int(n) }")
  let span ← (flatModule raw)["functions"][0]["body"]["result"]["span"].get
  expect! (← check (← raw.get))["ok"] == true
  let different ← Place.of (← raw.get)
  different["root_source"]["text"].set (json% "fn convert(n: Nat) -> Int { 0      }")
  discard <| diagnostic (← check (← different.get)) "E_FUNCTION_SOURCE"
  (flatModule raw)["functions"][0]["params"][0]["ty"]["name"].set (json% "Int")
  let d ← diagnostic (← check (← raw.get)) "E_TYPE"
  expect! d["message"] == "expected Nat, found Int"
  expect! d["notes"] == json% []
  (flatModule raw)["functions"][0]["body"]["result"]["args"].set (json% [])
  let d ← diagnostic (← check (← raw.get)) "E_ARITY"
  expect! d["message"] == "int expects 1 argument, found 0"
  expect! d["span"] == span

@[test] def source_reserved_keywords_are_also_rejected_in_forged_ir : IO Unit := do
  for name in #["return", "while", "for", "loop", "mut", "int"] do
    let raw ← Place.of (← request "fn harmless() -> Int { 0 }")
    (flatModule raw)["functions"][0]["name"].set (toJson name)
    let d ← diagnostic (← check (← raw.get)) "E_RESERVED"
    expect! (← d["message"].text).contains "reserved"

@[test] def named_endpoint_notes_are_deduplicated_and_aliases_keep_identity : IO Unit := do
  let source :=
      "fn main() -> Int {\n let X = Affine(RationalBase, 2);\n let Alias = X;\n let Y = Affine(RationalBase, 2);\n let p = apply(id(Alias), origin(Y));\n 0\n}"
  let d ← diagnostic (← check (← request source)) "E_ENDPOINT"
  expect! d["message"] ==
        "apply requires a point with target X (the map's source), but the supplied point has target Y",
    s!"{d.compress}"
  let notes ← d["notes"].items
  expect! notes.size == 2, s!"{d.compress}"
  expect! (← notes[0]?.must)["span"]["line"] == 2
  expect! (← notes[1]?.must)["span"]["line"] == 4
  expect! (← notes.allM (fun note => do return (← note["message"].text).contains "Affine"))
  let source := source.replace "origin(Y)" "origin(X)"
  expect! (← check (← request source))["ok"] == true

@[test] def generative_constructions_keep_their_own_introduction_reason : IO Unit := do
  let examples :=
      #[
        ("fn create() -> Scheme { Affine(RationalBase, 2) }\nfn main() -> Int {\n let X = create();\n let Y = create();\n let p: Point<X, Base(RationalBase)> = origin(Y);\n 0\n}",
         "function call 'create'",
         3,
         4),
        ("fn main() -> Int {\n let X = Affine(RationalBase, 2);\n let package = pack { scheme: X, point: origin(X) };\n unpack package as { scheme: A, point: p };\n unpack package as { scheme: B, point: q };\n let r: Point<A, Base(RationalBase)> = q;\n 0\n}",
         "unpack",
         4,
         5),
        ("fn main() -> Int {\n let X = Affine(RationalBase, 2);\n let Y = Affine(RationalBase, 2);\n let Z = if true { X } else { Y };\n let p: Point<X, Base(RationalBase)> = origin(Z);\n 0\n}",
         "if merge of distinct objects",
         2,
         4)]
  for (source, reason, firstLine, secondLine) in examples do
    let d ← diagnostic (← check (← request source)) "E_TYPE"
    let notes ← d["notes"].items
    expect! notes.size == 2, s!"{d.compress}"
    expect! (← notes[0]?.must)["span"]["line"] == firstLine, s!"{d.compress}"
    expect! (← notes[1]?.must)["span"]["line"] == secondLine, s!"{d.compress}"
    expect! (← notes.anyM (fun note => do return (← note["message"].text).contains reason)),
      s!"{d.compress}"

@[test] def anonymous_and_escaped_objects_have_source_locations : IO Unit := do
  let source :=
      "fn main() -> Int {\n let p = origin(Affine(RationalBase, 2));\n let f = id(Affine(RationalBase, 2));\n let q = apply(f, p);\n 0\n}"
  let d ← diagnostic (← check (← request source)) "E_ENDPOINT"
  let message ← d["message"].text
  expect! message.contains "Scheme from Affine at 2:", s!"{d.compress}"
  expect! message.contains "Scheme from Affine at 3:", s!"{d.compress}"
  expect! !message.contains "Scheme#", s!"{d.compress}"
  let notes ← d["notes"].items
  expect! notes.size == 3
  expect! (← (← notes[2]?.must)["message"].text).contains "bind the object once"
  let source :=
      "fn main() -> Int {\n let p = {\n let Hidden = Affine(RationalBase, 2);\n origin(Hidden)\n };\n 0\n}"
  let d ← diagnostic (← check (← request source)) "E_ESCAPE"
  expect! (← d["message"].text).contains "Point<Hidden,"
  let notes ← d["notes"].items
  expect! notes.size == 1
  expect! (← notes[0]?.must)["span"]["line"] == 3

@[test] def dependent_parameter_notes_refer_to_the_parameter_declarations : IO Unit := do
  let source := "fn bad(X: Scheme, Y: Scheme) -> Point<X, Base(RationalBase)> { origin(Y) }"
  let d ← diagnostic (← check (← request source)) "E_TYPE"
  let notes ← d["notes"].items
  expect! notes.size == 2
  for (note, name) in notes.zip #["X", "Y"] do
    expect! (← note["message"].text).contains "parameter"
    expect! note["span"]["start"] == (← (source.offset? name).must)

def explained (source : String) : IO Json := do
  diagnostic (← check (← request source)) "E_ENDPOINT"

@[test] def rejected_apply_names_the_point_target_and_the_map_source : IO Unit := do
  -- The #602 reproduction: equal dimensions never identify X and Y.
  let source :=
      "fn main() -> Int {\n    let X = Affine(RationalBase, 3);\n    let Y = Affine(RationalBase, 3);\n    let point_x = origin(X);\n    let crossed = apply(id(Y), point_x);\n    0\n}"
  let d ← explained source
  expect! d["message"] ==
        "apply requires a point with target Y (the map's source), but the supplied point has target X",
    s!"{d.compress}"
  expect! d["span"]["line"] == 5, s!"{d.compress}"
  expect! d["span"]["column"] == 19, s!"{d.compress}"
  let notes ← d["notes"].items
  expect! notes.size == 2, s!"{d.compress}"
  for (note, (name, line)) in notes.zip #[("Y", 3), ("X", 2)] do
    expect! note["span"]["line"] == line, s!"{d.compress}"
    expect! note["message"] == s!"object {name} was introduced here by Affine", s!"{d.compress}"
  expect! (← check (← request (source.replace "id(Y)" "id(X)")))["ok"] == true

@[test] def rejected_compose_names_the_disagreeing_intermediate_endpoints : IO Unit := do
  let d ← explained
      "fn main() -> Int { let X = Affine(RationalBase, 2); let Y = Affine(RationalBase, 2); let f = compose(id(X), id(Y)); 0 }"
  expect! d["message"] ==
        "compose requires a second map with target X (the first map's source), but the supplied second map has target Y",
    s!"{d.compress}"
  expect! (← d["notes"].items).size == 2, s!"{d.compress}"
  -- Objects over different coefficient markers also name that difference.
  let d ← explained
      "fn main() -> Int { let X = Affine(RationalBase, 2); let Y = Affine(CInfReal, 2); let f = compose(id(X), id(Y)); 0 }"
  expect! d["message"] ==
        "compose requires a second map with target X (the first map's source), but the supplied second map has target Y, whose coefficient marker CInfReal differs from RationalBase",
    s!"{d.compress}"

@[test] def family_failures_are_not_reported_as_endpoint_disagreements : IO Unit := do
  for (call, message, notes) in #[
    ("apply(origin(X), origin(X))",
     "apply requires a map of family Morphism, but the supplied map has family Point",
     1),
    -- Every check fails here; the first operand's family is reported first.
    ("apply(origin(X), id(Y))",
     "apply requires a map of family Morphism, but the supplied map has family Point",
     2),
    ("apply(id(X), id(Y))",
     "apply requires a point of family Point, but the supplied point has family Morphism",
     2),
    ("compose(id(X), origin(Y))",
     "compose requires a second map of family Morphism, but the supplied second map has family Point",
     2)
  ] do
    let d ← explained
        s!"fn main() -> Int \{ let X = Affine(RationalBase, 2); let Y = Affine(RationalBase, 2); let p = {call}; 0 }"
    expect! d["message"] == message, s!"{d.compress}"
    expect! (← d["notes"].items).size == notes, s!"{d.compress}"

@[test] def tampered_primitive_calls_remain_rejected_with_the_same_explanation : IO Unit := do
  let raw ← Place.of (← request
      "fn main() -> Int { let X = Affine(RationalBase, 2); let Y = Affine(RationalBase, 2); let p = apply(id(X), origin(X)); 0 }")
  expect! (← check (← raw.get))["ok"] == true
  let call := "/packages/0/modules/0/functions/0/body/statements/2/value"
  let point ← raw.pointer s!"{call}/args/1/args/0"
  expect! (← point["name"].get) == Json.str "X"
  point["name"].set (json% "Y")
  let d ← diagnostic (← check (← raw.get)) "E_ENDPOINT"
  expect! d["message"] ==
        "apply requires a point with target X (the map's source), but the supplied point has target Y",
    s!"{d.compress}"
  (← raw.pointer call)["callee"].set (json% "compose")
  let d ← diagnostic (← check (← raw.get)) "E_ENDPOINT"
  expect! d["message"] ==
        "compose requires a second map of family Morphism, but the supplied second map has family Point",
    s!"{d.compress}"

end Vastitas.Test.UsabilityKernel
