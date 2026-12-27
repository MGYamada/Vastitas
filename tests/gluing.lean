import tests.common

/-! The Stage 7 (#878) source forms through the public source path: glued
objects, covers, and separation, manifold and projective claims, in the
Zariski site of presented objects and in the smooth site of `Affine(n)`
objects. The frontend parses each form into the wire record that the
kernel decodes; these tests capture the wire, check its records, submit it
to the kernel and forge it, and check, build and run the program that
glues the projective line over QQ and the real projective line. Stage 7
declarations have no runtime value, so they leave the generated code
unchanged. -/
namespace Vastitas.Test.Gluing

open Lean (Json toJson)
open System (FilePath)

def MANIFEST : String :=
  "[package]\nedition = \"2026\"\nname = \"gluing\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n"

/-- The charts of both sites, with the Stage 2 transition of #104 as declared
morphisms, which the entry point uses. -/
def CHARTS : String := "// The charts of the projective line over QQ and of the real one (#878).
indexed marker QQ;
indexed implementation AffineQQ(QQ, presented_affine(rational)) capabilities();
indexed classification AffineScheme { parents(); domain(AffineQQ); };
indexed family Over(object(AffineScheme), object(AffineScheme), object(AffineScheme))
    = relative constraints(structural(0, 2), structural(1, 2));
indexed primitive compose = relative_compose(Over);
indexed primitive same = relative_equal(Over);
indexed affine SpecQQ(AffineQQ) = spec[];
indexed affine L1(AffineQQ) = spec[x] over SpecQQ;
indexed affine L2(AffineQQ) = spec[y] over SpecQQ;
indexed affine U1(AffineQQ) = localize(L1, x) inverse xi;
indexed affine U2(AffineQQ) = localize(L2, y) inverse yi;
indexed morphism there: Over<U1, U2, SpecQQ> = pullback(y -> xi, yi -> x);
indexed morphism back: Over<U2, U1, SpecQQ> = pullback(x -> yi, xi -> y);
indexed morphism stay: Over<U1, U1, SpecQQ> = identity;
indexed affine V1(AffineQQ) = localize(L1, x) inverse a;
indexed affine V2(AffineQQ) = localize(L2, y) inverse b;
indexed affine Line(AffineQQ) = spec[t] over SpecQQ;
indexed affine Dt(AffineQQ) = localize(Line, t) inverse u;
indexed affine Dmt(AffineQQ) = localize(Line, 1 - t) inverse w;
indexed marker CInfReal;
indexed implementation SmoothR(CInfReal, smooth_affine) capabilities();
indexed affine M1(SmoothR) = Affine(1)[x];
indexed affine M2(SmoothR) = Affine(1)[y];
"

/-- The Stage 7 declarations: ℙ¹ with its separation and its projective
claim, the doubled origin, a cover of the line, and the smooth opens and
ℝP¹ with its manifold claim. -/
def GLUING : String := "
indexed glued P(AffineQQ) = glue(U1, U2) by(y -> xi, yi -> x) inverse(x -> yi, xi -> y);
indexed separated sep = separated(P) by(xi -> L2::y);
indexed projective line = proj(P)[s, t] chart(L1, s, x) inverse(x -> t) chart(L2, t, y) inverse(y -> s);
indexed glued Doubled(AffineQQ) = glue(V1, V2) by(y -> x, b -> a) inverse(x -> y, a -> b);
indexed cover halves = cover(Line, Dt, Dmt) by(1, 1);
indexed affine W1(SmoothR) = localize(M1, x) inverse u;
indexed affine W2(SmoothR) = localize(M2, y) inverse v;
indexed glued RP1(SmoothR) = glue(W1, W2) by(y -> u, v -> x) inverse(x -> v, u -> y);
indexed manifold circle = manifold(RP1, 1) by(u -> M2::y);
"

/-- The entry point: the declared transition and its inverse compose to the
identity of U1. -/
def MAIN : String := "
fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(log: &mut StdErr) -> Int
        !{io.stderr(log)} {
        let inverse = if same(compose(back(), there()), stay()) { 1 } else { 0 };
        let shown = log.show_or_exit(inverse);
        if inverse == 1 { 0 } else { 1 }
    })
}
"

def package (main : String) : IO Scratch := do
  let s ← Scratch.empty "gluing"
  discard <| s.write "Vastitas.toml" MANIFEST
  discard <| s.write "main.vast" main
  return s

def check (s : Scratch) : IO Output := do
  s.checkManifest "Vastitas.toml"

def program (extra : String) : String := s!"{CHARTS}{GLUING}{extra}{MAIN}"

/-- The diagnostic of `extra` after the accepted program. -/
def rejected (extra : String) (code : String) : IO String := do
  expectCode (← check (← package (program extra))) code

def declaration (wire : Json) (name : String) : IO Json := do
  ((← wire["packages"][0]["modules"][0]["indexed_declarations"].items).find?
      (fun (d : Json) => d["name"] == name)).mustOr s!"no declaration {name}"

def withoutSpans (value : Json) : IO Json := do
  let value ← Place.of value
  removeSpans value
  value.get

def p (name : String) : Json := json% {"path": [$(name)]}

def coordinate (name : String) : Json := json% {"op": "coordinate", "name": $(name)}

def binding (name : String) (image : String) : Json :=
  json% {"name": $(name), "image": $(coordinate image)}

/-- Every Stage 7 form serializes to the record that the kernel decodes, and
a smooth open keeps the record of a principal open. -/
@[test] def the_stage7_forms_serialize_to_their_records : IO Unit := do
  let wire ← (← package (program "")).captured "Vastitas.toml" currentProtocol
  let record := fun (name : String) => do
    let record ← Place.of (← withoutSpans (← declaration wire name))
    let object := record
    discard <| object.erase "name"
    discard <| object.erase "public"
    return record
  expect! (← (← record "P").get) ==
      json% {"kind": "glued",
       "implementation": $(p "AffineQQ"),
       "opens": [$(p "U1"), $(p "U2")],
       "forward": [$(binding "y" "xi"), $(binding "yi" "x")],
       "inverse": [$(binding "x" "yi"), $(binding "xi" "y")]}
  expect! (← (← record "sep").get) ==
      json% {"kind": "separated", "glued": $(p "P"), "witness": $(binding "xi" "L2::y")}
  expect! (← (← record "circle").get) ==
      json% {"kind": "manifold",
       "glued": $(p "RP1"),
       "dimension": "1",
       "witness": $(binding "u" "M2::y")}
  expect! (← (← record "halves").get) ==
      json% {"kind": "cover",
       "object": $(p "Line"),
       "opens": [$(p "Dt"), $(p "Dmt")],
       "coefficients": [{"op": "natural", "value": "1"}, {"op": "natural", "value": "1"}]}
  expect! (← (← record "line").get) ==
      json% {"kind": "projective",
       "glued": $(p "P"),
       "homogeneous": ["s", "t"],
       "charts": [{"chart": $(p "L1"),
         "dehomogenized": "s",
         "image": $(coordinate "x"),
         "inverse": [$(binding "x" "t")]},
        {"chart": $(p "L2"),
         "dehomogenized": "t",
         "image": $(coordinate "y"),
         "inverse": [$(binding "y" "s")]}]}
  expect! (← (← record "W1")["kind"].get) == Json.str "affine_localization"
  expect! (← (← record "W1")["implementation"].get) == p "SmoothR"

/-- The acceptance program of Stage 7 checks, builds and runs. -/
@[test] def the_projective_line_checks_builds_and_runs : IO Unit := do
  expect! (← (← package (program "")).checkBuildAndRun "Vastitas.toml") == shows #["inverse = 1"]

/-- Stage 7 declarations are evidence with no runtime value: the kernel
emits the same code, byte for byte, with and without them. -/
@[test] def stage7_declarations_leave_the_generated_code_unchanged : IO Unit := do
  let emitted := fun (source : String) => do
    let response ← lowered (← (← package source).captured "Vastitas.toml" currentProtocol)
    return response.ir
  expect! (← emitted s!"{CHARTS}{GLUING}{MAIN}") == (← emitted s!"{CHARTS}{MAIN}")

/-- No function names a Stage 7 declaration as a value. -/
@[test] def a_stage7_declaration_is_not_a_value : IO Unit := do
  for (name, kind) in #[
    ("P", "a glued object"),
    ("sep", "a separation claim"),
    ("circle", "a manifold claim"),
    ("halves", "a cover"),
    ("line", "a projective claim"),
    ("W1", "a smooth open")] do
    let source := s!"{CHARTS}{GLUING}fn main() -> Int \{\n    let value = {name};\n    0\n}\n"
    let stderr ← expectCode (← check (← package source)) "E_TYPE"
    expect! stderr.contains s!"names {kind}, which is not a value", stderr

/-- The kernel decides every rule of the profile, with the code of its rule. -/
@[test] def stage7_rejections_have_their_codes : IO Unit := do
  for (extra, code, text) in #[
    ("indexed glued Three(AffineQQ) = glue(U1, U2, V1) by(y -> xi, yi -> x) inverse(x -> yi, xi -> y);\n",
     "E_GLUE",
     "exactly two charts"),
    ("indexed glued Same(AffineQQ) = glue(U1, V1) by(x -> xi, a -> x) inverse(x -> a, xi -> x);\n",
     "E_GLUE",
     "a gluing needs two charts"),
    ("indexed glued Half(AffineQQ) = glue(U1, U2) by(y -> 2 * xi, yi -> x) inverse(x -> yi, xi -> y);\n",
     "E_GLUE",
     "does not respect the target's relations"),
    ("indexed glued Flip(AffineQQ) = glue(U1, U2) by(y -> -xi, yi -> -x) inverse(x -> yi, xi -> y);\n",
     "E_GLUE",
     "not mutually inverse"),
    ("indexed glued Mixed(SmoothR) = glue(U1, U2) by(y -> xi, yi -> x) inverse(x -> yi, xi -> y);\n",
     "E_GLUE",
     "the smooth site"),
    ("indexed glued Mixed(AffineQQ) = glue(W1, W2) by(y -> u, v -> x) inverse(x -> v, u -> y);\n",
     "E_GLUE",
     "the Zariski site"),
    ("indexed separated no = separated(Doubled) by(a -> L2::y);\n", "E_GLUE", "inverse coordinate"),
    ("indexed separated no = separated(RP1) by(u -> M2::y);\n", "E_GLUE", "manifold("),
    ("indexed manifold no = manifold(RP1, 2) by(u -> M2::y);\n", "E_GLUE", "dimension 2"),
    ("indexed projective no = proj(Doubled)[s, t] chart(L1, s, x) inverse(x -> t) chart(L2, t, y) inverse(y -> s);\n",
     "E_GLUE",
     "disagree on the overlap"),
    ("indexed projective no = proj(P)[s, t] chart(L1, s, x) inverse(x -> t) chart(L2, s, y) inverse(y -> t);\n",
     "E_GLUE",
     "different coordinates"),
    ("indexed affine Dsq(AffineQQ) = localize(Line, t^2 + 1) inverse k;\n\
             indexed cover no = cover(Line, Dsq) by(1);\n", "E_GLUE", "do not combine the opens to 1"),
    ("indexed cover no = cover(Line, Dt, U1) by(1, 1);\n", "E_GLUE", "not of `gluing::Line`"),
    ("indexed glued Short(AffineQQ) = glue(U1, U2) by(y -> xi) inverse(x -> yi, xi -> y);\n",
     "E_AFFINE_COORDINATE",
     "exactly one image")] do
    let stderr ← rejected extra code
    expect! stderr.contains text, s!"{extra}: {stderr}"

/-- A witness is one binding, and a cover names its object. -/
@[test] def stage7_syntax_errors_are_reported : IO Unit := do
  for extra in #[
    "indexed separated no = separated(P) by(xi -> L2::y, yi -> L1::x);\n",
    "indexed cover no = cover() by();\n",
    "indexed manifold no = manifold(RP1, one) by(u -> M2::y);\n"] do
    discard <| rejected extra "E_PARSE"

/-- The kernel checks the wire records, not the frontend: forged images,
witnesses, coefficients, opens and chart entries are rejected. -/
@[test] def forged_stage7_records_are_rejected_by_the_kernel : IO Unit := do
  let wire ← (← package (program "")).captured "Vastitas.toml" currentProtocol
  let index := fun (name : String) => do
    ((← wire["packages"][0]["modules"][0]["indexed_declarations"].items).findIdx?
        (fun (d : Json) => d["name"] == name)).must
  -- A forged path carries a span, as every path of the wire does.
  let span := (← declaration wire "P")["span"]
  let p := fun (name : String) => json% {"path": [$(name)], "span": $(span)}
  let forged := fun (name : String) (field : String) (value : Json) => do
    let changed ← Place.of wire
    let target := s!"/packages/0/modules/0/indexed_declarations/{(← index name)}"
    (← changed.pointer target)[field].set value
    kernel (← changed.get) "check"
  assertWireRejected (← forged "P" "forward" (json% [$(binding "y" "x"), $(binding "yi" "x")]))
      "E_GLUE"
  assertWireRejected (← forged "P" "opens" (json% [$(p "U1"), $(p "V1")])) "E_GLUE"
  assertWireRejected (← forged "P" "implementation" (p "SmoothR")) "E_GLUE"
  assertWireRejected (← forged "sep" "witness" (binding "xi" "L1::x")) "E_GLUE"
  assertWireRejected (← forged "sep" "glued" (p "Doubled")) "E_GLUE"
  assertWireRejected (← forged "circle" "dimension" (json% "2")) "E_GLUE"
  assertWireRejected
      (← forged "halves" "coefficients"
          (json% [{"op": "natural", "value": "2"}, {"op": "natural", "value": "1"}])) "E_GLUE"
  assertWireRejected (← forged "line" "homogeneous" (json% ["s", "s"])) "E_GLUE"
  for (name, field) in #[("P", "transition"), ("sep", "certificate"), ("line", "isomorphism")] do
    assertWireRejected (← forged name field (json% [])) "E_PROTOCOL"
  assertWireRejected (← forged "circle" "dimension" (json% "one")) "E_PROTOCOL"

end Vastitas.Test.Gluing
