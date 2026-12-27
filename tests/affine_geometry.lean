import tests.common

/-! Stage 2: presented affine objects through the public source path. The
kernel expands, bounds and checks every polynomial; these tests exercise
acceptance, base chains, rejections and forged wire. -/
namespace Vastitas.Test.AffineGeometry

open Lean (Json toJson)
open System (FilePath)

def PROFILE : IO String := read "examples/packages/geometry/affine-geometry/src/profile.vast"

def MAIN : IO String := read "examples/packages/geometry/affine-geometry/src/main.vast"

def fixture (main : String) : IO Scratch := do
  let s ← Scratch.empty "affine geometry"
  discard <| s.write "Vastitas.toml"
      (← read "examples/packages/geometry/affine-geometry/Vastitas.toml")
  discard <| s.write "src/main.vast" main
  discard <| s.write "src/profile.vast" (← PROFILE)
  return s

def check (s : Scratch) : IO Output := do
  s.checkManifest "Vastitas.toml"

/-- The example with extra items inserted before its helper and entrypoint. -/
def with' (extra : String) : IO String := do
  expect! (← MAIN).contains "fn verdict("
  return (← MAIN).replaceFirst "fn verdict(" s!"{extra}\nfn verdict("

def rejects (main : String) (code : String) : IO String := do
  expectCode (← check (← fixture main)) code

def request (s : Scratch) : IO Json := do
  let mut command ← cli
  command := command.within s.path |>.args #["check", "--manifest-path", "Vastitas.toml"]
  capturedWire command currentProtocol

/-- JSON pointer to a named declaration in the root module. -/
def declarationPointer (raw : Json) (name : String) : IO String := do
  let modules ← raw["packages"][0]["modules"].items
  for (m, module) in modules.enumerated do
    if let some d := module["indexed_declarations"].items?.bind
        (fun declarations => declarations.findIdx? (fun (d : Json) => d["name"] == name)) then
      return s!"/packages/0/modules/{m}/indexed_declarations/{d}"
  throw <| IO.userError s!"no declaration {name}"

def rejectedWith (changed : Json) (code : String) : IO Unit := do
  assertWireRejected (← kernel changed "check-entry") code

/-- The result type `R<P, X, P>` of `relative_int_point(R, X, P)` is fixed by
the binding, so the compiler checks it at the declaration (#737). It used
to accept the declaration and reject each call with `E_ENDPOINT`. -/
@[test] def a_rational_point_over_an_object_off_the_base_chain_is_rejected_at_its_declaration : IO Unit := do
  let main ← with'
      "indexed affine Pt2(AffineQQ) = spec[] over SpecQQ;\nindexed primitive at2 = relative_int_point(Over, Line, Pt2);\nfn probe() -> Bool { same(at2(3), at2(3)) }"
  let line := (← (main.textLines.findIdx? (·.startsWith "indexed primitive at2")).must) + 1
  let stderr ← rejects main "E_TYPE"
  let first ← stderr.textLines[0]?.must
  expect! first.cut (← (first.offset? "src/main.vast:").must) ==
        s!"src/main.vast:{line}:1: E_TYPE: the result type `Over<Pt2, Line, Pt2>` of the `relative_int_point` primitive `affine_geometry::at2` is not a valid type: `affine_geometry::Pt2` is not on the base chain of `affine_geometry::Line`",
    stderr

/-- An error of the exact algebra about an object that a path of the
declaration names has the place of that path (#736). It used to have the
place of the declaration. -/
@[test] def an_affine_error_about_a_named_object_is_reported_at_its_path : IO Unit := do
  let global :=
      "indexed implementation Grid(profile::RationalBase, affine_descriptor) capabilities();\nindexed global G(Grid);\n"
  for (declaration, at', expected) in #[
    ("indexed morphism bad: Over<D, Line, S> = pullback(t -> e);",
     "S>",
     "E_AFFINE_BASE: the base is not on the source's base chain"),
    (s!"{global}indexed affine Bad(AffineQQ) = spec[] over G;",
     "G;",
     "E_AFFINE_BASE: the declared base or factor is not a presented affine object"),
    (s!"{global}indexed primitive bad = relative_coefficient(Over, Line, G, t, t);",
     "G, t",
     "E_AFFINE_BASE: the target is not a presented affine object")] do
    let main ← with' declaration
    let (line, text) ← (main.textLines.enumerated.find?
        (fun (_, text) => text.contains " bad" || text.contains " Bad")).must
    let column := (← (text.offset? at').must) + 1
    let stderr ← rejects main "E_AFFINE_BASE"
    let first ← stderr.textLines[0]?.must
    expect! first.cut (← (first.offset? "src/main.vast:").must) ==
          s!"src/main.vast:{line + 1}:{column}: {expected}",
      stderr

@[test] def affine_example_checks_builds_and_executes : IO Unit := do
  expect! (← (← fixture (← MAIN)).checkBuildAndRun "Vastitas.toml") == shows #["failures = 0"]

@[test] def affine_forms_are_accepted_in_the_current_envelope : IO Unit := do
  let raw ← request (← fixture (← MAIN))
  expect! raw["version"] == currentProtocol
  let accepted ← kernel raw "check-entry"
  expect! accepted["ok"] == true, s!"{accepted.compress}"

@[test] def physical_affine_relations_and_substitutions_match_before_normalization : IO Unit := do
  let main ← with'
      "indexed affine Extra(AffineQQ) = spec[x,] relations(((x^2)) + frac(-1, 2) * x,) over SpecQQ;"
  let raw ← request (← fixture main)
  expect! (← kernel raw "check")["ok"] == true
  -- Keep the source byte extents and the valid, previously accepted wire.
  for (from', to, token) in #[
    ("((x^2)) + frac(-1, 2) * x", "((x^3)) + frac(-1, 2) * x", "(("),
    ("((x^2)) + frac(-1, 2) * x", "((x^2)) + frac(-2, 2) * x", "(("),
    ("relations(x^2 - t)", "relations(x^2 + t)", "x^2"),
    ("over S by(t -> t)", "over S by(t -> 0)", "0)"),
    ("via(t -> t) inverse(t -> t)", "via(t -> t) inverse(t -> 0)", "0)"),
    ("localize(Line, t^2)", "localize(Line, t^3)", "t^3"),
    ("pullback(t -> t^2)", "pullback(t -> t^3)", "t^3"),
    ("pullback(e -> X::x)", "pullback(e -> X::t)", "X::t"),
    ("restrict(sq)", "restrict(to)", "to"),
    ("forward glue inverse", "forward copy inverse", "copy"),
    ("inverse unglue;", "inverse reglue;", "reglue"),
    ("square(toX,", "square(toS,", "toS"),
    ("toX, toOrigin)", "toX, noOrigin)", "noOrigin"),
    ("through Fiber inverse", "through Other inverse", "Other"),
    ("Fiber inverse back;", "Fiber inverse twin;", "twin"),
    ("dsToS: Over<DS, S, S>", "dsToS: Over<DS, X, S>", "X")] do
    let changed ← Place.of raw
    let source ← checkedReplace main from' to
    expect! source.utf8ByteSize == main.utf8ByteSize
    let start := (← (source.offset? to).must) + (← (to.offset? token).must)
    let before := source.cut 0 start
    changed["root_source"]["text"].set source
    for args in #[
      #["check"],
      #["check-entry"],
      #["function-revision"],
      #["llvm-check", "aarch64-apple-darwin", "e-m:o-i64:64-n32:64-S128"],
      #["llvm-build", "aarch64-apple-darwin", "e-m:o-i64:64-n32:64-S128"]] do
      let response ← kernelWithArgs (← changed.get) args
      assertWireRejected response "E_AFFINE_SOURCE"
      let span := response["diagnostics"][0]["span"]
      expect! span["line"] == before.textLines.size, to
      expect! span["column"] == toJson ((← (before.pieces '\n').back?.must).characters.size + 1), to
      expect! (response.get? "llvm").isNone && (response.get? "function_revision").isNone

@[test] def valid_geometry_witnesses_reject_each_others_physical_inputs : IO Unit := do
  let before := (← ((← MAIN).splitOnce? "fn verdict(").must).1
  let main := s!"{before}fn main() -> Int \{ 10 }"
  let main :=
      main.replace "indexed cartesian fiberIsDual"
          "indexed morphism twin: Over<Fiber, DS, S> = pullback(e -> X::x);\nindexed cartesian fiberIsDual"
  let s ← fixture main
  let original ← request s
  let target := llvmCheck
  let bytes ← read "llvm/src/folded-arithmetic.ll"
  let baseline ← kernelWithArgs original target
  expect! baseline["ok"] == true, s!"{baseline.compress}"
  expect! baseline["llvm"]["ir"] == bytes
  for (from', to, witness, field) in #[
    ("forward glue inverse unglue", "forward unglue inverse glue", "transition", "forward"),
    ("Fiber inverse back", "Fiber inverse twin", "fiberIsDual", "inverse")] do
    let changed ← checkedReplace main from' to
    discard <| s.write "src/main.vast" changed
    let other ← request s
    let accepted ← kernelWithArgs other target
    expect! accepted["ok"] == true, s!"{accepted.compress}"
    expect! accepted["llvm"]["ir"] == bytes
    let path ← declarationPointer other witness
    expect! (← original.pointer path)[field] != (← other.pointer path)[field]
    for (wire, physical) in #[(original, other), (other, original)] do
      let stale ← Place.of wire
      stale["root_source"].set physical["root_source"]
      let rejected ← kernelWithArgs (← stale.get) target
      assertWireRejected rejected "E_AFFINE_SOURCE"
      expect! (rejected.get? "llvm").isNone
    let misplaced ← Place.of other
    let span := (← misplaced.pointer path)[field]["span"]
    span["column"].set (toJson ((← (← span["column"].get).nat) + 1))
    assertWireRejected (← kernel (← misplaced.get) "check") "E_AFFINE_SOURCE"

@[test] def even_an_unused_affine_object_must_match_its_declaring_module : IO Unit := do
  let s ← fixture (← MAIN)
  let profile :=
      s!"{(← PROFILE)}\npub indexed affine Extra(AffineQQ) = spec[u] relations(u^2) over SpecQQ;\n"
  discard <| s.write "src/profile.vast" profile
  let raw ← request s
  expect! (← kernel raw "check")["ok"] == true
  let path ← declarationPointer raw "Extra"
  let changed ← Place.of raw
  let d ← changed.pointer path
  d["public"].set (json% false)
  assertWireRejected (← kernel (← changed.get) "check") "E_AFFINE_SOURCE"
  let changed ← Place.of raw
  let file ← (← (← changed["root_source"]["files"].items).findM?
      (fun f => do return (← f["text"].get) == Json.str profile)).must
  file["text"].set (← checkedReplace profile "relations(u^2)" "relations(u^3)")
  assertWireRejected (← kernel (← changed.get) "check") "E_AFFINE_SOURCE"
  let omitted ← Place.of raw
  let (list, index) ← (path.splitLast? "/").must
  discard <| (← omitted.pointer list).remove (← index.toNat?.must)
  assertWireRejected (← kernel (← omitted.get) "check") "E_AFFINE_SOURCE"

@[test] def structural_applications_follow_declared_base_chains : IO Unit := do
  for probe in #[
    "fn probe(arrow: Over<X, X, S>) -> Int { 0 }",
    "fn probe(arrow: Over<DS, X, S>) -> Int { 0 }",
    "fn probe(arrow: Over<D, Line, SpecQQ>) -> Int { 0 }",
    "fn probe(arrow: Over<X, X, SpecQQ>) -> Int { 0 }"] do
    success (← check (← fixture (← with' probe)))
  for probe in #[
    "fn probe(arrow: Over<X, D, S>) -> Int { 0 }",
    "fn probe(arrow: Over<S, X, X>) -> Int { 0 }",
    "fn probe(arrow: Over<Line, Line, S>) -> Int { 0 }"] do
    discard <| rejects (← with' probe) "E_TYPE"

@[test] def affine_source_rejections_are_specific : IO Unit := do
  for (declaration, code) in #[
    ("indexed affine Bad(AffineQQ) = spec[t, x] relations(x^2 - t) over S;", "E_AFFINE_BASE"),
    ("indexed affine Bad(AffineQQ) = spec[] over S by(t -> 0, u -> 0);", "E_AFFINE_BASE"),
    ("indexed affine Bad(AffineQQ) = spec[e] over D by(e -> e);", "E_AFFINE_BASE"),
    ("indexed affine Bad(AffineQQ) = spec[e] relations(x^2) over SpecQQ;", "E_AFFINE_COORDINATE"),
    ("indexed affine Bad(AffineQQ) = spec[t, t] over SpecQQ;", "E_AFFINE_COORDINATE"),
    ("indexed affine Bad(AffineQQ) = spec[e] relations(e^17) over SpecQQ;", "E_LIMIT"),
    ("indexed affine Bad(AffineQQ) = spec[e] relations(e^9 * e^8) over SpecQQ;", "E_LIMIT"),
    ("indexed affine A(AffineQQ) = spec[a] over B by(b -> a);\nindexed affine B(AffineQQ) = spec[b] over A by(a -> b);",
     "E_AFFINE_BASE"),
    ("indexed implementation Grid(profile::RationalBase, affine_descriptor) capabilities();\nindexed global G(Grid);\nindexed affine Bad(AffineQQ) = spec[] over G;",
     "E_AFFINE_BASE"),
    ("indexed global Plain(AffineQQ);", "E_TYPE"),
    ("indexed family BadPoint(object(profile::AffineScheme), object(profile::AffineScheme)) = point constraints(same_base(0, 1));",
     "E_TYPE")] do
    discard <| rejects (← with' declaration) code
  -- Literal digits and nesting are bounded before the kernel sees them.
  let digits := "9".times 65
  discard <| rejects
      (← with' s!"indexed affine Bad(AffineQQ) = spec[e] relations(e - {digits}) over SpecQQ;")
      "E_LIMIT"
  -- `frac(` is a fraction literal with its own diagnostics, even where
  -- `frac` is also a coordinate (#599).
  for generator in #["e", "frac"] do
    let relation := fun (relation : String) => do
      with' s!"indexed affine Bad(AffineQQ) = spec[{generator}] relations({relation}) over SpecQQ;"
    discard <| rejects (← relation "frac(1, 0)") "E_AFFINE_COORDINATE"
    let missing ← rejects (← relation "frac(1)") "E_PARSE"
    expect! missing.contains "expected `,`, found `)`", missing
    let inexact ← rejects (← relation "frac(1.5, 2)") "E_PARSE"
    expect! inexact.contains "expected an unsigned decimal literal", inexact
    discard <| rejects (← relation s!"frac({digits}, 2)") "E_LIMIT"
  let nested := s!"{"(".times 70}e{")".times 70}"
  discard <| rejects
      (← with' s!"indexed affine Bad(AffineQQ) = spec[e] relations({nested}) over SpecQQ;")
      "E_LIMIT"
  -- `^` is only polynomial syntax.
  discard <| rejects "mod profile;\nfn main() -> Int { 2 ^ 3 }" "E_PARSE"

/-- The frontend counts the levels that the kernel decodes (#631): the leaf
and every sum, product, negation and power above it, not only parentheses.
A deeper expression is `E_LIMIT` at its source, where it used to fail wire
decoding with `E_PROTOCOL` at the manifest. -/
@[test] def polynomial_nesting_is_bounded_at_the_expression : IO Unit := do
  -- Each wrap puts a sum and a product above the leaf.
  let wrapped := fun (leaf : String) (wraps : Nat) =>
    (Array.range wraps).foldl (fun inner _ => s!"({inner}*1+1)") leaf
  let relation := fun (entry : String) => do
    let main ← with' s!"indexed affine Deep(AffineQQ) = spec[e] relations({entry}) over SpecQQ;"
    return ((← fixture main), main)
  -- Gram entries and smooth images use the same parser.
  let smooth := fun (declaration : String) => do
    let main :=
        s!"mod profile;\nuse profile::Smooth;\nuse profile::MetricForm;\nuse profile::Line;\n{declaration}\nfn main() -> Int \{ 0 }\n"
    let s ← fixture main
    discard <| s.write "src/profile.vast"
        (← read "examples/packages/geometry/smooth-metric/src/profile.vast")
    return (s, main)
  let gram := fun (entry : String) => do
    smooth s!"indexed metric Deep: MetricForm<Line> = gram(({entry}));"
  let map := fun (entry : String) => do
    smooth s!"indexed morphism deep: Smooth<Line, Line> = pullback(t -> {entry});"
  -- Each form builds a package around one expression and returns its main.
  let forms := #[(relation, "e"), (gram, "1"), (map, "t")]
  for (form, leaf) in forms do
    -- 31 wraps under one negation are 64 levels, which the kernel decodes.
    success (← check (← form s!"-{wrapped leaf 31}").1)
    -- 32 wraps are 65 levels, and 33 wraps are the reported program.
    for wraps in #[32, 33] do
      let entry := wrapped leaf wraps
      let (s, main) ← form entry
      let stderr ← expectCode (← check s) "E_LIMIT"
      let before := main.cut 0 (← (main.offset? entry).must)
      let line := before.count "\n" + 1
      let column := (← (before.pieces '\n').back?.must).characters.size + 1
      expect! stderr.contains
            s!"src/main.vast:{line}:{column}: E_LIMIT: polynomial expression is nested too deeply",
        stderr
      expect! !stderr.contains "E_PROTOCOL", stderr

@[test] def degree_and_digit_boundaries_are_accepted : IO Unit := do
  let digits := "9".times 64
  success
      (← check
          (← fixture
              (← with'
                  s!"indexed affine Edge(AffineQQ) = spec[e] relations(e^16 - {digits} * e + frac(-3, 7)) over SpecQQ;")))

/-- #599: `frac` begins a fraction literal only when `(` follows it; otherwise
it is a coordinate, unqualified or qualified. -/
@[test] def coordinates_named_frac_are_not_fraction_literals : IO Unit := do
  -- A same-length control name keeps every span equal, so the captured
  -- control wire with only the coordinate renamed is the expected request.
  let minimal := fun (name : String) =>
    s!"mod profile;\nuse profile::AffineQQ;\nuse profile::SpecQQ;\nindexed affine A(AffineQQ) = spec[{name}] relations({name}^2) over SpecQQ;\nfn main() -> Int \{ 0 }\n"
  let parsed ← request (← fixture (minimal "frac"))
  let raw ← Place.of (← request (← fixture (minimal "trac")))
  let a ← declarationPointer (← raw.get) "A"
  (← raw.pointer s!"{a}/generators/0").set (json% "frac")
  (← raw.pointer s!"{a}/relations/0/base/name").set (json% "frac")
  expect! parsed.pointer? a == (← raw.get).pointer? a
  assertWireRejected (← kernel (← raw.get) "check-entry") "E_AFFINE_SOURCE"
  raw["root_source"]["text"].set (minimal "frac")
  let expected ← kernel (← raw.get) "check-entry"
  expect! expected["ok"] == true, s!"{expected.compress}"
  expect! (← kernel parsed "check-entry") == expected
  -- In pullback images: beside fraction literals, qualified by a factor
  -- (`Q::frac`) and as a factor name (`frac::t`).
  let s ← fixture
      (← with' "indexed affine Q(AffineQQ) = spec[frac] relations(frac^2) over SpecQQ;\n\
         indexed morphism toD: Over<Q, D, SpecQQ> = pullback(e -> frac);\n\
         indexed morphism toLine: Over<Q, Line, SpecQQ> = pullback(t -> frac(1, 2) * frac + frac(-3, 4));\n\
         indexed affine QL(AffineQQ) = fiber(Q, Line);\n\
         indexed morphism fromQL: Over<QL, D, SpecQQ> = pullback(e -> Q::frac);\n\
         indexed affine frac(AffineQQ) = spec[t] over SpecQQ;\n\
         indexed affine FP(AffineQQ) = fiber(frac, Line);\n\
         indexed morphism fromFP: Over<FP, Line, SpecQQ> = pullback(t -> frac::t * Line::t);")
  success (← check s)
  let raw ← request s
  let coordinate := fun (name : String) => json% {"op": "coordinate", "name": $(name)}
  let fraction := fun (numerator : String) (denominator : String) =>
    json% {"op": "fraction", "numerator": $(numerator), "denominator": $(denominator)}
  for (morphism, image) in #[
    ("toD", coordinate "frac"),
    ("toLine",
     json% {"op": "sum",
      "terms": [{"op": "product", "factors": [$(fraction "1" "2"), $(coordinate "frac")]},
       $(fraction "-3" "4")]}),
    ("fromQL", coordinate "Q::frac"),
    ("fromFP",
     json% {"op": "product", "factors": [$(coordinate "frac::t"), $(coordinate "Line::t")]})] do
    let path := s!"{(← declarationPointer raw morphism)}/definition/images/0/image"
    expect! raw.pointer? path == some image, morphism

@[test] def raw_wire_rejects_forged_affine_records : IO Unit := do
  let raw ← request (← fixture (← MAIN))
  let x ← declarationPointer raw "X"
  let origin ← declarationPointer raw "Origin"
  let forged := fun (path : String) (value : Json) => do
    let changed ← Place.of raw
    (← changed.pointer path).set value
    return changed
  let extra ← Place.of raw
  (← extra.pointer x)["basis"].set (json% [])
  rejectedWith (← extra.get) "E_PROTOCOL"
  for (path, value) in #[
    (s!"{x}/relations/0", json% {"op": "sum", "terms": [{"op": "coordinate", "name": "x"}]}),
    (s!"{x}/relations/0", json% {"op": "coordinate", "name": "x", "checked": true}),
    (s!"{x}/relations/0", json% {"op": "natural", "value": "1e3"}),
    (s!"{x}/relations/0", json% {"op": "natural", "value": "-1"}),
    (s!"{x}/relations/0", json% {"op": "natural", "value": $("9".times 65)}),
    (s!"{x}/relations/0", json% {"op": "basis"}),
    (s!"{origin}/bindings/0",
     json% {"name": "t", "image": {"op": "natural", "value": "0"}, "normal": []})] do
    rejectedWith (← (← forged path value).get) "E_PROTOCOL"
  -- Consistent but mathematically wrong data is rejected by the checker.
  rejectedWith
      (← (← forged s!"{origin}/bindings/0/image" (json% {"op": "coordinate", "name": "t"})).get)
      "E_AFFINE_COORDINATE"
  rejectedWith (← (← forged s!"{x}/base" Json.null).get) "E_AFFINE_BASE"

@[test] def morphism_declarations_reject_relation_variance_base_and_type_errors : IO Unit := do
  for (declaration, code) in #[
    ("indexed morphism bad: Over<D, X, SpecQQ> = pullback(t -> 1, x -> e);", "E_AFFINE_RELATION"),
    ("indexed morphism bad: Over<D, Line, SpecQQ> = pullback(e -> t);", "E_AFFINE_COORDINATE"),
    ("indexed morphism bad: Over<D, Line, SpecQQ> = pullback(t -> t);", "E_AFFINE_COORDINATE"),
    ("indexed morphism bad: Over<D, Line, SpecQQ> = identity;", "E_AFFINE_BASE"),
    ("indexed morphism bad: Over<D, S, SpecQQ> = structure;", "E_AFFINE_BASE"),
    ("indexed primitive bad = relative_coefficient(Over, D, Line, u, e);", "E_AFFINE_COORDINATE"),
    ("indexed primitive bad = relative_coefficient(Over, D, Line, t, e + 1);",
     "E_AFFINE_COORDINATE"),
    ("indexed implementation Grid(profile::RationalBase, affine_descriptor) capabilities();\nindexed classification Grids { parents(); domain(Grid); };\nindexed family Bad(object(Grids), object(Grids), object(Grids)) = relative constraints(structural(0, 2), structural(1, 2));",
     "E_TYPE"),
    ("indexed family Bad(object(profile::AffineScheme), object(profile::AffineScheme), object(profile::AffineScheme)) = relative constraints(structural(0, 2));",
     "E_TYPE")] do
    discard <| rejects (← with' declaration) code
  -- A zero selector is not the constant monomial.
  for selector in #["0", "e - e"] do
    discard <| rejects
        (← with' s!"indexed primitive bad = relative_coefficient(Over, D, Line, t, {selector});")
        "E_AFFINE_COORDINATE"
  -- Substitution is budgeted: small declarations whose expansions are huge
  -- fail with E_LIMIT instead of exhausting the checker.
  let coordinates := (Array.range 16).map (fun i => s!"x{i}")
  discard <| rejects
      (← with'
          s!"indexed affine Free(AffineQQ) = spec[{coordinates.joined
              ", "}] over SpecQQ;\nindexed affine T16(AffineQQ) = spec[t] relations(t^16) over SpecQQ;\nindexed morphism bad: Over<Free, T16, SpecQQ> = pullback(t -> {coordinates.joined
              " + "});") "E_LIMIT"
  let mut chain := "indexed affine C0(AffineQQ) = spec[a0];\n"
  for k in [0:3] do
    chain :=
        chain ++
            s!"indexed affine C{k + 1}(AffineQQ) = spec[a{k + 1}] over C{k} by(a{k} -> (a{k +
                1} + 1)^16);\n"
  discard <| rejects (← with' (chain ++ "indexed morphism bad: Over<C3, C0, C0> = structure;"))
      "E_LIMIT"
  -- Composition and equality need matching endpoints and the same base.
  for body in #[
    "fn bad() -> Bool { same(compose(toX(), p()), compose(toX(), p())) }",
    "fn bad() -> Bool { same(p(), sq()) }",
    "fn bad() -> Bool { same(compose(toS(), toX()), p()) }"] do
    discard <| rejects (← with' body) "E_ENDPOINT"

@[test] def rejected_relative_primitives_name_the_disagreeing_objects : IO Unit := do
  let extra :=
      "indexed morphism overQQ: Over<X, X, SpecQQ> = identity;\nindexed primitive view = relative_view(Over, S, SpecQQ);"
  success
      (← check
          (← fixture
              (← with'
                  s!"{extra}\nfn good() -> Bool \{ same(view(toX()), compose(overQQ(), view(toX()))) && same(lift(toX(), toOrigin()), lift(toX(), toOrigin())) }")))
  for (body, message) in #[
    -- Both the middle object and the base disagree; the middle is reported.
    ("same(compose(toX(), p()), p())",
     "compose requires a second map with target DS (the first map's source), but the supplied second map has target Line"),
    ("same(compose(toS(), overQQ()), toS())",
     "compose requires a second map with base S (the first map's base), but the supplied second map has base SpecQQ"),
    ("same(view(p()), p())",
     "view requires a map with base S (the view's source base), but the supplied map has base SpecQQ"),
    ("same(p(), sq())",
     "same requires a second map with source D (the first map's source), but the supplied second map has source Line"),
    ("same(lift(prX(), toOrigin()), lift(prX(), toOrigin()))",
     "lift requires a second map with source Fiber (the first map's source), but the supplied second map has source DS"),
    ("same(lift(toX(), toX()), lift(toX(), toX()))",
     "lift requires a second map with target Origin (the fiber's second factor), but the supplied second map has target X"),
    ("pair_first(eps(sq())) == 1",
     "eps requires a map with source D (the primitive's declared source), but the supplied map has source Line")
  ] do
    let stderr ← rejects (← with' s!"{extra}\nfn bad() -> Bool \{ {body} }") "E_ENDPOINT"
    let (_, primary) ← ((← stderr.textLines[0]?.must).splitOnce? ": E_ENDPOINT: ").must
    expect! primary == message, s!"{body}: {stderr}"

@[test] def mutated_observations_change_the_native_result : IO Unit := do
  let s ← fixture
      (((← MAIN).replace "verdict(!same(p(), q()), 1)" "verdict(same(p(), q()), 1)").replace
          "== 9, 7)" "== 3, 7)")
  -- Checks 1 and 7 fail: the program shows the sum of their codes and
  -- returns 1.
  expect! (← s.checkBuildAndRun "Vastitas.toml") ==
      { status := 1, stderr := "failures = 8\n" : Run }

@[test] def nineteen_squarings_nested_on_the_left_compose_in_constant_native_stack : IO Unit := do
  -- `relative_compose` composes at run time. ((sq . sq) . sq) . ... substitutes
  -- t^2 into t^(2^k) at step k, so the last step raises t^2 to the power
  -- 2^18 (#630). Nested on the right, every step squares instead.
  let left := (Array.range' 1 (19 - 1)).foldl (fun inner _ =>
            s!"compose({inner}, sq())") "sq()"
  let right := (Array.range' 1 (19 - 1)).foldl (fun inner _ =>
            s!"compose(sq(), {inner})") "sq()"
  let s ← fixture s!"mod profile;
use profile::AffineQQ;
use profile::Over;
use profile::SpecQQ;
use profile::compose;
use profile::same;
indexed affine Line(AffineQQ) = spec[t] over SpecQQ;
indexed morphism sq: Over<Line, Line, SpecQQ> = pullback(t -> t^2);
fn main() -> Int \{
    let left: Over<Line, Line, SpecQQ> = {left};
    let right: Over<Line, Line, SpecQQ> = {right};
    if same(left, right) && !same(left, compose(right, sq())) \{ 42 } else \{ 0 }
}
"
  expect! (← s.checkBuildAndRun "Vastitas.toml") == exits 42

@[test] def relative_forms_reject_forged_wire : IO Unit := do
  let raw ← request (← fixture (← MAIN))
  let p ← declarationPointer raw "p"
  let toX ← declarationPointer raw "toX"
  let forged := fun (path : String) (value : Json) => do
    let changed ← Place.of raw
    (← changed.pointer path).set value
    return changed
  for (path, value) in #[
    (s!"{p}/definition", json% {"kind": "pullback"}),
    (s!"{p}/definition", json% {"kind": "cached", "images": []}),
    (s!"{p}/definition", json% {"kind": "identity", "map": []})] do
    rejectedWith (← (← forged path value).get) "E_PROTOCOL"
  let extra ← Place.of raw
  (← extra.pointer p)["map"].set (json% {"images": []})
  rejectedWith (← extra.get) "E_PROTOCOL"
  -- x |-> 1 sends x^2 - t to 1, which is not in the ideal (e^2).
  rejectedWith
      (← (← forged s!"{toX}/definition/images/1/image" (json% {"op": "natural", "value": "1"})).get)
      "E_AFFINE_RELATION"

@[test] def fiber_products_reject_unchosen_bases_non_isomorphisms_and_forged_squares : IO Unit := do
  for (declaration, code) in #[
    ("indexed affine Bad(AffineQQ) = fiber(X, Origin2);", "E_AFFINE_BASE"),
    ("indexed affine Bad(AffineQQ) = fiber(X, Origin2) via(t -> t^2) inverse(t -> t);",
     "E_AFFINE_RELATION"),
    ("indexed morphism badBack: Over<Fiber, DS, S> = pullback(e -> 0);\nindexed cartesian bad = square(toX, toOrigin) through Fiber inverse badBack;",
     "E_AFFINE_RELATION"),
    ("indexed cartesian bad = square(toOrigin, toX) through Fiber inverse back;", "E_AFFINE_BASE"),
    ("indexed morphism bad: Over<X, S, S> = first;", "E_AFFINE_BASE"),
    ("indexed primitive bad = relative_pair(Over, Fiber2);", "E_TYPE")] do
    discard <| rejects (← with' declaration) code
  -- Self-products are qualified by occurrence, and nested fiber coordinates
  -- keep every qualifier through the parser.
  success
      (← check
          (← fixture
              (← with'
                  "indexed affine Plane(AffineQQ) = fiber(Line, Line);\nindexed morphism diagonal: Over<Line, Plane, SpecQQ> = pullback(first::t -> t, second::t -> t);")))
  success
      (← check
          (← fixture
              (← with'
                  "indexed affine Nested(AffineQQ) = fiber(Fiber, Origin);\nindexed primitive nx = relative_coefficient(Over, DS, Nested, Fiber::X::x, e);")))
  discard <| rejects
      (← with'
          "indexed affine Nested(AffineQQ) = fiber(Fiber, Origin);\nindexed primitive nx = relative_coefficient(Over, DS, Nested, X::x, e);")
      "E_AFFINE_COORDINATE"
  -- `pair` needs both arrows over the fiber's base with one source.
  discard <| rejects
      (← with' "fn bad() -> Bool { same(lift(toX(), toX()), lift(toX(), toOrigin())) }")
      "E_ENDPOINT"

@[test] def fiber_and_evidence_records_reject_forged_wire : IO Unit := do
  let raw ← request (← fixture (← MAIN))
  let fiber2 ← declarationPointer raw "Fiber2"
  let square ← declarationPointer raw "fiberIsDual"
  let extra ← Place.of raw
  (← extra.pointer fiber2)["basis"].set (json% [])
  rejectedWith (← extra.get) "E_PROTOCOL"
  let extra ← Place.of raw
  (← extra.pointer square)["comparison"].set (json% [])
  rejectedWith (← extra.get) "E_PROTOCOL"
  let changed ← Place.of raw
  (← changed.pointer s!"{fiber2}/via").set (json% {"forward": [], "inverse": [], "checked": true})
  rejectedWith (← changed.get) "E_PROTOCOL"
  -- A consistent but non-invertible base map is a mathematical rejection.
  let changed ← Place.of raw
  (← changed.pointer s!"{fiber2}/via/forward/0/image").set (json% {"op": "natural", "value": "0"})
  rejectedWith (← changed.get) "E_AFFINE_RELATION"

@[test] def principal_opens_and_restrictions_reject_non_preimages_and_non_isomorphisms : IO Unit := do
  for (declaration, code) in #[
    ("indexed morphism bad: Over<Dt, Dt, SpecQQ> = restrict(sq);", "E_AFFINE_BASE"),
    ("indexed morphism bad: Over<Line, Dt, SpecQQ> = restrict(sq);", "E_AFFINE_BASE"),
    ("indexed morphism bad: Over<U1, U2, SpecQQ> = pullback(y -> xi, yi -> x^2);\nindexed iso badIso = forward bad inverse unglue;",
     "E_AFFINE_RELATION"),
    ("indexed affine Bad(AffineQQ) = localize(Line, x) inverse w;", "E_AFFINE_COORDINATE"),
    ("indexed affine Bad(AffineQQ) = localize(Line, t) inverse t;", "E_AFFINE_COORDINATE")] do
    discard <| rejects (← with' declaration) code
  let raw ← request (← fixture (← MAIN))
  let open' ← declarationPointer raw "Dt"
  let extra ← Place.of raw
  (← extra.pointer open')["basis"].set (json% [])
  rejectedWith (← extra.get) "E_PROTOCOL"

end Vastitas.Test.AffineGeometry
