import tests.common

/-! Compiled reverse Core (#623). After acceptance, the kernel compiles every
reverse site — a pullback in either mode, a differential, or the reverse
pass of a tape that `linearize` builds — into Core: forward Core at the
site, and one generated backward function per site, placed first in the
module. A declared map is pulled back by its Jacobian table; a map value
whose structure the compilation does not open (a function parameter, a
composite, a branch) by the runtime reverse pass with saved forward values.
These tests pin that shape for the Stage 3 acceptance program, check that
the wire cannot name the compiler's declarations, and run the corpus
packages where a branch chooses the map, where a tape is bound by `let`,
returned or passed to a function, and where a site has several steps that
the compilation does not open. `tests/emit_golden.lean` pins the same programs
byte for byte; `tests/smooth_differential.lean` runs the acceptance program
with its mutations. -/
namespace Vastitas.Test.ReverseCore

open Lean (Json toJson)
open System (FilePath)

def ACCEPTANCE : String := "examples/packages/geometry/smooth-differential/Vastitas.toml"

def BRANCH_MANIFEST : IO String := read "tests/emit_corpus/reverse-branch/Vastitas.toml"

def BRANCH_MAIN : IO String := read "tests/emit_corpus/reverse-branch/main.vast"

def TAPE_MANIFEST : IO String := read "tests/emit_corpus/reverse-tape/Vastitas.toml"

def TAPE_MAIN : IO String := read "tests/emit_corpus/reverse-tape/main.vast"

def DOMAIN_MANIFEST : IO String := read "tests/emit_corpus/reverse-domain/Vastitas.toml"

def DOMAIN_MAIN : IO String := read "tests/emit_corpus/reverse-domain/main.vast"

def OPAQUE_MANIFEST : IO String := read "tests/emit_corpus/reverse-opaque/Vastitas.toml"

def OPAQUE_MAIN : IO String := read "tests/emit_corpus/reverse-opaque/main.vast"

/-- The names under which these programs call the reverse passes. -/
def REVERSE : Array String := #["pullback", "pullback_recomputed", "differential", "backward"]

/-- The runtime reverse pass along a map value that the compilation does not open. -/
def REFERENCE : String := "pullback saved"

/-- The same at a recomputing site: an opaque step keeps the site's policy. -/
def RECOMPUTED_REFERENCE : String := "pullback recomputed"

/-- The wire of `tests/emit_corpus/reverse-midir`, a program whose `main`
observes nothing.
`VastitasAlgebraTest.ReverseMidIRRegression` lowers it to MidIR, where each
compiled site keeps the pullback of its generated backward function. -/
def MIDIR_WIRE : String := "tests/fixtures/reverse-midir.wire.json"

def MIDIR_MANIFEST : String := "tests/emit_corpus/reverse-midir/Vastitas.toml"

def MIDIR_MAIN_MANIFEST : IO String := read "tests/emit_corpus/reverse-midir/Vastitas.toml"

def MIDIR_MAIN : IO String := read "tests/emit_corpus/reverse-midir/main.vast"

/-- The wire of the acceptance example. `VastitasAlgebraTest.ReverseExampleRegression`
runs it through the public checker and evaluates `main` before and after
the compilation. -/
def EXAMPLE_WIRE : String := "tests/fixtures/reverse-example.wire.json"

/-- The wire request that `check` sends for a manifest. -/
def wire (manifest : FilePath) : IO Json := do
  capturedWire (← manifestCommand "check" manifest) currentProtocol

/-- A function of a lowered program: its id, its text and its primitive calls. -/
structure Function where
  id : Nat
  text : String
  primitives : Array Primitive

def Function.uses (self : Function) (name : String) : Nat := Test.uses self.primitives name

/-- The calls of any of `callees` in a wire value. -/
partial def calls (value : Json) (callees : Array String) : Nat := match value with
  | .obj fields =>
    let own := fields["kind"]? == some (json% "call") && (fields["callee"]?.bind (·.text?)).any (fun callee => callees.contains callee)
    own.toNat + (fields.valuesArray.map (fun child => calls child callees)).sum
  | .arr items => (items.map (fun child => calls child callees)).sum
  | _ => 0

/-- The arguments of each call of the function `id`. -/
def Function.calls (self : Function) (id : Nat) : IO (Array (Array String)) := do
  let callee := s!" @vq_f{id}("
  (self.text.textLines.filterMap (·.splitOnce? callee)).mapM (fun (_, arguments) => do
        let arguments := (← (arguments.before? ")").must).pieces ", "
        arguments.mapM (fun argument => do return (← (argument.splitOnce? " ").must).2))

def rootIndex (request : Json) : IO Nat := do
  ((← request["packages"].items).findIdx? (fun (p : Json) => p["source"] == request["root"])).must

/-- The functions of the root module, in wire order. -/
def functions (request : Json) : IO (Array Json) := do
  request["packages"][(← rootIndex request)]["modules"][0]["functions"].items

/-- The functions of a lowered program: those of the source, `sources` in
number, and the backward functions that the kernel generates for its reverse
sites (#623). -/
def programFunctions (program : Lowered) (sources : Nat)
    : IO ((Array Function) × (Array Function)) := do
  let mut functions := #[]
  for (id, text) in (← program.functions).enumerated do
    expect! text.contains s!" @vq_f{id}(", text
    functions :=
        functions.push
            { id := id, text := text, primitives := (← program.primitives text) : Function }
  return (functions.extract 0 sources, functions.extract sources)

/-- The calls of any of `callees` in the root module's functions. -/
def functionCalls (request : Json) (callees : Array String) : IO Nat := do
  return ((← functions request).map (fun function => calls function callees)).sum

/-- The reverse sites of the root module's functions. -/
def sites (request : Json) : IO Nat := do
  functionCalls request REVERSE

/-- The source function `name`, whose id is its position in the wire. -/
def definition (sources : Array Function) (request : Json) (name : String) : IO Function := do
  let index ← ((← functions request).findIdx?
      (fun (function : Json) => function["name"] == name)).must
  sources[index]?.must

/-- The generated functions that `caller` calls, in the order of their sites. -/
def called (caller : Function) (generated : Array Function) : IO (Array Function) := do
  generated.filterM (fun function => do return !(← caller.calls function.id).isEmpty)

def package (manifest : String) (main : String) : IO Scratch := do
  let s ← Scratch.empty "reverse core"
  discard <| s.write "Vastitas.toml" manifest
  discard <| s.write "main.vast" main
  return s

/-- `check`, `build` and run a package; what the program did. -/
def run (s : Scratch) : IO Run := do
  s.checkBuildAndRun "Vastitas.toml"

@[test] def acceptance_sites_compile_to_generated_backward_functions : IO Unit := do
  let request ← wire ((← root) / ACCEPTANCE)
  let program ← lowered request
  let revision ← kernel request "function-revision"
  let symbols ← revision["function_revision"]["pure"]["symbols"].items
  let count := (program.originals.filter (· < symbols.size)).size
  -- Each metric instantiates one reverse site in the same library body.
  let gradients := (symbols.filter (fun (s : Json) => s["id"]["name"] == "gradient")).size
  expect! gradients == 3
  let template ← ((← (← ((← request["packages"].items).find?
          (fun (p : Json) =>
            p["name"] == "vastitas_differential")).must)["modules"][0]["functions"].items).find?
      (fun (f : Json) => f["name"] == "gradient")).must
  expect! calls template REVERSE == 1
  expect! calls template #["differential"] == 1
  let sites := (← sites request) + gradients
  expect! sites == 22
  let (sources, generated) ← programFunctions program count
  expect! generated.size == sites, program.ir
  -- The function that holds a site calls its generated function once.
  for function in generated do
    expect! program.count s!"vq_f{function.id}" == 1
  let inside := fun (name : String) =>
    (generated.map (·.uses name)).sum
  -- Every Jacobian step lies in a generated function and holds its table: a
  -- constant of rational polynomials.
  let steps ← program.uses "jacobianStep"
  expect! steps > 0, program.ir
  expect! inside "jacobianStep" == steps, program.ir
  let tables :=
      Std.TreeSet.ofArray
          (((generated.flatMap (·.primitives)).filter (·.name == "jacobianStep")).map (·.data))
  expect! tables.size < steps, s!"{repr tables}"
  -- The three gradient instances differentiate their map parameter, and code 3 pulls back along composite(gAfterF). Each
  -- is the whole body of its generated function, and the map it pulls back
  -- along is the first argument of the call.
  expect! (← program.uses REFERENCE) == 4
  expect! (← program.uses RECOMPUTED_REFERENCE) == 0
  expect! inside REFERENCE == 4
  let mut callers : Std.TreeSet String := {}
  for function in generated.filter (fun f => f.uses REFERENCE > 0) do
    expect! function.primitives.size == 1, function.text
    let caller ← (← sources.findM?
        (fun source => do return !(← source.calls function.id).isEmpty)).must
    let map ← (← (← caller.calls function.id)[0]?.must)[0]?.must
    let original ← program.originals[caller.id]?.must
    let symbol ← (symbols.find? (fun (s : Json) => s["core"] == original)).must
    let caller ← if symbol["id"]["name"] == "main" then
        -- The composite is evaluated before the site and passed as the map.
        let composite := caller.primitives.find? (·.result == map)
        expect! (← composite.must).name == "smoothComposite", caller.text
        pure
            "main"
      else
        expect! symbol["id"]["package"]["name"] == "vastitas_differential"
        expect! symbol["id"]["name"] == "gradient"
        -- The map is the gradient function's first parameter.
        let (_, parameters) ← ((← caller.text.textLines[0]?.must).splitOnce? "(").must
        expect! parameters.startsWith s!"ptr {map}, ", caller.text
        let indices := symbol["specialization"]["finite_indices"]
        expect! indices[0]["global"]["name"] == "Plane"
        let metric ← indices[1]["global"]["name"].text
        expect! indices[2]["global"]["name"] == s!"{metric}Invertible"
        pure
            metric
    expect! !callers.contains caller, caller
    callers := callers.insert caller
  expect! callers == Std.TreeSet.ofArray #["Euclid", "Lorentz", "Skew", "main"]
  -- The two recomputing passes (codes 12 and 25) evaluate the forward
  -- images of their 2 and 3 steps in their generated function; the saved
  -- ones receive the images from the caller.
  expect! (generated.filter (fun f => f.uses "smoothApply" > 0)).size ==
      (← functionCalls request #["pullback_recomputed"])
  expect! inside "smoothApply" == 5, program.ir
  -- Each differential (dg and the three gradients) passes the unit
  -- covector at the image of its point, which the site evaluates, to its
  -- generated function.
  let mut unitSeeds := 0
  for function in generated do
    let source ← (← sources.findM? (fun s => do return !(← s.calls function.id).isEmpty)).must
    let arguments ← (← source.calls function.id)[0]?.must
    let result := fun (register : String) => source.primitives.find? (·.result == register)
    let some seed := result (← arguments.back?.must) | continue
    let #[point, component] := seed.arguments | continue
    let image := (result point).any (·.name == "smoothApply")
    let one := program.integer source.text component == some "1"
    unitSeeds := unitSeeds + (seed.name == "fiberVector" && image && one).toNat
  expect! unitSeeds == (← functionCalls request #["differential"]) + gradients
  expect! unitSeeds == 4
  -- No routine that the compiled Core replaces remains.
  for absent in #["differential", "backward", "linearize", RECOMPUTED_REFERENCE] do
    expect! (← program.uses absent) == 0, absent

@[test] def the_wire_cannot_name_the_compiled_declarations : IO Unit := do
  -- After compilation, the first site (the inner pullback of `stepwise`,
  -- along g) calls the declarations `__vastitas_rd0_0`, `__vastitas_rd0_1`
  -- and its generated function, which the ledger names `__vastitas_rf0`.
  -- The compilation runs after the check, so the wire can neither declare
  -- nor call these names.
  let raw ← wire ((← root) / ACCEPTANCE)
  let module := s!"/packages/{(← rootIndex raw)}/modules/0"
  let declarations ← (← raw.pointer s!"{module}/indexed_declarations").items
  let declaration := fun (name : String) =>
    (declarations.findIdx? (fun (d : Json) => d["name"] == name)).must
  let function := fun (name : String) => do
    ((← functions raw).findIdx? (fun (f : Json) => f["name"] == name)).must
  let renamed := fun (value : Json) (name : String) => do
    let value ← Place.of value
    value["name"].set (toJson name)
    return value
  let appended := fun (path : String) (value : Json) => do
    let changed ← Place.of raw
    (← changed.pointer path).push value
    return changed
  let replaced := fun (path : String) (value : Json) => do
    let changed ← Place.of raw
    (← changed.pointer path).set value
    return changed
  let stepwise := s!"{module}/functions/{(← function "stepwise")}/body/result"
  expect! (← raw.pointer stepwise)["callee"] == "pullback"
  let verdict := s!"{module}/functions/{(← function "verdict")}"
  -- `let failures = verdict(…, 1) + … + verdict(…, 24);`: the last
  -- addition's right operand.
  let main := s!"{module}/functions/{(← function "main")}/body/statements"
  let failures ← ((← (← raw.pointer main).items).findIdx?
      (fun (statement : Json) => statement["name"] == "failures")).must
  let main := s!"{main}/{failures}/value"
  expect! (← raw.pointer s!"{main}/right")["callee"] == "verdict",
    s!"{(← raw.pointer main).compress}"
  let dline ← declarations[(← declaration "dline")]?.must
  let sq ← declarations[(← declaration "sq")]?.must
  let cases := #[
        -- A declaration, a morphism or a function under a compiler name.
        ((← appended s!"{module}/indexed_declarations" (← (← renamed dline "__vastitas_rd0_0").get)), "E_RESERVED"),
        ((← appended s!"{module}/indexed_declarations" (← (← renamed sq "__vastitas_rd0_1").get)), "E_RESERVED"),
        ((← appended s!"{module}/functions" (← (← renamed (← raw.pointer verdict) "__vastitas_rf0").get)), "E_RESERVED"),
        -- A call of a compiler name that nothing declares.
        ((← replaced s!"{stepwise}/callee" (json% "__vastitas_rd0_1")), "E_NAME"),
        ((← replaced s!"{main}/right/callee" (json% "__vastitas_rf0")), "E_NAME")
      ]
  for (request, code) in cases do
    assertWireRejected (← kernel (← request.get) "check") code
    assertWireRejected (← kernel (← request.get) "check-entry") code
  -- The bindings of the compiled steps have no wire form: the decoder knows
  -- no such operation, with no other field that it could refuse.
  let binding := s!"{module}/indexed_declarations/{(← declaration "dline")}/binding"
  for operation in #["smooth_apply", "cotangent_jacobian"] do
    let request ← replaced binding (json% {"op": $(operation)})
    for mode in #["check", "check-entry"] do
      let response ← kernel (← request.get) mode
      assertWireRejected response "E_PROTOCOL"
      expect! response["diagnostics"][0]["message"] == "unknown indexed primitive contract",
        s!"{response.compress}"

/-- A run of a program that shows its failures and exits with status 1 when
one fails. -/
def failed (failures : Int) : Run := { status := 1, stderr := s!"failures = {failures}\n" : Run }

@[test] def a_branch_chooses_the_map_of_a_reverse_pass : IO Unit := do
  -- Both branches are observed: g after f and h send 3 to 18 with
  -- derivatives 12 and 6, and every observation has its own power of two.
  expect! (← run (← package (← BRANCH_MANIFEST) (← BRANCH_MAIN))) == shows #["failures = 0"]
  -- h(t) = 5t + 3 has h(3) = 18 and derivative 5: the observations of the
  -- else branch fail (2 + 8 + 32 + 128).
  let main ← checkedReplace (← BRANCH_MAIN) "pullback(t -> 6*t)" "pullback(t -> 5*t + 3)"
  expect! (← run (← package (← BRANCH_MANIFEST) main)) == failed 170
  -- g(x, y) = x + y + 6 has g(f(3)) = 18 and (g after f)'(3) = 7: the
  -- observations of the then branch fail (1 + 4 + 16 + 64).
  let main ← checkedReplace (← BRANCH_MAIN) "pullback(t -> x^2 + y)" "pullback(t -> x + y + 6)"
  expect! (← run (← package (← BRANCH_MANIFEST) main)) == failed 85
  -- Each of the four sites is compiled. The branch stays in the function
  -- that holds the site and is one step, pulled back by the runtime reverse
  -- pass in the site's policy; in `squared` the declared sq after it is a
  -- Jacobian step.
  let request ← wire ((← root) / "tests/emit_corpus/reverse-branch/Vastitas.toml")
  let program ← lowered request
  let (sources, generated) ← programFunctions program (← functions request).size
  expect! generated.size == (← sites request), program.ir
  expect! generated.size == 4
  for (name, steps, reference) in #[
    ("chosen", 0, REFERENCE),
    ("recomputed", 0, RECOMPUTED_REFERENCE),
    ("squared", 1, REFERENCE),
    ("slope", 0, REFERENCE)] do
    let caller ← definition sources request name
    expect! caller.text.count "br i1 " == 1, caller.text
    let #[function] ← called caller generated | throw <| IO.userError s!"{name}: {caller.text}"
    let passes := function.uses REFERENCE + function.uses RECOMPUTED_REFERENCE
    expect! passes == 1, s!"{name}: {function.text}"
    expect! function.uses reference == 1, s!"{name}: {function.text}"
    expect! function.uses "jacobianStep" == steps, s!"{name}: {function.text}"
    -- The recomputing function reads no image of its one opaque step, so
    -- it evaluates none: its body is the runtime reverse pass alone.
    if name == "recomputed" then
      expect! function.primitives.size == 1, function.text
  expect! (← program.uses "differential") == 0

@[test] def a_tape_bound_by_let_compiles_and_a_tape_built_elsewhere_keeps_its_routine : IO Unit := do
  expect! (← run (← package (← TAPE_MANIFEST) (← TAPE_MAIN))) == shows #["failures = 0"]
  -- g(x, y) = x + y + 6: (g after f)'(3) = 7. Every pass along g after f
  -- reads the new map, so codes 1, 2, 8, 128, 256 and 1024 fail. The
  -- comparisons still hold, and h is as before.
  let main ← checkedReplace (← TAPE_MAIN) "pullback(t -> x^2 + y)" "pullback(t -> x + y + 6)"
  expect! (← run (← package (← TAPE_MANIFEST) main)) == failed (1 + 2 + 8 + 128 + 256 + 1024)
  -- h(t) = 5t + 3 has h(3) = 18 and derivative 5: the tapes of the else
  -- branches fail.
  let main ← checkedReplace (← TAPE_MAIN) "pullback(t -> 6*t)" "pullback(t -> 5*t + 3)"
  expect! (← run (← package (← TAPE_MANIFEST) main)) == failed (512 + 2048)
  -- The four passes in `main` on the `let`-bound tape and along g after f
  -- are compiled, and the tape's `let` stays. Four passes keep the Stage 3
  -- routine: on the tape that `through` receives, on the tape that
  -- `recorded` returns, on the tape that a branch chooses, and on the tape
  -- along the map that a call returns.
  let request ← wire ((← root) / "tests/emit_corpus/reverse-tape/Vastitas.toml")
  let program ← lowered request
  let (sources, generated) ← programFunctions program (← functions request).size
  expect! (← sites request) == 8
  expect! generated.size == 4, program.ir
  let main ← definition sources request "main"
  for function in generated do
    expect! (← main.calls function.id).size == 1, main.text
  -- Each generated function has a step along f and a step along g. The
  -- eight steps have two tables.
  let steps ← generated.mapM (fun function => do
        expect! function.uses "jacobianStep" == 2, function.text
        return function.primitives.map (·.data))
  expect! (← program.uses "jacobianStep") == 8
  expect! (← (← steps[0]?.must)[0]?.must) != (← (← steps[0]?.must)[1]?.must)
  expect! (← steps.allM (fun step => do return step == (← steps[0]?.must))), s!"{repr steps}"
  -- Each function records and reads the tapes that its source names.
  for (name, recorded, read) in #[
    ("main", 1, 1),
    ("recorded", 1, 0),
    ("through", 0, 1),
    ("chosen", 2, 1),
    ("along_call", 1, 1)] do
    let body ← definition sources request name
    expect! #[body.uses "linearize", body.uses "backward"] == #[recorded, read],
      s!"{name}: {body.text}"
  expect! (← program.uses "linearize") == 5
  expect! (← program.uses "backward") == 4
  expect! (← program.uses REFERENCE) + (← program.uses RECOMPUTED_REFERENCE) == 0

@[test] def a_site_with_several_opaque_steps_passes_each_map_to_its_generated_function : IO Unit := do
  expect! (← run (← package (← OPAQUE_MANIFEST) (← OPAQUE_MAIN))) == shows #["failures = 0"]
  -- k(t) = 2t + 2 has k(3) = 8 and derivative 2. Every pass along k at 3
  -- fails (1 + 256 + 512). k(9) = 20 and k(18) = 38 are other points, so the
  -- passes after k fail as well (2 + 64 + 128).
  let main ← checkedReplace (← OPAQUE_MAIN) "pullback(t -> t + 5)" "pullback(t -> 2*t + 2)"
  expect! (← run (← package (← OPAQUE_MANIFEST) main)) == failed (1 + 2 + 64 + 128 + 256 + 512)
  -- Two maps exchanged at a call: k after sq is not sq after k.
  let main ← checkedReplace (← OPAQUE_MAIN) "pullback(compose(p, q), x, seed)"
      "pullback(compose(q, p), x, seed)"
  expect! (← run (← package (← OPAQUE_MANIFEST) main)) == failed (1 + 2)
  let request ← wire ((← root) / "tests/emit_corpus/reverse-opaque/Vastitas.toml")
  let program ← lowered request
  let (sources, generated) ← programFunctions program (← functions request).size
  expect! (← sites request) == 9
  expect! generated.size == 9, program.ir
  -- For each function, the runtime passes and the Jacobian steps of the
  -- generated functions that it calls, in the order of their sites. A site
  -- in the seed comes before the site that it seeds.
  for (name, expected) in #[
    ("two_maps", #[(2, 0)]),
    ("iterated", #[(2, 0)]),
    ("called", #[(1, 0)]),
    ("repeated", #[(2, 0)]),
    ("compounds", #[(2, 1)]),
    ("nested", #[(0, 1), (1, 0)]),
    ("nested_tape", #[(0, 1), (1, 0)])] do
    let caller ← definition sources request name
    let passes := (← called caller generated).map (fun function =>
              let passes := function.uses REFERENCE + function.uses RECOMPUTED_REFERENCE
              (passes, function.uses "jacobianStep"))
    expect! passes == expected, s!"{name}: {caller.text}"
  -- The two branches of `repeated` are one term. The site evaluates each, and
  -- both steps take the value of the first.
  let maps := fun (name : String) => do
    let caller ← definition sources request name
    let #[function] ← called caller generated | throw <| IO.userError s!"{name}: {caller.text}"
    return (← (← caller.calls function.id)[0]?.must).take 2
  let repeated ← definition sources request "repeated"
  expect! repeated.text.count "br i1 " == 2, repeated.text
  let first ← maps "repeated"
  expect! (← first[0]?.must) == (← first[1]?.must), repeated.text
  let compounds ← maps "compounds"
  expect! (← compounds[0]?.must) != (← compounds[1]?.must)

@[test] def a_reverse_pass_through_an_object_outside_the_cotangent_domain_keeps_the_runtime_pass : IO Unit := do
  -- psi after phi passes through `Out`, which the cotangent family does not
  -- cover; the three sites through it keep the runtime reverse pass in the
  -- policy of their site, and the site along `twice` is compiled.
  expect! (← run (← package (← DOMAIN_MANIFEST) (← DOMAIN_MAIN))) == exits 42
  -- phi(t) = t^3 makes psi after phi 3t^3, which is 24 at 2, so the three
  -- observations through `Out` fail (2 + 4 + 16).
  let main ← checkedReplace (← DOMAIN_MAIN) "pullback(u -> t^2)" "pullback(u -> t^3)"
  expect! (← run (← package (← DOMAIN_MANIFEST) main)) == exits 64
  let request ← wire ((← root) / "tests/emit_corpus/reverse-domain/Vastitas.toml")
  let program ← lowered request
  let (_, generated) ← programFunctions program (← functions request).size
  expect! generated.size == 1, program.ir
  for operation in #["jacobianStep", REFERENCE, RECOMPUTED_REFERENCE, "differential"] do
    expect! (← program.uses operation) == 1, s!"{operation}: {program.ir}"

@[test] def the_midir_pullback_wire_fixture_is_current_and_its_program_passes : IO Unit := do
  let manifest := (← root) / MIDIR_MANIFEST
  let request ← wire manifest
  -- The request names its files by package labels, so it holds no trace of
  -- the checkout's location (#1046).
  let text := s!"{request.indented}\n"
  expect! !text.contains (← root).toString
  let path := (← root) / MIDIR_WIRE
  if (← regenerateFixture "VASTITAS_UPDATE_EMIT_FIXTURES") then
    write path text
  expect! (← read path) == text,
    "regenerate with VASTITAS_UPDATE_EMIT_FIXTURES=1 lake test -- --file reverse_core"
  -- Every site compiles, and the native program reads every expected covector.
  expect! (← sites request) == 5
  expect! (← run (← package (← MIDIR_MAIN_MANIFEST) (← MIDIR_MAIN))) == exits 0

@[test] def the_acceptance_example_wire_fixture_is_current : IO Unit := do
  let request ← wire ((← root) / ACCEPTANCE)
  -- The request names its files by package labels, so it holds no trace of
  -- the checkout's location (#1046).
  let text := s!"{request.indented}\n"
  expect! !text.contains (← root).toString
  let path := (← root) / EXAMPLE_WIRE
  if (← regenerateFixture "VASTITAS_UPDATE_EMIT_FIXTURES") then
    write path text
  expect! (← read path) == text,
    "regenerate with VASTITAS_UPDATE_EMIT_FIXTURES=1 lake test -- --file reverse_core"

end Vastitas.Test.ReverseCore
