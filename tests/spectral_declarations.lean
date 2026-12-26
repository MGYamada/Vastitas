import tests.common

/-! The Stage 5 (#806) source forms of `std::linalg::spectral` through the
public source path: the spectral families, the free module,
endomorphism, spectrum and branch declarations, the invariants
`trace_power` and `char_coefficient`, and the five observations. The
frontend parses each form into the wire record that the kernel decodes and
checks no spectral rule of its own; these tests capture the wire, check its
records and its round trip, and submit it to the kernel, which decodes and
judges it. -/
namespace Vastitas.Test.SpectralDeclarations

open Lean (Json toJson)
open System (FilePath)

def MANIFEST : String :=
  "[package]\nedition = \"2026\"\nname = \"spectral_declarations\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n"

/-- Every Stage 5 form of the frontend in one module, on the plane of the
roadmap: H = rows((x, y), (y, -x)) on V = basis(e1, e2), its spectrum S
with fiber coordinate t, and the branch chart D(x² + y²) with witness t/2. -/
def MAIN : String := "// The Stage 5 forms of the frontend (#806).
indexed marker CInfReal;
indexed implementation SmoothR(CInfReal, smooth_affine) capabilities();
indexed classification CInfAffine { parents(); domain(SmoothR); };
indexed family Smooth(object(CInfAffine), object(CInfAffine))
    = smooth constraints(canonical(0), canonical(1));
indexed family Cotangent(object(CInfAffine)) = cotangent constraints(canonical(0));
indexed family FreeModule(object(CInfAffine)) = free_module constraints(canonical(0));
indexed family Endomorphism(object(CInfAffine)) = endomorphism constraints(canonical(0));
indexed family Spectrum(object(CInfAffine)) = spectrum constraints(canonical(0));
indexed family Branch(object(CInfAffine)) = branch constraints(canonical(0));
indexed affine Pt(SmoothR) = Affine(0)[];
indexed affine Line(SmoothR) = Affine(1)[s];
indexed affine Plane(SmoothR) = Affine(2)[x, y];

indexed free_module V: FreeModule<Plane> = basis(e1, e2);
indexed endomorphism H: Endomorphism<Plane> = rows((x, y), (y, -x)) of V symmetric;
indexed spectrum S: Spectrum<Plane> = eigen(H, t);
indexed branch B: Branch<Plane> = simple(S, localize = x^2 + y^2, witness = frac(1, 2) * t, exponent = 1);
indexed morphism tr2: Smooth<Plane, Line> = trace_power(H, 2);
indexed morphism c0: Smooth<Plane, Line> = char_coefficient(S, 0);
indexed primitive ann = annihilates(Smooth, spectrum = S, element = t - 2);
indexed primitive act = action_entry(Smooth, spectrum = S, element = t - 2, e1, e2);
indexed primitive on = on_branch(Smooth, Line, branch = B);
indexed primitive dl = branch_differential(Smooth, Cotangent, Line, branch = B);
indexed primitive pr = branch_projector(Smooth, Line, branch = B, e1, e2);

fn main() -> Int { 42 }
"

/-- Each Stage 5 form alone in a package, with the frontend's only other item
`fn main`. Paths are unresolved on the wire; the kernel resolves them. A
spectral family appears with the library's shape and without parameters
and constraints, and a morphism declaration is an algebraic affine form. -/
def LONE_FORMS : Array String :=
  #[
    "indexed family FreeModule(object(CInfAffine)) = free_module constraints(canonical(0));",
    "indexed family FreeModule() = free_module constraints();",
    "indexed family Endomorphism(object(CInfAffine)) = endomorphism constraints(canonical(0));",
    "indexed family Endomorphism() = endomorphism constraints();",
    "indexed family Spectrum(object(CInfAffine)) = spectrum constraints(canonical(0));",
    "indexed family Spectrum() = spectrum constraints();",
    "indexed family Branch(object(CInfAffine)) = branch constraints(canonical(0));",
    "indexed family Branch() = branch constraints();",
    "indexed free_module V: FreeModule<Plane> = basis(e1, e2);",
    "indexed endomorphism H: Endomorphism<Plane> = rows((x, y), (y, -x)) of V symmetric;",
    "indexed spectrum S: Spectrum<Plane> = eigen(H, t);",
    "indexed branch B: Branch<Plane> = simple(S, localize = x^2 + y^2, witness = frac(1, 2) * t, exponent = 1);",
    "indexed morphism tr2: Smooth<Plane, Line> = trace_power(H, 2);",
    "indexed morphism c0: Smooth<Plane, Line> = char_coefficient(S, 0);",
    "indexed primitive ann = annihilates(Smooth, spectrum = S, element = t - 2);",
    "indexed primitive act = action_entry(Smooth, spectrum = S, element = t - 2, e1, e2);",
    "indexed primitive on = on_branch(Smooth, Line, branch = B);",
    "indexed primitive dl = branch_differential(Smooth, Cotangent, Line, branch = B);",
    "indexed primitive pr = branch_projector(Smooth, Line, branch = B, e1, e2);"]

def package (main : String) : IO Scratch := do
  let s ← Scratch.empty "spectral declarations"
  discard <| s.write "Vastitas.toml" MANIFEST
  discard <| s.write "main.vast" main
  return s

/-- The wire that the frontend sends for `main`, which must use `version`. -/
def request (main : String) (version : Nat) : IO Json := do
  (← package main).captured "Vastitas.toml" version

def n (value : String) : Json := json% {"op": "natural", "value": $(value)}

/-- `MAIN` with the line `from` replaced by `to`. -/
def replaced (from' : String) (to : String) : IO String := do
  expect! (MAIN.textLines.filter (fun line => line == from')).size == 1, from'
  return String.join ((MAIN.textLines.map (fun line => if line == from' then to else line)).map
          (fun line => s!"{line}\n")).toList

/-- The named declaration of the package's only module. -/
def declaration (raw : Json) (name : String) : IO Json := do
  let #[module] ← raw["packages"][0]["modules"].items | throw <| IO.userError "one module expected"
  ((← module["indexed_declarations"].items).find?
      (fun (d : Json) => d["name"] == name)).mustOr s!"no declaration {name}"

/-- The JSON pointer of the named declaration in the package's only module. -/
def pointer (raw : Json) (name : String) : IO String := do
  let index ← ((← raw["packages"][0]["modules"][0]["indexed_declarations"].items).findIdx?
      (fun (d : Json) => d["name"] == name)).mustOr s!"no declaration {name}"
  return s!"/packages/0/modules/0/indexed_declarations/{index}"

def p (name : String) : Json := json% {"path": [$(name)]}

def coordinate (name : String) : Json := json% {"op": "coordinate", "name": $(name)}

/-- Checking `main` fails first with the diagnostic `expected`, written
`main.vast:<line>:<column>: <code>: <message>`. -/
def rejectedAt (main : String) (expected : String) : IO Unit := do
  let code ← (expected.pieces ": ")[1]?.must
  let stderr ← expectCode (← (← package main).checkManifest "Vastitas.toml") code
  expect! stderr.contains s!"/{expected}", s!"expected {expected.quote}: {stderr}"

/-- The kernel decodes the request: whatever it decides about the program, a
decoding failure would be `E_PROTOCOL`. -/
def decoded (response : Json) : IO Unit := do
  expect! response["diagnostics"][0]["code"] != "E_PROTOCOL", s!"{response.compress}"

/-- A package with a Stage 5 form alone, and an indexed package without one,
decode: their requests are of the current protocol (#533). -/
@[test] def invariant_morphisms_preserve_the_written_subject_and_index : IO Unit := do
  let wire ← request MAIN currentProtocol
  expect! (← kernel wire "check")["ok"] == true
  for (from', to, token) in #[
    ("trace_power(H, 2)", "trace_power(H, 3)", "3"),
    ("char_coefficient(S, 0)", "char_coefficient(H, 0)", "H")] do
    let changed ← Place.of wire
    let source ← checkedReplace MAIN from' to
    let column :=
        (← ((← (source.textLines.find? (·.contains to)).must).offset? to).must) +
                (← (to.offset? token).must) +
            1
    changed["root_source"]["text"].set source
    let result ← kernel (← changed.get) "function-revision"
    assertWireRejected result "E_AFFINE_SOURCE"
    expect! result["diagnostics"][0]["span"]["column"] == column

@[test] def spectral_forms_decode_alone : IO Unit := do
  discard <| request "indexed marker M;\nfn main() -> Int { 0 }\n" currentProtocol
  for form in LONE_FORMS do
    let raw ← request s!"{form}\nfn main() -> Int \{ 0 }\n" currentProtocol
    -- The record decodes; its unresolved paths are the kernel's next
    -- rejection.
    decoded (← kernel raw "check")

/-- The frontend sends the Stage 5 declarations of `MAIN` as their wire
records, with the common fields of every indexed declaration. -/
@[test] def the_wire_carries_the_spectral_records : IO Unit := do
  let raw ← request MAIN currentProtocol
  let record := fun (name : String) => do
    let value ← Place.of (← declaration raw name)
    expect! (← value["span"].get).isObject, name
    removeSpans value
    return value
  for (name, representation) in #[
    ("FreeModule", "free_module"),
    ("Endomorphism", "endomorphism"),
    ("Spectrum", "spectrum"),
    ("Branch", "branch")] do
    expect! (← (← record name).get) ==
        json% {"kind": "family",
         "name": $(name),
         "public": false,
         "parameters": [{"kind": "object", "domain": $(p "CInfAffine")}],
         "constraints": [{"kind": "canonical", "object": 0}],
         "representation": $(representation)}
  let x := fun () => coordinate "x"
  let y := fun () => coordinate "y"
  let t := fun () => coordinate "t"
  let neg := fun (operand : Json) => json% {"op": "neg", "operand": $(operand)}
  let pow := fun (base : Json) => json% {"op": "pow", "base": $(base), "exponent": "2"}
  let shifted := fun () => json% {"op": "sum", "terms": [$(t ()), $(neg (n "2"))]}
  expect! (← (← record "V").get) ==
      json% {"kind": "free_module",
       "name": "V",
       "public": false,
       "family": $(p "FreeModule"),
       "indices": [$(p "Plane")],
       "basis": ["e1", "e2"]}
  expect! (← (← record "H").get) ==
      json% {"kind": "endomorphism",
       "name": "H",
       "public": false,
       "family": $(p "Endomorphism"),
       "indices": [$(p "Plane")],
       "module": $(p "V"),
       "rows": [[$(x ()), $(y ())], [$(y ()), $(neg (x ()))]],
       "symmetric": true}
  expect! (← (← record "S").get) ==
      json% {"kind": "spectrum",
       "name": "S",
       "public": false,
       "family": $(p "Spectrum"),
       "indices": [$(p "Plane")],
       "endomorphism": $(p "H"),
       "fiber": "t"}
  expect! (← (← record "B").get) ==
      json% {"kind": "branch",
       "name": "B",
       "public": false,
       "family": $(p "Branch"),
       "indices": [$(p "Plane")],
       "spectrum": $(p "S"),
       "localize": {"op": "sum", "terms": [$(pow (x ())), $(pow (y ()))]},
       "witness": {"op": "product",
        "factors": [{"op": "fraction", "numerator": "1", "denominator": "2"}, $(t ())]},
       "exponent": "1"}
  let invariant := fun (name : String) (definition : Json) =>
    json% {"kind": "morphism",
     "name": $(name),
     "public": false,
     "family": $(p "Smooth"),
     "indices": [$(p "Plane"), $(p "Line")],
     "definition": $(definition)}
  expect! (← (← record "tr2").get) ==
      invariant "tr2" (json% {"kind": "trace_power", "endomorphism": $(p "H"), "power": "2"})
  expect! (← (← record "c0").get) ==
      invariant "c0" (json% {"kind": "char_coefficient", "spectrum": $(p "S"), "index": "0"})
  let primitive := fun (name : String) (binding : Json) =>
    json% {"kind": "primitive", "name": $(name), "public": false, "binding": $(binding)}
  expect! (← (← record "ann").get) ==
      primitive "ann"
          (json% {"op": "annihilates",
           "map_family": $(p "Smooth"),
           "spectrum": $(p "S"),
           "element": $(shifted ())})
  expect! (← (← record "act").get) ==
      primitive "act"
          (json% {"op": "action_entry",
           "map_family": $(p "Smooth"),
           "spectrum": $(p "S"),
           "element": $(shifted ()),
           "row": "e1",
           "column": "e2"})
  expect! (← (← record "on").get) ==
      primitive "on"
          (json% {"op": "on_branch",
           "map_family": $(p "Smooth"),
           "line": $(p "Line"),
           "branch": $(p "B")})
  expect! (← (← record "dl").get) ==
      primitive "dl"
          (json% {"op": "branch_differential",
           "map_family": $(p "Smooth"),
           "cotangent": $(p "Cotangent"),
           "line": $(p "Line"),
           "branch": $(p "B")})
  expect! (← (← record "pr").get) ==
      primitive "pr"
          (json% {"op": "branch_projector",
           "map_family": $(p "Smooth"),
           "line": $(p "Line"),
           "branch": $(p "B"),
           "row": "e1",
           "column": "e2"})

/-- The kernel decodes the whole program. -/
@[test] def the_kernel_decodes_the_spectral_program : IO Unit := do
  let raw ← request MAIN currentProtocol
  decoded (← kernel raw "check")

/-- The kernel accepts every form of the program: the
declarations, the invariants and the observations. The program checks,
builds and runs. -/
@[test] def the_spectral_program_checks_and_runs : IO Unit := do
  let response ← kernel (← request MAIN currentProtocol) "check"
  expect! response["ok"] == true, s!"{response.compress}"
  let s ← package MAIN
  success (← s.checkManifest "Vastitas.toml")
  expect! (← s.buildAndRun "Vastitas.toml") == exits 42

/-- The wire carries no certificate: the kernel computes χ, the adjugate and
every quotient, so a certificate field is an unknown field. Every field of
a spectral record is required and has its one type. Each forgery is a
protocol error of the kernel's decoder, whatever the frontend would send. -/
@[test] def raw_wire_rejects_certificates_and_forged_spectral_fields : IO Unit := do
  let raw ← request MAIN currentProtocol
  let with' := fun (name : String) (path : String) (value : Json) => do
    let changed ← Place.of raw
    (← changed.field s!"{(← pointer raw name)}{path}").set value
    return changed
  let without := fun (name : String) (path : String) => do
    let changed ← Place.of raw
    let target := s!"{(← pointer raw name)}{path}"
    let (parent, field) ← (target.splitLast? "/").must
    discard <| (← (← changed.pointer parent).erase field).mustOr s!"no {target}"
    return changed
  let empty := fun () => json% []
  let forgeries := #[
        -- Certificates of a spectrum, a branch, an invariant and an
        -- observation.
        ("spectrum characteristic", (← (← with' "S" "/characteristic" (empty ())).get)),
        ("spectrum adjugate", (← (← with' "S" "/adjugate" (empty ())).get)),
        ("spectrum idempotence", (← (← with' "S" "/idempotence" (empty ())).get)),
        ("branch quotient", (← (← with' "B" "/quotient" (n "0")).get)),
        ("invariant map", (← (← with' "tr2" "/definition/map" (empty ())).get)),
        ("observation certificate", (← (← with' "pr" "/binding/certificate" (empty ())).get)),
        ("endomorphism transpose", (← (← with' "H" "/transpose" (empty ())).get)),
        -- Required fields.
        ("no basis", (← (← without "V" "/basis").get)),
        ("no symmetric", (← (← without "H" "/symmetric").get)),
        ("no fiber", (← (← without "S" "/fiber").get)),
        ("no witness", (← (← without "B" "/witness").get)),
        ("no exponent", (← (← without "B" "/exponent").get)),
        ("no power", (← (← without "tr2" "/definition/power").get)),
        ("no index", (← (← without "c0" "/definition/index").get)),
        ("no element", (← (← without "ann" "/binding/element").get)),
        ("no column", (← (← without "act" "/binding/column").get)),
        ("no branch", (← (← without "dl" "/binding/branch").get)),
        -- Types: naturals are unsigned decimal strings within the decoder's
        -- digit bound, `symmetric` is a boolean, basis names are strings.
        ("symmetric string", (← (← with' "H" "/symmetric" (json% "true")).get)),
        ("exponent number", (← (← with' "B" "/exponent" (json% 1)).get)),
        ("negative exponent", (← (← with' "B" "/exponent" (json% "-1")).get)),
        ("negative power", (← (← with' "tr2" "/definition/power" (json% "-2")).get)),
        ("empty index", (← (← with' "c0" "/definition/index" (json% "")).get)),
        ("long power", (← (← with' "tr2" "/definition/power" (toJson ("9".times 65))).get)),
        ("numeric row", (← (← with' "act" "/binding/row" (json% 0)).get)),
        ("numeric basis", (← (← with' "V" "/basis" (json% [1, 2])).get))
      ]
  for (what, forged) in forgeries do
    let response ← kernel forged "check-entry"
    expect! response["ok"] == false, s!"{what}: {response.compress}"
    expect! response["diagnostics"][0]["code"] == "E_PROTOCOL", s!"{what}: {response.compress}"

/-- The frontend's one duplicated limit on these forms is the decoder's digit
bound on a natural (`algebraCoefficientDigits` = 64): a power, an index or
an exponent of 64 digits goes to the wire as written and decodes there,
and one of 65 digits is the frontend's `E_LIMIT` at the literal, as the
kernel's decoder would refuse it. -/
@[test] def natural_digits_are_bounded_as_the_decoder_bounds_them : IO Unit := do
  let widest := "9".times 64
  let long := "9".times 65
  let tr2 := "indexed morphism tr2: Smooth<Plane, Line> = trace_power(H, 2);"
  let c0 := "indexed morphism c0: Smooth<Plane, Line> = char_coefficient(S, 0);"
  let b :=
      "indexed branch B: Branch<Plane> = simple(S, localize = x^2 + y^2, witness = frac(1, 2) * t, exponent = 1);"
  let cases :=
      #[
        (tr2, "trace_power(H, 2)", "trace_power(H, {})", "tr2", "/definition/power"),
        (c0, "char_coefficient(S, 0)", "char_coefficient(S, {})", "c0", "/definition/index"),
        (b, "exponent = 1", "exponent = {}", "B", "/exponent")]
  let messages :=
      #[
        "the power of `trace_power` has at most 64 decimal digits",
        "the index of `char_coefficient` has at most 64 decimal digits",
        "the exponent of `simple` has at most 64 decimal digits"]
  for ((line, from', to, name, field), message) in cases.zip messages do
    let wide ← replaced line (line.replace from' (to.replace "{}" widest))
    let raw ← request wide currentProtocol
    let path := s!"{(← pointer raw name)}{field}"
    expect! (← raw.pointer path) == toJson widest, name
    decoded (← kernel raw "check")
    let source ← replaced line (line.replace from' (to.replace "{}" long))
    let row := (← (source.textLines.findIdx? (·.contains long)).must) + 1
    let column := (← ((← source.textLines[row - 1]?.must).offset? long).must) + 1
    rejectedAt source s!"main.vast:{row}:{column}: E_LIMIT: {message}"

/-- The frontend checks no spectral rule: a repeated basis name, a rank beyond
`spectralRank`, an unknown basis name, ragged rows, a false `symmetric`
claim, a fiber name that clashes with a coordinate or a basis name, a
localization in the fiber coordinate, an exponent or a power beyond
`spectralPower`, a second object, and families in the wrong places all go
to the wire as written. The kernel decodes each and rejects it with its
own code and exact message. -/
@[test] def the_frontend_leaves_spectral_rules_to_the_kernel : IO Unit := do
  let v := "indexed free_module V: FreeModule<Plane> = basis(e1, e2);"
  let h := "indexed endomorphism H: Endomorphism<Plane> = rows((x, y), (y, -x)) of V symmetric;"
  let s := "indexed spectrum S: Spectrum<Plane> = eigen(H, t);"
  let b :=
      "indexed branch B: Branch<Plane> = simple(S, localize = x^2 + y^2, witness = frac(1, 2) * t, exponent = 1);"
  let tr2 := "indexed morphism tr2: Smooth<Plane, Line> = trace_power(H, 2);"
  let act := "indexed primitive act = action_entry(Smooth, spectrum = S, element = t - 2, e1, e2);"
  let dl := "indexed primitive dl = branch_differential(Smooth, Cotangent, Line, branch = B);"
  let vName := "`spectral_declarations::V`"
  let hName := "`spectral_declarations::H`"
  let sName := "`spectral_declarations::S`"
  let bName := "`spectral_declarations::B`"
  let tr2Name := "`spectral_declarations::tr2`"
  -- (line, replacement, field, wire value, code, message)
  let cases := #[
        (v, "indexed free_module V: FreeModule<Plane> = basis(e1, e1);", "V/basis", json% ["e1", "e1"], "E_SPECTRAL", s!"the free module {vName} names the basis vector `e1` twice"),
        (v, "indexed free_module V: FreeModule<Plane> = basis(e1, e2, e3, e4, e5);", "V/basis", json% ["e1", "e2", "e3", "e4", "e5"], "E_LIMIT", s!"the free module {vName} has rank 5, beyond the limit of 4 (`spectralRank`)"),
        (v, "indexed free_module V: FreeModule<Plane, Pt> = basis(e1, e2);", "V/indices", json% [$(p "Plane"), $(p "Pt")], "E_SPECTRAL", "a free module names one object, as in `FreeModule<X>`, but 2 are given"),
        (h, "indexed endomorphism H: Endomorphism<Plane> = rows((x, y, 1), (y)) of V;", "H/rows", json% [[$(coordinate "x"), $(coordinate "y"), $(n "1")], [$(coordinate "y")]], "E_SPECTRAL", s!"the endomorphism {hName} of the free module {vName} of rank 2 needs 2 entries \
                 in each row, but row 1 has 3"),
        (h, "indexed endomorphism H: Endomorphism<Plane> = rows((x, y), (x, y)) of V symmetric;", "H/rows", json% [[$(coordinate "x"), $(coordinate "y")], [$(coordinate "x"), $(coordinate "y")]], "E_SPECTRAL", s!"the endomorphism {hName} is declared `symmetric`, but its entry (e1, e2) differs \
                 from its entry (e2, e1)"),
        (s, "indexed spectrum S: Spectrum<Plane> = eigen(H, x);", "S/fiber", json% "x", "E_SPECTRAL", s!"the fiber coordinate `x` of the spectrum {sName} is a coordinate of \
                 `spectral_declarations::Plane`; `eigen(H, t)` needs a new name for the fiber coordinate"),
        (s, "indexed spectrum S: Spectrum<Plane> = eigen(H, e1);", "S/fiber", json% "e1", "E_SPECTRAL", s!"the fiber coordinate `e1` of the spectrum {sName} is a basis vector of the free \
                 module {vName}; `eigen(H, t)` needs a new name for the fiber coordinate"),
        (b, "indexed branch B: Branch<Plane> = simple(S, localize = t, witness = frac(1, 2) * t, exponent = 1);", "B/localize", coordinate "t", "E_SPECTRAL", s!"the localization of the branch {bName} contains the fiber coordinate `t`; it is a \
                 polynomial in the coordinates of `spectral_declarations::Plane`"),
        (b, "indexed branch B: Branch<Plane> = simple(S, localize = x^2 + y^2, witness = frac(1, 2) * t, exponent = 9);", "B/exponent", json% "9", "E_LIMIT", s!"the branch {bName} has the exponent 9, beyond the limit of 8 (`spectralPower`)"),
        (tr2, "indexed morphism tr2: Smooth<Plane, Line> = trace_power(H, 9);", "tr2/definition/power", json% "9", "E_LIMIT", s!"the `trace_power` declaration {tr2Name} takes the power 9, beyond the limit of 8 \
                 (`spectralPower`)"),
        (tr2, "indexed morphism tr2: Smooth<Plane, Line> = trace_power(H, 0);", "tr2/definition/power", json% "0", "E_SPECTRAL", s!"the `trace_power` declaration {tr2Name} takes the power 0; `trace_power(H, k)` needs \
                 1 ≤ k ≤ 8"),
        (act, "indexed primitive act = action_entry(Smooth, spectrum = S, element = t - 2, e3, e1);", "act/binding/row", json% "e3", "E_SPECTRAL", s!"`e3` is not a basis vector of the free module {vName} of `action_entry`, whose basis \
                 is e1, e2"),
        -- The positional families are taken in wire order and never
        -- reordered: with the line before the cotangent family, each lands
        -- in the other's field.
        (dl, "indexed primitive dl = branch_differential(Smooth, Line, Cotangent, branch = B);", "dl/binding", json% {"op": "branch_differential", "map_family": $(p "Smooth"), "cotangent": $(p "Line"), "line": $(p "Cotangent"), "branch": $(p "B")}, "E_TYPE", "the family `spectral_declarations::Line` of the `branch_differential` primitive \
             `spectral_declarations::dl` must have the representation `cotangent`")
      ]
  for (from', to, field, expected, code, message) in cases do
    let raw ← request (← replaced from' to) currentProtocol
    let (name, rest) ← (field.splitOnce? "/").must
    let path := s!"{(← pointer raw name)}/{rest}"
    let sent ← Place.of (← raw.pointer path)
    removeSpans sent
    expect! (← sent.get) == expected, to
    let response ← kernel raw "check"
    expect! response["ok"] == false, s!"{to}: {response.compress}"
    decoded response
    let diagnostic := response["diagnostics"][0]
    expect! diagnostic["code"] == code, s!"{to}: {response.compress}"
    expect! diagnostic["message"] == message, s!"{to}: {response.compress}"

/-- Malformed Stage 5 sources are the frontend's `E_PARSE` at the offending
token, before any kernel check: the place is the line and column of the
first character of `context` in the changed line. -/
@[test] def malformed_spectral_sources_are_rejected_at_their_place : IO Unit := do
  let cases :=
      #[
        ("indexed primitive on = on_branch(Smooth, Line, branch = B);",
         "indexed primitive on = on_branch(Smooth, Line, B);",
         ", B)",
         "`on_branch` needs an explicit branch: write `branch = …`"),
        ("indexed primitive ann = annihilates(Smooth, spectrum = S, element = t - 2);",
         "indexed primitive ann = annihilates(Smooth, spectrum = S);",
         ");",
         "`annihilates` needs an explicit element: write `element = …`"),
        ("indexed primitive act = action_entry(Smooth, spectrum = S, element = t - 2, e1, e2);",
         "indexed primitive act = action_entry(Smooth, spectrum = S, element = t - 2, 0, 1);",
         "0, 1",
         "the row of `action_entry` is a basis name, as in `e1`"),
        ("indexed branch B: Branch<Plane> = simple(S, localize = x^2 + y^2, witness = frac(1, 2) * t, exponent = 1);",
         "indexed branch B: Branch<Plane> = simple(S, localize = x^2 + y^2, witness = frac(1, 2) * t);",
         ");",
         "`simple` needs an explicit exponent: write `exponent = …`"),
        ("indexed endomorphism H: Endomorphism<Plane> = rows((x, y), (y, -x)) of V symmetric;",
         "indexed endomorphism H: Endomorphism<Plane> = rows(x, y) of V symmetric;",
         "x, y",
         "an endomorphism row is a parenthesized tuple of entries, as in `rows((x, y), (y, -x))`"),
        ("indexed spectrum S: Spectrum<Plane> = eigen(H, t);",
         "indexed spectrum S: Spectrum<Plane> = eigen(H, Plane::t);",
         "::t",
         "expected `)`, found `::`"),
        ("indexed morphism tr2: Smooth<Plane, Line> = trace_power(H, 2);",
         "indexed morphism tr2: Smooth<Plane, Line> = trace_power(H, k);",
         "k)",
         "the power of `trace_power` is a natural literal, written as an unsigned integer")]
  for (from', to, context, message) in cases do
    let source ← replaced from' to
    expect! to.count context == 1, s!"{to}: {context}"
    let row := (← (source.textLines.findIdx? (fun line => line == to)).must) + 1
    let column := (← (to.offset? context).must) + 1
    rejectedAt source s!"main.vast:{row}:{column}: E_PARSE: {message}"

/-- The Stage 5 words are reserved nowhere: programs that use them as names of
functions, parameters and bindings check as before. -/
@[test] def stage5_words_remain_names_through_the_kernel : IO Unit := do
  let WORDS := #[
    "free_module",
    "endomorphism",
    "spectrum",
    "branch",
    "basis",
    "rows",
    "symmetric",
    "eigen",
    "simple",
    "localize",
    "witness",
    "exponent",
    "element",
    "trace_power",
    "char_coefficient",
    "annihilates",
    "action_entry",
    "on_branch",
    "branch_differential",
    "branch_projector"]
  let functions := String.join (WORDS.map (fun w => s!"fn {w}(n: Int) -> Int \{ n }\n")).toList
  let calls := WORDS.map (fun w => s!"{w}(1)")
  let named := s!"{functions}fn main() -> Int \{ {calls.joined " + "} }\n"
  let parameters := WORDS.map (fun w => s!"{w}: Int")
  let lets := String.join (WORDS.map (fun w => s!"let {w} = 1; ")).toList
  let bound :=
      s!"fn all({parameters.joined ", "}) -> Int \{ {WORDS.joined
          " + "} }\nfn main() -> Int \{ {lets}all({WORDS.joined ", "}) }\n"
  for source in #[named, bound] do
    success (← check source "names.vast")

/-- The fiber coordinate of a spectrum is an identifier of the source grammar,
which excludes the strict keywords (#831). A request that names
a strict keyword as the fiber coordinate, which the frontend never sends,
is the kernel's `E_SPECTRAL`; the source is the frontend's `E_PARSE`. An
ordinary identifier, and a word that is a keyword only where a construct
spells it, are fiber coordinates in both. -/
@[test] def strict_keywords_are_no_fiber_coordinates : IO Unit := do
  -- The module without the declarations that read the fiber coordinate `t`.
  let main := String.join ((MAIN.textLines.filter (fun line =>
                !line.startsWith "indexed branch" && !line.startsWith "indexed primitive")).map (fun line => s!"{line}\n")).toList
  let spectrum := "indexed spectrum S: Spectrum<Plane> = eigen(H, t);"
  let raw ← request main currentProtocol
  let fiber := s!"{(← pointer raw "S")}/fiber"
  expect! raw.pointer? fiber == some (json% "t")
  let withFiber := fun (name : String) => do
    let tampered ← Place.of raw
    (← tampered.pointer fiber).set (toJson name)
    kernel (← tampered.get) "check"
  for keyword in #[
    "if",
    "fn",
    "let",
    "as",
    "true",
    "while",
    "return",
    "generic",
    "domain",
    "type",
    "subtype"] do
    let response ← withFiber keyword
    expect! response["ok"] == false, s!"{keyword}: {response.compress}"
    decoded response
    let diagnostic := response["diagnostics"][0]
    expect! diagnostic["code"] == "E_SPECTRAL", s!"{keyword}: {response.compress}"
    expect! diagnostic["message"] ==
          s!"the fiber coordinate `{keyword}` of the spectrum `spectral_declarations::S` is a strict \
                 keyword, not an identifier; `eigen(H, t)` names the fiber coordinate with a new identifier",
      s!"{keyword}: {response.compress}"
  -- The source: a strict keyword is no name, and the other words are.
  let at' := fun (to : String) => do
    let source :=
        String.join ((main.textLines.map (fun line => if line == spectrum then to else line)).map
            (fun line => s!"{line}\n")).toList
    let row := (← (source.textLines.findIdx? (fun line => line == to)).must) + 1
    return (source, row)
  let (source, row) ← at' "indexed spectrum S: Spectrum<Plane> = eigen(H, if);"
  rejectedAt source s!"main.vast:{row}:48: E_PARSE: expected an identifier"
  for name in #["lambda", "_t", "witness", "indexed", "eigen", "Ifs"] do
    let stale ← withFiber name
    assertWireRejected stale "E_MODULE_SOURCE"
    expect! stale["diagnostics"][0]["span"]["line"] == row
    expect! stale["diagnostics"][0]["span"]["column"] == 48
    let (source, _) ← at' s!"indexed spectrum S: Spectrum<Plane> = eigen(H, {name});"
    success (← (← package source).checkManifest "Vastitas.toml")

/-- A failed gap identity shows a term of the remainder of W·χ′ − gᵉ modulo χ
that the kernel computed, with the names of the coordinates and the fiber
coordinate (#833). For H = diag(t, −t) with the fiber coordinate z,
χ = z² − t², and the witness z/2 gives W·χ′ − (t² + 1) = χ − 1: the
remainder is the constant −1. The localization t² is certified by the same
witness, and the witness z/2 + t leaves the remainder 2tz. -/
@[test] def a_failed_gap_identity_shows_a_term_of_its_remainder : IO Unit := do
  let header :=
      String.join ((MAIN.textLines.takeWhile
              (fun line => !line.startsWith "indexed free_module")).map
          (fun line => s!"{line}\n")).toList
  let branch := fun (localize : String) (witness : String) =>
    s!"{header}indexed affine T(SmoothR) = Affine(1)[t];\n\
             indexed free_module VT: FreeModule<T> = basis(e1, e2);\n\
             indexed endomorphism D: Endomorphism<T> = rows((t, 0), (0, -t)) of VT symmetric;\n\
             indexed spectrum SD: Spectrum<T> = eigen(D, z);\n\
             indexed branch BD: Branch<T> = simple(SD, localize = {localize}, witness = {witness}, exponent = 1);\n\
             fn main() -> Int \{ 42 }\n"
  let row := fun (source : String) => do
    return (← (source.textLines.findIdx? (·.startsWith "indexed branch BD")).must) + 1
  let failure :=
      "E_SPECTRAL: the witness of the branch `spectral_declarations::BD` does not certify the \
                   gap: W·χ′ − g^e is not a multiple of the characteristic polynomial χ; its remainder \
                   modulo χ"
  let constant' := branch "t^2 + 1" "frac(1, 2) * z"
  rejectedAt constant' s!"main.vast:{(← row constant')}:1: {failure} is `-1`"
  let linear := branch "t^2" "frac(1, 2) * z + t"
  rejectedAt linear s!"main.vast:{(← row linear)}:1: {failure} is `2 * t * z`"
  success (← (← package (branch "t^2" "frac(1, 2) * z")).checkManifest "Vastitas.toml")

end Vastitas.Test.SpectralDeclarations
