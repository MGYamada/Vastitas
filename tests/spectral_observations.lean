import tests.common

/-! The Stage 5 acceptance program, `examples/packages/geometry/spectral-observations`
(#806; the native evidence of C3 to C5, C9 to C11, C14 and C18). The
program depends on std and on `nature`, declares its free modules,
endomorphism fields, spectra, branch, invariants and dimensionless chart in
`src/profile.vast`, and observes them in `src/main.vast`, where observation
`k` adds `2^(k - 1)` when it fails. These tests run it in place and
mutated, submit forged and tampered wire to the kernel, and run the
rejected packages of Stage 5 under `examples/reject/packages/`. -/
namespace Vastitas.Test.SpectralObservations

open Lean (Json toJson)
open System (FilePath)

def EXAMPLE : String := "examples/packages/geometry/spectral-observations"

def MANIFEST : IO String := read "examples/packages/geometry/spectral-observations/Vastitas.toml"

def PROFILE : IO String := read "examples/packages/geometry/spectral-observations/src/profile.vast"

def MAIN : IO String := read "examples/packages/geometry/spectral-observations/src/main.vast"

/-- The program has the observations `1..=CODES`. -/
def CODES : Nat := 32

/-- The name of the program's package. -/
def PACKAGE : String := "spectral_observations"

/-- The rejected packages of Stage 5, by directory. Each must be rejected,
print nothing on standard output and print exactly the lines of
`<directory>.stderr`, with the repository root removed. -/
def REJECTED_PACKAGES : Array String :=
  #[
    "examples/reject/packages/spectral-gap-at-origin",
    "examples/reject/packages/spectral-jordan-branch",
    "examples/reject/packages/spectral-not-symmetric",
    "examples/reject/packages/spectral-other-object",
    "examples/reject/packages/spectral-wrong-witness",
    "examples/reject/packages/spectral-rank-limit"]

/-- The program's two modules. -/
structure Program where
  profile : String
  main : String

/-- The program with `profile` and `main` as its two modules, in a scratch
directory. It depends on the repository's std and nature packages by
absolute path, so that both reach one std package. -/
def fixture (profile : String) (main : String) : IO Scratch := do
  prepareStdlibPackage
  let s ← Scratch.empty "spectral observations"
  let manifest ← checkedReplace
      (← checkedReplace (← MANIFEST) "\"../../../../stdlib\""
          s!"{((← root) / "stdlib").toString.quote}") "\"../../../../nature\""
      s!"{((← root) / "nature").toString.quote}"
  discard <| s.write "app/Vastitas.toml" manifest
  discard <| s.write "app/src/profile.vast" profile
  discard <| s.write "app/src/main.vast" main
  return s

def Program.fixture (self : Program) : IO Scratch :=
  SpectralObservations.fixture self.profile self.main

def check (s : Scratch) : IO Output := do
  s.checkManifest "app/Vastitas.toml"

def run (s : Scratch) : IO Run := do
  s.checkBuildAndRun "app/Vastitas.toml"

/-- What the program does when the bits of its failed observations add up to
`failures`: it shows the sum, and returns 0 only when it is 0. -/
def failed (failures : Nat) : Run :=
  { status := (failures != 0).toNat, stderr := s!"failures = {failures}\n" : Run }

/-- `MAIN` with extra items inserted before its helpers. -/
def with' (extra : String) : IO String := do
  checkedReplace (← MAIN) "fn verdict(" s!"{extra}\nfn verdict("

def rejects (main : String) (code : String) : IO String := do
  expectCode (← check (← fixture (← PROFILE) main)) code

def request (s : Scratch) : IO Json := do
  s.captured "app/Vastitas.toml" currentProtocol

/-- The bits that the `verdict` calls of `main` add on failure, in source
order. Each is the last argument of its call. -/
def bits (main : String) : IO (Array Nat) := do
  let mut found := #[]
  let mut rest := main
  while let some at' := rest.offset? "verdict(" do
    let open' := at' + "verdict".utf8ByteSize
    if (rest.cut 0 at').endsWith "fn " then
      -- The helper's definition, not a call.
      rest := rest.cut open'
      continue
    let mut (depth, comma, close) := (0, none, none)
    for (i, c) in (rest.cut open').charOffsets do
      match c with
      | '(' => depth := depth + 1
      | ')' =>
        if depth == 1 then
          close := some (open' + i)
          break
        depth := depth - 1
      | ',' => if depth == 1 then comma := some (open' + i)
      | _ => pure ()
    let (some from', some to) := (comma, close) | throw <| IO.userError "a call with no code"
    found := found.push (← (rest.cut (from' + 1) to).trimmed.toNat?.must)
    rest := rest.cut to
  return found

/-- The bit of observation `code`. -/
def bit (code : Nat) : Nat := 1 <<< (code - 1)

/-- JSON pointer to the module `path` of the program's package. -/
def modulePointer (raw : Json) (path : Array String) : IO String := do
  let packages ← raw["packages"].items
  let p ← (packages.findIdx? (fun (p : Json) => p["name"] == PACKAGE)).must
  let m ← ((← (← packages[p]?.must)["modules"].items).findIdx?
      (fun (m : Json) => m["path"] == toJson path)).mustOr s!"no module {repr path}"
  return s!"/packages/{p}/modules/{m}"

/-- JSON pointer to a named declaration of the program, in either module. -/
def declarationPointer (raw : Json) (name : String) : IO String := do
  for path in #[#[], #["profile"]] do
    let module ← modulePointer raw path
    if let some d := (← (← raw.pointer s!"{module}/indexed_declarations").items).findIdx?
        (fun (d : Json) => d["name"] == name) then
      return s!"{module}/indexed_declarations/{d}"
  throw <| IO.userError s!"no declaration {name}"

/-- JSON pointer to the body of a named function of `main.vast`. -/
def bodyPointer (raw : Json) (name : String) : IO String := do
  let module ← modulePointer raw #[]
  let f ← ((← (← raw.pointer s!"{module}/functions").items).findIdx?
      (fun (f : Json) => f["name"] == name)).mustOr s!"no function {name}"
  return s!"{module}/functions/{f}/body"

partial def find (value : Json) (at' : String) (callee : String) : IO (Option String) := do
  match value with
  | .obj fields =>
    if value["kind"] == "call" && value["callee"] == callee then
      return some at'
    (fields.toArray.filter (fun (key, _) => key != "span")).findSomeM? (fun (key, child) => find child s!"{at'}/{key}" callee)
  | .arr items =>
    items.enumerated.findSomeM? (fun (index, child) => find child s!"{at'}/{index}" callee)
  | _ => return none

/-- JSON pointer to the first call of `callee`, in source order, below `at`. -/
def callPointer (raw : Json) (at' : String) (callee : String) : IO String := do
  (← find (← raw.pointer at') at' callee).mustOr s!"no call of {callee} below {at'}"

/-- `raw` with the value at `path` replaced. -/
def forged (raw : Json) (path : String) (value : Json) : IO Json := do
  let changed ← Place.of raw
  (← changed.pointer path).set value
  changed.get

/-- The kernel's response rejects the wire with `code`, and its first
diagnostic says `message`. -/
def rejectedWith (response : Json) (code : String) (message : String) : IO Unit := do
  assertWireRejected response code
  let said ← response["diagnostics"][0]["message"].text
  expect! said.contains message, said

def Program.shipped : IO Program := do
  return { profile := (← PROFILE), main := (← MAIN) : Program }

/-- The program with the only occurrence of `from`, in either module,
replaced by `to`. -/
def Program.mutate (self : Program) (from' : String) (to : String) : IO Program := do
  let count := self.profile.count from' + self.main.count from'
  expect! count == 1, s!"{from'.quote} must occur once"
  return { profile := self.profile.replaceFirst from' to, main := self.main.replaceFirst from' to }

/-- Observation `k` adds `2^(k - 1)`: the bits of `main` are exactly those of
`1..=CODES`, each once, so the failures `m` that the program shows name
the failed observations. -/
@[test] def each_observation_adds_its_own_bit : IO Unit := do
  let found ← bits (← MAIN)
  expect! found == (Array.range' 1 CODES).map bit, "the bits of main, in source order"

/-- The program checks, builds and shows no failures in place, with the paths
of its manifest (C18). -/
@[test] def the_example_checks_builds_and_shows_no_failures_in_place : IO Unit := do
  prepareStdlibPackage
  let manifest := s!"{EXAMPLE}/Vastitas.toml"
  success (← (← cli).within (← root) |>.args #["check", "--manifest-path", manifest] |>.output)
  let scratch ← Scratch.empty "spectral observations in place"
  let program := scratch.path / "program"
  success
      (← (← cli).within (← root)
          |>.args #["build", "--manifest-path", manifest, "-o"]
          |>.arg program
          |>.output)
  let output ← (Command.new program).output
  expect! (← ran output) == failed 0
  -- The copy that the other tests mutate is the same program.
  expect! (← run (← (← Program.shipped).fixture)) == failed 0

/-- Each observation can fail. Within a group, the mutations falsify disjoint
observations, the program shows exactly the sum of their bits, and every
observation is falsified by some group. -/
@[test] def mutated_observations_change_the_native_result : IO Unit := do
  let groups := #[#[
          -- C4: another reference, another tr(H), another coefficient.
          ("pullback(t -> 2*x^2 + 2*y^2)", "pullback(t -> 2*x^2 + 3*y^2)", #[1]),
          ("tr1: Smooth<Plane, Line> = trace_power(H, 1)", "tr1: Smooth<Plane, Line> = trace_power(H, 2)", #[2]),
          -- The coefficient of t^1 is 0, whose gradient is not -1/2 of (4x, 4y).
          ("c0: Smooth<Plane, Line> = char_coefficient(S, 0)", "c0: Smooth<Plane, Line> = char_coefficient(S, 1)", #[3]),
          -- C5: the gradient at (2, 1) is (8, 4).
          ("a: Smooth<Pt, Plane> = plane_at(1, 2)", "a: Smooth<Pt, Plane> = plane_at(2, 1)", #[4]),
          -- C9: 6 and 2 are no eigenvalues; -5 is one.
          ("on(p, line_at(5)), 64)", "on(p, line_at(6)), 64)", #[7]),
          ("on(q, line_at(1)), 256)", "on(q, line_at(2)), 256)", #[9]),
          ("!on(p, line_at(4)), 1024)", "!on(p, line_at(-5)), 1024)", #[11]),
          -- C10: d lambda at ((1, 0), 1) is (1, 0), still a unit covector,
          -- and it lies over (1, 0), not over p.
          ("d_plus: Cotangent<Plane> = dlambda(p, line_at(5))", "d_plus: Cotangent<Plane> = dlambda(q, line_at(1))", #[13, 32]),
          -- C11: the entry (e1, e2) read at (e2, e2), in both projectors.
          ("p12 = branch_projector(Smooth, Line, branch = B, e1, e2)", "p12 = branch_projector(Smooth, Line, branch = B, e2, e2)", #[16, 17]),
          -- C3: t does not annihilate H(1, 0); another polynomial is not chi.
          ("verdict(ann_h(z), 131072)", "verdict(ann_h(q), 131072)", #[18]),
          ("element = t^2 - x^2 - y^2)", "element = t^2 - x^2 + y^2)", #[20]),
          -- [[2, 1], [1, 2]] in place of 2I: t - 2 does not annihilate it,
          -- its entry (f1, f2) is 1, and its invariants are not those of J.
          ("TwoI: Endomorphism<Pt> = rows((2, 0), (0, 2)) of W symmetric", "TwoI: Endomorphism<Pt> = rows((2, 1), (1, 2)) of W symmetric", #[21, 23, 25]),
          -- 0 in place of N: t annihilates it and its entry (f1, f2) is 0.
          ("N: Endomorphism<Pt> = rows((0, 1), (0, 0)) of W;", "N: Endomorphism<Pt> = rows((0, 0), (0, 0)) of W;", #[27, 29])
        ], #[
          -- C5: the gradients at (3, 4) and at the origin.
          ("vplane(p, 12, 16)", "vplane(p, 16, 12)", #[5]),
          ("vplane(z, 0, 0)", "vplane(a, 0, 0)", #[6]),
          -- C9: -5 is no eigenvalue at (1, 0), nor -1 at the origin, which
          -- is off the chart; (1, 0) with -1 is a branch point.
          ("on(p, line_at(-5)), 128)", "on(q, line_at(-5)), 128)", #[8]),
          ("on(q, line_at(-1)), 512)", "on(z, line_at(-1)), 512)", #[10]),
          ("!on(z, line_at(0)), 2048)", "!on(q, line_at(-1)), 2048)", #[12]),
          -- C10: d lambda at 5 in place of -5.
          ("d_minus: Cotangent<Plane> = dlambda(p, line_at(-5))", "d_minus: Cotangent<Plane> = dlambda(p, line_at(5))", #[14]),
          -- C3: 0 annihilates every H(p).
          ("ann_h = annihilates(Smooth, spectrum = S, element = t);", "ann_h = annihilates(Smooth, spectrum = S, element = 0 * t);", #[19]),
          -- (t - 2)^2 annihilates J (Cayley-Hamilton), (t - 3)^2 does not.
          ("ann_j2 = annihilates(Smooth, spectrum = SJ, element = (t - 2)^2)", "ann_j2 = annihilates(Smooth, spectrum = SJ, element = (t - 3)^2)", #[31]),
          ("ann_j = annihilates(Smooth, spectrum = SJ, element = t - 2)", "ann_j = annihilates(Smooth, spectrum = SJ, element = (t - 2)^2)", #[22]),
          -- [[2, 2], [0, 2]] in place of J: its entry (f1, f2) of J - 2I is 2,
          -- and its invariants are still those of 2I.
          ("J: Endomorphism<Pt> = rows((2, 1), (0, 2)) of W;", "J: Endomorphism<Pt> = rows((2, 2), (0, 2)) of W;", #[24]),
          -- diag(0, 1) in place of 0: t does not annihilate it, and its
          -- invariants are not those of N.
          ("Zero: Endomorphism<Pt> = rows((0, 0), (0, 0)) of W symmetric", "Zero: Endomorphism<Pt> = rows((0, 0), (0, 1)) of W symmetric", #[26, 30]),
          -- The entry (f1, f1) of diag(0, 1) - I is -1.
          ("act_zero = action_entry(Smooth, spectrum = SZero, element = t, f1, f2)", "act_zero = action_entry(Smooth, spectrum = SZero, element = t - 1, f1, f1)", #[28])
        ], #[
          -- C10: d lambda at 5 against the sharp of d lambda at -5 is -1.
          ("reads(pairing(d_plus, sharp_euclid(d_plus)), 1, 1)", "reads(pairing(d_plus, sharp_euclid(d_minus)), 1, 1)", #[15]),
          -- d lambda at -5 lies over p, not over (1, 0).
          ("lies_over(d_minus, p), 2147483648)", "lies_over(d_minus, q), 2147483648)", #[32]),
          -- C11: the entry (e2, e2) at 5 is 1/5.
          ("reads(p22(p, line_at(-5)), 4, 5)", "reads(p22(p, line_at(5)), 4, 5)", #[17]),
          -- The other contrasts of the point, one at a time.
          ("ann_two = annihilates(Smooth, spectrum = STwoI, element = t - 2)", "ann_two = annihilates(Smooth, spectrum = STwoI, element = t - 3)", #[21]),
          ("act_two = action_entry(Smooth, spectrum = STwoI, element = t - 2, f1, f2)", "act_two = action_entry(Smooth, spectrum = STwoI, element = t - 1, f1, f1)", #[23]),
          ("ann_zero = annihilates(Smooth, spectrum = SZero, element = t)", "ann_zero = annihilates(Smooth, spectrum = SZero, element = t - 1)", #[26]),
          ("ann_n = annihilates(Smooth, spectrum = SN, element = t);", "ann_n = annihilates(Smooth, spectrum = SN, element = t^2);", #[27]),
          ("act_n = action_entry(Smooth, spectrum = SN, element = t, f1, f2)", "act_n = action_entry(Smooth, spectrum = SN, element = t, f2, f1)", #[29]),
          -- [[2, 1], [0, 3]] in place of J has other invariants, and
          -- (t - 2)^2 does not annihilate it.
          ("J: Endomorphism<Pt> = rows((2, 1), (0, 2)) of W;", "J: Endomorphism<Pt> = rows((2, 1), (0, 3)) of W;", #[25, 31])
        ]]
  let mut shown : Std.TreeSet Nat := {}
  for (index, mutations) in groups.enumerated do
    let mut program ← Program.shipped
    let mut flipped : Std.TreeSet Nat := {}
    for (from', to, codes) in mutations do
      program ← program.mutate from' to
      for code in codes do
        expect! !flipped.contains code, s!"group {index} repeats code {code}"
        flipped := flipped.insert code
    let expected := (flipped.toArray.map (fun code => bit code)).sum
    expect! (← run (← program.fixture)) == failed expected, s!"group {index}: {repr flipped}"
    shown := shown.insertMany flipped
  expect! shown == Std.TreeSet.ofArray (Array.range' 1 CODES)

/-- The frontend's request for the program is of the current protocol, and the
kernel emits it (C14). -/
@[test] def the_example_emits_from_the_frontend_request : IO Unit := do
  let raw ← request (← (← Program.shipped).fixture)
  expect! raw["version"] == currentProtocol
  let accepted ← kernel raw "check-entry"
  expect! accepted["ok"] == true, s!"{accepted.compress}"

/-- No spectral record carries a characteristic polynomial, an adjugate, a
quotient, a map or an embedded field: each is an unknown field of the
kernel's decoder, which computes them all (C2, C14). -/
@[test] def raw_wire_rejects_spectral_certificates_and_forged_maps : IO Unit := do
  let raw ← request (← (← Program.shipped).fixture)
  let h ← declarationPointer raw "H"
  let s ← declarationPointer raw "S"
  let b ← declarationPointer raw "B"
  let tr2 ← declarationPointer raw "tr2"
  let c0 ← declarationPointer raw "c0"
  let ann ← declarationPointer raw "ann_j"
  let dlambda ← declarationPointer raw "dlambda"
  let p12 ← declarationPointer raw "p12"
  expect! (← raw.pointer s)["kind"] == "spectrum"
  expect! (← raw.pointer b)["kind"] == "branch"
  expect! (← raw.pointer tr2)["definition"]["kind"] == "trace_power"
  expect! (← raw.pointer p12)["binding"]["op"] == "branch_projector"
  let polynomial := json% [{"op": "natural", "value": "1"}]
  for (pointer, field) in #[
    (h, "characteristic"),
    (s, "characteristic"),
    (s, "adjugate"),
    (s, "quotient"),
    (s, "certificate"),
    (b, "quotient"),
    (b, "certificate"),
    (s!"{tr2}/definition", "map"),
    (s!"{tr2}/definition", "image"),
    (s!"{c0}/definition", "characteristic"),
    (s!"{ann}/binding", "rows"),
    (s!"{ann}/binding", "characteristic"),
    (s!"{dlambda}/binding", "witness"),
    (s!"{dlambda}/binding", "quotient"),
    (s!"{p12}/binding", "adjugate")] do
    let extra ← Place.of raw
    (← extra.pointer pointer)[field].set polynomial
    rejectedWith (← kernel (← extra.get) "check-entry") "E_PROTOCOL"
        s!"unknown protocol field '{field}'"

/-- The kernel checks every declaration that the wire carries: a field that is
not symmetric, a chart without a gap, a perturbed witness, a localization
with the fiber coordinate, a spectrum or a branch that names a declaration
of another object, and an invariant of a field of another object are each
`E_SPECTRAL`, and a power beyond the limit is `E_LIMIT` (C1, C8, C14). -/
@[test] def tampered_spectral_declarations_are_rejected_by_the_kernel : IO Unit := do
  let raw ← request (← (← Program.shipped).fixture)
  let h ← declarationPointer raw "H"
  let s ← declarationPointer raw "S"
  let b ← declarationPointer raw "B"
  let tr2 ← declarationPointer raw "tr2"
  let n := fun (value : String) => json% {"op": "natural", "value": $(value)}
  let coordinate := fun (name : String) => json% {"op": "coordinate", "name": $(name)}
  let gap :=
      "does not certify the gap: W·χ′ − g^e is not a multiple of the characteristic polynomial χ"
  for (path, value, code, message) in #[
    -- The entry (e2, e1) of H is -y, its entry (e1, e2) y.
    (s!"{h}/rows/1/0",
     json% {"op": "neg", "operand": $(coordinate "y")},
     "E_SPECTRAL",
     "is declared `symmetric`, but its entry (e1, e2) differs from its entry (e2, e1)"),
    -- g = 1: the eigenvalues meet at the origin.
    (s!"{b}/localize", n "1", "E_SPECTRAL", gap),
    -- W = (1/2 + 10^-20) t.
    (s!"{b}/witness/factors/0",
     json% {"op": "fraction",
      "numerator": "50000000000000000001",
      "denominator": "100000000000000000000"},
     "E_SPECTRAL",
     gap),
    (s!"{b}/localize", coordinate "t", "E_SPECTRAL", "contains the fiber coordinate `t`"),
    (s!"{b}/localize", n "0", "E_SPECTRAL", "is zero; a branch localizes at a nonzero `localize`"),
    -- W = t^2 / 2 is not reduced.
    (s!"{b}/witness/factors/1",
     json% {"op": "pow", "base": $(coordinate "t"), "exponent": "2"},
     "E_SPECTRAL",
     "has degree 2 in the fiber coordinate `t`; a witness is reduced, of degree below the rank 2"),
    -- A spectrum on the plane of the field J on the point.
    (s!"{s}/endomorphism/path",
     json% ["J"],
     "E_SPECTRAL",
     "its endomorphism `spectral_observations::profile::J` is on `vastitas_geometry::smooth::affine::Pt`"),
    -- A branch on the plane of the spectrum of J.
    (s!"{b}/spectrum/path",
     json% ["SJ"],
     "E_SPECTRAL",
     "a branch and its spectrum have one object"),
    -- tr(J^2) as a map on the plane.
    (s!"{tr2}/definition/endomorphism/path",
     json% ["J"],
     "E_SPECTRAL",
     "is a smooth map on `spectral_observations::profile::Plane`, but its endomorphism"),
    (s!"{s}/fiber", json% "x", "E_SPECTRAL", "the fiber coordinate `x`"),
    (s!"{tr2}/definition/power",
     json% "9",
     "E_LIMIT",
     "takes the power 9, beyond the limit of 8 (`spectralPower`)")
  ] do
    rejectedWith (← kernel (← forged raw path value) "check-entry") code message

/-- The bindings and bodies are checked as the frontend sends them: an
observation that names the spectrum of another object than its point, or a
function body whose call reaches a primitive of another object, fails its
call (`E_ENDPOINT`), and a binding that names a spectrum where its branch
must be fails the declaration (`E_SPECTRAL`) (C14). The kernel regression
`SpectralRegression.lean` tampers with the embedded data of checked Core,
which the wire cannot carry. -/
@[test] def tampered_spectral_bindings_and_bodies_are_rejected_by_the_kernel : IO Unit := do
  let raw ← request (← (← Program.shipped).fixture)
  let main ← bodyPointer raw "main"
  let gradient ← bodyPointer raw "gradient"
  let annTwo ← declarationPointer raw "ann_two"
  let on ← declarationPointer raw "on"
  for (path, value, code, message) in #[
    -- ann_two observes the spectrum of H on the plane, at the point o.
    (s!"{annTwo}/binding/spectrum/path",
     json% ["S"],
     "E_ENDPOINT",
     "ann_two requires a point with target Plane (the spectrum's object), but the supplied point has target Pt"),
    -- The point o reaches an observation of the plane.
    (s!"{(← callPointer raw main "ann_two")}/callee",
     json% "ann_h",
     "E_ENDPOINT",
     "ann_h requires a point with target Plane (the spectrum's object), but the supplied point has target Pt"),
    -- A spectrum where the branch must be.
    (s!"{on}/binding/branch/path", json% ["S"], "E_SPECTRAL", "is not a branch declaration"),
    -- The gradient of a map on the plane with the eigenvalue's
    -- differential, whose operands are a point and an eigenvalue: the map
    -- Plane -> Line is no point of the plane.
    (s!"{(← callPointer raw gradient "differential")}/callee",
     json% "dlambda",
     "E_ENDPOINT",
     "dlambda requires a point with target Plane (the branch's object), but the supplied point has target Line")
  ] do
    rejectedWith (← kernel (← forged raw path value) "check-entry") code message

/-- Objects, spectra and lines are static: an observation of the point at a
point of the plane, a branch observation at the point, and an eigenvalue
that is not on the line are each rejected before code generation (C1). -/
@[test] def spectral_mismatches_are_rejected_statically : IO Unit := do
  for (body, message) in #[
    ("fn bad() -> Bool { ann_two(plane_at(1, 2)) }",
     "ann_two requires a point with target Pt (the spectrum's object), but the supplied point has target Plane"),
    ("fn bad() -> Bool { on(pt_at(), line_at(5)) }",
     "on requires a point with target Plane (the branch's object), but the supplied point has target Pt"),
    ("fn bad() -> Pair<Int> { p11(plane_at(3, 4), plane_at(5, 0)) }",
     "p11 requires a value with target Line (the primitive's declared line), but the supplied value has target Plane")] do
    let stderr ← rejects (← with' body) "E_ENDPOINT"
    expect! stderr.contains message, s!"{body}: {stderr}"

/-- The rejected packages of Stage 5 print their recorded diagnostics: the
gap at the origin and the Jordan block (C8), a field that is not
symmetric and a field of another object (C1), a perturbed witness (C8)
and a rank beyond the limit (C1, C16). -/
@[test] def rejected_stage5_packages_print_their_diagnostics : IO Unit := do
  prepareStdlibPackage
  for directory in REJECTED_PACKAGES do
    let manifest := s!"{directory}/Vastitas.toml"
    let output ← (← cli).within (← root) |>.args #["check", "--manifest-path", manifest] |>.output
    expect! output.code == some 1, s!"{directory} must be rejected"
    expect! output.stdout.isEmpty, s!"{directory}: no output on stdout"
    -- The driver prints canonical paths, so remove both spellings of the
    -- root: a checkout reached through a symbolic link differs.
    let mut stderr ← utf8 output.stderr
    for prefix' in #[(← root), (← IO.FS.realPath (← root))] do
      stderr := stderr.replace s!"{prefix'}/" ""
    let expected ← read ((← root) / s!"{directory}.stderr")
    expect! stderr == expected, directory
    expect! expected.textLines.size == 1, directory
    assertSourceNames expected

end Vastitas.Test.SpectralObservations
