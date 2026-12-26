import tests.common

/-! The Stage 4 acceptance program, `examples/packages/nature/frames-and-dimensions`
(#759; C22, and the native evidence of C1 to C19). The program depends on
std and on `nature`, declares its frames, maps, metrics and physical
reading in `src/profile.vast`, and observes them in `src/main.vast`, one
failure code per observation. These tests run it in place and mutated,
check the envelope that the frontend writes, submit forged and tampered
wire to the kernel, and run the rejected packages of Stage 4 under
`examples/reject/packages/`. The byte identity of C17 is tested in
`tests/nature_dimension.lean`. -/
namespace Vastitas.Test.FramesDimensions

open Lean (Json toJson)
open System (FilePath)

def EXAMPLE : String := "examples/packages/nature/frames-and-dimensions"

def MANIFEST : IO String := read "examples/packages/nature/frames-and-dimensions/Vastitas.toml"

def PROFILE : IO String := read "examples/packages/nature/frames-and-dimensions/src/profile.vast"

def MAIN : IO String := read "examples/packages/nature/frames-and-dimensions/src/main.vast"

/-- The program's failure codes are exactly `1..=CODES`. -/
def CODES : Nat := 36

/-- The name of the program's package. -/
def PACKAGE : String := "frames_and_dimensions"

/-- The rejected packages of Stage 4, by directory. Each must be rejected,
print nothing on standard output and print exactly the lines of
`<directory>.stderr`, with the repository root removed. -/
def REJECTED_PACKAGES : Array String :=
  #[
    "examples/reject/packages/frame-singular",
    "examples/reject/packages/frame-wrong-inverse",
    "examples/reject/packages/frame-other-frame",
    "examples/reject/packages/frame-other-object",
    "examples/reject/packages/dimension-dx2-dt2",
    "examples/reject/packages/dimension-wrong-kind"]

/-- The program's two modules. -/
structure Program where
  profile : String
  main : String

/-- The program with `profile` and `main` as its two modules, in a scratch
directory. It depends on the repository's std and nature packages by
absolute path, so that both reach one std package. -/
def fixture (profile : String) (main : String) : IO Scratch := do
  prepareStdlibPackage
  let s ← Scratch.empty "frames and dimensions"
  let manifest ← checkedReplace
      (← checkedReplace (← MANIFEST) "\"../../../../stdlib\""
          s!"{((← root) / "stdlib").toString.quote}") "\"../../../../nature\""
      s!"{((← root) / "nature").toString.quote}"
  discard <| s.write "app/Vastitas.toml" manifest
  discard <| s.write "app/src/profile.vast" profile
  discard <| s.write "app/src/main.vast" main
  return s

def Program.fixture (self : Program) : IO Scratch :=
  FramesDimensions.fixture self.profile self.main

def check (s : Scratch) : IO Output := do
  s.checkManifest "app/Vastitas.toml"

def run (s : Scratch) : IO Run := do
  s.checkBuildAndRun "app/Vastitas.toml"

/-- What the program does when its failed checks have codes that add up to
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

/-- JSON pointer to the result expression of a named function of `main.vast`. -/
def resultPointer (raw : Json) (name : String) : IO String := do
  let module ← modulePointer raw #[]
  let f ← ((← (← raw.pointer s!"{module}/functions").items).findIdx?
      (fun (f : Json) => f["name"] == name)).mustOr s!"no function {name}"
  return s!"{module}/functions/{f}/body/result"

/-- `raw` with the value at `path` replaced. -/
def forged (raw : Json) (path : String) (value : Json) : IO Json := do
  let changed ← Place.of raw
  (← changed.pointer path).set value
  changed.get

def Program.shipped : IO Program := do
  return { profile := (← PROFILE), main := (← MAIN) : Program }

/-- The program with the only occurrence of `from`, in either module,
replaced by `to`. -/
def Program.mutate (self : Program) (from' : String) (to : String) : IO Program := do
  let count := self.profile.count from' + self.main.count from'
  expect! count == 1, s!"{from'.quote} must occur once"
  return { profile := self.profile.replaceFirst from' to, main := self.main.replaceFirst from' to }

/-- The program with the failure code `k` of every `verdict` call replaced by
`2^(k - 1)`, as in `tests/smooth_differential.lean`. The failures `m` that
it shows then name exactly the failed observations, as the bits of `m`.
The codes must be exactly `1..=CODES`, each used once. -/
def bitmask (main : String) : IO String := do
  let mut masked := ""
  let mut codes := #[]
  let mut rest := main
  while let some at' := rest.offset? "verdict(" do
    let open' := at' + "verdict".utf8ByteSize
    masked := masked ++ rest.cut 0 open'
    if (rest.cut 0 at').endsWith "fn " then
      -- The helper's definition, not a call.
      rest := rest.cut open'
      continue
    -- The code is the last argument, before the call's closing parenthesis.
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
    let code ← (rest.cut (from' + 1) to).trimmed.toNat?.must
    codes := codes.push code
    masked := masked ++ rest.cut open' (from' + 1)
    masked := masked ++ s!" {1 <<< (code - 1)}"
    rest := rest.cut to
  masked := masked ++ rest
  codes := codes.sorted
  expect! codes == (Array.range' 1 CODES)
  return masked

/-- The program checks, builds and shows no failures in place, with the paths
of its manifest (C22). -/
@[test] def the_example_checks_builds_and_shows_no_failures_in_place : IO Unit := do
  prepareStdlibPackage
  let manifest := s!"{EXAMPLE}/Vastitas.toml"
  success (← (← cli).within (← root) |>.args #["check", "--manifest-path", manifest] |>.output)
  let scratch ← Scratch.empty "frames and dimensions in place"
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
observations, and every code is falsified by some group. -/
@[test] def mutated_observations_change_the_native_result : IO Unit := do
  let groups := #[(#[
           -- C1: the array of v in b lies over p, not over q.
           ("over(w, p), 1)", "over(w, q), 1)", #[1]),
           -- C4: v = (3, 2) decodes from its array, not (2, 1).
           ("same_vector(dec_b(w), v)", "same_vector(dec_b(w), vplane(p, 2, 1))", #[4]),
           -- A seed at f(p) = (5, 2) is no failure.
           ("dimage(image_at(5, 3), 1, 2)", "dimage(image_at(5, 2), 1, 2)", #[8]),
           -- C7: the entry (0, 0) of M_b2c2 is 2/3, not 4.
           ("reads(entry_00(m), 4, 1)", "reads(entry_00(m2), 4, 1)", #[13]),
           -- The rank-one map in place of f.
           ("then(m, move_b2b(p))), m2)", "then(k, move_b2b(p))), m2)", #[17]),
           -- C9: r at p reads -1, not -2.
           ("reads(entry_01(move_xyr(q)), -2, 1)", "reads(entry_01(move_xyr(p)), -2, 1)", #[21]),
           -- C10: apply moves the array to f(p) = (5, 2).
           ("!over(apply_map(m, w), image_at(2, 1))", "!over(apply_map(m, w), image_at(5, 2))", #[25]),
           -- C11: a map of rank two sends neither array to zero.
           ("pullback(u -> x + y, v -> 2*x + 2*y)", "pullback(u -> x + y, v -> 2*x + 3*y)", #[29, 30]),
           -- C12: another metric has another Gram matrix in b, and
           -- another inverse.
           ("gram((2, 1), (1, 1))", "gram((3, 1), (1, 1))", #[33, 35])
         ], 22298038409), (#[
           -- C2: the coordinate frame is not b.
           ("reads(first(enc_xy(v)), 3, 1)", "reads(first(enc_b(v)), 3, 1)", #[2]),
           ("same_vector(dec_r(enc_r(v)), v)", "same_vector(dec_r(enc_r(v)), vplane(p, 1, 1))", #[5]),
           -- C5: changes of frame at p and at q do not compose.
           ("then(move_b2b(p), move_bb2(p))", "then(move_b2b(p), move_bb2(q))", #[9]),
           ("reads(entry_00(m2), 2, 3)", "reads(entry_00(m), 2, 3)", #[14]),
           -- C7: coapply of another covector.
           ("coapply_map(m, coenc_c(beta))), pullback(f(), p, beta)), 18)", "coapply_map(m, coenc_c(dimage(fp, 2, 1)))), pullback(f(), p, beta)), 18)", #[18]),
           -- C8 and C10: with g(u, v) = u + v, g(f(p)) = 7 and the
           -- composite reads (5/2, 11/2).
           ("pullback(t -> u*v)", "pullback(t -> u + v)", #[20, 27]),
           -- C9: the array lies over p.
           ("over(enc_r(v), p) && !over(enc_r(v), q), 22)", "over(enc_r(v), q) && !over(enc_r(v), q), 22)", #[22]),
           -- C10: coapply moves the array back to p, not to q.
           ("coover(coapply_map(m, coenc_c(beta)), p)", "coover(coapply_map(m, coenc_c(beta)), q)", #[26])
         ], 103424274), (#[
           -- C2: r at q gives v = (3, 2) the array (-1, 1).
           ("reads(first(enc_r(v)), 1, 1)", "reads(first(enc_r(vplane(q, 3, 2))), 1, 1)", #[3]),
           -- C4: a covector decodes over its own point.
           ("same_covector(codec_b(coenc_b(alpha)), alpha)", "same_covector(codec_b(coenc_b(alpha)), dplane(q, 1, 3))", #[6]),
           ("then(move_b2r(p), move_bb2(p))", "then(move_b2r(q), move_bb2(q))", #[10]),
           -- C6: alpha pairs with (2, 3) to 11.
           ("pairing(alpha, v)", "pairing(alpha, vplane(p, 2, 3))", #[11]),
           -- C7: the Jacobian at q.
           ("matrix_xyuv(f(), p)), 15)", "matrix_xyuv(f(), q)), 15)", #[15]),
           ("coenc_c2(beta)", "coenc_c2(dimage(fp, 2, 1))", #[19]),
           -- C9: the change of frame at p accepts the array over p.
           ("first(apply_map(move_rb(q), enc_r(v)))", "first(apply_map(move_rb(p), enc_r(v)))", #[23]),
           -- C10: g at f(p) composes with f at p.
           ("matrix_cl(g(), image_at(5, 3))", "matrix_cl(g(), image_at(5, 2))", #[28]),
           -- C11: the 0 x 2 matrix at q does not apply to an array over p.
           ("matrix_bz(to_pt(), p), w)", "matrix_bz(to_pt(), q), w)", #[32]),
           -- C12: the first row of the Gram matrix in b2.
           ("gram_b(apply_map(move_b2b(p), vec_b2(p, 0, 1)))", "gram_b(apply_map(move_b2b(p), vec_b2(p, 1, 0)))", #[34])
         ], 10876110372), (#[
           -- C4: r at q gives alpha the array (1, 10).
           ("reads(cosecond(coenc_r(alpha)), 8, 1)", "reads(cosecond(coenc_r(dplane(q, 1, 3))), 8, 1)", #[7]),
           -- C6: arrays over one point pair to 9.
           ("enc_b(vplane(q, 3, 2))", "enc_b(vplane(p, 3, 2))", #[12]),
           ("matrix_xyuv(f(), p)), 16)", "matrix_xyuv(flatten(), p)), 16)", #[16]),
           -- C9: the change from the coordinate frame to r at p does not
           -- compose with the matrix of the shear, whose target point is
           -- shear(p) = (4, 1).
           ("move_xyr(compose_smooth(shear(), p))", "move_xyr(p)", #[24]),
           -- C11: the point p as a map has its image at p, not at q.
           ("vec_b(p, 0, 0)", "vec_b(q, 0, 0)", #[31]),
           -- C12: the second column of the inverse Gram matrix in b.
           ("covec_b(p, 1, 0)", "covec_b(p, 0, 1)", #[35]),
           -- C18: the gradient of x + 2t is (9, 8).
           ("pullback(t -> x + t)", "pullback(t -> x + 2*t)", #[36])
         ], 52621772864)]
  let mut shown : Std.TreeSet Nat := {}
  for (index, (mutations, expected)) in groups.enumerated do
    let mut program ← Program.shipped
    let mut flipped : Std.TreeSet Nat := {}
    for (from', to, codes) in mutations do
      program ← program.mutate from' to
      for code in codes do
        expect! !flipped.contains code, s!"group {index} repeats code {code}"
        flipped := flipped.insert code
    let bits := (flipped.toArray.map (fun code => 1 <<< (code - 1))).sum
    expect! expected == bits, s!"group {index}: {repr flipped}"
    let masked := { program with main := (← bitmask program.main) }
    expect! (← run (← masked.fixture)) == failed expected, s!"group {index}: {repr flipped}"
    if index == 0 then
      -- The shipped codes add up: 1 + 4 + 8 + 13 + 17 + 21 + 25 + 29 +
      -- 30 + 33 + 35.
      expect! (← run (← program.fixture)) == failed 216
    shown := shown.insertMany flipped
  expect! shown == Std.TreeSet.ofArray (Array.range' 1 CODES)

/-- The frontend writes the example in the current envelope, and the kernel
accepts it (C14). -/
@[test] def the_example_is_accepted_in_the_current_envelope : IO Unit := do
  let raw ← request (← (← Program.shipped).fixture)
  expect! raw["version"] == currentProtocol
  let accepted ← kernel raw "check-entry"
  expect! accepted["ok"] == true, s!"{accepted.compress}"

/-- The kernel's response rejects the wire with `code`, and its first
diagnostic says `message`. -/
def rejectedWith (response : Json) (code : String) (message : String) : IO Unit := do
  assertWireRejected response code
  let said ← response["diagnostics"][0]["message"].text
  expect! said.contains message, said

/-- A constant frame has no inverse on the wire, a frame polynomial in the
point needs a true one, and no frame record or frame binding carries a
matrix: the kernel computes every certificate and every embedded frame
itself (C1, C2, C14). -/
@[test] def raw_wire_rejects_forged_frame_records : IO Unit := do
  let raw ← request (← (← Program.shipped).fixture)
  let b ← declarationPointer raw "b"
  let r ← declarationPointer raw "r"
  let matrix ← declarationPointer raw "matrix_bc"
  let transition ← declarationPointer raw "move_bb2"
  let encode ← declarationPointer raw "enc_b"
  expect! (← raw.pointer b)["kind"] == "frame"
  expect! (← raw.pointer b)["inverse"] == Json.null
  expect! (← raw.pointer r)["inverse"]["kind"] == "columns"
  expect! (← raw.pointer matrix)["binding"]["op"] == "frame_matrix"
  expect! (← raw.pointer transition)["binding"]["op"] == "frame_transition"
  let n := fun (value : String) => json% {"op": "natural", "value": $(value)}
  let half := fun (numerator : String) =>
    json% {"op": "fraction", "numerator": $(numerator), "denominator": "2"}
  for (path, value, message) in #[
    -- The exact inverse of b, declared for the constant frame: the
    -- kernel computes it, so a declared one is rejected.
    (s!"{b}/inverse",
     json% {"kind": "columns", "columns": [[$(n "1"), $(n "0")], [$(half "-1"), $(half "1")]]},
     "is constant, so the kernel computes its inverse"),
    -- r without its inverse.
    (s!"{r}/inverse", Json.null, "depends on the point, so it needs its inverse"),
    -- r with the inverse of b, columns((1, 0), (-1/2, 1/2)).
    (s!"{r}/inverse/columns/1/0", half "-1", "is not its inverse: P·Q ≠ I"),
    -- b with the columns (1, 0) and (2, 0).
    (s!"{b}/columns/columns/1", json% [$(n "2"), $(n "0")], "is singular")
  ] do
    rejectedWith (← kernel (← forged raw path value) "check-entry") "E_FRAME" message
  -- A matrix, an inverse or a transition on a frame declaration or binding
  -- is an unknown field.
  let identity := json% [["1", "0"], ["0", "1"]]
  for (pointer, field) in #[
    (b, "matrix"),
    (b, "rows"),
    (s!"{matrix}/binding", "matrix"),
    (s!"{matrix}/binding", "inverse"),
    (s!"{matrix}/binding", "entries"),
    (s!"{transition}/binding", "transition"),
    (s!"{transition}/binding", "matrix"),
    (s!"{encode}/binding", "inverse"),
    (s!"{encode}/binding", "variance")] do
    let extra ← Place.of raw
    (← extra.pointer pointer)[field].set identity
    rejectedWith (← kernel (← extra.get) "check-entry") "E_PROTOCOL"
        s!"unknown protocol field '{field}'"

/-- A frame binding embeds the declaration of the frame it names, so a binding
that names another frame changes the type of its value, and a function
body that mixes frames fails its call (C3, C5, C14). The wire names
frames only; the kernel regression `FrameRegression.lean` tampers with the
embedded matrices of checked Core, which the wire cannot carry. -/
@[test] def tampered_frame_bindings_and_bodies_are_rejected_by_the_kernel : IO Unit := do
  let raw ← request (← (← Program.shipped).fixture)
  let encode ← declarationPointer raw "enc_b"
  let matrix ← declarationPointer raw "matrix_bc"
  let transition ← declarationPointer raw "move_bb2"
  let gram ← resultPointer raw "gram_b"
  expect! (← raw.pointer gram)["callee"] == "coenc_b"
  expect! (← raw.pointer s!"{gram}/args/0/args/0/callee") == Json.str "dec_b"
  for (path, value, code, message) in #[
    -- The encoding into b names b2.
    (s!"{encode}/binding/frame/path",
     json% ["b2"],
     "E_TYPE",
     "expected Coords<b>, found Coords<b2>"),
    -- The matrix of f names a source frame on the target of f.
    (s!"{matrix}/binding/source/path",
     json% ["c"],
     "E_ENDPOINT",
     "matrix_bc requires a map with source Image (the source frame's object), but the supplied map has source Plane"),
    -- A change of frame from b on Plane to c on Image.
    (s!"{transition}/binding/target/path",
     json% ["c"],
     "E_ENDPOINT",
     "the source frame `frames_and_dimensions::profile::b` is on `frames_and_dimensions::profile::Plane` \
             and the target frame `frames_and_dimensions::profile::c` is on `frames_and_dimensions::profile::Image`"),
    -- A name that is not a frame.
    (s!"{transition}/binding/target/path",
     json% ["Plane"],
     "E_FRAME",
     "`frames_and_dimensions::profile::Plane` is not a frame declaration"),
    -- The Gram row decodes an array in b with the frame b2.
    (s!"{gram}/args/0/args/0/callee",
     json% "dec_b2",
     "E_ENDPOINT",
     "dec_b2 requires an array with frame b2 (the primitive's frame), but the supplied array has frame b"),
    -- A covector decoding where the vector array of b is decoded.
    (s!"{gram}/args/0/args/0/callee",
     json% "codec_b",
     "E_ENDPOINT",
     "codec_b requires an array of family CoCoords, but the supplied array has family Coords")
  ] do
    rejectedWith (← kernel (← forged raw path value) "check-entry") code message

/-- Frames, objects and variance are static: arrays in b and in b2, a vector
of another object of the same dimension, a map from b applied to an array
in b2, a vector where an array is expected, and a vector array where a
covector array is expected are each rejected before code generation (C3). -/
@[test] def frame_mismatches_are_rejected_statically : IO Unit := do
  let stderr ← rejects
      (← with' "fn bad(v: Tangent<Plane>) -> Bool { same_coords(enc_b(v), enc_b2(v)) }")
      "E_ENDPOINT"
  expect! stderr.contains
        "same_coords requires a second operand with frame b (the first operand's frame), but the supplied second operand has frame b2",
    stderr
  let stderr ← rejects
      (← with'
          ("indexed primitive vimage = fiber_vector(Tangent, Smooth, Image);\n" ++ "fn bad(p: Smooth<Pt, Image>) -> Coords<b> { enc_b(vimage(p, 1, 2)) }"))
      "E_ENDPOINT"
  expect! stderr.contains
        "enc_b requires a vector with object Plane (the frame's object), but the supplied vector has object Image",
    stderr
  let stderr ← rejects
      (← with'
          "fn bad(w: Coords<b>) -> Coords<c> { apply_map(matrix_bc(f(), plane_at(1, 1)), apply_map(move_bb2(plane_at(1, 1)), w)) }")
      "E_ENDPOINT"
  expect! stderr.contains
        "apply_map requires an array with frame b (the map's source frame), but the supplied array has frame b2",
    stderr
  let stderr ← rejects (← with' "fn bad(v: Tangent<Plane>) -> Bool { same_coords(enc_b(v), v) }")
      "E_ENDPOINT"
  expect! stderr.contains
        "same_coords requires a second operand of family Coords, but the supplied second operand has family Tangent",
    stderr
  let stderr ← rejects
      (← with' "fn bad(alpha: CoCoords<b>, w: Coords<b>) -> Pair<Int> { pair_arrays(w, alpha) }")
      "E_ENDPOINT"
  expect! stderr.contains
        "pair_arrays requires a covector array of family CoCoords, but the supplied covector array has family Coords",
    stderr

/-- The rejected packages of Stage 4 print their recorded diagnostics: a
singular frame and a wrong declared inverse (C1, C2), arrays of two frames
and a change of frame between two objects (C3, C5), the Euclidean metric
under a length and a time (C17) and a scale of another kind (C19). -/
@[test] def rejected_stage4_packages_print_their_diagnostics : IO Unit := do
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
    assertSourceNames expected

end Vastitas.Test.FramesDimensions
