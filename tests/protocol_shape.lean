import tests.common

/-! Adversarial schema mutations at the public kernel boundary. -/
namespace Vastitas.Test.ProtocolShape

open Lean (Json toJson)
open System (FilePath)

/-- The fewest record shapes that the sweeps of the flat requests and of the
captured package requests exercise: a little below the 97 and 694 that
they reach, so that a sweep that loses its records fails. -/
def MIN_FLAT_SHAPES : Nat := 90

def MIN_CAPTURED_SHAPES : Nat := 650

/-- The shape of a record: its keys and its `kind` and `op` tags. -/
def shape (fields : Std.TreeMap String Json) : String :=
  s!"{repr fields.keysArray}:{repr fields["kind"]?}:{repr fields["op"]?}"

-- Select a representative of every distinct record shape/tag. This avoids
-- rerunning identical span mutations for every scalar leaf in a source file.
partial def recordPaths (value : Json) (path : String)
    (records : IO.Ref (Std.TreeMap String String)) : IO Unit := do
  match value with
  | .obj fields =>
    records.modify (·.insertIfNew (shape (.ofList fields.toList)) path)
    for (name, child) in fields do
      let escaped := (name.replace "~" "~0").replace "/" "~1"
      recordPaths child s!"{path}/{escaped}" records
  | .arr items => for (index, child) in items.enumerated do
      recordPaths child s!"{path}/{index}" records
  | _ => pure ()

/-- The sweep over the requests that the frontend writes for flat units: the
examples with their observations, a program with the legacy geometry, a
dispatch program and the abstract contracts. Every record shape rejects
an unknown field, the top-level envelope included. -/
@[test] def flat_requests_reject_unknown_fields_in_every_nested_record_shape : IO Unit := do
  let geometric :=
      s!"{(← read "examples/book/geometry/pointed.vast")}\nfn preserve_map(X: Scheme, f: Morphism<X, X>) -> Morphism<X, X> \{ f }"
  let mut cases := #[]
  for source in #[
    (← read "examples/book/functions/functions.vast"),
    (← read "examples/book/values/pairs.vast"),
    geometric,
    "fn empty() -> Unit { { () } } fn f(x) domain((Int)); fn f(x: Int) -> Int { x } fn main() -> Int { f(0) }",
    (← read "examples/book/abstract/abstract-contracts.vast")] do
    cases := cases.push (← request source "shape.vast")
  let mut mutated := 0
  for raw in cases do
    let baseline ← kernel raw "check"
    expect! baseline["ok"] == true, s!"{baseline.compress}\n{raw}"
    let records ← IO.mkRef {}
    recordPaths raw "" records
    for path in (← records.get).valuesArray do
      let changed ← Place.of raw
      (← changed.pointer path)["forged_authority"].set (json% "untrusted")
      let response ← kernel (← changed.get) "check-entry"
      expect! response["version"] == raw["version"], s!"{response.compress}"
      expect! response["ok"] == false, s!"accepted {path}: {response.compress}"
      assertWireRejected response "E_PROTOCOL"
      expect! (← response["diagnostics"][0]["message"].text).contains "forged_authority"
      expect! (response.get? "lean_source").isNone
      mutated := mutated + 1
  expect! mutated >= MIN_FLAT_SHAPES, s!"only {mutated} record shapes were exercised"

-- #557: the same sweep over the public decoder, using wires the actual
-- frontend sends for indexed, resource, numerical, tree, network, storage and
-- named-recipient edit programs.
@[test] def public_decoder_rejects_unknown_fields_in_every_captured_record_shape : IO Unit := do
  -- The promotion example depends on the generated stdlib package.
  prepareStdlibPackage
  let examples := (← root) / "examples/packages"
  let mut cases : Array (String × Json) := #[]
  for package in #[
    "geometry/indexed",
    -- Its stdlib dependency declares Stage 2 presented affine geometry.
    "stdlib/promotion",
    "storage/resource-values",
    "numerical/numerical",
    "storage/runtime-shapes",
    "numerical/tensor-packing",
    "numerical/contraction-tree",
    "numerical/finite_network",
    "storage/storage/app",
    "authority/edit-borrow/app",
    "authority/edit-authority/app",
    "geometry/smooth-objects",
    "geometry/smooth-cotangent",
    "geometry/smooth-metric",
    "geometry/smooth-differential"
  ] do
    let mut command ← cli
    command := command.args #["check", "--manifest-path"]
        |>.arg (examples / package / "Vastitas.toml")
    let wire ← capturedWire command currentProtocol
    cases := cases.push (package, wire)
  let recipients ← parseJson (← read "tests/fixtures/edit-recipients.json")
  expect! recipients["version"] == currentProtocol
  cases := cases.push ("edit-recipients fixture", recipients)
  let mut forgeries := #[]
  for (name, raw) in cases do
    let baseline ← kernel raw "check"
    expect! baseline["ok"] == true, s!"{name}: {baseline.compress}"
    let records ← IO.mkRef {}
    recordPaths raw "" records
    for path in (← records.get).valuesArray do
      let changed ← Place.of raw
      (← changed.pointer path)["forged_authority"].set (json% "untrusted")
      forgeries := forgeries.push (name, raw["version"], path, changed)
  expect! forgeries.size >= MIN_CAPTURED_SHAPES,
    s!"only {forgeries.size} record shapes were exercised"
  -- The kernel runs are independent; share them across a few threads.
  let runs ← (forgeries.chunks (forgeries.size / 8 + 1)).mapM fun part => IO.asTask (prio := .dedicated) do
    for (name, version, path, changed) in part do
      let response ← kernel (← changed.get) "check-entry"
      expect! response["version"] == version, s!"{name} {path}: {response.compress}"
      assertWireRejected response "E_PROTOCOL"
      let message ← response["diagnostics"][0]["message"].text
      -- A one-key tagged union reports the extra key as a second tag.
      let tagged := path.endsWith "/representation" && message == "expected exactly one concrete representation"
      expect! message.contains "forged_authority" || tagged, s!"{name} {path}: {response.compress}"
  for run in runs do IO.ofExcept run.get

-- #759: the frame and `nature::dimension` records, in the wire
-- that the frontend sends for `tests/fixtures/frame-dimension-declarations`.
-- Records of one shape can have different decoders (the Gram matrix of a
-- metric and of a physical metric), so the sweep also keeps one
-- representative per shape and declaration kind. The kernel accepts the
-- baseline; every forged field is a decoder rejection.
@[test] def frame_and_nature_records_reject_unknown_fields : IO Unit := do
  let mut command ← cli
  command := command.args #["check", "--manifest-path"]
      |>.arg ((← root) / "tests/fixtures/frame-dimension-declarations/Vastitas.toml")
  let raw ← capturedWire command currentProtocol
  let baseline ← kernel raw "check"
  expect! baseline["ok"] == true, s!"{baseline.compress}"
  let records ← IO.mkRef {}
  recordPaths raw "" records
  let base := "/packages/0/modules/0/indexed_declarations"
  for (index, declaration) in (← (← raw.pointer base).items).enumerated do
    let own ← IO.mkRef {}
    recordPaths declaration s!"{base}/{index}" own
    for (record, path) in ← own.get do
      records.modify (·.insertIfNew s!"{declaration["kind"].compress}/{record}" path)
  -- Each Stage 4 record shape, under the declaration kind that holds it.
  let header := json% {"kind": null, "name": null, "public": null, "span": null}
  let declaration := fun (kind : String) (fields : Array String) => do
    let mut record ← header.fields
    record := record.insert "kind" (toJson kind)
    for field in fields do
      record := record.insert field Json.null
    return s!"{kind.quote}/{shape record}"
  let nested := fun (kind : String) (record : Json) => do
    return s!"{kind.quote}/{shape (← record.fields)}"
  for expected in #[
    (← declaration "family" #["parameters", "constraints", "representation"]),
    (← nested "family" (json% {"kind": "frame", "family": null})),
    (← declaration "frame" #["family", "indices", "columns", "inverse"]),
    (← nested "frame" (json% {"kind": "columns", "columns": null})),
    (← nested "frame" (json% {"kind": "coordinates"})),
    (← declaration "base_dimension" #[]),
    (← declaration "quantity" #["dimension"]),
    (← nested "quantity" (json% {"base": null, "exponent": null})),
    (← declaration "reading" #["family", "indices", "quantities"]),
    (← nested "reading" (json% {"coordinate": null, "quantity": null})),
    (← declaration "scale" #["quantity", "magnitude"]),
    (← nested "scale" (json% {"op": "fraction", "numerator": null, "denominator": null})),
    (← declaration "physical_metric"
        #["family", "indices", "metric", "reading", "value", "entries"]),
    (← nested "physical_metric" (json% {"kind": "euclidean"})),
    (← nested "physical_metric" (json% {"kind": "gram", "rows": null})),
    (← nested "physical_metric" (json% {"kind": "normalized", "scales": null})),
    (← nested "physical_metric" (json% {"coefficient": null, "factors": null})),
    (← nested "physical_metric" (json% {"scale": null, "exponent": null})),
    (← nested "physical_metric" (json% {"coordinate": null, "scale": null})),
    (← nested "physical_metric" (json% {"base": null, "exponent": null})),
    (← nested "physical_metric" (json% {"op": "neg", "operand": null}))] do
    expect! (← records.get).contains expected, s!"no record {expected}"
  let paths := Std.TreeSet.ofArray (← records.get).valuesArray
  for path in paths do
    let changed ← Place.of raw
    (← changed.pointer path)["forged_authority"].set (json% "untrusted")
    let response ← kernel (← changed.get) "check-entry"
    expect! response["version"] == currentProtocol, s!"{path}: {response.compress}"
    assertWireRejected response "E_PROTOCOL"
    let message ← response["diagnostics"][0]["message"].text
    let tagged :=
        path.endsWith "/representation" && message == "expected exactly one concrete representation"
    expect! message.contains "forged_authority" || tagged, s!"{path}: {response.compress}"

/-- The envelope admits no unknown field, also at the top level of a flat
unit's request, and the kernel checks the scalar of a subtype before its
authority analysis. -/
@[test] def the_envelope_admits_no_hint_and_checks_membership_scalars : IO Unit := do
  let raw ← Place.of (← request "fn main() -> Int { 0 }" "shape.vast")
  expect! (← kernel (← raw.get) "check")["ok"] == true
  raw["untrusted_hint"].set (json% {"owner": "forged", "checked": true})
  let response ← kernel (← raw.get) "check"
  assertWireRejected response "E_PROTOCOL"
  expect! response["diagnostics"][0]["message"] == "unknown protocol field 'untrusted_hint'"
  let raw ← Place.of (← request "abstract type B; subtype Int <: B; fn main() -> Int { 0 }"
      "shape.vast")
  (flatModule raw)["subtypes"][0]["scalar"].set (json% "Float")
  let response ← kernel (← raw.get) "check"
  assertWireRejected response "E_TYPE"
  expect! (← response["diagnostics"][0]["message"].text).contains "Nat, Int, Bool, or Unit"

@[test] def malformed_versions_and_non_utf8_input_return_protocol_json : IO Unit := do
  for version in #[Json.null, json% "6", json% -1, json% 1.5, json% {}, json% []] do
    let response ← kernel (json% {"version": $(version)}) "check"
    expect! response["version"] == currentProtocol, s!"{response.compress}"
    assertWireRejected response "E_PROTOCOL"
    expect! (← response["diagnostics"][0]["message"].text).contains
        "version must be a natural number"
  assertWireRejected (← kernel (json% {}) "check") "E_PROTOCOL"
  for mode in #["check", "check-entry"] do
    let mut input := s!"\{\"version\":{currentProtocol},\"file\":\"".toUTF8
    input := input ++ ⟨#[0xff]⟩ ++ "\"}".toUTF8
    let result ← kernelBytes mode input
    expect! !result.success
    expect! result.stderr.isEmpty, s!"{repr result}"
    let response ← parseBytes result.stdout
    expect! response["version"] == currentProtocol
    assertWireRejected response "E_PROTOCOL"

/-- The package requests that carry `legacy_geometry: true`, with which the
kernel appends the compatibility profile of the legacy geometry (#533),
are exactly those without a record of the indexed envelope. No other
program carries the field, no request carries `input`, and the kernel
accepts every request. -/
@[test] def package_requests_carry_legacy_geometry_exactly_without_indexed_records : IO Unit := do
  prepareStdlibPackage
  let s ← Scratch.empty "legacy geometry field"
  let packages := #[
        -- Programs without a record of the indexed envelope, the last one
        -- with the legacy geometry.
        ("plain", "fn main() -> Int { 0 }", "", true),
        ("abstract", "pub abstract type Numeric;\nsubtype Int <: Numeric;\nfn f(x) domain((Int));\nfn f(x: Numeric) -> Int { 0 }\nfn main() -> Int { f(1) }", "", true),
        ("assembled", "pub fn g(x) domain((Int));\ncontribution c : g { fn g(x: Int) -> Int { x } }\nassemble g {\n  apply c;\n}\nfn main() -> Int { g(42) }", "", true),
        ("legacy", "fn main() -> Int {\n    let X = Affine(QQ, 2);\n    int(dim(X)) - 2\n}", "", true),
        -- Programs with a record of the indexed envelopes.
        ("observed", "fn main() -> StdIO<Int> { StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let x = log.show_or_exit(1); x - 1 }) }", "", false),
        ("resource", "resource fn main() -> Int { value { 0 } }", "", false),
        ("app", "pub fn g(x) domain((Int));\npub grant spare : g to app::a { domain (Int); }\npub mod a {}\ncontribution c : g { fn g(x: Int) -> Int { x } }\nassemble g {\n  apply c;\n}\nfn main() -> Int { g(42) }", "", false),
        ("indexed", "pub indexed marker Tag;\nfn main() -> Int { 0 }", "", false),
        ("library", "use std::algebra::field::QQ;\nfn main() -> Int {\n    let X = Affine(QQ, 2);\n    int(dim(X)) - 2\n}", "std = { path = '../stdlib' }", false)
      ]
  s.copyStdlib stdlibPackages #[]
  for (name, source, dependencies, flagged) in packages do
    s.writePackage name source dependencies
    let wire ← s.captured s!"{name}/Vastitas.toml" currentProtocol
    expect! (wire.get? "input").isNone, s!"{name}: {wire.compress}"
    if flagged then
      expect! wire["legacy_geometry"] == true, s!"{name}: {wire.compress}"
    else
      expect! (wire.get? "legacy_geometry").isNone, s!"{name}: {wire.compress}"
    let response ← kernel wire "check"
    expect! response["ok"] == true, s!"{name}: {response.compress}"

/-- The driver writes every flat unit, also with a `--lib` input and with
`show!`, as one package with `legacy_geometry: true` (#533), and the kernel
accepts it. -/
@[test] def flat_requests_carry_legacy_geometry : IO Unit := do
  let s ← Scratch.empty "legacy geometry flat"
  discard <| s.write "lib.vast" "fn one() -> Int { 1 }"
  for (file, source, libraries) in #[
    ("flat.vast", "fn main() -> Int { 0 }", #[]),
    ("with_lib.vast", "fn main() -> Int { one() - 1 }", #["lib.vast"]),
    ("shown.vast",
     "fn main() -> StdIO<Int> { StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let X = Affine(QQ, 2); let d = log.show_or_exit(dim(X)); int(d) - 2 }) }",
     #[])] do
    discard <| s.write file source
    let mut command ← s.cli
    command := command.args #["check", file]
    for library in libraries do
      command := command.args #["--lib", library]
    let wire ← capturedWire command currentProtocol
    expect! (wire.get? "input").isNone, s!"{file}: {wire.compress}"
    expect! wire["root"] == "vastitas:compat:flat", s!"{file}: {wire.compress}"
    expect! wire["legacy_geometry"] == true, s!"{file}: {wire.compress}"
    let response ← kernel wire "check"
    expect! response["ok"] == true, s!"{file}: {response.compress}"

end Vastitas.Test.ProtocolShape
