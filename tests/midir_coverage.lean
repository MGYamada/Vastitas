import tests.common

/-! The fixtures of the admitted rows of the MidIR coverage ledger (#750, #751).
`check_midir_coverage.py` checks each admitted row's opcode and lowering
theorem against the compiled registry; this test checks that its fixtures
actually lower to those opcodes. Each fixture is an LLVM preview source or
an accepting package of the conformance corpus. The `midir-dump` action
reports the registry tags of both phases of the module; together the
fixtures of a row must use every opcode the row names. It also reports the
constructor census of the checked input (`LLVM.Census`): a row admitted
through the storage effects must occur in the census of one of its fixtures.
No census contains an unreachable row: neither a checked input nor a MidIR
module can hold one. No dump of an admitted fixture contains an excluded row
or uses its opcode: the public check refuses every input that would reach it.
No row is refused or pending: every constructor of a checked input reaches
the LLVM module. -/
namespace Vastitas.Test.MidirCoverage

open Lean (Json toJson)
open System (FilePath)

def TRIPLE : String := "aarch64-apple-darwin"

def LAYOUT : String := "e-m:o-i64:64-n32:64-S128"

/-- The opcodes of the storage effects: a statement with constant words and one
that reads extents of the run. -/
def STORAGE_OPCODES : Array String := #["midir.storage.statement.v1", "midir.storage.shaped.v1"]

def json (path : String) : IO Json := do
  parseJson (← read ((← root) / path))

/-- The cases of the example corpus by their identity. -/
partial def corpus : IO (Std.TreeMap String Json) := do
  let corpus ← toml ((← root) / "examples/corpus.toml")
  let cases ← corpus["case"].items
  return Std.TreeMap.ofArray (← cases.mapM (fun case => do return ((← case["id"].text), case)))

/-- The checked request of a fixture: an LLVM preview source as the root module
of a package, or a corpus package by its case identity. -/
def fixtureWire (fixture : String) (corpus : Std.TreeMap String Json) : IO Json := do
  if let some name := fixture.after? "llvm/fixtures/" then
    let s ← Scratch.empty "coverage fixture"
    let source ← read ((← root) / fixture)
    s.writePackage "app" source ""
    let manifest := s.path / "app/Vastitas.toml"
    expect! name.endsWith ".vast", fixture
    return (← capturedWire (← manifestCommand "check" manifest) currentProtocol)
  let case ← corpus[fixture]?.mustOr s!"unknown corpus case {fixture}"
  expect! case["kind"].text? == some "package", fixture
  expect! case["expect"].text? == some "accept", fixture
  let manifest := (← root) / "examples" / (← case["path"].text)
  capturedWire (← manifestCommand "check" manifest) currentProtocol

/-- The rows of the ledger with one disposition. -/
def rows (ledger : Json) (disposition : String) : IO (Array Json) := do
  return (← ledger["coverage"].items).filter (fun (row : Json) => row["disposition"] == disposition)

/-- The constructors of the unreachable rows of the ledger. -/
def unreachable (ledger : Json) : IO (Std.TreeSet String) := do
  return Std.TreeSet.ofArray (← (← rows ledger "unreachable").mapM (fun row => row["origin"].text))

/-- A sorted, unique list of strings that the dump reports. -/
def sortedNames (response : Json) (field : String) (fixture : String)
    : IO (Std.TreeSet String) := do
  let names ← (← response["midir"][field].items).mapM (fun name => name.text)
  let mut sorted := names
  sorted := sorted.sorted
  sorted := sorted.deduplicated
  expect! names == sorted, s!"{fixture}: {field} are sorted and unique"
  return Std.TreeSet.ofArray names

/-- The registry tags that the dumped modules of a fixture use, and the
constructor census of its checked input. -/
def fixtureDump (fixture : String) (corpus : Std.TreeMap String Json)
    : IO ((Std.TreeSet String) × (Std.TreeSet String)) := do
  let wire ← fixtureWire fixture corpus
  let response ← kernelWithArgs wire #["midir-dump", TRIPLE, LAYOUT]
  expect! response["ok"] == true, s!"{fixture}: {response.compress}"
  return ((← sortedNames response "tags" fixture), (← sortedNames response "origins" fixture))

def fixtureTags (fixture : String) (corpus : Std.TreeMap String Json)
    : IO (Std.TreeSet String) := do
  return (← fixtureDump fixture corpus).1

@[test] def admitted_rows_lower_their_fixtures_to_their_registered_opcodes : IO Unit := do
  let ledger ← json "config/midir-coverage.json"
  let registry ← json "config/midir-registry.json"
  let registered :=
      Std.TreeSet.ofArray (← (← registry["entries"].items).mapM (fun entry => entry["tag"].text))
  let corpus ← corpus
  let admitted :=
      (← ledger["coverage"].items).filter (fun (row : Json) => row["disposition"] == "admitted")
  expect! !admitted.isEmpty
  let mut dumped : Std.TreeMap String ((Std.TreeSet String) × (Std.TreeSet String)) := {}
  for row in admitted do
    let origin ← row["origin"].text
    let fixtures ← row["fixtures"].items
    expect! !fixtures.isEmpty, s!"{origin}: no fixture"
    let mut used : Std.TreeSet String := {}
    let mut census : Std.TreeSet String := {}
    for fixture in fixtures do
      let fixture ← fixture.text
      if !dumped.contains fixture then
        let (tags, origins) ← fixtureDump fixture corpus
        for tag in tags do
          expect! registered.contains tag, s!"{fixture}: unregistered tag {tag}"
        dumped := dumped.insert fixture (tags, origins)
      used := used.insertMany (← dumped[fixture]?.must).1
      census := census.insertMany (← dumped[fixture]?.must).2
    -- A row without an opcode of its own names a constructor that its
    -- fixtures hold.
    if row["opcode"].isNull || STORAGE_OPCODES.any (fun op => row["opcode"] == op) then
      expect! census.contains origin, s!"{origin}: absent from the census of its fixtures"
    let opcodes ← match row["opcode"] with
      | .null => pure #[]
      | .str opcode => pure #[opcode]
      | .arr opcodes => opcodes.mapM (fun op => op.text)
      | other => throw <| IO.userError s!"{origin}: opcode {other.compress}"
    for opcode in opcodes do
      let tag ← (opcode.after? "midir.").must
      expect! used.contains tag, s!"{origin}: no fixture uses {tag}; fixtures use {repr used}"
  let hidden ← unreachable ledger
  expect! !hidden.isEmpty
  let excluded :=
      Std.TreeSet.ofArray (← (← rows ledger "excluded").mapM (fun row => row["origin"].text))
  let excludedTags := Std.TreeSet.ofArray (← (← rows ledger "excluded").mapM (fun row => do
                ((← row["opcode"].text).after? "midir.").must))
  expect! !excluded.isEmpty
  for (fixture, (tags, census)) in dumped do
    expect! !census.any hidden.contains,
      s!"{fixture}: unreachable rows in its census: {repr (census.filter hidden.contains)}"
    expect! !census.any excluded.contains && !tags.any excludedTags.contains,
      s!"{fixture}: excluded rows in its dump: {repr (census.filter excluded.contains)}"

/-- Every row has one of the dispositions of a constructor that reaches the LLVM
module or that no checked input holds. -/
@[test] def no_row_is_refused_or_pending : IO Unit := do
  let ledger ← json "config/midir-coverage.json"
  let mut dispositions : Std.TreeSet String := {}
  for row in ← ledger["coverage"].items do
    dispositions := dispositions.insert (← row["disposition"].text)
  expect! dispositions.toArray ==
      #["admitted", "carried", "erased", "excluded", "held", "registry", "unreachable"]

/-- The census of a checked input before any lowering: it is the census that
`midir-dump` reports for a storage program, without the native instructions
and MidIR operations that only the lowering creates. -/
@[test] def the_checked_census_needs_no_lowering : IO Unit := do
  let corpus ← corpus
  let wire ← fixtureWire "package.storage.payloads" corpus
  let checked :=
      Std.TreeSet.ofArray
          (← (← (← kernelWithArgs wire #["census"])["census"]["origins"].items).mapM
              (fun name => name.text))
  let (_, dumped) ← fixtureDump "package.storage.payloads" corpus
  expect! checked.all dumped.contains, s!"{repr (checked.filter (!dumped.contains ·))}"
  expect! checked.contains "VastitasKernel.Storage.Action.fill"
  expect! !checked.contains "VastitasKernel.Storage.Native.Instruction.fill"
  expect! dumped.contains "VastitasKernel.Storage.Native.Instruction.fill"
  -- The census of a runtime plan reports the runtime actions and the shapes
  -- that the checker derived for them. Its dump uses the shaped effects.
  let wire ← fixtureWire "llvm/fixtures/RuntimeMove.vast" corpus
  let (tags, _) ← fixtureDump "llvm/fixtures/RuntimeMove.vast" corpus
  expect! tags.contains "storage.shaped.v1", s!"{repr tags}"
  let runtime ← kernelWithArgs wire #["census"]
  for name in #[
    "VastitasKernel.ResourceSource.RuntimeAction.move",
    "VastitasKernel.Storage.Shapes.Action.move",
    "VastitasKernel.Storage.Shapes.Extent.literal"] do
    expect! (← runtime["census"]["origins"].items).any (fun (origin : Json) => origin == name),
      s!"{name}: {runtime.compress}"
  -- An input that does not check has no census.
  let broken ← Place.of wire
  broken["version"].set 9
  let refused ← kernelWithArgs (← broken.get) #["census"]
  expect! refused["ok"] == false, s!"{refused.compress}"
  expect! refused["diagnostics"][0]["code"] == "E_PROTOCOL"

@[test] def the_dump_reports_the_tags_of_both_phases : IO Unit := do
  let corpus := {}
  -- Both phases of a Nat library keep the same arithmetic tags. A finite
  -- lookup reports the nominal form of the optimization phase and the
  -- ordinal form of the execution phase.
  let tags ← fixtureTags "llvm/fixtures/NaturalArithmetic.vast" corpus
  expect! tags.toArray == #["control.ret.v1", "nat_add.v1", "nat_div.v1", "nat_mul.v1"]
  let lookup ← fixtureTags "llvm/fixtures/StructuredLookup.vast" corpus
  for tag in #[
    "finite.tag.v1",
    "finite.ordinal.v1",
    "finite.lookup.tag.v1",
    "finite.lookup.ordinal.v1"] do
    expect! lookup.contains tag, s!"{tag}: {repr lookup}"

@[test] def the_census_reports_the_constructors_of_the_checked_input : IO Unit := do
  let corpus ← corpus
  -- A storage program reports its source actions, the checked actions and
  -- statements of its entry and its value flow; a numerical one also its
  -- coverage origins, which have no derived `Repr`.
  let (tags, payloads) ← fixtureDump "package.storage.payloads" corpus
  expect! tags.contains "storage.statement.v1", s!"{repr tags}"
  for name in #[
    "VastitasKernel.ResourceSource.Action.fill",
    "VastitasKernel.ResourceSource.Statement.action",
    "VastitasKernel.Storage.Action.fill",
    "VastitasKernel.Storage.Statement.action",
    "VastitasKernel.Storage.ValueFlow.Statement.value"] do
    expect! payloads.contains name, s!"{name}: {repr payloads}"
  expect! !payloads.contains "VastitasKernel.Storage.Action.gemm"
  let (_, numerical) ← fixtureDump "package.numerical.numerical" corpus
  for name in #[
    "VastitasKernel.Storage.Action.gemm",
    "VastitasKernel.Storage.NumericalCoverage.Origin.product"] do
    expect! numerical.contains name, s!"{name}: {repr numerical}"
  -- The receipts contribute the plain data beside their proofs: the steps
  -- of a contraction tree, named by hand, and the families of coverage
  -- origins; a diagonal pairing contributes the statements it replays.
  let (_, tree) ← fixtureDump "package.tensor.contraction-tree" corpus
  for name in #[
    "VastitasKernel.Storage.TensorTree.StepOperation.contraction",
    "VastitasKernel.Storage.TensorTree.Producer.join",
    "VastitasKernel.Storage.NumericalCoverage.Family.tree"] do
    expect! tree.contains name, s!"{name}: {repr tree}"
  let (_, pairing) ← fixtureDump "llvm/fixtures/DiagonalPairing.vast" corpus
  expect! pairing.contains "VastitasKernel.Storage.Action.diagonalScale"
  expect! !pairing.contains "VastitasKernel.Storage.Native.Instruction.diagonalScale"
  -- Text of the input is data: a comment that names a constructor reaches
  -- the checked source only inside a string literal, which the census
  -- skips. A request names no package directory (#1046).
  let s ← Scratch.empty "coverage census"
  let directory := "VastitasKernel.Storage.Action.gemm"
  let example' := (← root) / "examples/packages/storage/payloads"
  discard <| s.write "payloads/Vastitas.toml" (← read (example' / "Vastitas.toml"))
  discard <| s.write "payloads/main.vast" s!"// {directory}\n{(← read (example' / "main.vast"))}"
  let wire ← capturedWire (← manifestCommand "check" (s.path / "payloads/Vastitas.toml"))
      currentProtocol
  expect! wire.compress.contains directory
  let response ← kernelWithArgs wire #["midir-dump", TRIPLE, LAYOUT]
  expect! response["ok"] == true, s!"{response.compress}"
  let named ← sortedNames response "origins" directory
  expect! named.contains "VastitasKernel.Storage.Action.fill"
  expect! !named.contains directory, s!"{repr named}"
  -- A pure program reports only the constructors of its source.
  let (_, pure) ← fixtureDump "llvm/fixtures/NaturalArithmetic.vast" corpus
  expect! pure.toArray.all (·.startsWith "VastitasKernel.")
  expect! !pure.toArray.any (·.startsWith "VastitasKernel.Storage.")

end Vastitas.Test.MidirCoverage
