import VastitasStorageTest.SourceRegression
import VastitasKernel.MidIR.StorageEntry

namespace VastitasKernel.Storage.ValueFlow.Regression
open ResourceSource

private def require (name : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError s!"value flow regression: {name}")

private def signatures : List Signature := [⟨[], .bool⟩, ⟨[], .int⟩, ⟨[.bool, .int], .int⟩]
private def intBlock (value : String) : Indexed.FunctionSource.Block := .mk [] (.integer value {}) {}
private def boolBlock : Indexed.FunctionSource.Block := .mk [] (.boolean true {}) {}

private def changeMain (change : ResourceSource.Function → ResourceSource.Function) : ResourceSource.Program :=
  let input := ResourceSource.Regression.fixture
  {input with packages := input.packages.map fun pkg => {pkg with modules := pkg.modules.map fun m =>
    {m with functions := m.functions.map fun f => if f.name == "main" then change f else f}}}

private def fixture : ResourceSource.Program := changeMain fun f => {f with
  body :=
  [.value "decision" .bool boolBlock {},
   .branchValue "decision" [.value "leftOnly" .int (intBlock "11") {}]
     [.value "rightOnly" .int (intBlock "19") {}] {},
   .value "answerInput" .int (intBlock "42") {}] ++ f.body
  valueBody := .mk [] (.variable "answerInput" {}) {}}

/-- The scalar statements of `fixture` alone. The entry has no operation on an
arena (#681). -/
private def scalarOnly : ResourceSource.Program := changeMain fun f => {f with
  body :=
  [.value "decision" .bool boolBlock {},
   .branchValue "decision" [.value "leftOnly" .int (intBlock "11") {}]
     [.value "rightOnly" .int (intBlock "19") {}] {},
   .value "answerInput" .int (intBlock "42") {}]
  valueBody := .mk [] (.variable "answerInput" {}) {}}

/-- The blocks of the entry of a program, with a call of the Core function of
each fragment (`MidIR.StorageEntry.blocks`). No program here has a nominal
operation or a product. -/
private def entryBlocks (program : ResourceSource.Program) : Option (Array (MidIR.Block .optimization)) := do
  let checked ← (ResourceSource.check program true).toOption
  let entry ← program.entry
  if selected : program.entry = some entry then
    let context := (checked.execution entry selected).checked.context
    let value (fragment : Nat) : Option (MidIR.Opcode .optimization) := do
      let target ← checked.targets.entries[fragment]?
      let function ← checked.values.compiled.core.module.functions.find? (·.id == target.function)
      return .call (← MidIR.CallTarget.ofCore function ⟨fragment, []⟩)
    MidIR.StorageEntry.blocks value [] [] context.flow.toList (← context.returnedValue).1
  else none

private def valueCalls (blocks : Array (MidIR.Block .optimization)) : Nat :=
  (blocks.toList.flatMap (·.ops.toList)).countP (·.code matches .call _)
private def callees (blocks : Array (MidIR.Block .optimization)) : List MidIR.StorageEffects.Callee :=
  blocks.toList.flatMap MidIR.StorageEntry.Block.callees
private def codeAt (blocks : Array (MidIR.Block .optimization)) (ref : MidIR.Ref) :
    Option (MidIR.Opcode .optimization) := do
  return (← (← blocks[ref.block]?).ops[ref.slot]?).code

#eval show IO Unit from do
  let code : List ValueFlow.Statement := [.value 0 0 [], .branch (.slot 0)
    [.value 1 1 []] [.value 2 1 []], .value 3 1 [], .value 4 2 [0, 3]]
  let .ok checked := ValueFlow.check signatures [] code
    | throw (IO.userError "well-typed branch slots rejected")
  require "branch locals leave lexical scalar scope"
    (type? checked.finalState.slots 1 == none && type? checked.finalState.slots 2 == none)
  for (name, input) in [
    ("missing fragment", [.value 0 999 []]),
    ("wrong argument order/types", [.value 0 0 [], .value 1 1 [], .value 2 2 [1, 0]]),
    ("undefined branch slot", [.branch (.slot 0) [] []]),
    ("non-Bool branch", [.value 0 1 [], .branch (.slot 0) [] []]),
    ("duplicate slot", [.value 0 0 [], .value 0 1 []]),
    ("sibling slot leak", [.value 0 0 [], .branch (.slot 0) [.value 1 1 []] [.value 2 2 [0, 1]]]),
    ("branch result leak", [.value 0 0 [], .branch (.slot 0) [.value 1 1 []] [], .value 2 2 [0, 1]]),
    ("branch name resurrection", [.value 0 0 [], .branch (.slot 0) [.value 1 1 []] [], .value 1 1 []])
  ] do require name (!(ValueFlow.check signatures [] input).isOk)
  require "duplicate typed inputs" (!(ValueFlow.check signatures [(0, .bool), (0, .bool)] []).isOk)
  let .ok source := ResourceSource.check fixture true
    | throw (IO.userError "mixed full-authority source rejected")
  require "one source position per fragment" (source.lowered.sites.length == source.targets.entries.length)
  require "fresh source positions" (decide source.lowered.sites.Nodup)
  let some entry := fixture.entry | throw (IO.userError "missing source main")
  let some function := source.lowered.functions[entry]? | throw (IO.userError "missing lowered main")
  let some (fragment, arguments, _) := function.valueResult | throw (IO.userError "missing main return")
  let some target := source.targets.entries[fragment]? | throw (IO.userError "missing main Core target")
  -- The terminal block names `answerInput` only: the visible `decision` is
  -- no parameter (#797), and the branch-local scalars are out of scope.
  require "terminal signature takes the one scalar it names, and no branch-local one"
    (target.signature.parameters == [.int] && arguments.length == 1)
  let some blocks := entryBlocks fixture | throw (IO.userError "mixed lowering rejected")
  let some head := blocks[0]? | throw (IO.userError "mixed lowering has no block")
  require "the runtime condition is the value of the actual slot" (match head.term with
    | .branch choice .. => (codeAt blocks choice).any (· matches .call _)
    | _ => false)
  let returned (blocks : Array (MidIR.Block .optimization)) : Bool := blocks.back?.any fun block =>
    match block.term with
    | .ret _ value => (codeAt blocks value).any fun
      | .call function => function.result == .int
      | _ => false
    | _ => false
  require "the entry calls each checked Core function once and returns the last value"
    (blocks.size == 4 && valueCalls blocks == 5 && returned blocks)
  let some static := entryBlocks ResourceSource.Regression.fixture
    | throw (IO.userError "static resource lowering rejected")
  require "a static resource entry has one value call and no branch"
    (static.size == 1 && valueCalls static == 1 && returned static)
  -- Only a checked operation on an arena becomes a storage call (#681).
  require "both entries perform the storage calls of the schedule in order"
    ([blocks, static].all fun blocks => callees blocks == [.allocate, .fill, .expect, .drop])
  let some scalar := entryBlocks scalarOnly | throw (IO.userError "scalar-only resource lowering rejected")
  require "a scalar-only entry keeps its value flow, runtime condition and returned value, and calls no storage"
    (scalar.size == 4 && valueCalls scalar == 5 && returned scalar && callees scalar == [] &&
      scalar.all fun block => block.ops.all fun op => op.code matches .call _)
  let .ok markers := Native.compile [.branch true [] [.branch false [] []]]
    | throw (IO.userError "branch-only schedule rejected")
  require "branch markers alone are no storage call"
    (markers.instructions.length == 10 && MidIR.StorageEffects.resolveArms markers.instructions == some [])
  let lifecycle : List Storage.Statement := [.action (.allocate 0 .f64 1), .action (.drop 0)]
  let .ok allocated := Native.compile [.branch true lifecycle lifecycle]
    | throw (IO.userError "allocating schedule rejected")
  require "the operations under a branch are storage calls"
    (allocated.instructions.length == 9 &&
      (MidIR.StorageEffects.resolveArms allocated.instructions).map (·.map (·.target)) ==
        some [.allocate, .drop, .allocate, .drop])
  let raw : Functions.Program := ⟨source.lowered.functions, entry⟩
  for (name, mutate) in [
    ("forged return fragment", fun (f : Functions.Function) => {f with valueResult := some (999999, arguments, .int)}),
    ("forged return slot", fun f => {f with valueResult := some (fragment, [999999, 999999], .int)}),
    ("forged result type", fun f => {f with valueResult := some (fragment, arguments, .bool)}),
    ("forged branch slot", fun f => {f with body := .branch (.slot 999999) [] [] :: f.body})
  ] do
    let forged := {raw with functions := raw.functions.map fun f => if f.id == entry then mutate f else f}
    require name (!(Functions.check forged (ResourceSource.numericalEnvironment source.pureProgram) source.targets.signatures).isOk)
  let unusedBad : Functions.Function := {
    id := 999999, parameters := [], results := [], body := [], valueResult := some (999999, [], .pair .int)}
  require "discarded Pair result still audits fragment signature"
    (!(Functions.check {raw with functions := raw.functions ++ [unusedBad]}
      (ResourceSource.numericalEnvironment source.pureProgram) source.targets.signatures).isOk)
  IO.println "Resource value flow: both-arm scalar scope, fresh slots, actual Core target signatures, source positions, runtime branch extraction, storage calls and forged return IR passed"

end VastitasKernel.Storage.ValueFlow.Regression
