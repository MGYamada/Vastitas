import VastitasPublicTest.SingletonFixtures
import VastitasKernel.MidIR.PackageLink
import VastitasKernel.MidIR.StorageEntry
import VastitasKernel.RegressionRequest
import VastitasKernel.RegressionSupport

set_option autoImplicit false

namespace VastitasKernel.MidIR.Regression
open Indexed
private def owner (n : String) : DeclId := ⟨⟨⟨"/mid", "mid", "1"⟩, []⟩, n⟩
private def bit : FiniteSort := .carrier (owner "Bit")
private def other : FiniteSort := .carrier (owner "Other")
private def env : Environment :=
  [⟨owner "Bit", .finiteCarrier ["off", "on"]⟩, ⟨owner "Other", .finiteCarrier ["off", "on"]⟩]
private def check := RegressionSupport.check "finite MidIR regression"

#eval check "finite declaration replay compares rows, carrier order and nominal owners in final Core" (Id.run do
  let tag (n : String) : Source.FiniteTag := ⟨n, {}⟩
  let carrier : Source.Declaration := ⟨"Bit", .finiteCarrier [tag "off", tag "on"], true, {}⟩
  let point : Source.Declaration := ⟨"point", .finiteTable [] ⟨["Bit"], {}⟩ [⟨[], tag "on", {}⟩], true, {}⟩
  let module : Source.Module := ⟨{ (default : Namespace.Module) with path := [], isPublic := true }, [point, carrier], []⟩
  let id := (owner "point").scope.package
  let program : Source.Program := ⟨"main.vast", id.source, [⟨id, [], [module], none⟩], false, false, false⟩
  let matchesCore := ResourceSource.Wire.finiteEntriesMatch program.indexed program.owned
  let table (result : String) : Entry := ⟨owner "point", .finiteTable [] (owner "Bit") [([], result)]⟩
  let bits : Entry := ⟨owner "Bit", .finiteCarrier ["off", "on"]⟩
  return matchesCore [table "on", bits] && !matchesCore [table "off", bits] &&
    !matchesCore [table "on", ⟨owner "Bit", .finiteCarrier ["on", "off"]⟩] &&
    !matchesCore [⟨owner "unrelated", (table "on").declaration⟩, bits] && !matchesCore [bits] &&
    !matchesCore [table "on", bits, ⟨owner "Extra", .finiteCarrier ["other"]⟩] &&
    !ResourceSource.Wire.finiteEntriesMatch program.indexed [] [bits])

#guard ExactFold.literalComparison .ne (.ascribe (.pure .nat) (.natural (2^128))) (.natural 0) == some true
#guard ExactFold.literalComparison .eq (.natural (2^128)) (.natural (2^128)) == some true
#guard (ExactFold.literalComparison .eq (.integer 0) (.natural 0)).isNone
#guard (ExactFold.literalComparison .ne (.ascribe (.pure .int) (.natural 0)) (.integer 1)).isNone
#guard (ExactFold.literalComparison .eq (.variable 0 ⟨.pure .int, none⟩) (.integer 0)).isNone

private def fn (blocks : Array (Block .optimization)) : Function .optimization :=
  ⟨⟨owner "flip"⟩, 0, ⟨0, []⟩, #[.finite bit], .finite bit, blocks⟩
private def graph : Array (Block .optimization) := #[
  ⟨#[.finite bit], #[⟨.finiteTag bit "on", []⟩, ⟨.compare .eq (.finite bit), [⟨0,0⟩, ⟨0,1⟩]⟩],
    .branch ⟨0,2⟩ ⟨1, ⟨0⟩, []⟩ ⟨2, ⟨0⟩, []⟩⟩,
  ⟨#[], #[⟨.finiteTag bit "off", []⟩], .jump ⟨3, ⟨1⟩, [⟨1,0⟩]⟩⟩,
  ⟨#[], #[], .jump ⟨3, ⟨2⟩, [⟨0,1⟩]⟩⟩,
  ⟨#[.finite bit], #[], .ret ⟨3⟩ ⟨3,0⟩⟩]

private def update (i : Nat) (f : Block .optimization → Block .optimization) :=
  fn (graph.modify i f)
#eval check "both tag phases validate" ((fn graph).execute env).isSome
#eval check "membership of a symbolic tag" (!(validFunction env (update 1 fun b =>
  { b with ops := #[⟨.finiteTag bit "bad", []⟩] })))
#eval check "ordinal range" (!(Opcode.valid env (.finiteOrdinal bit 2)))
#eval check "same labels in two nominal carriers" (!(validFunction env (update 1 fun b =>
  { b with ops := #[⟨.finiteTag other "off", []⟩] })))
#eval check "a join may not use a definition from a sibling" (!(validFunction env (update 3 fun b =>
  { b with term := .ret ⟨3⟩ ⟨1,0⟩ })))
#eval check "same-block self-use" (!(validFunction env (update 0 fun b =>
  { b with ops := b.ops.set! 1 ⟨.compare .eq (.finite bit), [⟨0,1⟩, ⟨0,2⟩]⟩ })))
#eval check "every incoming edge supplies the join parameter" (!(validFunction env (update 2 fun b =>
  { b with term := .jump ⟨3, ⟨2⟩, []⟩ })))
#eval check "unreachable block" (!(validFunction env (update 0 fun b =>
  { b with term := .jump ⟨1, ⟨0⟩, []⟩ })))
#eval check "absent destination" (!(validFunction env (update 1 fun b =>
  { b with term := .jump ⟨9, ⟨1⟩, []⟩ })))
#eval check "backedge" (!(validFunction env (update 1 fun b =>
  { b with term := .jump ⟨1, ⟨1⟩, []⟩ })))
#eval check "sibling token" (!(validFunction env (update 2 fun b =>
  { b with term := .jump ⟨3, ⟨1⟩, [⟨0,1⟩]⟩ })))
#eval check "stale token at return" (!(validFunction env (update 3 fun b =>
  { b with term := .ret ⟨0⟩ ⟨3,0⟩ })))

#eval check "distinct specializations may share a family; duplicate keys, symbols and stale entries fail" (Id.run do
  let first := fn graph
  let second := { first with coreId := 1, specialization := ⟨1, []⟩ }
  let m := Module.mk .null env #[first, second] none [] []
  let distinct := { second with id := ⟨owner "other"⟩ }
  return m.execute.isSome &&
    ({ m with functions := #[first, { second with specialization := first.specialization }] }).execute.isNone &&
    ({ m with functions := #[first, { distinct with specialization := first.specialization }] }).execute.isNone &&
    ({ m with functions := #[first, { second with coreId := first.coreId }] }).execute.isNone &&
    ({ m with functions := #[first, distinct] }).execute.isSome &&
    ({ m with functions := #[first], entry := some 0 }).execute.isNone)

#eval check "module resolves direct calls by owner, key, symbol and exact nominal ABI" (Id.run do
  let leaf := { fn graph with specialization := ⟨0,[.concrete 7]⟩ }
  let caller (target : CallTarget) : Function .optimization :=
    { leaf with
      coreId := 1, specialization := ⟨1,[]⟩, id := ⟨owner "forward"⟩
      blocks := #[⟨#[.finite bit], #[⟨.call target,[⟨0,0⟩]⟩], .ret ⟨0⟩ ⟨0,1⟩⟩] }
  let module (target : CallTarget) := Module.mk .null env #[leaf,caller target] none [] []
  let target := leaf.target
  let probe := {leaf with specialization := ⟨0,[.probe 7]⟩}
  return (module target).execute.isSome &&
    (module {target with symbol := 1}).execute.isNone &&
    (module {target with family := ⟨owner "wrong"⟩}).execute.isNone &&
    (module {target with key := ⟨9,[]⟩}).execute.isNone &&
    (module {target with key := ⟨0,[.concrete 8]⟩}).execute.isNone &&
    (Module.mk .null env #[probe, caller probe.target] none [] []).execute.isNone &&
    (module {target with params := [.finite other]}).execute.isNone &&
    (module {target with result := .finite other}).execute.isNone &&
    ({module target with functions := #[caller target,leaf]}).execute.isNone)

#eval check "Unit and Bool stay distinct before their shared internal i1 ABI" (Id.run do
  let unit := { (fn graph) with
    params := #[]
    result := .unit
    blocks := #[⟨#[], #[⟨.unit, []⟩], .ret ⟨0⟩ ⟨0,0⟩⟩] }
  let badReturn := {unit with result := .bool}
  let withOp (op : Op .optimization) := {unit with blocks := unit.blocks.modify 0 fun b =>
    {b with ops := b.ops.push op}}
  let v : Ref := ⟨0,0⟩
  return (unit.execute env).isSome && (badReturn.execute env).isNone &&
    ([⟨.boolAnd,[v,v]⟩, ⟨.boolOr,[v,v]⟩, ⟨.boolNot,[v]⟩].all fun op => ((withOp op).execute env).isNone))
#eval check "Boolean opcodes reject the wrong operand count" (Id.run do
  let invalid (op : Op .optimization) := validFunction env (update 0 fun b =>
    {b with ops := b.ops.push op})
  let v : Ref := ⟨0,2⟩
  return !invalid ⟨.boolOr,[v]⟩ && !invalid ⟨.boolNot,[v,v]⟩)

private def tagResult : Core.Result := ⟨.finite bit, none⟩
private def boolResult : Core.Result := ⟨.pure .bool, none⟩
private def body : Core.Term :=
  .letE 12 (.finiteTag bit "on")
    (.branch (.binary .eq (.variable 9 tagResult) (.variable 12 tagResult) boolResult)
      (.scope (.finiteTag bit "off")) (.variable 12 tagResult) tagResult)
private def core (body : Core.Term) : Core.Function :=
  ⟨0, owner "flip", [⟨9, tagResult⟩], .finite bit, body, {}⟩
#eval check "accepted indexed Core lowers to four typed blocks" (Id.run do
  let f := core body
  let m : Core.Module := ⟨⟨env, [], []⟩, [f], none⟩
  let .ok checked := Core.Typing.checkModule m false | return false
  let some source := checked.module.functions.head? | return false
  let some out := lowerFunction env ⟨0, []⟩ source | return false
  return out.blocks.size == 4 && (out.execute env).isSome)
#eval check "unsupported call in a dead branch rejects the function" (
  (lowerFunction env ⟨0, []⟩ (core (.branch (.boolean false)
    (.call 42 [] [] tagResult) (.finiteTag bit "on") tagResult))).isNone)

#eval check "omission of a root, dependency call or nonwinning sibling rejects the link witness" (Id.run do
  let foreign : DeclId := ⟨⟨⟨"/dep","dep","1"⟩,[]⟩,"select"⟩
  let left := {core (.finiteTag bit "off") with id := 0, definition := foreign}
  let right := {left with id := 1, body := .finiteTag bit "on"}
  let entry := {core (.call 1 [.finiteTag bit "off"] [] tagResult) with id := 2, definition := owner "main"}
  let m : Core.Module := ⟨⟨env, [], []⟩, [left,right,entry], some 2⟩
  return PackageLink.rootCovered m "/mid" #[0,1,2] && !PackageLink.rootCovered m "/mid" #[0,1] &&
    PackageLink.closed m #[0,1,2] && !PackageLink.closed m #[0,2] &&
    PackageLink.familiesCovered m #[0,1,2] && !PackageLink.familiesCovered m #[1,2])

#eval check "finite literal actuals lower at direct calls and both Bool operands are typed" (Id.run do
  let target : CallTarget := ⟨⟨owner "select"⟩,0,⟨0,[]⟩,[.finite bit],.finite bit⟩
  let term := Core.Term.call 0 [.finiteTag bit "on"] [] tagResult
  let some f := lowerFunction env ⟨1,[]⟩ {core term with id := 1} #[target] | return false
  let yes := Core.Term.binary .and (.boolean true) (.boolean false) boolResult
  let bad := Core.Term.binary .and (.finiteTag bit "on") (.boolean true) boolResult
  return f.blocks[0]?.any (fun b => b.ops.toList.map (·.code.tag) == ["finite.tag.v1","static.call.v1"]) &&
    (lowerFunction env ⟨2,[]⟩ {core yes with returnType := .pure .bool}).isSome &&
    (lowerFunction env ⟨2,[]⟩ {core bad with returnType := .pure .bool}).isNone)

open Lean
private def request (value : Bool) : Json :=
  RegressionRequest.physical (if value then "choiceTrue" else "choiceFalse")

#eval check "same-identity functions with different bodies retain different checked revisions" (Id.run do
  let .ok a := ResourceSource.Wire.check (request true) false | return false
  let .ok b := ResourceSource.Wire.check (request false) false | return false
  let some ma := (PackageLink.link a).map (·.opt) | return false
  let some mb := (PackageLink.link b).map (·.opt) | return false
  let some ea := ma.execute | return false
  let some f := ea.functions[0]? | return false
  return ma.revision != mb.revision && ma.revision == ea.revision &&
    ma.functions.size == 1 && f.id.owner.name == "choice" &&
    f.specialization.definition == 0 && f.specialization.targets.isEmpty)

#eval check "a library links its functions without an entry" (Id.run do
  let .ok library := ResourceSource.Wire.check (request true) false | return false
  let some linked := PackageLink.link library | return false
  return linked.opt.entry == none && linked.originals == #[0] && linked.outputs.isEmpty &&
    linked.dispositions.map (·.localId) == #[some 0])

/-! The entry of a resource program is a function of the same MidIR. -/
section StorageEntries
open StorageEntry StorageEffects

private def entryOf (blocks : Array (Block .optimization)) : Function .optimization :=
  ⟨⟨owner "main"⟩, 0, ⟨0, []⟩, #[], .int, blocks⟩
/-- The scalar body 0 is the constant 42, and the body 1 is the constant `true`. -/
private def constants : Nat → Option (Opcode .optimization)
  | 0 => some (.integer 42)
  | 1 => some (.boolean true)
  | _ => none
/-- Allocate, choose one of two arms by a computed condition, drop, return 42. -/
private def flow : List Storage.ValueFlow.Statement :=
  [.value 90 0 [], .value 91 1 [], .action (.allocate 17 .f32 2),
   .branch (.slot 91) [.action (.allocate 18 .f64 1), .action (.drop 18)]
     [.action (.allocate 19 .f32 3), .action (.drop 19)],
   .action (.drop 17)]
private def plan : List Storage.Statement := Storage.ValueFlow.project flow
private def built : Option (Function .optimization) := (blocks constants [] [] flow 90).map entryOf
private def physicalCalls : List (Site Storage.Symbol) := ((physical plan).map (·.calls.map Call.site)).getD []
private def executed : Option (Function .execution) := do Function.perform env (← built) physicalCalls
private def withBlock (f : Function .execution) (i : Nat) (g : Block .execution → Block .execution) :=
  { f with blocks := f.blocks.modify i g }

#eval check "a schedule keeps the order of its actions, and a value stands before its first use" (Id.run do
  let some opt := built | return false
  return validFunction env opt && opt.blocks.size == 4 &&
    opt.blocks.toList.map (·.ops.toList.map (·.code.tag)) ==
      [["storage.statement.v1", "bool.const.v1"], ["storage.statement.v1", "storage.statement.v1"],
       ["storage.statement.v1", "storage.statement.v1"], ["storage.statement.v1", "int.const.v1"]] &&
    (opt.blocks[0]?.any fun b => b.term matches .branch ⟨0, 1⟩ ⟨1, _, []⟩ ⟨2, _, []⟩))

#eval check "a value waits for the first statement that reads it" (
  let value (name : Nat) (arguments : List Nat := []) : Storage.ValueFlow.Statement := .value name 0 arguments
  let action (name : Nat) : Storage.ValueFlow.Statement := .action (.drop name)
  let event (name : Nat) : Storage.ValueFlow.Statement := .runtime (.guard [.equal (.slot name) (.literal 3)])
  let choose (name : Nat) (yes no : List Storage.ValueFlow.Statement) : Storage.ValueFlow.Statement :=
    .branch (.slot name) yes no
  -- An unread value stays at the end, and arguments come before the value that reads them.
  sink [] [value 1, value 2, value 3 [1], action 7, event 3, action 8, event 1] ==
      [action 7, value 1, value 3 [1], event 3, action 8, event 1, value 2] &&
    sink [] [value 1, value 2 [1], event 2, event 1] == [value 1, value 2 [1], event 2, event 1] &&
    -- A value that an arm reads stands before the branch, and a value of an arm stays in it.
    sink [] [value 1, value 2, value 3, choose 1 [value 4, action 7, event 4] [event 2], event 3] ==
      [value 1, value 2, choose 1 [action 7, value 4, event 4] [event 2], value 3, event 3])

#eval check "the blocks grow in proportion to values that are defined together" (
  let program (n : Nat) : List Storage.ValueFlow.Statement :=
    (List.range n).map (.value · 0 []) ++ (List.range n).flatMap fun i =>
      [.runtime (.guard [.equal (.slot i) (.literal 3)]), .action (.allocate i .f64 1), .action (.drop i)]
  -- No value passes from the block of its definition through a call that another value precedes.
  [1, 8, 64, 512].all fun n => match blocks constants [] [] (program n ++ [.value n 0 []]) n with
    | some built => (built.foldl (fun most b => max most b.ops.size) 0) ≤ 9 && built.size == 4 * n + 1
    | none => false)

#eval check "each physical call ends a block, and all failure edges share one exit" (Id.run do
  let some f := executed | return false
  let invokes := f.blocks.toList.filter (·.term matches .invoke ..)
  let fails := f.blocks.toList.filter (·.term matches .fail _ none)
  return physicalCalls.map (·.target) == [.allocate, .allocate, .drop, .allocate, .drop, .drop] &&
    (calls f).map (·.shape) == physicalCalls.map (·.shape) && (calls f).all (·.reads.isEmpty) && invokes.length == 6 && fails.length == 1 &&
    f.blocks.size == 4 + 6 + 1 && validFunction env f && !pureTerminators f)

#eval check "a run performs the calls of the chosen arm only" (Id.run do
  let some f := executed | return false
  let some opt := built | return false
  let m : Module .execution := ⟨.null, env, #[f], some 0, [], []⟩
  let some ran := traceEntry m 8 | return false
  let some optRan := traceEntry ⟨.null, env, #[opt], some 0, [], []⟩ 8 | return false
  let some ⟨some slots, taken⟩ := run (fun i _ => if i == 0 then some (.integer 42) else some (.boolean true)) (some {}) [] flow
    | return false
  return ran.value == some (.integer 42) && optRan.value == ran.value && slots.lookup 90 == ran.value &&
    ran.calls.map (·.target) == [.allocate, .allocate, .drop, .drop] && ran.extents.isEmpty &&
    (planCalls taken).map (·.2) == some ran.calls && plannedCalls opt physicalCalls optRan == some ran.calls &&
    visitedActions opt optRan == selectedActions taken)

#eval check "the storage checker decides the phase transition" (Id.run do
  let some opt := built | return false
  let doubled := plan ++ [.action (.drop 17)]
  let reordered := [.action (.drop 17), .action (.allocate 17 .f32 2)]
  return (physical doubled).isNone && (physical reordered).isNone && (opt.execute env).isNone &&
    -- The calls must be those of the actions, in their order and number.
    (Function.perform env opt (physicalCalls.drop 1)).isNone &&
    (Function.perform env opt physicalCalls.reverse).isNone &&
    (Function.perform env opt (physicalCalls ++ physicalCalls)).isNone)

#eval check "invoke and fail are execution-phase terminators" (Id.run do
  let some f := executed | return false
  let some opt := built | return false
  let some b := f.blocks[0]? | return false
  let inOpt (term : Terminator) := validFunction env
    { opt with blocks := opt.blocks.modify 0 fun b => { b with term } }
  return !inOpt b.term && !inOpt (.fail ⟨0⟩) &&
    -- A refusal ends the optimization phase, and a failed call does not.
    !(Terminator.fail ⟨0⟩ (some .guard) matches .fail _ none) && b.term matches .invoke ..)

#eval check "each invoke needs a valid call, distinct successors and the block's token" (Id.run do
  let some f := executed | return false
  let some (Terminator.invoke call normal failure) := f.blocks[0]?.map (·.term) | return false
  let failedAt := f.blocks.size - 1
  let bad (term : Terminator) := !validFunction env (withBlock f 0 fun b => { b with term })
  return bad (.invoke {call with arguments := call.arguments ++ [.constant 0]} normal failure) &&
    -- Only an `expect` reports its source.
    bad (.invoke {call with places := [⟨1, 1, ["main"]⟩]} normal failure) &&
    bad (.invoke call normal normal) &&
    bad (.invoke call normal { failure with token := ⟨1⟩ }) &&
    bad (.invoke call { normal with token := ⟨1⟩ } failure) &&
    -- A failed call stops the function: no block runs on the failure edge.
    bad (.invoke call normal { failure with dest := normal.dest + 1 }) &&
    !validFunction env (withBlock f failedAt fun b => { b with ops := #[⟨.unit, []⟩] }) &&
    !validFunction env (withBlock f failedAt fun b => { b with term := .fail ⟨0⟩ }))

#eval check "a value of an arm and an unknown value have no place after the branch" (Id.run do
  let inside : List Storage.ValueFlow.Statement := [.value 91 1 [], .branch (.slot 91) [.value 90 0 []] []]
  let guarded : Storage.ValueFlow.Statement := .runtime (.guard [])
  return (blocks constants [] [] inside 90).isNone && (blocks constants [] [] flow 92).isNone &&
    (blocks constants [] [] (flow ++ [.value 93 2 []]) 90).isNone &&
    -- An arm has no storage with run-time extents.
    (blocks constants [] [] (flow ++ [guarded]) 90).isSome &&
    (blocks constants [] [] (flow ++ [.branch (.slot 91) [guarded] []]) 90).isNone)

/-! Storage with run-time extents. The scalar body 0 gives the extent. -/

private def sized (size : Int) : Nat → Option (Opcode .optimization)
  | 0 => some (.integer size)
  | 1 => some (.integer 42)
  | _ => none
private def extent : Storage.Shapes.Extent := .slot 80
private def column : Storage.Shapes.Layout := ⟨extent, .literal 1, extent, false⟩
private def shaped (action : Storage.Shapes.Action) : Storage.ValueFlow.Statement := .runtime (.action action)
/-- Allocate `n` cells, require `n = 3`, fill them, read the last one and drop them. -/
private def shapedFlow : List Storage.ValueFlow.Statement :=
  [.value 80 0 [], .value 90 1 [], shaped (.allocate 17 .f64 extent column),
   .runtime (.guard [.equal extent (.literal 3)]),
   shaped (.borrow 18 (.owner 17) .write), shaped (.fill 18 (.f64 1)), shaped (.release 18),
   shaped (.borrow 19 (.owner 17) .read), shaped (.expect 19 2 0 (.f64 1)), shaped (.release 19),
   shaped (.drop 17)]
private def shapedEntry (size : Int) : Option (Function .optimization × Function .execution × List (Site Storage.Symbol)) := do
  let opt ← (blocks (sized size) [] [] shapedFlow 90).map entryOf
  let places ← sites shapedFlow (← physical (Storage.ValueFlow.project shapedFlow))
  return (opt, ← Function.perform env opt places, places)
private def shapedRun (size : Int) : Option (Evaluation.Trace × Evaluation.Trace × Outcome × List (Site Storage.Symbol)) := do
  let (opt, exe, places) ← shapedEntry size
  return (← traceEntry ⟨.null, env, #[opt], some 0, [], []⟩ 8, ← traceEntry ⟨.null, env, #[exe], some 0, [], []⟩ 8,
    ← run (fun i _ => some (.integer (if i == 0 then size else 42))) (some {}) [] shapedFlow, places)

#eval check "a run-time extent gives the words of its calls" (Id.run do
  let some (opt, exe, places) := shapedEntry 3 | return false
  let some (planned, ran, source, _) := shapedRun 3 | return false
  let refusals := fun (f : Function .optimization) => f.blocks.toList.filterMap fun b =>
    match b.term with | .fail _ refusal => refusal | _ => none
  return validFunction env opt && validFunction env exe && refusals opt == [.extent, .guard, .guard, .guard] &&
    places.map (·.target) == [.allocate, .fill, .expect, .drop] && places.map (·.reads.length) == [1, 2, 2, 0] &&
    planned.value == some (.integer 42) && ran.value == planned.value &&
    ran.calls.map (·.arguments.length) == places.map (·.arguments.length) &&
    ran.calls.head?.any (·.arguments == [0, 0, 3]) && plannedCalls opt places planned == some ran.calls &&
    (planCalls source.plan).map (·.2) == some ran.calls && source.slots.isSome &&
    visitedActions opt planned == selectedActions source.plan)

#eval check "a false guard ends both phases before the next action" (Id.run do
  -- The extent 4 passes the tests of the allocation, and 2 to the power 62 does not.
  for (size, count) in [((4 : Int), 1), (2^62, 0), (-1, 0), (2^70, 0)] do
    let some (planned, ran, source, _) := shapedRun size | return false
    unless planned.value.isNone && ran.value.isNone && source.slots.isNone do return false
    unless ran.calls.length == count && (planCalls source.plan).map (·.2) == some ran.calls do return false
  return true)

#eval check "a refusal needs its reason, and an extent an integer operand" (Id.run do
  let some (opt, exe, _) := shapedEntry 3 | return false
  let edit (g : Block .optimization → Block .optimization) := validFunction env { opt with blocks := opt.blocks.map g }
  let bare := edit fun b => match b.term with
    | .fail token _ => { b with term := .fail token none }
    | _ => b
  let cut := edit fun b => { b with ops := b.ops.map fun op => match op.code with
    | .shaped _ => { op with args := op.args.drop 1 }
    | _ => op }
  -- The boolean of the first test stands where the extent does.
  let some place := opt.blocks.findIdx? (·.ops.any (·.code matches .shaped _)) | return false
  let boolean := edit fun b => { b with ops := b.ops.map fun op => match op.code with
    | .shaped _ => { op with args := op.args.map fun _ => ⟨0, 2⟩ }
    | _ => op }
  let reasoned := validFunction env { exe with blocks := exe.blocks.map fun b => match b.term with
    | .fail token none => { b with term := .fail token (some .guard) }
    | _ => b }
  return place > 0 && !bare && !cut && !boolean && !reasoned)

end StorageEntries

section StorageNominals
open StorageNominal
open Storage (Action Statement)

/-- A primal basis of a fresh space; bases with equal dimensions remain distinct
when their brands differ. -/
private def basis (brand dimension : Nat) : Storage.Numerical.Basis :=
  ⟨{ (default : Storage.Numerical.Space) with brand, dimension }, brand + 100, none⟩
private def dualOf (brand : Nat) (primal : Storage.Numerical.Basis) : Storage.Numerical.Basis :=
  ⟨{ primal.space with brand, origin := .dual primal.space.brand }, brand + 100, some primal.brand⟩
private def loan (name : Nat) : Storage.Loan := { (default : Storage.Loan) with name }
private def mapView (name : Nat) (source target : Storage.Numerical.Basis) : Storage.Numerical.MapView :=
  { source, target, loan := loan name, precision := .binary64 }
private def u := basis 1 2
private def v := basis 2 3
private def w := basis 3 2
/-- Same dimension as `v`, another nominal basis. -/
private def v' := basis 4 3
private def maps : Storage.Numerical.Product := { left := mapView 31 v w, right := mapView 32 u v, output := mapView 33 u w }
private def gemmOf (p : Storage.Numerical.Product) : Action := .gemm (p.request .overwrite .nativeFast)
private def productOf (p : Storage.Numerical.Product) : Meaning := .product p .overwrite .nativeFast
/-- The actions of a slice. -/
private def actionsOf (m : Meaning) : List Action := m.code.filterMap fun | .action a => some a | .branch .. => none

#eval check "a product keeps the nominal bases of its maps at its instruction" (Id.run do
  return (productOf maps).lawful && valid [gemmOf maps] (some (productOf maps)) &&
    (productOf maps).code == [.action (gemmOf maps)])

#eval check "equal dimensions never satisfy a nominal law" (Id.run do
  let crossed := { maps with right := mapView 32 u v' }
  let rebranded := { maps with right := mapView 32 u { v with brand := 99 } }
  let conjugated := { maps with output := { maps.output with conjugate := true } }
  return v.space.dimension == v'.space.dimension &&
    !valid [gemmOf crossed] (some (productOf crossed)) &&
    !valid [gemmOf rebranded] (some (productOf rebranded)) &&
    !valid [gemmOf conjugated] (some (productOf conjugated)))

#eval check "each numerical instruction has the operation of its exact slice" (Id.run do
  let m := productOf maps
  let other := { maps with output := mapView 34 u w }
  return !valid [gemmOf maps] none && !valid [gemmOf maps, gemmOf maps] (some m) &&
    !valid [] (some m) && !valid [gemmOf maps] (some (productOf other)) &&
    !valid [gemmOf maps] (some (.product maps .accumulate .nativeFast)) &&
    !valid [.drop 33] (some m) && valid [.drop 33] none && !valid [.drop 33, .drop 34] none && !valid [] none)

#eval check "a contraction needs a dual pair, not an equal dimension" (Id.run do
  let a := basis 5 2
  let b := basis 6 2
  let c := basis 7 2
  let view (name : Nat) (axes : List Storage.Numerical.Basis) (grouping : Storage.Tensor.Grouping) : Storage.Tensor.View :=
    ⟨axes, grouping, loan name, .binary64⟩
  let contraction (d : Storage.Numerical.Basis) : Meaning :=
    .contraction (view 41 [a, d, b] Storage.Tensor.packed) (view 42 [v, c] Storage.Tensor.matrix)
      (view 43 [a, b, c] Storage.Tensor.boundary) .nativeFast
  let dual := contraction (dualOf 8 v)
  let primal := contraction (basis 8 3)
  return dual.lawful && valid (actionsOf dual) (some dual) && !primal.lawful && !valid (actionsOf primal) (some primal))

#eval check "every action of a contraction tree is a lawful step" (Id.run do
  let a := basis 5 2
  let c := basis 7 2
  let view (name : Nat) (axes : List Storage.Numerical.Basis) (grouping : Storage.Tensor.Grouping) : Storage.Tensor.View :=
    ⟨axes, grouping, loan name, .binary64⟩
  let join (d : Storage.Numerical.Basis) : TreeStep :=
    .contraction (view 41 [a, d] (Storage.Tensor.leftGrouping 2 1)) (view 42 [v, c] (Storage.Tensor.rightGrouping 2 0))
      (view 43 [a, c] (Storage.Tensor.resultGrouping 2 2)) 1 0
  let borrow : Storage.Action := .borrow 44 (.loan 40) (loan 40).layout .read
  let steps := [TreeStep.prepare borrow, join (dualOf 8 v), .prepare (.release 44)]
  let tree (steps : List TreeStep) (actions : List Storage.Action) : Meaning := .tree steps actions
  let lawful := tree steps (steps.map TreeStep.action)
  let gemm := (maps.request .overwrite .nativeFast)
  -- A tree without steps cannot cover a GEMM, nor a step cover another action.
  let bare := tree [] [.gemm gemm]
  return lawful.lawful && valid (actionsOf lawful) (some lawful) &&
    !bare.lawful && !valid [gemmOf maps] (some bare) &&
    !(tree steps (steps.map TreeStep.action ++ [.gemm gemm])).lawful &&
    !(tree steps ((steps.map TreeStep.action).reverse)).lawful &&
    !(tree [join (basis 8 3)] [(join (basis 8 3)).action]).lawful &&
    !(tree [.prepare (.drop 40)] [.drop 40]).lawful)

/-- A cached contraction is a slice of two statements. -/
private def cachedOf (d : Storage.Numerical.Basis) : Meaning :=
  let view (name : Nat) (axes : List Storage.Numerical.Basis) (grouping : Storage.Tensor.Grouping) : Storage.Tensor.View :=
    ⟨axes, grouping, loan name, .binary64⟩
  .cached 50 (view 41 [u, d, w] Storage.Tensor.packed) (view 42 [v, basis 9 2] Storage.Tensor.matrix)
    (view 43 [u, w, basis 9 2] Storage.Tensor.boundary) .nativeFast

/-- The effects of a schedule with one block. -/
private def effects (placed : List Placed) (flow : List Storage.ValueFlow.Statement) :
    Option (List (List Action × Option Meaning)) := do
  let blocks ← StorageEntry.blocks (fun _ => some (.integer 42)) placed [] (flow ++ [.value 90 0 []]) 90
  let #[b] := blocks | none
  return b.ops.toList.filterMap fun op => match op.code with
    | .storage actions meaning => some (actions, meaning)
    | _ => none

#eval check "a numerical slice of several actions is one effect" (Id.run do
  let m := cachedOf (dualOf 8 v)
  let slice := actionsOf m
  return m.lawful && slice.length == 2 &&
    effects [(([], 1), m)] (([Action.drop 60] ++ slice ++ [Action.drop 61]).map .action) ==
      some [([.drop 60], none), (slice, some m), ([.drop 61], none)] &&
    valid slice (some m) && !valid slice none && !valid (slice ++ [Action.drop 61]) (some m) &&
    !valid slice (some (cachedOf (basis 8 3))))

#eval check "each operation goes to the effect at its address, and none is lost" (Id.run do
  let m := productOf maps
  let cached := cachedOf (dualOf 8 v)
  let plain : List Storage.ValueFlow.Statement := [.action (.drop 1), .action (gemmOf maps)]
  let branch : Storage.ValueFlow.Statement := .branch (.literal true) [] [.action (.drop 2), .action (gemmOf maps)]
  let inArm (address : Address) := StorageEntry.blocks (fun _ => some (.integer 42)) [(address, m)] []
    [.action (.drop 1), branch, .value 90 0 []] 90
  return effects [(([], 1), m)] plain == some [([.drop 1], none), ([gemmOf maps], some m)] &&
    -- A misplaced, repeated, overlapping or cut operation has no blocks.
    effects [(([], 2), m)] plain == none && effects [(([(5, true)], 0), m)] plain == none &&
    effects [(([], 1), m), (([], 1), m)] plain == none &&
    effects [(([], 0), cached), (([], 1), m)] ((actionsOf cached).map .action) == none &&
    effects [(([], 0), cached)] (((actionsOf cached).take 1).map .action) == none && effects [] [] == some [] &&
    -- An address inside an arm names its branch and its side.
    (inArm ([(1, false)], 1)).any (fun blocks => blocks[2]?.any fun b =>
      b.ops.toList.map (·.code) == [.storage [.drop 2] none, .storage [gemmOf maps] (some m)]) &&
    (inArm ([(1, true)], 1)).isNone && (inArm ([(0, false)], 1)).isNone && (inArm ([], 1)).isNone)

#eval check "validation and the phase transition reject an operation at the wrong instruction" (Id.run do
  let entry (op : Opcode .optimization) : Function .optimization :=
    ⟨⟨owner "main"⟩, 0, ⟨0, []⟩, #[], .int,
      #[⟨#[], #[⟨op, []⟩, ⟨.integer 42, []⟩], .ret ⟨0⟩ ⟨0, 1⟩⟩]⟩
  let allocate : StorageEffects.Site Storage.Symbol := StorageEffects.Call.site ⟨.allocate, [0, 0, 2], []⟩
  let misplaced := entry (.storage [.allocate 17 .f32 2] (some (productOf maps)))
  return !validFunction env misplaced && (StorageEntry.Function.perform env misplaced [allocate]).isNone &&
    (StorageEntry.Function.perform env (entry (.storage [.allocate 17 .f32 2] none)) [allocate]).isSome)

end StorageNominals

end VastitasKernel.MidIR.Regression
