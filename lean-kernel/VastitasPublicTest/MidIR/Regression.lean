import VastitasPublicTest.SingletonFixtures
import VastitasKernel.MidIR.PackageLink
import VastitasKernel.MidIR.StorageFunction
import VastitasKernel.MidIR.StorageOrigins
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
    linked.dispositions.map (·.localId) == #[some 0] && (PackageLink.compile library).isNone)

/-! Storage schedules are functions of the same MidIR. -/
section StorageFunctions
open StorageFunction

private def storageMain : StorageFunction.Identity := ⟨⟨owner "main"⟩, 0, ⟨0, []⟩⟩
private def plan : List Storage.Statement :=
  [.action (.allocate 17 .f32 2),
   .branch false [.action (.allocate 18 .f64 1), .action (.drop 18)] [],
   .action (.drop 17)]
/-- A plan without numerical instructions has no placed operations. -/
private def bare (statements : List Storage.Statement) :
    List (List Storage.Statement × List StorageNominal.Placed) :=
  statements.map ([·], [])
private def planModule (statements : List Storage.Statement) : Module .optimization :=
  ⟨.null, env, #[optimization storageMain (bare statements) 42], some 0, [], []⟩
private def physical : List StorageEffects.Op :=
  ((StorageEffects.lower plan).map fun l => StorageEffects.operations l.exe).getD []
private def executed : Option (Function .execution) :=
  (StorageFunction.Module.execute (planModule plan)).bind (·.functions[0]?)
private def withBlock (f : Function .execution) (i : Nat) (g : Block .execution → Block .execution) :=
  { f with blocks := f.blocks.modify i g }

#eval check "the optimization phase keeps each checked logical statement in order" (Id.run do
  let opt := optimization storageMain (bare plan) 42
  return statements opt == some (bare plan, 42) && validFunction env opt &&
    opt.blocks.size == 1 && opt.blocks.all (·.ops.size == plan.length + 1) &&
    (opt.blocks[0]?.any fun b => (b.ops.toList.take plan.length).map (·.code.tag) ==
      List.replicate plan.length "storage.statement.v1"))

#eval check "the execution phase gives each physical call an invoke block and reads back the same steps" (Id.run do
  let some f := executed | return false
  let n := physical.length
  let invokes := f.blocks.toList.filter fun b => match b.term with | .invoke .. => true | _ => false
  let fails := f.blocks.toList.filter fun b => match b.term with | .fail _ => true | _ => false
  return physical.length == 6 && steps f == some (physical, 42) &&
    invokes.length == (physical.filterMap StorageEffects.Op.call?).length && fails.length == 1 &&
    f.blocks.size == n + 2 && validFunction env f && !pureTerminators f &&
    StorageFunction.Identity.of f == storageMain)

#eval check "the storage checker decides the phase transition" (Id.run do
  let doubled := plan ++ [.action (.drop 17)]
  let reordered := [.action (.drop 17), .action (.allocate 17 .f32 2)]
  return (StorageFunction.Module.execute (planModule doubled)).isNone &&
    (StorageFunction.Module.execute (planModule reordered)).isNone &&
    ((optimization storageMain (bare plan) 42).execute env).isNone)

#eval check "invoke and fail are execution-phase terminators" (Id.run do
  let some f := executed | return false
  let some b := f.blocks[0]? | return false
  let opt := optimization storageMain (bare plan) 42
  let inOpt (term : Terminator) := validFunction env
    { opt with blocks := opt.blocks.modify 0 fun b => { b with term } }
  return !inOpt b.term && !inOpt (.fail ⟨0⟩) &&
    (match b.term with | .invoke .. => true | _ => false))

#eval check "each invoke needs a valid call, distinct successors and the block's token" (Id.run do
  let some f := executed | return false
  let some (Terminator.invoke call normal failure) := f.blocks[0]?.map (·.term) | return false
  let failedAt := f.blocks.size - 1
  let bad (term : Terminator) := !validFunction env (withBlock f 0 fun b => { b with term })
  return validFunction env f &&
    bad (.invoke ⟨call.target, call.arguments ++ [0], call.diagonals⟩ normal failure) &&
    bad (.invoke call normal normal) &&
    bad (.invoke call normal { failure with token := ⟨1⟩ }) &&
    bad (.invoke call { normal with token := ⟨1⟩ } failure) &&
    !validFunction env (withBlock f failedAt fun b => { b with term := .fail ⟨0⟩ }))

#eval check "read-back accepts only the canonical execution function" (Id.run do
  let some f := executed | return false
  let some (Terminator.invoke call normal failure) := f.blocks[0]?.map (·.term) | return false
  let exitAt := physical.length
  let swapped := withBlock f 0 fun b => { b with term := .invoke call normal { failure with dest := exitAt } }
  let renumbered := withBlock f exitAt fun b => { b with ops := #[⟨.integer 43, []⟩] }
  return steps swapped == none && steps renumbered == some (physical, 43) &&
    steps { f with result := .bool } == none && steps { f with blocks := f.blocks.pop } == none)

#eval check "a storage module is exactly one entry named main" (Id.run do
  let m := planModule plan
  let opt := optimization storageMain (bare plan) 42
  return validModule m && !validModule { m with entry := none } &&
    !validModule { m with functions := #[opt, opt] } &&
    !validModule { m with functions := #[{ opt with id := ⟨owner "other"⟩ }] } &&
    (StorageFunction.Module.execute { m with functions := #[{ opt with id := ⟨owner "other"⟩ }] }).isNone)

end StorageFunctions

section StorageNominals
open StorageNominal
open Storage (Statement)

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
private def gemmOf (p : Storage.Numerical.Product) : Statement := .action (.gemm (p.request .overwrite .nativeFast))
private def productOf (p : Storage.Numerical.Product) : Meaning := .product p .overwrite .nativeFast
private def at0 (m : Meaning) : List Placed := [(([], 0), m)]

#eval check "a product keeps the nominal bases of its maps at its instruction" (Id.run do
  return (productOf maps).lawful && valid [gemmOf maps] (at0 (productOf maps)) &&
    (productOf maps).code == [gemmOf maps])

#eval check "equal dimensions never satisfy a nominal law" (Id.run do
  let crossed := { maps with right := mapView 32 u v' }
  let rebranded := { maps with right := mapView 32 u { v with brand := 99 } }
  let conjugated := { maps with output := { maps.output with conjugate := true } }
  return v.space.dimension == v'.space.dimension &&
    !valid [gemmOf crossed] (at0 (productOf crossed)) &&
    !valid [gemmOf rebranded] (at0 (productOf rebranded)) &&
    !valid [gemmOf conjugated] (at0 (productOf conjugated)))

#eval check "each numerical instruction has exactly one operation at its exact cells" (Id.run do
  let m := productOf maps
  let other := { maps with output := mapView 34 u w }
  return !valid [gemmOf maps] [] && !valid [gemmOf maps] (at0 m ++ at0 m) &&
    !valid [gemmOf maps] [(([], 1), m)] && !valid [gemmOf maps] (at0 (productOf other)) &&
    !valid [gemmOf maps] (at0 (.product maps .accumulate .nativeFast)) &&
    !valid [.action (.drop 33)] (at0 m) && valid [.action (.drop 33)] [])

#eval check "operations inside a literal branch keep their arm" (Id.run do
  let m := productOf maps
  let branch : Statement := .branch false [gemmOf maps] [.action (.drop 33)]
  return valid [branch] [(([(0, true)], 0), m)] && !valid [branch] [(([(0, false)], 0), m)] &&
    !valid [branch] [] && !valid [branch] (at0 m))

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
  return dual.lawful && valid dual.code (at0 dual) && !primal.lawful && !valid primal.code (at0 primal))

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
  return lawful.lawful && valid lawful.code (at0 lawful) &&
    !bare.lawful && !valid [gemmOf maps] (at0 bare) &&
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

#eval check "a numerical slice of several statements is one effect" (Id.run do
  let m := cachedOf (dualOf 8 v)
  let before : Statement := .action (.drop 60)
  let after : Statement := .action (.drop 61)
  return m.lawful && m.code.length == 2 &&
    group ([before] ++ m.code ++ [after]) [(([], 1), m)] == some [([before], []), (m.code, at0 m), ([after], [])] &&
    valid m.code (at0 m) && !valid m.code [] && !valid (m.code ++ [after]) (at0 m) &&
    !valid m.code [(([], 1), productOf maps)] &&
    !valid m.code (at0 (cachedOf (basis 8 3))))

#eval check "plan addresses go to the effect that holds them" (Id.run do
  let m := productOf maps
  let s0 : Statement := .action (.drop 1)
  let s1 := gemmOf maps
  let s2 : Statement := .branch true [] [.action (.drop 2)]
  let cached := cachedOf (dualOf 8 v)
  return group [s0, s1, s2] [(([], 1), m), (([(0, false), (2, true)], 4), m)] ==
      some [([s0], []), ([s1], at0 m), ([s2], [(([(0, false), (0, true)], 4), m)])] &&
    group [s0] [(([], 1), m)] == none && group [s0] [(([(5, true)], 0), m)] == none &&
    group (cached.code ++ [s0]) [(([], 0), cached), (([], 1), m)] == none &&
    group [s0, s1] [(([], 1), m), (([], 1), m)] == none &&
    group (cached.code.take 1) [(([], 0), cached)] == none && group [] [] == some [])

#eval check "validation and the phase transition reject an operation at the wrong instruction" (Id.run do
  let misplaced := (plan.head?.toList.map fun s => ([s], at0 (productOf maps))) ++ bare plan.tail
  let opt := StorageFunction.optimization storageMain misplaced 42
  return !validFunction env opt && (StorageFunction.execute env opt).isNone &&
    (StorageFunction.execute env (StorageFunction.optimization storageMain (bare plan) 42)).isSome &&
    StorageFunction.statements opt == some (misplaced, 42))

end StorageNominals

end VastitasKernel.MidIR.Regression
