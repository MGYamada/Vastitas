import VastitasKernel.MidIR.PackageLink
import VastitasKernel.ResourceProtocol
import VastitasKernel.RegressionSupport

set_option autoImplicit false

/-! Selected pullbacks in MidIR (#750).

`tests/fixtures/reverse-midir.wire.json` is the wire of
`tests/emit_corpus/reverse-midir`, with the checkout root written as
`/vastitas`; `tests/reverse_core.lean` keeps it current and runs the native
program. The public checker accepts it and reverse compilation compiles its
five sites. The package link lowers the compiled Core: each site keeps
one pullback, in the function that holds it, to the generated backward function
of the site, with the site's maps, objects, residual policy and seed. The
execution phase keeps the pullbacks. Validation and the phase transition reject
a pullback that names another site, an object of equal dimension, another
residual policy or another caller, and a plain call of a generated function. A
primitive operation is checked against its declaration. This is an executable
regression, not a proof. -/
namespace VastitasAlgebraTest.ReverseMidIRRegression

open VastitasKernel VastitasKernel.MidIR VastitasKernel.Indexed

private def json : Lean.Json :=
  (Lean.Json.parse (include_str "../../tests/fixtures/reverse-midir.wire.json")).toOption.getD .null

private def check := RegressionSupport.check "reverse MidIR regression failed"

/-- Every pullback of a module: the function that holds it, its site and its target. -/
private def pullbacks {p : Phase} (m : Module p) : List (Nat × Core.Reverse.Entry × CallTarget) :=
  m.functions.toList.flatMap fun f => f.blocks.toList.flatMap fun b => b.ops.toList.filterMap fun op =>
    match op.code with
    | .pullback entry target => some (f.coreId, entry, target)
    | _ => none

/-- The sites of the pullbacks of a module, in order. -/
private def sitesOf {p : Phase} (m : Module p) : List Core.Reverse.Entry :=
  (pullbacks m).map fun pullback => pullback.2.1

/-- Rewrite every operation of a module. -/
private def mapOps (m : Module .optimization) (change : Nat → Opcode .optimization → Opcode .optimization) :
    Module .optimization :=
  { m with functions := m.functions.map fun f => { f with blocks := f.blocks.map fun b =>
      { b with ops := b.ops.map fun op => { op with code := change f.coreId op.code } } } }

/-- Rewrite the pullback of the site with index `index`. -/
private def mapPullback (m : Module .optimization) (index : Nat)
    (change : Nat → Core.Reverse.Entry → CallTarget → Opcode .optimization) : Module .optimization :=
  mapOps m fun caller code => match code with
    | .pullback entry target => if entry.index == index then change caller entry target else code
    | code => code

/-- The same declaration under another name of its scope. -/
private def renamed (id : DeclId) (name : String) : DeclId := { id with name }

#eval do
  let .ok accepted := ResourceSource.Wire.check json true
    | throw (IO.userError "reverse MidIR regression failed: the checker rejects the fixture")
  let source := accepted.checked.pureProgram
  let entries := source.compiled.entries
  let some linked := PackageLink.link accepted
    | throw (IO.userError "reverse MidIR regression failed: MidIR lowering rejects the fixture")
  let m := linked.opt
  check "every original has a disposition and each local address points back to its original"
    (linked.dispositions.size == source.compiled.core.module.functions.length &&
      linked.dispositions.all fun d => d.localId == linked.originals.idxOf? d.original)
  check "`compile` refuses a request with a reverse site" (PackageLink.compile accepted).isNone
  let pulled := pullbacks m
  check "the five compiled sites" (entries.length == 5)
  check "each site keeps one pullback in the function that holds it, to its generated function"
    (pulled.length == 5 && entries.all fun entry => pulled.any fun (caller, e, target) =>
      { e with caller := entry.caller, function := entry.function } == entry &&
        linked.originals[caller]? == some entry.caller && linked.originals[target.symbol]? == some entry.function &&
        (m.functions[target.symbol]?).any fun (callee : Function .optimization) => callee.target == target)
  check "a missing generated symbol cannot leave its caller linked"
    (entries.all fun e => !PackageLink.sitesCovered (linked.originals.filter (· != e.function)) m.functions entries)
  check "the generated functions follow the source functions, in Core order"
    (m.functions.toList.zipIdx.all fun (f, i) => f.coreId == i)
  check "a generated function takes its caller's specialization and runs no call"
    (pulled.all fun (caller, _, target) => match m.functions[caller]?, m.functions[target.symbol]? with
      | some f, some callee => callee.specialization == f.specialization && callee.leaf
      | _, _ => false)
  check "the sites keep both residual policies, declared and opaque steps, and the unit seed of a differential"
    (entries.any (·.site.mode == SmoothRuntime.PullbackMode.recomputed) &&
      entries.any (·.site.mode == SmoothRuntime.PullbackMode.saved) &&
      entries.any (fun entry => entry.site.steps.all fun step => step.kind != Core.Reverse.StepKind.opaque) &&
      entries.any (·.site.steps.any (·.kind == Core.Reverse.StepKind.opaque)) &&
      entries.any (·.seed == Core.Reverse.Seed.unit) &&
      entries.any (·.seed == Core.Reverse.Seed.operand))
  check "the module keeps the declared primitives, including those of the generated Core"
    (m.primitives == source.compiled.core.module.declarations.primitives &&
      m.primitives.any (·.id.name.startsWith "__vastitas_rd"))
  let some exe := m.execute
    | throw (IO.userError "reverse MidIR regression failed: the phase transition rejects the module")
  check "the execution phase keeps every pullback" (sitesOf exe == sitesOf m)
  -- A pullback that names another site, an object of equal dimension, another
  -- residual policy or another caller fails validation and the phase transition.
  let some (_, first, _) := pulled[0]? | throw (IO.userError "reverse MidIR regression failed: no pullback")
  let some (_, second, _) := pulled[1]? | throw (IO.userError "reverse MidIR regression failed: one pullback")
  let line := first.site.input
  let time := renamed line "Time"
  check "Time is a declared object of the dimension of Line"
    (validApplication m.env ⟨first.site.cotangent, [.object (.global time)]⟩ &&
      line.name == "Line")
  let retimed (entry : Core.Reverse.Entry) : Core.Reverse.Entry :=
    { entry with site := { entry.site with steps := entry.site.steps.map fun (step : Core.Reverse.Step) =>
        { step with source := if step.source == line then time else step.source } } }
  check "another site's pullback" (mapPullback m first.index fun _ _ target => .pullback second target).execute.isNone
  check "an object of equal dimension" (mapPullback m first.index fun _ entry target =>
    .pullback (retimed entry) target).execute.isNone
  check "another residual policy" (mapPullback m first.index fun _ entry target =>
    .pullback { entry with site := { entry.site with mode := SmoothRuntime.PullbackMode.recomputed } }
      target).execute.isNone
  check "another caller" (mapPullback m first.index fun caller entry target =>
    .pullback { entry with caller := caller + 1 } target).execute.isNone
  check "a plain call of a generated function" (mapPullback m first.index fun _ _ target =>
    .call target).execute.isNone
  check "a result of equal dimension" (mapPullback m first.index fun _ entry target =>
    .pullback entry { target with result := .indexed ⟨entry.site.cotangent, [.object (.global time)]⟩ }).execute.isNone
  -- A primitive operation is a call of its declaration: a point of Line is not
  -- a point of Time, and an undeclared primitive has no call.
  let some lineAt := m.primitives.find? fun (named : Core.NamedPrimitive) => named.id.name == "line_at"
    | throw (IO.userError "reverse MidIR regression failed: no line_at")
  let point (object : DeclId) : MidIR.Ty := .indexed ⟨first.site.smooth, [.object (.global first.site.point), .object (.global object)]⟩
  check "a declared primitive call" (m.validPrimitive lineAt.id [.int] (point line))
  check "a primitive result of equal dimension" (!m.validPrimitive lineAt.id [.int] (point time))
  check "an undeclared primitive" (!m.validPrimitive (renamed lineAt.id "line_at_elsewhere") [.int] (point line))
  check "a primitive result changed in the module" (mapOps m fun _ code => match code with
    | .primitive declaration [.int] _ =>
      if declaration == lineAt.id then .primitive declaration [.int] (point time) else code
    | code => code).execute.isNone

end VastitasAlgebraTest.ReverseMidIRRegression
