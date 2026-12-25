import RevisionBound
import VastitasOracle.PackageLink

/-! Identify the modules that the one pure entry returns for the checked request.
`linked` states every part of the link. `VastitasOracle.PackageLink.link_complete`
turns it into the result of `PackageLink.link`. -/
namespace VastitasQualification.ExitAdmission
open VastitasKernel Indexed MidIR LLVM VastitasQualification.ExitFixture
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def literal : MidIR.IntLiteral := .negated 340282366920938463463374607431768211457
def midMain (p : Phase) : MidIR.Function p := ⟨⟨owner⟩,0,⟨0,[]⟩,#[],.int,#[literal.block p]⟩
def middle (p : Phase) : MidIR.Module p := ⟨revision,accumulated.indexed,#[midMain p],some 0,accumulated.primitives,accumulated.packages⟩

private theorem mapSize {α β : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] (a : α) (b : β) (n : Nat) :
    ((Std.HashMap.emptyWithCapacity n).insert a b).size = 1 := by simp [Std.HashMap.size_insert]
private theorem setContains {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] (a b : α) (n : Nat) :
    ((Std.HashSet.emptyWithCapacity n).insert a).contains b = (a == b) := by simp [Std.HashSet.contains_insert]
private theorem setList {α : Type} [BEq α] [Hashable α] (n : Nat) :
    (Std.HashSet.emptyWithCapacity (α := α) n).toList = [] := by simp

attribute [local cbv_opaque] accumulated idx geometry revision ResourceSource.FunctionRevision.artifact ResourceSource.FunctionRevision.boundedDerived
attribute [local cbv_eval] guardOption Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.getElem?_insert_self
attribute [local cbv_eval] mapSize setContains setList
attribute [local cbv_opaque] guard

theorem exe : (middle .optimization).execute = some (middle .execution) := by cbv

/-- The program has no resource entry. -/
theorem pure (a receipt) : (request a receipt).input.entry = none := by cbv

/-! Without a resource entry, a family is a declaration, no function belongs to
the body of a resource function and no schedule calls a function. -/
private theorem families (a receipt) :
    PackageLink.family (request a receipt) = fun f => (f.definition, none) :=
  funext (PackageLink.family_pure (pure a receipt))
private theorem bodyless (a receipt) : PackageLink.resourceBody (request a receipt) = fun _ => false :=
  funext (PackageLink.resourceBody_pure (pure a receipt))
private theorem unscheduled (a receipt) : PackageLink.scheduled (request a receipt) = [] := by
  unfold PackageLink.scheduled
  split
  · rfl
  · rename_i id entry
    cases (pure a receipt).symm.trans entry

def linked (a receipt) : PackageLink.Linked (request a receipt) := {
  originals := #[0], dispositions := #[⟨0,owner,owner.scope,⟨0,[]⟩,[],some 0⟩]
  opt := middle .optimization, exe := middle .execution, outputs := #[]
  entered := by cbv
  accounted := by cbv
  allRoots := by rw [bodyless]; cbv
  omitted := []
  rootSources := by cbv
  rootMethods := by cbv
  allSiblings := by rw [families]; cbv
  staticTargets := by cbv
  allCalls := by cbv
  bodies := by cbv
  lowering := by cbv
  pulled := by cbv
  revision := rfl
  environment := rfl
  executed := exe }

private theorem edges (a receipt) : PackageLink.staticEdges (request a receipt) = some {} := by cbv

/-- The closure from the one root function, with every argument evaluated. -/
private theorem closureMain (declarations : Core.Declarations) :
    PackageLink.closure ⟨declarations,[⟨0,⟨⟨⟨"vastitas:compat:flat","legacy_flat","1.0.0"⟩,[]⟩,"main"⟩,[],.pure .int,
      .scope (.unary .neg (.integer 340282366920938463463374607431768211457) ⟨.pure .int,none⟩),
      {start := 64, «end» := 125, line := 2}⟩],some 0⟩
      "vastitas:compat:flat" Std.HashSet.emptyWithCapacity #[⟨0,[]⟩] Std.HashMap.emptyWithCapacity
      (fun f => (f.definition, none)) [] =
      (Std.HashSet.emptyWithCapacity : Std.HashSet Nat).insert 0 := by
  unfold PackageLink.closure
  simp [Id.run, Core.Term.callIds]
  rfl

attribute [local cbv_opaque] PackageLink.closure
attribute [local cbv_eval] edges closureMain

theorem kept (a receipt) : PackageLink.retained (request a receipt) true = some #[0] := by
  unfold PackageLink.retained
  rw [families, unscheduled]
  cbv

theorem link (a receipt) : PackageLink.link (request a receipt) true = some (linked a receipt) :=
  VastitasOracle.PackageLink.link_complete (linked a receipt) true (kept a receipt) boundedDerivedRevision (by cbv) rfl rfl
end VastitasQualification.ExitAdmission
#print axioms VastitasQualification.ExitAdmission.link
