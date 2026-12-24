import VastitasOracle.StageValidation
import VastitasOracle.ExactProgram
import VastitasOracle.ExactFlow
import VastitasOracle.ExitFunction
import VastitasOracle.DispatchFunction

set_option autoImplicit false

/-! Stage validators for closed programs (#752).

Each published closed program passes five stages: Core to optimization MidIR,
optimization to execution MidIR, execution MidIR to the modeled LLVM module,
and the module to its bytes. Every stage uses the generic validator, so its
soundness holds for every witness. The theorems below show that each
published artifact passes every stage with a witness read from the artifact,
and that the stages compose to a refinement of the Core entry by the bytes. -/
namespace VastitasOracle.StageValidation
open VastitasKernel VastitasKernel.Indexed VastitasKernel.LLVM
open VastitasKernel.Indexed.Core.Semantics

/-! ## Modeled LLVM observers -/

/-- The boxed Int that the modeled program returns from its entry. -/
def program : Observer LLVM.ExactProgram.Code Value :=
  total fun c => c.entryValue.map .integer

/-- The boxed Int that the modeled control-flow program returns from its entry. -/
def flow : Observer LLVM.ExactFlow.Code Value :=
  total fun c => c.entryValue.map .integer

/-- The status that the modeled `main` returns. -/
def exitMain : Observer ExitMain.Module UInt32 :=
  total fun m => some (ExitMain.evaluate m)

/-- The status that the modeled `main` returns after the Boolean call and its join. -/
def dispatchBool : Observer DispatchBool.Module UInt32 :=
  total fun m => some (DispatchBool.evaluate m)

/-! ## The stages -/

abbrev coreToOpt := validate core (mid .optimization)
abbrev optToExec := validate (mid .optimization) (mid .execution)
abbrev execToProgram := validate (mid .execution) program
abbrev programToBytes := validate program (parsed LLVM.ExactProgram.parse program)
abbrev execToFlow := validate (mid .execution) flow
abbrev flowToBytes := validate flow (parsed LLVM.ExactFlow.parse flow)
abbrev execToExit := validate ((mid .execution).map status) exitMain
abbrev exitToBytes := validate exitMain (parsed ExitMain.parse exitMain)
abbrev execToDispatch := validate ((mid .execution).map status) dispatchBool
abbrev dispatchToBytes := validate dispatchBool (parsed DispatchBool.parse dispatchBool)

private theorem status_integer (n : Int) : status (.integer n) = some (ExitMain.statusOf n).toUInt32 := rfl

private theorem word_of_toNat {w : UInt32} {n : Int} (h : w.toNat = (n % 256).toNat) :
    w = (ExitMain.statusOf n).toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [h, UInt8.toNat_toUInt32, ExitMain.statusOf_exact]

/-- Core, optimization and execution MidIR at the value level, then the
status level for the rest of the chain. -/
private theorem compose_status {α : Type} {L : Observer α UInt32} {core' : Core.Module}
    {opt : MidIR.Module .optimization} {exe : MidIR.Module .execution} {model : α} {v : Int}
    {wc wo : Witness Value} {we : Witness UInt32}
    (co : coreToOpt core' opt wc = true) (oe : optToExec opt exe wo = true)
    (exeValue : (mid .execution).Behaves exe (.integer v))
    (el : validate ((mid .execution).map status) L exe model we = true) :
    Refines (core.map status).Behaves L.Behaves core' model := by
  have r := (validate_sound _ _ _ _ _ co).1.trans (validate_sound _ _ _ _ _ oe).1
  exact (Refines.map status r ⟨_, (mid .execution).map_behaves status exeValue (status_integer v)⟩).trans
    (validate_sound _ _ _ _ _ el).1

/-! ## Boxed programs -/

/-- Each stage of a published boxed program accepts the witness read from the
artifact. Through all of them, the bytes refine the Core entry, and both
observe the Int that the Core entry returns. -/
theorem program_validated {json main header} {req : ResourceSource.Wire.CheckedInput json main}
    (a : LLVM.ExactProgram.Artifact req header) (bytes : List UInt8)
    (read : LLVM.ExactProgram.parse bytes = some a.model) :
    coreToOpt (MidIR.PackageLink.core req) a.linked.opt ⟨a.fuel, a.fuel, .integer a.value⟩ = true ∧
    optToExec a.linked.opt a.linked.exe ⟨a.fuel, a.fuel, .integer a.value⟩ = true ∧
    execToProgram a.linked.exe a.model ⟨a.fuel, 0, .integer a.value⟩ = true ∧
    programToBytes a.model bytes ⟨0, 0, .integer a.value⟩ = true ∧
    Refines core.Behaves (parsed LLVM.ExactProgram.parse program).Behaves (MidIR.PackageLink.core req) bytes ∧
    core.Behaves (MidIR.PackageLink.core req) (.integer a.value) := by
  obtain ⟨-, -, -, -, hc, ho, he, hm, -⟩ := ExactProgram.correspondence a bytes read
  have model : program.run a.model 0 = some (.integer a.value) := by simp [program, total, hm]
  have v1 : coreToOpt (MidIR.PackageLink.core req) a.linked.opt ⟨a.fuel, a.fuel, .integer a.value⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨hc, ho⟩
  have v2 : optToExec a.linked.opt a.linked.exe ⟨a.fuel, a.fuel, .integer a.value⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨ho, he⟩
  have v3 : execToProgram a.linked.exe a.model ⟨a.fuel, 0, .integer a.value⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨he, model⟩
  have v4 : programToBytes a.model bytes ⟨0, 0, .integer a.value⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨model, by simp [parsed, read, model]⟩
  exact ⟨v1, v2, v3, v4,
    (((validate_sound _ _ _ _ _ v1).1.trans (validate_sound _ _ _ _ _ v2).1).trans
      (validate_sound _ _ _ _ _ v3).1).trans (validate_sound _ _ _ _ _ v4).1,
    (validate_sound _ _ _ _ _ v1).2.1⟩

/-- At each stage of a published boxed program, a witness that claims any
observation other than the returned Core Int fails, whatever its budgets. -/
theorem program_rejects {json main header} {req : ResourceSource.Wire.CheckedInput json main}
    (a : LLVM.ExactProgram.Artifact req header) (bytes : List UInt8)
    (read : LLVM.ExactProgram.parse bytes = some a.model) (w : Witness Value)
    (other : w.observation ≠ .integer a.value) :
    coreToOpt (MidIR.PackageLink.core req) a.linked.opt w = false ∧
    optToExec a.linked.opt a.linked.exe w = false ∧
    execToProgram a.linked.exe a.model w = false ∧
    programToBytes a.model bytes w = false := by
  obtain ⟨v1, v2, v3, v4, -⟩ := program_validated a bytes read
  exact ⟨validate_rejects _ _ _ _ _ w v1 other, validate_rejects _ _ _ _ _ w v2 other,
    validate_rejects _ _ _ _ _ w v3 other, validate_rejects _ _ _ _ _ w v4 other⟩

/-- The same chain for a published control-flow program. -/
theorem flow_validated {json main header} {req : ResourceSource.Wire.CheckedInput json main}
    (a : LLVM.ExactFlow.Artifact req header) (bytes : List UInt8)
    (read : LLVM.ExactFlow.parse bytes = some a.model) :
    coreToOpt (MidIR.PackageLink.core req) a.linked.opt ⟨a.fuel, a.fuel, .integer a.value⟩ = true ∧
    optToExec a.linked.opt a.linked.exe ⟨a.fuel, a.fuel, .integer a.value⟩ = true ∧
    execToFlow a.linked.exe a.model ⟨a.fuel, 0, .integer a.value⟩ = true ∧
    flowToBytes a.model bytes ⟨0, 0, .integer a.value⟩ = true ∧
    Refines core.Behaves (parsed LLVM.ExactFlow.parse flow).Behaves (MidIR.PackageLink.core req) bytes ∧
    core.Behaves (MidIR.PackageLink.core req) (.integer a.value) := by
  obtain ⟨-, -, -, -, hc, ho, he, hm, -⟩ := ExactFlow.correspondence a bytes read
  have model : flow.run a.model 0 = some (.integer a.value) := by simp [flow, total, hm]
  have v1 : coreToOpt (MidIR.PackageLink.core req) a.linked.opt ⟨a.fuel, a.fuel, .integer a.value⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨hc, ho⟩
  have v2 : optToExec a.linked.opt a.linked.exe ⟨a.fuel, a.fuel, .integer a.value⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨ho, he⟩
  have v3 : execToFlow a.linked.exe a.model ⟨a.fuel, 0, .integer a.value⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨he, model⟩
  have v4 : flowToBytes a.model bytes ⟨0, 0, .integer a.value⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨model, by simp [parsed, read, model]⟩
  exact ⟨v1, v2, v3, v4,
    (((validate_sound _ _ _ _ _ v1).1.trans (validate_sound _ _ _ _ _ v2).1).trans
      (validate_sound _ _ _ _ _ v3).1).trans (validate_sound _ _ _ _ _ v4).1,
    (validate_sound _ _ _ _ _ v1).2.1⟩

/-! ## Entry status -/

private theorem core_entry (m : Core.Module) (fuel : Nat) :
    core.run m fuel = ExitFunction.coreEntry m fuel := rfl

private theorem mid_entry {p : MidIR.Phase} (m : MidIR.Module p) :
    (mid p).run m 1 = ExitFunction.midEntry m := rfl

/-- A published literal entry passes every stage. Its bytes refine the
status of the Core entry. -/
theorem entry_validated {json : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput json main}
    {target : TargetHeader} (a : LLVM.ExitFunction.Artifact req target) (bytes : List UInt8)
    (read : ExitMain.parse bytes = some a.toModule) :
    coreToOpt (LLVM.ExitFunction.core req) a.linked.opt ⟨3, 1, .integer a.literal.value⟩ = true ∧
    optToExec a.linked.opt a.linked.exe ⟨1, 1, .integer a.literal.value⟩ = true ∧
    execToExit a.linked.exe a.toModule ⟨1, 0, (ExitMain.statusOf a.literal.value).toUInt32⟩ = true ∧
    exitToBytes a.toModule bytes ⟨0, 0, (ExitMain.statusOf a.literal.value).toUInt32⟩ = true ∧
    Refines (core.map status).Behaves (parsed ExitMain.parse exitMain).Behaves
      (LLVM.ExitFunction.core req) bytes := by
  obtain ⟨-, hc, ho, he, hs, -⟩ := ExitFunction.correspondence a bytes read 0
  have model : exitMain.run a.toModule 0 = some (ExitMain.statusOf a.literal.value).toUInt32 := by
    simp [exitMain, total, word_of_toNat hs]
  have v1 : coreToOpt (LLVM.ExitFunction.core req) a.linked.opt ⟨3, 1, .integer a.literal.value⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨hc, ho⟩
  have v2 : optToExec a.linked.opt a.linked.exe ⟨1, 1, .integer a.literal.value⟩ = true := (validate_iff _ _ _ _ _).mpr ⟨ho, he⟩
  have v3 : execToExit a.linked.exe a.toModule ⟨1, 0, (ExitMain.statusOf a.literal.value).toUInt32⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨by simp [Observer.map, mid_entry, he, status_integer], model⟩
  have v4 : exitToBytes a.toModule bytes ⟨0, 0, (ExitMain.statusOf a.literal.value).toUInt32⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨model, by simp [parsed, read, model]⟩
  exact ⟨v1, v2, v3, v4, (compose_status v1 v2 (validate_sound _ _ _ _ _ v2).2.2 v3).trans
    (validate_sound _ _ _ _ _ v4).1⟩

/-- A published folded entry passes every stage, with the Core budget read
from the derivation of its fold. -/
theorem fold_validated {json : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput json main}
    {target : TargetHeader} (a : LLVM.ExitFunction.FoldArtifact req target) (bytes : List UInt8)
    (read : ExitMain.parse bytes = some a.toModule) :
    (∃ budget, coreToOpt (LLVM.ExitFunction.core req) a.linked.opt ⟨budget, 1, .integer a.literal.value⟩ = true) ∧
    optToExec a.linked.opt a.linked.exe ⟨1, 1, .integer a.literal.value⟩ = true ∧
    execToExit a.linked.exe a.toModule ⟨1, 0, (ExitMain.statusOf a.literal.value).toUInt32⟩ = true ∧
    exitToBytes a.toModule bytes ⟨0, 0, (ExitMain.statusOf a.literal.value).toUInt32⟩ = true ∧
    Refines (core.map status).Behaves (parsed ExitMain.parse exitMain).Behaves
      (LLVM.ExitFunction.core req) bytes := by
  obtain ⟨-, ⟨bound, hc⟩, ho, he, hs, -⟩ := ExitFunction.fold_correspondence a bytes read
  have model : exitMain.run a.toModule 0 = some (ExitMain.statusOf a.literal.value).toUInt32 := by
    simp [exitMain, total, word_of_toNat hs]
  have v1 : coreToOpt (LLVM.ExitFunction.core req) a.linked.opt ⟨bound, 1, .integer a.literal.value⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨hc bound (Nat.le_refl _), ho⟩
  have v2 : optToExec a.linked.opt a.linked.exe ⟨1, 1, .integer a.literal.value⟩ = true := (validate_iff _ _ _ _ _).mpr ⟨ho, he⟩
  have v3 : execToExit a.linked.exe a.toModule ⟨1, 0, (ExitMain.statusOf a.literal.value).toUInt32⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨by simp [Observer.map, mid_entry, he, status_integer], model⟩
  have v4 : exitToBytes a.toModule bytes ⟨0, 0, (ExitMain.statusOf a.literal.value).toUInt32⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨model, by simp [parsed, read, model]⟩
  exact ⟨⟨bound, v1⟩, v2, v3, v4, (compose_status v1 v2 (validate_sound _ _ _ _ _ v2).2.2 v3).trans
    (validate_sound _ _ _ _ _ v4).1⟩

/-! ## Assembled Boolean dispatch -/

private theorem dispatch_entry {p : MidIR.Phase} {json main} {req : ResourceSource.Wire.CheckedInput json main}
    {m : MidIR.Module p} {s : LLVM.DispatchSource.Selection req} (st : LLVM.DispatchFunction.Stage m s) :
    (mid p).run m 2 = MidIR.invoke m 2 st.caller.target [] := by
  have cid : st.caller.coreId = s.caller.id :=
    congrArg MidIR.CallTarget.symbol st.callerTarget
  simp [mid, PackageLink.entry, st.entry, cid, st.callerAt]

/-- A published assembled-Bool program passes every stage through the caller
entry. Its bytes refine the status of the Core entry. -/
theorem dispatch_validated {json main} {req : ResourceSource.Wire.CheckedInput json main}
    (a : LLVM.DispatchFunction.Artifact req) (header : TargetHeader) (bytes : List UInt8)
    (read : DispatchBool.parse bytes = some (a.toModule header)) :
    coreToOpt (LLVM.ExitFunction.core req) a.linked.opt ⟨8, 2, .integer (DispatchFunction.value a.selection)⟩ = true ∧
    optToExec a.linked.opt a.linked.exe ⟨2, 2, .integer (DispatchFunction.value a.selection)⟩ = true ∧
    execToDispatch a.linked.exe (a.toModule header) ⟨2, 0, (ExitMain.statusOf (DispatchFunction.value a.selection)).toUInt32⟩ = true ∧
    dispatchToBytes (a.toModule header) bytes ⟨0, 0, (ExitMain.statusOf (DispatchFunction.value a.selection)).toUInt32⟩ = true ∧
    Refines (core.map status).Behaves (parsed DispatchBool.parse dispatchBool).Behaves
      (LLVM.ExitFunction.core req) bytes := by
  obtain ⟨-, hc, ho, he, hs, -⟩ := DispatchFunction.correspondence a header bytes read 0
  rw [← dispatch_entry a.optStage] at ho
  rw [← dispatch_entry a.exeStage] at he
  have model : dispatchBool.run (a.toModule header) 0 = some (ExitMain.statusOf (DispatchFunction.value a.selection)).toUInt32 := by
    simp [dispatchBool, total, word_of_toNat hs]
  have v1 : coreToOpt (LLVM.ExitFunction.core req) a.linked.opt ⟨8, 2, .integer (DispatchFunction.value a.selection)⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨hc, ho⟩
  have v2 : optToExec a.linked.opt a.linked.exe ⟨2, 2, .integer (DispatchFunction.value a.selection)⟩ = true := (validate_iff _ _ _ _ _).mpr ⟨ho, he⟩
  have v3 : execToDispatch a.linked.exe (a.toModule header) ⟨2, 0, (ExitMain.statusOf (DispatchFunction.value a.selection)).toUInt32⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨by simp [Observer.map, he, status_integer], model⟩
  have v4 : dispatchToBytes (a.toModule header) bytes ⟨0, 0, (ExitMain.statusOf (DispatchFunction.value a.selection)).toUInt32⟩ = true :=
    (validate_iff _ _ _ _ _).mpr ⟨model, by simp [parsed, read, model]⟩
  exact ⟨v1, v2, v3, v4, (compose_status v1 v2 (validate_sound _ _ _ _ _ v2).2.2 v3).trans
    (validate_sound _ _ _ _ _ v4).1⟩

end VastitasOracle.StageValidation
