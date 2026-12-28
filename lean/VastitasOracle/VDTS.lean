import VastitasOracle.FlowCertificate

set_option autoImplicit false

/-! Transfer a unary integer contract to the bytes of a published library.
There is no entry point and no finite list of example arguments. -/
namespace VastitasOracle.VDTSTransfer
open VastitasKernel VastitasKernel.Indexed
open VastitasOracle.StageValidation (coreFunction Typed modelCall parsed)
open VastitasKernel.MidIR.PackageLink (functions core reverseSites)

variable {json : Lean.Json} {req : ResourceSource.Wire.CheckedInput json false}
  {fn : Core.Function} {target : LLVM.TargetHeader} {text : String}

/-- The first pilot has one exported function. Check both indices and the
owner even when two functions would have the same integer signature. -/
structure Site {j : Lean.Json} (r : ResourceSource.Wire.CheckedInput j false)
    (src : Core.Function) (header : LLVM.TargetHeader) (ir : String) where
  lib : LLVM.ExactFlow.Library r header
  read : LLVM.ExactFlow.parse ir.toUTF8.data.toList = some lib.model
  returned : LLVM.Emission.check j header false = .ok (.library lib ir read)
  same : core r = r.checked.pureProgram.executable.core.module
  found : (functions r)[0]? = some src
  straight : Composition.Straight (functions r) (LLVM.ExactFlow.observedEntry r) 0
  original : lib.linked.originals[0]? = some 0
  exported : (lib.model.functions[0]?.bind fun f => f.exported) = some src.definition.name
  mid : VastitasKernel.MidIR.Function .execution
  slot : lib.linked.exe.functions[0]? = some mid
  signature : mid.params.toList = [.int] ∧ mid.result = .int

private theorem unchanged (entry : req.input.entry = none) (plain : reverseSites req = []) :
    core req = req.checked.pureProgram.executable.core.module := by
  have valid := req.checked.pureProgram.compiled.validated
  have empty : req.checked.pureProgram.compiled.entries = [] := by
    unfold reverseSites at plain
    rw [VastitasKernel.MidIR.PackageLink.passes_pure entry] at plain
    exact plain
  rw [empty] at valid
  unfold core
  rw [VastitasKernel.MidIR.PackageLink.passes_pure entry]
  exact IndexedReverseCore.validate_no_entries valid

/-- Attach the emitted text to the same wire receipt as the body proof.
The kernel's library theorem reconstructs the public emission equation. -/
def checkSite (accepted : ResourceSource.Wire.check json false = .ok req)
    (single : req.checked.pureProgram.executable.core.module.functions = [fn])
    (header : LLVM.TargetHeader) (ir : String) : Option (Site req fn header ir) := do
  if h : req.input.entry = none ∧ reverseSites req = [] ∧ LLVM.Emission.declaresEntry req.input = false then
    have same := unchanged h.1 h.2.1
    have found : (functions req)[0]? = some fn := by
      rw [VastitasKernel.MidIR.PackageLink.functions_plain h.2.1, same, single] <;> rfl
    if ok : LLVM.ExactFlow.observedEntry req ≠ some 0 ∧
        VastitasKernel.MidIR.StraightLine.simple fn.body = true ∧ fn.body.callIds = [] then
      have straight : Composition.Straight (functions req) (LLVM.ExactFlow.observedEntry req) 0 :=
        .intro found ok.1 ok.2.1 (by simp [ok.2.2])
      match built : LLVM.ExactFlow.library req header with
      | none => none
      | some a =>
        match slot : a.linked.exe.functions[0]? with
        | none => none
        | some f =>
          if checks : LLVM.ExactFlow.parse ir.toUTF8.data.toList = some a.model ∧
              a.linked.originals[0]? = some 0 ∧
              (a.model.functions[0]?.bind fun g => g.exported) = some fn.definition.name ∧
              f.params.toList = [.int] ∧ f.result = .int then
            return ⟨a, checks.1, LLVM.Emission.check_library accepted h.2.2 a built ir checks.1,
              same, found, straight, checks.2.1, checks.2.2.1, f, slot, checks.2.2.2⟩
          else none
    else none
  else none

/-- The observable result of invoking the unary integer export in the
module read from these bytes, at every sufficiently large call depth. -/
def Returns (ir : String) (x y : Int) : Prop :=
  (parsed LLVM.ExactFlow.parse (modelCall 0 [.integer x])).Behaves
    ir.toUTF8.data.toList (.integer y)

/-- Reuse the single Core result at all inputs. Refinement supplies existence
at the byte level. Determinism identifies that result with the proved one. -/
theorem transfer (site : Site req fn target text) (x y : Int) (fuel : Nat)
    (ran : (coreFunction fn [.integer x]).run
      req.checked.pureProgram.executable.core.module fuel = some (.integer y)) :
    Returns text x y := by
  have published := Composition.published site.lib.toArtifact _ site.read
  have typed : Typed site.lib.exe.env site.mid.params.toList [.integer x] := by
    rw [site.signature.1]
    exact ⟨True.intro, True.intro⟩
  have values : FlowRefinement.Values site.lib.exe.env site.mid.params.toList
      [.integer x] [.integer x] := by
    rw [site.signature.1]
    exact .cons (Or.inl rfl) .nil
  have refines := published.refines 0 0 fn site.mid site.original site.slot site.found
    site.straight _ _ typed values
  obtain ⟨out, result⟩ := refines.1
  have source := refines.2 out result
  rw [site.same] at source
  have eq := (coreFunction fn [.integer x]).unique source
    ((coreFunction fn [.integer x]).persists ran)
  rw [eq, site.signature.2] at result
  obtain ⟨word, observed, decoded⟩ := StageValidation.Observer.behaves_of_map _ _ result
  have sameWord : word = .integer y := by
    simpa [StageValidation.readBack] using decoded
  rw [sameWord] at observed
  exact observed

end VastitasOracle.VDTSTransfer
