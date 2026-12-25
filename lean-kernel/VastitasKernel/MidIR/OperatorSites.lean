import VastitasKernel.MidIR.ExactFold
import VastitasKernel.MidIR.PackageLink

set_option autoImplicit false

/-! The operator sites of a checked request. Every arithmetic site of the
returned Core has one protected method, and the ordered sites are those of the
pass from which the public receipt was printed. -/
namespace VastitasKernel.MidIR.OperatorSites
open Indexed PackageLink

structure Site where
  caller : Nat
  selection : ExactOperators.Selection
  method : ExactFold.Method selection

def Site.key (site : Site) := (site.caller, site.selection)

/-- Every arithmetic site in the actual returned module has one concrete protected
method. The ordered keys match the pass from which the public receipt was printed. -/
structure ModuleSites (returned revision : Core.Module) where
  sites : List Site
  coreSites : sites.map Site.key = ExactOperators.selections returned
  revisionSites : sites.map Site.key = ExactOperators.selections revision

structure CheckedSites {json : Lean.Json} {main : Bool} (req : Request json main)
    extends ModuleSites (core req) req.checked.pureProgram.executable.core.module

private def locate (key : Nat × ExactOperators.Selection) : Option Site :=
  (ExactFold.resolve key.2).map (Site.mk key.1 key.2)

def ModuleSites.check (returned revision : Core.Module) : Option (ModuleSites returned revision) := do
  let keys := ExactOperators.selections returned
  let sites ← keys.mapM locate
  let ⟨coreSites⟩ ← certify (sites.map Site.key = keys)
  let ⟨revisionSites⟩ ← certify (sites.map Site.key = ExactOperators.selections revision)
  return ⟨sites, coreSites, revisionSites⟩

def check {json : Lean.Json} {main : Bool} (req : Request json main) : Option (CheckedSites req) := do
  return ⟨← ModuleSites.check (core req) req.checked.pureProgram.executable.core.module⟩

private theorem resolve_complete {s : ExactOperators.Selection} (m : ExactFold.Method s) :
    ExactFold.resolve s = some m := by
  obtain ⟨ordinal, result, sole⟩ := m
  unfold ExactFold.resolve
  split
  next i ty h =>
    cases h.symm.trans sole
    rfl
  next other => exact absurd sole (other _ _)

/-- The checked keys determine the sites, so `check` returns every such record. -/
theorem ModuleSites.check_complete {returned revision : Core.Module} (s : ModuleSites returned revision) :
    ModuleSites.check returned revision = some s := by
  obtain ⟨sites, coreSites, revisionSites⟩ := s
  have found : ∀ sites : List Site, (sites.map Site.key).mapM locate = some sites := by
    intro sites
    induction sites with
    | nil => rfl
    | cons site sites ih =>
      have one : locate site.key = some site := by
        rw [locate, show ExactFold.resolve site.key.2 = some site.method from resolve_complete site.method]
        rfl
      simp [one, ih]
  unfold ModuleSites.check
  have keys := found sites
  rw [coreSites] at keys
  simp only [keys, bind, Option.bind_some, certify, dite_eq_left coreSites, dite_eq_left revisionSites]
  rfl

end VastitasKernel.MidIR.OperatorSites
