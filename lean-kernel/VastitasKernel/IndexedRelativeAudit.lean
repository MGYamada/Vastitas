import VastitasKernel.IndexedPrimitiveBinding
import VastitasKernel.IndexedStructureImages

set_option autoImplicit false

/-! One pass over the exact declaration environment (#593, #594).
A hit supplies a proof of the same predicate as the standalone descriptor.
The declaration audit also resolves every evidence reference against the
actual primitive entries, independently of the order in which they occur. -/
namespace VastitasKernel.Indexed

def prepareImages {env : Environment} (cache : StructureImages.Cache env) (application : Application) :
    StructureImages.Cache env :=
  match objectsOf application with
  | none => cache
  | some (x, y, s) => StructureImages.includePair (StructureImages.includePair cache x s) y s

structure RelativeMemo (env : Environment) where
  images : StructureImages.Cache env := {}
  checked : Std.HashMap DeclId {pair : Application × AlgebraRuntime.Map //
    relativeConstantValid env pair.1 pair.2 = true} := {}

namespace RelativeMemo

abbrev Result (env : Environment) (expected : Bool) :=
  {result : Bool × RelativeMemo env // result.1 = expected}

abbrev Audit (check : Environment → Bool) :=
  (env : Environment) → DeclId → RelativeMemo env → Result env (check env)

def direct (check : Environment → Bool) : Audit check :=
  fun env _ memo => ⟨(check env, memo), rfl⟩

private def fresh (ref : RelativeRef) : Audit (fun env => relativeConstantValid env ref.value.1 ref.value.2) :=
  fun env _ memo =>
    let images := prepareImages memo.images ref.value.1
    let ok := relativeConstantValidWith env
      (fun x s => (StructureImages.read images x s).toOption) ref.value.1 ref.value.2
    have correct : ok = relativeConstantValid env ref.value.1 ref.value.2 := by
      unfold ok
      rw [StructureImages.read_eq]
      rfl
    if valid : ok then
      ⟨(true, ⟨images, memo.checked.insert ref.id ⟨ref.value, correct.symm.trans valid⟩⟩),
        valid.symm.trans correct⟩
    else
      ⟨(ok, {memo with images}), correct⟩

/-- Never turn a key hit into a validity fact without comparing the full
application and the normalized map. A conflict is checked from scratch.
The environment index prevents reuse across revisions of a base or family. -/
def verify (env : Environment) (ref : RelativeRef) (memo : RelativeMemo env) :
    Result env (relativeConstantValid env ref.value.1 ref.value.2) :=
  match memo.checked[ref.id]? with
  | some prior =>
    if same : ref.value == prior.val then
      ⟨(true, memo), by rw [eq_of_beq same]; exact prior.property.symm⟩
    else fresh ref env ref.id memo
  | none => fresh ref env ref.id memo

def constant (application : Application) (map : AlgebraRuntime.Map) :
    Audit (fun env => relativeConstantValid env application map) :=
  fun env id memo => verify env ⟨id, (application, map)⟩ memo

def iso (forward backward : RelativeRef) :
    Audit (fun env => relativeIsoValid env forward.value backward.value) :=
  fun env _ memo =>
    let f := verify env forward memo
    let g := verify env backward f.val.2
    ⟨((relativeIsoCheckWith env forward.value backward.value f.val.1 g.val.1).isOk, g.val.2),
      by simp only [f.property, g.property]; rfl⟩

def cartesian (first second inverse : RelativeRef) (fiber : DeclId) :
    Audit (fun env => relativeCartesianValid env first.value second.value inverse.value fiber) :=
  fun env _ memo =>
    let f := verify env first memo
    let g := verify env second f.val.2
    let h := verify env inverse g.val.2
    ⟨((relativeCartesianCheckWith env first.value second.value inverse.value fiber
      f.val.1 g.val.1 h.val.1).isOk, h.val.2),
      by simp only [f.property, g.property, h.property]; rfl⟩

end RelativeMemo
end VastitasKernel.Indexed
