import VastitasKernel.Indexed

set_option autoImplicit false

/-! Reuse of base-chain composites in one declaration pass (#594).
A cell belongs to the exact declaration environment and the two canonical
owners. Its proof accounts for the depth at which the chain reaches the base
and for the work already charged to its composite. A shorter remaining chain
cannot become valid by a cache hit. -/
namespace VastitasKernel.Indexed
open AlgebraRuntime AlgebraDeclarations

namespace StructureImages

private abbrev Run := Except AlgebraBasis.Error (List Poly × Nat)
private def missing : AlgebraBasis.Error := .base "the base is not on the declared base chain"

/-- The complete budgeted result on reaching this base. -/
structure Cell (env : Environment) (object base : DeclId) where
  depth : Nat
  result : Run
  correct : ∀ fuel, (chainImages env fuel object base).run 0 =
    if depth ≤ fuel then result else .error missing

variable {env : Environment} {x b next : DeclId} {data : AffineData}

private def identity (h : affineData? env x = some data) : Cell env x x where
  depth := 1
  result := .ok ((Map.identity data.arity data.basis).images, 0)
  correct := by
    intro fuel
    cases fuel with
    | zero => rfl
    | succ fuel =>
      rw [chainImages, h]
      simp only [beq_self_eq_true, ite_true, Nat.le_add_left]
      rfl

private def extend (data : AffineData) (previous : Run) : Run := do
  let (images, used) ← previous
  let compose : AlgebraBasis.Work (List Poly) := images.mapM fun image => do
    AlgebraBasis.reduce data.basis (← AlgebraBasis.substitute data.arity data.structureImages image)
  compose.run used

private def step (h : affineData? env x = some data) (different : x ≠ b)
    (parent : data.base = some next) (tail : Cell env next b) : Cell env x b where
  depth := tail.depth + 1
  result := extend data tail.result
  correct := by
    intro fuel
    cases fuel with
    | zero => rfl
    | succ fuel =>
      have ne : (x == b) = false := beq_eq_false_iff_ne.mpr different
      rw [chainImages, h]
      simp only [ne, Bool.false_eq_true, ite_false, parent, Nat.succ_le_succ_iff]
      change extend data ((chainImages env fuel next b).run 0) = _
      rw [tail.correct]
      split <;> rfl

abbrev Cache (env : Environment) :=
  Std.DHashMap (DeclId × DeclId) fun key => Cell env key.1 key.2

/-- Only reachable pairs are retained. Missing declarations, off-chain
requests and cycles use the original diagnostic path. A successful suffix
can serve a subsequent request for a different object on this chain. -/
def prepare : (fuel : Nat) → (x b : DeclId) → Cache env → Cache env × Option (Cell env x b)
  | 0, _, _, cache => (cache, none)
  | fuel + 1, object, base, cache => Id.run do
    if let some hit := cache.get? (object, base) then
      return (cache, if hit.depth ≤ fuel + 1 then some hit else none)
    match found : affineData? env object with
    | none => return (cache, none)
    | some data =>
      if same : object = base then
        let cell : Cell env object base := same ▸ identity found
        return (cache.insert (object, base) cell, some cell)
      else
        match parent : data.base with
        | none => return (cache, none)
        | some next =>
          let (updated, suffix) := prepare fuel next base cache
          let some tail := suffix | return (updated, none)
          let cell := step found same parent tail
          return (updated.insert (object, base) cell, some cell)

def includePair (cache : Cache env) (object base : DeclId) : Cache env :=
  (prepare Limits.algebraChain object base cache).1

def read (cache : Cache env) (object base : DeclId) :
    Except AlgebraBasis.Error (List Poly) :=
  match cache.get? (object, base) with
  | none => structureImagesWithin env object base
  | some cell =>
    if cell.depth ≤ Limits.algebraChain then cell.result.map (·.1) else .error missing

theorem read_eq (cache : Cache env) : read cache = structureImagesWithin env := by
  funext object base
  unfold read
  split
  · rfl
  · rename_i cell _
    unfold structureImagesWithin AlgebraBasis.run
    rw [cell.correct]
    split <;> rfl

end StructureImages
end VastitasKernel.Indexed
