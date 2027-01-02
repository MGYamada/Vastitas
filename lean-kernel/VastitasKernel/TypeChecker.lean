import VastitasKernel.Effects.Elaborate
import VastitasKernel.Effects.Ordinary

set_option autoImplicit false

/-! One admission pass for every public action. A token-bearing dependency
changes the source projection, never the entry rule of its caller. -/
namespace VastitasKernel.ResourceSource.Wire
open Lean (Json)

/-- A check may accept a library. A preview and a census apply the entry
rule exactly when the root module declares an entry. -/
inductive Goal where
  | check | entry | revision | native | proof | inspect
  deriving BEq

private def Goal.requiresEntry (goal : Goal) (declared : Bool) : Bool :=
  match goal with
  | .check | .revision => false
  | .entry => true
  | .native | .proof | .inspect => declared

/-- The original wire is always the subject of revision comparison.
Only the independently replayed token files can change the module texts. -/
inductive Source (j : Json) where
  | direct
  | tokens (input : SurfaceInput) (decoded : surface j = .ok input)

variable {j : Json}

def Source.projection : Source j → Json
  | .direct => j
  | .tokens input _ => input.projection

private def Source.tokenEntry : Source j → Bool
  | .direct => false
  | .tokens input _ => input.entry

private def Source.validateRevision (source : Source j) {main : Bool}
    (req : CheckedInput source.projection main) : Except Diagnostic (PLift (RevisionMatches j req.checked)) :=
  match source with
  | .direct => .ok ⟨req.revisionMatches⟩
  | .tokens .. =>
    if valid : RevisionMatches j req.checked then .ok ⟨valid⟩
    else .error {code := "E_FUNCTION_REVISION", message :=
      "supplied function revision differs from the checked input or its selected methods"}

/-- Even when only dependencies contain tokens, elaborate all their bodies.
Only a token-bearing entry may supply an alternative executable module. -/
private def Source.bodies (goal : Goal) : Source j → Except Diagnostic (Option Effects.Module)
  | .direct => .ok none
  | .tokens input _ => do
    let m ← elaborateEffects input.project (input.entry && goal.requiresEntry true)
    return if input.entry then some m else none

structure TypedProgram (j : Json) (goal : Goal) where
  source : Source j
  main : Bool
  request : CheckedInput source.projection main
  entryRule : main = (!source.tokenEntry && goal.requiresEntry request.input.declaresEntry)
  admitted : check source.projection main = .ok request
  revision : RevisionMatches j request.checked
  effects : Option Effects.Module
  elaborated : source.bodies goal = .ok effects

/-- Decode the program once and choose the entry rule before checking any
body. Keep the equation for the same wire check used by the proof oracle. -/
def typeCheck (j : Json) (goal : Goal) : Except Diagnostic (TypedProgram j goal) := do
  -- The kernel alone reads a macro call: the expansion in a projection comes
  -- from `surface`, and never from the request.
  if holdsExpansion j then
    throw {code := "E_PROTOCOL", message := "a request cannot hold the expansion of a macro call"}
  let source ← if (j.getObjVal? "effects").isOk then
    match decoded : surface j with
    | .error d => throw d
    | .ok input => pure (Source.tokens input decoded)
  else pure (Source.direct (j := j))
  if source.tokenEntry && (goal == .proof || goal == .inspect) then
    throw {code := "E_UNSUPPORTED", message := "effect programs do not yet support MidIR inspection or proof input"}
  if goal == .proof && (j.getObjVal? "expected_function_revision").isOk then
    throw {code := "E_ARGUMENT", message := "proof input requires the original compilation request"}
  match decoded : program source.projection with
  | .error message => throw {code := "E_PROTOCOL", message}
  | .ok p =>
    let main := !source.tokenEntry && goal.requiresEntry p.declaresEntry
    match accepted : checkDecoded decoded main with
    -- The ordinary checker reads a binding of a quote under a name that the
    -- kernel makes. The message has the name of the macro.
    | .error d => throw (Indexed.Source.Bodies.quoteSpellings d)
    | .ok req =>
      have same := Except.ok.inj (decoded.symm.trans req.decoded)
      let ⟨revision⟩ ← source.validateRevision req
      match elaborated : source.bodies goal with
      | .error d => throw d
      | .ok m =>
        return ⟨source, main, req, by rw [← same],
          (check_of_decoded decoded main).trans accepted, revision, m, elaborated⟩

/-- The indexed certificate uses original file bytes, including all token
dependencies. Only the redundant token rows are removed. -/
structure DependencySource (j : Json) where
  checked : TypedProgram j .proof
  ordinary : checked.source.tokenEntry = false
  wire : Json
  original : without j "effects" = .ok wire
  raw : Program
  decoded : program wire = .ok raw

theorem DependencySource.entryRule (source : DependencySource j) :
    source.checked.main = source.checked.request.input.declaresEntry := by
  exact source.checked.entryRule.trans (by rw [source.ordinary]; rfl)

def dependencySource (checked : TypedProgram j .proof) : Except Diagnostic (DependencySource j) := do
  if let .direct := checked.source then
    throw {code := "E_PROTOCOL", message := "expected a token-bearing dependency"}
  if h : checked.source.tokenEntry = false then
    match stripped : without j "effects" with
    | .error msg => throw {code := "E_PROTOCOL", message := msg}
    | .ok wire =>
      match parsed : program wire with
      | .ok raw => return ⟨checked, h, wire, stripped, raw, parsed⟩
      | .error msg => throw {code := "E_UNSUPPORTED", message :=
          "the original dependency sources are outside the certified fragment: " ++ msg}
  else throw {code := "E_UNSUPPORTED", message := "cannot certify an effect entry as an indexed entry"}

end VastitasKernel.ResourceSource.Wire
