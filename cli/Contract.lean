import cli.Driver
import cli.Frontend.Declarations
import cli.Frontend.Inputs

/-! Standalone pure specifications. No executable declarations or wire requests. -/
namespace Vastitas.Contract
open Frontend Frontend.Parser

inductive Slot where
  | input | output
  deriving DecidableEq, Inhabited

inductive Formula where
  | const (b : Bool)
  | sorted (s : Slot)
  | nonempty (s : Slot)
  | permutation (a b : Slot)
  | sameLength (a b : Slot)
  | both (a b : Formula)
  | either (a b : Formula)
  deriving DecidableEq, Inhabited

structure Spec where
  name : String
  pre : Formula
  post : Formula

private def slot (param : String) (post : Bool) (e : Expr) : Parser Slot := do
  match e.kind with
  | .variable n =>
    if n == param then return .input
    if post && n == "result" then return .output
    throw ⟨"E_NAME", s!"unknown list variable '{n}' in this clause", e.span⟩
  | _ => throw ⟨"E_TYPE", "expected a List<Int> variable", e.span⟩

private partial def formula (param : String) (post : Bool) (e : Expr) : Parser Formula := do
  let arg := slot param post
  let recur := formula param post
  match e.kind with
  | .boolean b => return .const b
  | .call "sorted" #[x] => return .sorted (← arg x)
  | .call "nonempty" #[x] => return .nonempty (← arg x)
  | .call "permutation" #[x,y] => return .permutation (← arg x) (← arg y)
  | .call "sameLength" #[x,y] => return .sameLength (← arg x) (← arg y)
  | .binary "&&" x y => return .both (← recur x) (← recur y)
  | .binary "||" x y => return .either (← recur x) (← recur y)
  | .call n _ => throw ⟨"E_UNSUPPORTED", s!"unknown predicate or wrong arity: {n}", e.span⟩
  | _ => throw ⟨"E_TYPE", "expected a supported Bool contract expression", e.span⟩

private def listType : Parser Unit := do
  unless ← consume "List" do throw ⟨"E_TYPE", "expected List<Int>", (← peek).span⟩
  discard (expect "<")
  unless ← consume "Int" do throw ⟨"E_TYPE", "expected Int elements", (← peek).span⟩
  discard (expect ">")

private def clause (param : String) (post : Bool) : Parser Formula := do
  discard (expect "{")
  let e ← expressionFragment
  discard (expect "}")
  formula param post e

private def spec : Parser Spec := do
  discard (expect "fn")
  let name ← bindingName
  discard (expect "(")
  let x ← bindingName
  if x.value == "result" || x.value == name.value then
    throw ⟨"E_NAME", "parameter shadows result or operation", x.span⟩
  discard (expect ":")
  listType
  discard (expect ")")
  discard (expect "->")
  listType
  let pre ← if ← consume "requires" then
      clause x.value false
    else pure (.const true)
  discard (expect "ensures")
  let post ← clause x.value true
  discard (expect ";")
  unless (← peek).kind == .eof do throw ⟨"E_PARSE", "expected one specification", (← peek).span⟩
  return ⟨name.value, pre, post⟩

private def readSpec (path : Host.Path) : IO Spec := do
  let inputs ← Inputs.add {} none path (← Inputs.canonical path)
  if inputs.bytes > 4096 then Host.fail "E_LIMIT: contract exceeds 4096 bytes"
  inputs.accept (whole limits inputs.files[0]!.toSource false spec)

def Formula.eval (env : Slot → List Int) : Formula → Bool
  | .const b => b
  | .sorted s => let xs := env s; xs == xs.mergeSort
  | .nonempty s => !(env s).isEmpty
  | .permutation a b => (env a).mergeSort == (env b).mergeSort
  | .sameLength a b => (env a).length == (env b).length
  | .both a b => a.eval env && b.eval env
  | .either a b => a.eval env || b.eval env

def Formula.parts : Formula → List Formula
  | .both a b => a.parts ++ b.parts
  | .const true => []
  | f => [f]

def entails (a b : Formula) : Bool :=
  b.parts.all fun f => decide (f ∈ a.parts)

private theorem parts_eval (env : Slot → List Int) (f : Formula) :
    f.eval env = true ↔ ∀ g ∈ f.parts, g.eval env = true := by
  induction f with
  | const b => cases b <;> simp [Formula.parts, Formula.eval]
  | both a b ha hb => simp [Formula.parts, Formula.eval, ha, hb, or_imp, forall_and]
  | _ => simp [Formula.parts]

theorem entails_sound (a b : Formula) (h : entails a b = true) (env : Slot → List Int)
    (ha : a.eval env = true) : b.eval env = true := by
  apply (parts_eval env b).mpr
  intro g hg
  exact (parts_eval env a).mp ha g (of_decide_eq_true (List.all_eq_true.mp h g hg))

def proves (a b : Spec) : Bool :=
  entails b.pre a.pre && entails (.both b.pre a.post) b.post

/-- Soundness for the checked formula representation, independent of sampling. -/
theorem proves_sound (a b : Spec) (h : proves a b = true) (env : Slot → List Int)
    (hb : b.pre.eval env = true) :
    a.pre.eval env = true ∧ (a.post.eval env = true → b.post.eval env = true) := by
  obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨entails_sound _ _ hp env hb, fun ha => entails_sound _ _ hq env ?_⟩
  simp [Formula.eval, hb, ha]

-- Enumerate short lists in increasing length, retaining repeated elements.
private def samples : List (List Int) := Id.run do
  let mut layer : List (List Int) := [[]]
  let mut all := layer
  for _ in [:3] do
    layer := [0,1,-1].flatMap fun x => layer.map (x :: ·)
    all := all ++ layer
  return all

/-- A refines B when B.pre implies A.pre, and on B's domain A.post implies B.post. -/
def compareSpecs (a b : Spec) : String := Id.run do
  if proves a b then return "proved (conjunction)"
  for xs in samples do
    let input := fun _ : Slot => xs
    if b.pre.eval input && !a.pre.eval input then
      return s!"counterexample (requires): input={xs} B.pre=true A.pre=false"
  -- Prefer small outputs, including information-losing constant results.
  for ys in samples do
    for xs in samples do
      let env := fun s => match s with | Slot.input => xs | .output => ys
      if b.pre.eval env && a.pre.eval env && a.post.eval env && !b.post.eval env then
        return s!"counterexample (ensures): input={xs} result={ys} A.post=true B.post=false"
  return "unknown (no conjunction proof or sampled counterexample)"

def run (left : Host.Path) (right : Option Host.Path) : IO Unit := do
  let a ← readSpec left
  match right with
  | none => CLI.say s!"{a.name}: well-typed specification\n".toUTF8 "cannot write the contract result"
  | some path =>
    let b ← readSpec path
    unless a.name == b.name do Host.fail "E_TYPE: expected the same operation"
    CLI.say s!"{a.name}: A refines B: {compareSpecs a b}\n".toUTF8 "cannot write the contract result"

end Vastitas.Contract
