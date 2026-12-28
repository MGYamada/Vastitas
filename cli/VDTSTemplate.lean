namespace Vastitas.VDTS

def template := r###"import VastitasKernel.ResourceProtocol
import VastitasKernel.IndexedSemantics

namespace VDTS
set_option linter.unusedVariables false
open VastitasKernel.Indexed.Core VastitasKernel.Indexed.Core.Semantics

def intResult : Result := ⟨.pure .int, none⟩
def body (s : Nat) : Term :=
  .scope (.binary .@op@ (.variable s intResult) (.integer @n@) intResult)

structure Shape (f : Function) where
  symbol : Nat
  params : f.parameters = [⟨symbol, intResult⟩]
  output : f.returnType = .pure .int
  exactBody : f.body = body symbol

def recognize (f : Function) : Option (Shape f) := do
  let [p] := f.parameters | none
  if hp : f.parameters = [⟨p.symbol, intResult⟩] then
    if ht : f.returnType = .pure .int then
      match hb : f.body with
      | .scope (.binary .@op@ (.variable s r) (.integer k) t) =>
        if h : s = p.symbol ∧ r = intResult ∧ k = @n@ ∧ t = intResult then
          return ⟨p.symbol, hp, ht, by
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            exact hb⟩
        else none
      | _ => none
    else none
  else none

def underlying (x : Int) := x @sign@ @n@

theorem executes (m : Module) (s : Nat) (x : Int) :
    (bindArguments [⟨s, intResult⟩] [.integer x] >>= fun env =>
      eval m 3 env (body s)) = some (.integer (underlying x)) := by
  simp [bindArguments, bindValue, body, eval, evalBinary, evalIntBinary, underlying]

def Pre (x : Int) : Prop := @pre@
def Post (x result : Int) : Prop := @post@

theorem correct (x : Int) (h : @pre@) : @goal@ := by grind

def verified (x : Int) (h : Pre x) : {r : Int // Post x r} :=
  ⟨underlying x, correct x h⟩

theorem consume (m : Module) (s : Nat) (x : Int) (h : Pre x) :
    (bindArguments [⟨s, intResult⟩] [.integer x] >>= fun env =>
      eval m 3 env (body s)) = some (.integer (verified x h).val) ∧
      Post x (verified x h).val :=
  ⟨executes m s x, (verified x h).property⟩

theorem certified (m : Module) (f : Function) (shape : Shape f) (x : Int) (h : Pre x) :
    (bindArguments f.parameters [.integer x] >>= fun env =>
      eval m 3 env f.body) = some (.integer (verified x h).val) ∧
      Post x (verified x h).val := by
  rw [shape.params, shape.exactBody]
  exact consume m shape.symbol x h

#print axioms certified
end VDTS

-- This is generated checker code. The wire request is data, never Lean syntax.
#eval show IO Unit from do
  unless Lean.versionString == "4.35.0" && Lean.githash == "@commit@" do throw (IO.userError "Lean version mismatch")
  let .ok j := Lean.Json.parse @request@ | throw (IO.userError "invalid request")
  let .ok checked := VastitasKernel.ResourceSource.Wire.check j false
    | throw (IO.userError "kernel rejected request")
  let m := checked.checked.pureProgram.executable.core.module
  let [f] := m.functions | throw (IO.userError "expected one executable function")
  let some shape := VDTS.recognize f | throw (IO.userError "unsupported checked body")
  have _proof := VDTS.certified m f shape
  IO.println "VDTS_CORE_OK"
"###

end Vastitas.VDTS
