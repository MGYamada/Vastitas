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

-- The user's only proof obligation. Lean applies Post to the definition.
theorem correct (x : Int) (h : Pre x) : Post x (underlying x) := by
  unfold Pre at h
  unfold Post
  grind [underlying]

def verified (x : Int) (h : Pre x) : {r : Int // Post x r} :=
  ⟨underlying x, correct x h⟩

-- Keep the wire as data. A caller can obtain all the equalities below
-- from a successful check without evaluating the checker in the kernel.
def request : String := @request@
def owner : VastitasKernel.Namespace.Owner :=
  ⟨⟨VastitasKernel.flatPackageId, []⟩, @name@⟩

structure Binding where
  wire : Lean.Json
  parsed : Lean.Json.parse request = .ok wire
  receipt : VastitasKernel.ResourceSource.Wire.CheckedInput wire false
  accepted : VastitasKernel.ResourceSource.Wire.check wire false = .ok receipt
  fn : Function
  singleton : receipt.checked.pureProgram.executable.core.module.functions = [fn]
  named : fn.definition = owner
  index : fn.id = 0
  shape : Shape fn

def checkRequest : Except String Binding :=
  match hp : Lean.Json.parse request with
  | .error _ => .error "invalid request"
  | .ok j =>
    match ha : VastitasKernel.ResourceSource.Wire.check j false with
    | .error _ => .error "kernel rejected request"
    | .ok c =>
      match hf : c.checked.pureProgram.executable.core.module.functions with
      | [f] =>
        if hn : f.definition = owner ∧ f.id = 0 then
          match recognize f with
          | some shape => .ok ⟨j, hp, c, ha, f, hf, hn.1, hn.2, shape⟩
          | none => .error "unsupported checked body"
        else .error "unexpected checked declaration"
      | _ => .error "expected one executable function"

theorem certified (b : Binding) (x : Int) (h : Pre x) :
    (bindArguments b.fn.parameters [.integer x] >>= fun env =>
      eval b.receipt.checked.pureProgram.executable.core.module 3 env b.fn.body) =
      some (.integer (verified x h).val) ∧ Post x (verified x h).val := by
  rw [b.shape.params, b.shape.exactBody]
  exact ⟨executes _ b.shape.symbol x, (verified x h).property⟩

#print axioms certified
end VDTS

#eval show IO Unit from do
  unless Lean.versionString == "@release@" && Lean.githash == "@commit@" do throw (IO.userError "Lean version mismatch")
  match VDTS.checkRequest with
  | .error msg => throw (IO.userError msg)
  | .ok _ => IO.println "VDTS_CORE_OK"
"###

/-- The target and the candidate bytes are data. The oracle needs neither
the source predicate syntax nor a second proof of the arithmetic. -/
def llvmTemplate := r###"
namespace VDTS
open VastitasKernel.LLVM
open VastitasOracle.VDTSTransfer

def ir : String := @ir@

theorem llvmCertified (b : Binding) (target : TargetHeader)
    (site : Site b.receipt b.fn target ir) (x : Int) (h : Pre x) :
    Returns ir x (verified x h).val ∧ Post x (verified x h).val :=
  ⟨transfer site x _ 3 (certified b x h).1, (certified b x h).2⟩

#print axioms llvmCertified

#eval show IO Unit from do
  unless VastitasOracle.Capture.buildSources == "@oracle@" do
    throw (IO.userError "VDTS oracle build mismatch")
  let some t := checkTargetText .triple (@triple@ : String).toUTF8.data.toList
    | throw (IO.userError "invalid triple")
  let some l := checkTargetText .dataLayout (@layout@ : String).toUTF8.data.toList
    | throw (IO.userError "invalid data layout")
  let .ok b := checkRequest | throw (IO.userError "missing Core receipt")
  let some _ := checkSite b.accepted b.singleton ⟨t,l⟩ ir
    | throw (IO.userError "VDTS library or bytes differ")
  IO.println "VDTS_LLVM_OK"
end VDTS
"###

end Vastitas.VDTS
