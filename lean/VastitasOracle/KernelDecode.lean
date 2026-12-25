import Lean.Elab.Command
import Lean.Elab.Deriving.ToExpr
import Lean.Meta.Eval
import VastitasKernel.ResourceProtocol
import VastitasKernel.ExactModelSource

set_option autoImplicit false

/-! # Decoded values that the kernel checks by evaluation (#1039)

`kernel_decode% e`, for `e : Except String α`, elaborates to a value `v` with
the theorem `e = .ok v`, whose proof is `rfl`. The kernel checks that theorem
by evaluating `e` itself. The interpreter only proposes `v` and `ToExpr` only
spells it, so neither is trusted: a wrong spelling or a rejected input fails
the elaboration, and an export carries the value and the theorem alone.

Certificates use it for the package decoder `ResourceSource.Wire.package`.
The kernel then evaluates each package once, where the earlier `cbv` proofs
recorded every rewriting step in the export.

The evaluator is the one substituted definition here, and the `ToExpr`
instances of nested and mutual types are `partial`; `scripts/audit_axioms.lean`
lists both with this reason. -/
namespace VastitasOracle.KernelDecode
open Lean Elab Command Term Meta

/-- The inductive types of the kernel that the constructor fields of `ty`
mention, looking through definitions of types. -/
private def fieldTypes (fuel : Nat) (ty : Expr) : MetaM (Array Name) := do
  match fuel with
  | 0 => throwError "kernel types nest more deeply than expected"
  | fuel + 1 =>
    let mut found := #[]
    for c in ty.getUsedConstants do
      unless (`VastitasKernel).isPrefixOf c do continue
      match (← getEnv).find? c with
      | some (.inductInfo _) => found := found.push c
      | some (.defnInfo d) =>
        if (← forallTelescope d.type fun _ body => pure body.isSort) then
          found := found ++ (← fieldTypes fuel d.value)
      | _ => pure ()
    return found

/-- The mutual blocks of the kernel's inductive types under `root`, each after
the blocks of its fields. -/
def kernelTypes (root : Name) : MetaM (Array (List Name)) := do
  let rec visit (fuel : Nat) (n : Name) (seen : NameSet) (out : Array (List Name)) :
      MetaM (NameSet × Array (List Name)) := do
    match fuel with
    | 0 => throwError "kernel types nest more deeply than expected"
    | fuel + 1 =>
      if seen.contains n then return (seen, out)
      let some (.inductInfo i) := (← getEnv).find? n | return (seen, out)
      let mut seen := i.all.foldl (·.insert ·) seen
      let mut out := out
      for m in i.all do
        let some (.inductInfo mi) := (← getEnv).find? m | continue
        for ctor in mi.ctors do
          let some (.ctorInfo ci) := (← getEnv).find? ctor | continue
          for t in ← fieldTypes 64 ci.type do
            unless i.all.contains t do (seen, out) ← visit fuel t seen out
      return (seen, out.push i.all)
  return (← visit 1024 root {} #[]).2

/-- Derives `ToExpr` for every kernel type that `root` holds, fields first. -/
elab "derive_kernel_to_expr " root:ident : command => do
  let root ← liftCoreM <| realizeGlobalConstNoOverload root
  for group in ← liftTermElabM (kernelTypes root) do
    let types := group.toArray.map mkCIdent
    elabCommand (← `(deriving instance Lean.ToExpr for $types,*))

derive_kernel_to_expr VastitasKernel.ResourceSource.Package
derive_kernel_to_expr VastitasKernel.Indexed.Wire.PackageMetadata
derive_kernel_to_expr VastitasKernel.ExactModelSource.Request

private unsafe def evalSpellingImpl (e : Expr) : MetaM (Except String Expr) :=
  evalExpr (Except String Expr)
    (mkApp2 (mkConst ``Except [.zero, .zero]) (mkConst ``String) (mkConst ``Expr)) e

/-- The interpreter's value of `e : Except String Expr`. -/
@[implemented_by evalSpellingImpl]
private opaque evalSpelling (e : Expr) : MetaM (Except String Expr)

/-- The interpreter's value of the closed term `e : Except String Expr`. No
proof uses it: a spelling that it proposes needs a theorem of the kernel. -/
def proposed (e : Expr) : MetaM Expr := do
  match ← evalSpelling e with
  | .ok v => return v
  | .error message => throwError "{message}"

/-- `kernel_decode% e`, for `e : Except String α`, is `⟨v, h⟩ : {p // e = .ok p}`,
where the kernel checks `h : e = .ok v`, a theorem named `<declaration>.decoded`
whose proof is `rfl`. -/
elab "kernel_decode% " t:term : term => do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar || e.hasFVar then throwError "kernel_decode% needs a closed term"
  let ty ← whnfR (← inferType e)
  unless ty.isAppOfArity ``Except 2 && ty.appFn!.appArg!.isConstOf ``String do
    throwError "kernel_decode% needs an Except String value, not{indentExpr ty}"
  let α := ty.appArg!
  let spelled ← mkAppOptM ``Except.map
    #[mkConst ``String, none, none, ← mkAppOptM ``ToExpr.toExpr #[α, none], e]
  let v ← match ← evalSpelling spelled with
    | .ok v => pure v
    | .error message => throwError "the decoder rejects its input: {message}"
  let ok (p : Expr) := mkAppOptM ``Except.ok #[mkConst ``String, α, p]
  let some declName ← getDeclName? | throwError "kernel_decode% needs a declaration"
  let name := declName ++ `decoded
  addDecl <| .thmDecl
    { name, levelParams := [], type := ← mkEq e (← ok v), value := ← mkEqRefl e }
  let property ← withLocalDeclD `p α fun p => do mkLambdaFVars #[p] (← mkEq e (← ok p))
  mkAppOptM ``Subtype.mk #[α, property, v, mkConst name]

/-- `kernel_rfl%` proves the expected closed equation `a = b` by `rfl` in an
auxiliary theorem that only the kernel checks, by evaluation. The elaborator
does not reduce either side. -/
elab "kernel_rfl%" : term <= expected => do
  let expected ← tryPostponeIfHasMVars expected "kernel_rfl% needs a closed equation"
  if expected.hasFVar then throwError "kernel_rfl% needs a closed equation"
  let some (_, lhs, _) := expected.eq? | throwError "kernel_rfl% needs an equation, not{indentExpr expected}"
  mkAuxTheorem expected (← mkEqRefl lhs)

end VastitasOracle.KernelDecode
