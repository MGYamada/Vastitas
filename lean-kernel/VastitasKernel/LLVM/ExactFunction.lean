import VastitasKernel.LLVM.ExactLibrary
import VastitasKernel.LLVM.UnaryFunction
import VastitasKernel.MidIR.OperatorSites
import VastitasKernel.MidIR.StraightLine

set_option autoImplicit false

namespace VastitasKernel.LLVM.ExactFunction
open Indexed MidIR ResourceSource UnaryFunction

/-- A foreign caller follows the checked export signature for boxed integers,
pairs and canonical 32-bit Booleans. Every operator site is selected in that same function revision. -/
structure Artifact {json : Lean.Json} (req : Wire.CheckedInput json false) (header : TargetHeader)
    extends OperatorSites.CheckedSites req where
  source : Core.Function
  soleSource : (checkedCore req).functions = [source]
  complete : coversSourceFunctions req [source.definition] = true
  publicExport : exported req ⟨source.definition⟩ = true
  origin : FunctionSource.Compiler.Key
  selected : req.checked.pureProgram.executable.lowered.origins[source.id]? = some origin
  sourceTarget : CallTarget
  signature : CallTarget.ofCore source origin = some sourceTarget
  linked : PackageLink.Linked req
  optFn : MidIR.Function .optimization
  exeFn : MidIR.Function .execution
  soleOpt : linked.opt.functions = #[optFn]
  soleExe : linked.exe.functions = #[exeFn]
  optTarget : optFn.target = sourceTarget
  exeTarget : exeFn.target = sourceTarget
  /-- The Core-to-Opt validator accepts the kernel's witness. -/
  validated : StraightLine.validate source optFn (StraightLine.witness source optFn) = true
  model : ExactLibrary.Code
  lowered : ExactLibrary.translate header exeFn = some model

def compile {json : Lean.Json} (req : Wire.CheckedInput json false) (header : TargetHeader) :
    Option (Artifact req header) := do
  guard ((checkedCore req).main.isNone && req.checked.pureProgram.dispatcher.families.isEmpty)
  let ⟨source, soleSource⟩ ← only (checkedCore req).functions
  let ⟨complete⟩ ← confirm (coversSourceFunctions req [source.definition] = true)
  let ⟨publicExport⟩ ← confirm (exported req ⟨source.definition⟩ = true)
  let ⟨origin,selected⟩ ← getChecked req.checked.pureProgram.executable.lowered.origins[source.id]?
  let ⟨sourceTarget,signature⟩ ← getChecked (CallTarget.ofCore source origin)
  let linked ← PackageLink.link req
  let ⟨optFn,soleOpt⟩ ← only linked.opt.functions.toList
  let ⟨exeFn,soleExe⟩ ← only linked.exe.functions.toList
  let ⟨optTarget⟩ ← confirm (optFn.target = sourceTarget)
  let ⟨exeTarget⟩ ← confirm (exeFn.target = sourceTarget)
  let ⟨validated⟩ ← confirm (StraightLine.validate source optFn (StraightLine.witness source optFn) = true)
  let ⟨model,lowered⟩ ← getChecked (ExactLibrary.translate header exeFn)
  return {
    toCheckedSites := ← OperatorSites.check req, source, soleSource, complete, publicExport,
    origin, selected, sourceTarget, signature, linked, optFn, exeFn,
    soleOpt := Array.toList_inj.mp soleOpt, soleExe := Array.toList_inj.mp soleExe, optTarget, exeTarget, validated,
    model, lowered }

end VastitasKernel.LLVM.ExactFunction
