import VastitasKernel.LLVM.Emission

set_option autoImplicit false

/-! The module of the ordinary functions that a macro and IO program calls.
The ordinary checker has accepted the request as a library: the modules with
macros or IO are empty in it. The link of that library keeps every function of
the root package. This link also starts from each called function, in any
package, and exports it. The definitions of `MidIR.PackageLink` and of
`ExactFlow` for a program and a library stay as they are; the fields of
`Linked` and the translation hold for any set of functions that passes their
checks. -/
namespace VastitasKernel.LLVM.Callees
open Lean ResourceSource MidIR PackageLink

/-- A function of an ordinary module, by the label of its package, the path of
its module and its name. -/
structure Callee where
  owner : String
  path : List String
  name : String
  deriving BEq, Inhabited

def Callee.names (c : Callee) (id : Indexed.DeclId) : Bool :=
  id.scope.package.source == c.owner && id.scope.path == c.path && id.name == c.name

/-- The original symbols of the link: what a library of the request retains,
and each called function with all that it reaches. -/
def retained {json} (req : Request json false) (called : List Callee) : Option (Array Nat) := do
  let src := req.checked.pureProgram
  guard (req.checked.observations.isEmpty && (core req).main.isNone)
  let fs := functions req
  let rootEdited := src.authority.applied.foldl (init := src.authority.headers.assembled.state.sealed)
    fun owners method => if method.scope.package.source == req.input.root then owners.insert method.owner else owners
  let starts := fs.foldl (init := rootEdited) fun owners f =>
    if called.any (·.names f.definition) then owners.insert f.definition else owners
  let edges ← staticEdges req
  let keep := closure {core req with functions := fs.toList} req.input.root starts
    (passes req).executable.lowered.origins edges (family req) (entrySchedule req)
  return (fs.filter (fun f => keep.contains f.id)).map (·.id)

/-- Lower the retained functions. Each field has the check of `PackageLink.link`. -/
def link {json} (req : Request json false) (called : List Callee) : Option (Linked req) := do
  let m := core req
  let originals ← retained req called
  let ⟨(functions,outputs),bodies⟩ ← takeChecked (lowerFunctions req originals)
  let rev := FunctionRevision.artifact (Wire.revisionInput json) req.checked
  guard (FunctionRevision.boundedDerived rev)
  let opt := Module.mk rev m.declarations.indexed functions (localEntry req originals) m.declarations.primitives
    m.declarations.packages
  let ⟨entered⟩ ← certify (m.main = opt.entry.bind (originals[·]?) ∧ opt.entry.isSome = m.main.isSome)
  let ⟨allRoots⟩ ← certify (rootCovered m req.input.root originals (entrySchedule req) = true)
  let ⟨rootMethods⟩ ← certify (rootMethodsCovered req originals = true)
  let ⟨allSiblings⟩ ← certify (familiesCovered m originals (family req) = true)
  let ⟨staticTargets⟩ ← certify (staticClosed req originals = true)
  let ⟨allCalls⟩ ← certify (closed m originals = true)
  let ⟨lowering⟩ ← certify (aligned req originals opt = true)
  let ⟨pulled⟩ ← certify (sitesCovered originals opt.functions (reverseSites req) = true)
  match h : opt.execute, recorded : ledger req originals with
  | some exe, some dispositions =>
    return ⟨originals,dispositions,opt,exe,outputs,entered,recorded,allRoots,_,rfl,rootMethods,
      allSiblings,staticTargets,allCalls,bodies,lowering,pulled,rfl,rfl,h⟩
  | _, _ => none

/-- The module exports each called function under its qualified name, at the
index of the function. An instance for static arguments has no such name. -/
def exportNames (called : List Callee) (m : Module .execution) : Array (Option String) :=
  m.functions.map fun f =>
    if f.specialization.targets.isEmpty && called.any (·.names f.id.owner) then some f.id.owner.qualified else none

/-- The index of each called function in the module. A function has one. -/
def locate (called : List Callee) (m : Module .execution) : Option (Array Nat) :=
  called.toArray.mapM fun c =>
    match (m.functions.toList.zipIdx.filter fun (f, _) =>
        f.specialization.targets.isEmpty && c.names f.id.owner) with
    | [(_, i)] => some i
    | _ => none

/-- The module of the called functions and its translation, with the checks
of a library of the ordinary emitter. -/
structure Library {json : Json} (req : Request json false) (header : TargetHeader) (called : List Callee)
    extends OperatorSites.CheckedSites req where
  linked : Linked req
  straight : StraightLine.Levels (functions req) (ExactFlow.observedEntry req) linked.originals linked.opt
  model : ExactFlow.Code
  lowered : ExactFlow.translate linked.exe header linked.outputs (exportNames called linked.exe) = some model
  target : model.header = header
  closed : model.entry = none
  /-- No function of the module performs a storage call or writes output. -/
  plain : model.effects = false ∧ model.outputs.isEmpty = true
  symbols : Array Nat
  located : locate called linked.exe = some symbols
  text : String
  parsed : ExactFlow.parse text.toUTF8.data.toList = some model

/-- Whether a function of the module applies an indexed primitive. The caller
then starts the runtime of the primitives. -/
def Library.primitives {json : Json} {req : Request json false} {header : TargetHeader} {called : List Callee}
    (l : Library req header called) : Bool := !l.model.primitives.isEmpty

private def build {json : Json} (req : Request json false) (header : TargetHeader) (called : List Callee) :
    Option (Library req header called) := do
  let linked ← link req called
  let ⟨model, lowered⟩ ← takeChecked
    (ExactFlow.translate linked.exe header linked.outputs (exportNames called linked.exe))
  let ⟨target⟩ ← certify (model.header = header)
  let ⟨closed⟩ ← certify (model.entry = none)
  let ⟨plain⟩ ← certify (model.effects = false ∧ model.outputs.isEmpty = true)
  let ⟨symbols, located⟩ ← takeChecked (locate called linked.exe)
  let ⟨text, parsed⟩ ← Emission.checkedText model ExactFlow.Code.print ExactFlow.parse
  return {
    toCheckedSites := ← OperatorSites.check req, linked,
    straight := ← StraightLine.Levels.compute (functions req) (ExactFlow.observedEntry req) linked.originals linked.opt,
    model, lowered, target, closed, plain, symbols, located, text, parsed }

/-- Why the called functions have no module. This path publishes nothing. -/
private def refusal {json : Json} (req : Request json false) (header : TargetHeader) (called : List Callee) :
    Diagnostic := Id.run do
  let some linked := link req called
    | return Emission.unsupported "cannot lower the functions of the ordinary modules that the program calls"
  let some model := ExactFlow.translate linked.exe header linked.outputs (exportNames called linked.exe)
    | return Emission.untranslated linked.exe linked.outputs
  if model.print.length > ExactLibrary.maxBytes then return Emission.sizeLimit
  if model.effects || !model.outputs.isEmpty then
    return Emission.unsupported "a function of an ordinary module that the program calls uses storage or output"
  if (locate called linked.exe).isNone then
    return Emission.unsupported "a called function of an ordinary module has no single instance"
  return Emission.unsupported "the functions of the ordinary modules that the program calls failed validation"

/-- The module of the functions of ordinary modules that a macro and IO
program calls. The request is the one that the ordinary checker accepted for
the program, without an entry. -/
def emit {json : Json} {main : Bool} (req : Wire.CheckedInput json main) (header : TargetHeader)
    (called : List Callee) : Except Diagnostic (Σ' req : Request json false, Library req header called) :=
  match main, req with
  | false, req => match build req header called with
    | some library => .ok ⟨req, library⟩
    | none => .error (refusal req header called)
  | true, _ => .error {code := "E_INTERNAL", message := "the request of a macro and IO program has an entry"}

end VastitasKernel.LLVM.Callees
