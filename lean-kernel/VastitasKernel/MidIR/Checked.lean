import VastitasKernel.MidIR.Lower
import VastitasKernel.ResourceProtocol

set_option autoImplicit false

namespace VastitasKernel.MidIR

/-- Count every call occurrence against the compiler's selected specialization
record, including calls selected from the current assembled method table. -/
def exactCalls (functions : List (Function .optimization))
    (recorded : List Indexed.FunctionSource.Compiler.EmittedCall) : Bool := Id.run do
  let mut actual := []
  for f in functions do
    for b in f.blocks do
      for op in b.ops do
        match op.code with
        | .call target | .callWith target _ => actual := (f.specialization, target.symbol, target.key) :: actual
        | _ => pure ()
  return recorded.all (fun e => e.key == e.origin) &&
    Finite.sameCounts actual (recorded.map fun e => (e.caller, e.id, e.origin))

/-- Match the checked source owner for every specialization. The assembler
numbers applied method instances after the source functions. Its reconstructed
method/key map, never a spelling or expected return type, fixes that offset. -/
def validOrigin {p : Indexed.DispatchSource.Program} {main : Bool}
    (s : Indexed.AuthoritySource.CheckedProgram p main) (f : Indexed.Core.Function)
    (key : Indexed.FunctionSource.Compiler.Key) : Bool :=
  Id.run do
    let input := s.compiler.input
    let some entry := input.prepared[key.definition]? | return false
    let d := entry.definition
    unless Indexed.FunctionSource.Compiler.validKey input false key && d.id == key.definition &&
        d.owner == f.definition && entry.parameters == f.parameters && entry.result == f.returnType do
      return false
    if let some body := entry.finiteBody then
      return Indexed.Core.Reverse.termEq body f.body &&
        Indexed.FunctionSource.Compiler.validFinitePrepared input entry key.definition
    -- Lifted lambdas retain their containing ordinary function or applied method.
    let some parent := input.prepared[d.origin]? | return false
    unless !parent.definition.isLambda && parent.definition.id == d.origin &&
        parent.definition.owner == d.owner && parent.definition.bodyScope == d.bodyScope &&
        (d.isLambda || d.origin == d.id) do return false
    if let some named := input.named[f.definition]? then return named == d.origin
    let offset := p.source.functions.length
    return offset ≤ d.origin && (s.authority.applied[d.origin - offset]?).any fun inst =>
      inst.owner == f.definition && s.dispatcher.definitions[(inst.method,inst.key)]? == some d.origin

/-- Each compiled reverse site keeps exactly one pullback: the call of its
generated backward function in the function that holds the site. -/
def pulledBack (functions : List (Function .optimization)) (entries : List Indexed.Core.Reverse.Entry) : Bool :=
  let pulled := functions.flatMap fun f => f.blocks.toList.flatMap fun b => b.ops.toList.filterMap fun op =>
    match op.code with
    | .pullback entry _ => some entry
    | _ => none
  pulled.length == entries.length && entries.all fun entry => pulled.count entry == 1

theorem execute_identity (m : Module .optimization) (out : Module .execution) (h : m.execute = some out) :
    out.env = m.env ∧ out.revision = m.revision := by
  simp only [Module.execute, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, ho⟩ := h
  cases Option.some.inj ho
  exact ⟨rfl, rfl⟩

end VastitasKernel.MidIR
