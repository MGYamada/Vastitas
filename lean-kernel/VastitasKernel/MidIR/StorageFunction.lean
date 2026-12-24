import VastitasKernel.MidIR.StorageEffects
import VastitasKernel.MidIR.Check

set_option autoImplicit false

/-! A static storage schedule as a function of the one MidIR representation.
The optimization function keeps the checked plan, in order, as effect
operations of its entry block: each statement, or the slice of one numerical
operation, with its nominal operations. The execution function gives each
physical call its own block ending in an `invoke`, whose normal and failure
edges carry the effect token; a first error reaches the single `fail` block.
Only the storage checker's translation (`StorageEffects.lower`) relates the two
phases. The LLVM backend reads its call graph back from the execution function. -/
namespace VastitasKernel.MidIR.StorageFunction
open StorageEffects

/-- The selected identity shared by both phases. -/
structure Identity where
  id : Namespace.FunctionId
  coreId : Nat
  specialization : Indexed.FunctionSource.Compiler.Key
  deriving DecidableEq

def Identity.of {p : Phase} (f : Function p) : Identity := ⟨f.id, f.coreId, f.specialization⟩

/-- One effect operation per grouped statement list with its placed numerical
operations, then the returned integer. -/
def optimization (who : Identity) (statements : List (List Storage.Statement × List StorageNominal.Placed))
    (result : Int) : Function .optimization :=
  let effects := statements.map fun (s, meanings) => (⟨.storage s meanings, []⟩ : Op .optimization)
  ⟨who.id, who.coreId, who.specialization, #[], .int,
    #[⟨#[], (effects ++ [(⟨.integer result, []⟩ : Op .optimization)]).toArray,
      .ret ⟨0⟩ ⟨0, statements.length⟩⟩]⟩

/-- The canonical block of one physical step. A literal branch reads a local
Boolean constant; every edge forwards the block's token. -/
def blockOf (failed i : Nat) : StorageEffects.Op → Block .execution
  | .call c => ⟨#[], #[], .invoke c ⟨i+1, ⟨i⟩, []⟩ ⟨failed, ⟨i⟩, []⟩⟩
  | .branch condition target =>
    ⟨#[], #[⟨.boolean condition, []⟩], .branch ⟨i, 0⟩ ⟨i+1, ⟨i⟩, []⟩ ⟨target, ⟨i⟩, []⟩⟩
  | .jump target => ⟨#[], #[], .jump ⟨target, ⟨i⟩, []⟩⟩

/-- Steps `0 … n-1`, the normal exit `n` returning the unbounded integer, and,
when some step can fail, the first-error block `n+1`. -/
def executionBlocks (steps : List StorageEffects.Op) (result : Int) : Array (Block .execution) :=
  let n := steps.length
  let body := steps.zipIdx.map fun (op, i) => blockOf (n+1) i op
  let exit : Block .execution := ⟨#[], #[⟨.integer result, []⟩], .ret ⟨n⟩ ⟨n, 0⟩⟩
  let failed : List (Block .execution) :=
    if steps.any (·.call?.isSome) then [⟨#[], #[], .fail ⟨n+1⟩⟩] else []
  (body ++ [exit] ++ failed).toArray

def execution (who : Identity) (steps : List StorageEffects.Op) (result : Int) : Function .execution :=
  ⟨who.id, who.coreId, who.specialization, #[], .int, executionBlocks steps result⟩

private def isReturn (b : Block .execution) : Bool :=
  match b.term with
  | .ret .. => true
  | _ => false

private def decodeStep (b : Block .execution) : Option StorageEffects.Op :=
  match b.term, b.ops.toList with
  | .invoke c .., [] => some (.call c)
  | .branch _ _ no, [⟨.boolean condition, []⟩] => some (.branch condition no.dest)
  | .jump e, [] => some (.jump e.dest)
  | _, _ => none

/-- Read the physical steps and result of an execution function. The result
is accepted only if re-encoding it reproduces every block exactly. -/
def stepsChecked (f : Function .execution) :
    Option { s : List StorageEffects.Op × Int // executionBlocks s.1 s.2 = f.blocks } := do
  guard (f.params.isEmpty && f.result == .int)
  let n ← f.blocks.findIdx? isReturn
  let exit ← f.blocks[n]?
  let [⟨.integer result, []⟩] := exit.ops.toList | none
  let decoded ← (f.blocks.toList.take n).mapM decodeStep
  if same : executionBlocks decoded result = f.blocks then return ⟨(decoded, result), same⟩ else none

def steps (f : Function .execution) : Option (List StorageEffects.Op × Int) :=
  (stepsChecked f).map Subtype.val

theorem steps_blocks {f : Function .execution} {decoded : List StorageEffects.Op} {result : Int}
    (h : steps f = some (decoded, result)) : f.blocks = executionBlocks decoded result := by
  simp only [steps, Option.map_eq_some_iff] at h
  obtain ⟨⟨s, same⟩, _, rfl⟩ := h
  exact same.symm

/-- Read the grouped logical statements, their placed operations and the
result of an optimization function, again only in the canonical form. -/
def statements (f : Function .optimization) :
    Option (List (List Storage.Statement × List StorageNominal.Placed) × Int) := do
  guard (f.params.isEmpty && f.result == .int)
  let #[entry] := f.blocks | none
  let some ⟨.integer result, []⟩ := entry.ops.back? | none
  let decoded ← entry.ops.pop.toList.mapM fun op => match op with
    | ⟨.storage s meanings, []⟩ => some (s, meanings)
    | _ => none
  guard ((optimization (Identity.of f) decoded result).blocks = f.blocks)
  return (decoded, result)

/-- The phase transition of a storage function: the kernel storage checker
lowers the exact logical plan, and its physical graph becomes the execution
blocks. Validation first re-checks every numerical operation. The identity,
parameters and result are unchanged. -/
def execute (env : Indexed.Environment) (f : Function .optimization) : Option (Function .execution) := do
  guard (validFunction env f)
  let (effects, result) ← statements f
  let lowered ← StorageEffects.lower (effects.flatMap Prod.fst)
  let out := execution (Identity.of f) (operations lowered.exe) result
  guard (validFunction env out)
  return out

/-- A storage program is one entry function named `main` in both phases,
under the complete function revision of the request. -/
def validModule {p : Phase} (m : Module p) : Bool :=
  match m.functions.toList, m.entry with
  | [main], some 0 =>
    main.id.owner.name == "main" && main.id.owner.scope.path.isEmpty &&
      main.params.isEmpty && main.result == .int && validFunction m.env main
  | _, _ => false

/-- The physical steps and result of the entry function of a storage module. -/
def mainSteps (m : Module .execution) : Option (List StorageEffects.Op × Int) := do
  let [main] := m.functions.toList | none
  steps main

def Module.execute (m : Module .optimization) : Option (Module .execution) := do
  guard (validModule m)
  let [main] := m.functions.toList | none
  let out : Module .execution := ⟨m.revision, m.env, #[← StorageFunction.execute m.env main], m.entry, m.primitives, m.packages⟩
  guard (validModule out)
  return out

end VastitasKernel.MidIR.StorageFunction
