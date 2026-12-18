import VastitasOracle.KernelDecode
import VastitasKernel.LLVM.ExactProgram

set_option autoImplicit false

/-! The constants and instructions of adjacent boxed code fragments print
in source order. Each owned temporary is released in reverse order except
for the returned slot. The final equation uses the public printer. -/
namespace VastitasOracle.BoxedLines
open VastitasKernel.LLVM ExactProgram ExactLibrary

structure Piece where
  globals : List String
  calls : List String
  releases : List String
  deriving Lean.ToExpr

def join (a b : Piece) : Piece :=
  ⟨a.globals ++ b.globals, a.calls ++ b.calls, b.releases ++ a.releases⟩

def printOps (id result start : Nat) (instructions : List Instruction) : Piece :=
  let ops := instructions.zipIdx start
  let scope := s!"{id}_"
  let globals := ops.filterMap fun (op,i) => match op with
    | .primitive s => s.literal.map fun v => global v i scope
    | _ => none
  let calls := ops.map fun (op,i) => match op with
    | .primitive s => call s i scope
    | .invoke callee refs => "  " ++ slot i ++ " = call ptr " ++ s!"@vq_f{callee}" ++
      "(" ++ String.intercalate ", " (refs.map arg) ++ ")"
  let releases := (List.range' start instructions.length).reverse.filter (· != result)
  ⟨globals, calls, releases.map (rcCall "release")⟩

-- The spelling of each chunk is a proposal. The generated theorem for
-- `kernel_decode%` must prove its equality by kernel reduction.
def spell (id result start : Nat) (ops : List Instruction) : Except String Piece :=
  .ok (printOps id result start ops)

theorem checked {id result start : Nat} {xs : List Instruction}
    (p : {v // spell id result start xs = .ok v}) : printOps id result start xs = p.val :=
  Except.ok.inj p.property

theorem append {id result start next : Nat} {xs ys : List Instruction} {a b : Piece}
    (first : printOps id result start xs = a) (count : start + xs.length = next)
    (rest : printOps id result next ys = b) :
    printOps id result start (xs ++ ys) = join a b := by
  subst next a b
  simp only [printOps, join, List.zipIdx_append, List.filterMap_append, List.map_append, List.length_append]
  rw [← List.range'_append, Nat.one_mul, List.reverse_append, List.filter_append, List.map_append]

def assemble (f : ExactProgram.Function) (id : Nat) (p : Piece) : List String :=
  let signature := "; boxed (" ++ String.intercalate ", " (f.params.map Kind.name) ++ ") -> " ++ f.output.name
  let params := String.intercalate ", " ((List.range f.params.length).map arg)
  [signature] ++ p.globals ++ [s!"define internal ptr @vq_f{id}({params}) " ++ "{","entry:"] ++
    p.calls ++ f.retains.map (rcCall "retain") ++ p.releases ++ ["  ret " ++ arg f.result,"}"]

theorem single {id : Nat} {f : ExactProgram.Function} {p : Piece} {lines : List String}
    (parts : printOps id f.result f.params.length f.ops = p)
    (framing : assemble f id p = lines) :
    functionsLines [f] id = lines := by
  rw [← framing, ← parts]
  simp only [functionsLines, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rfl

end VastitasOracle.BoxedLines
