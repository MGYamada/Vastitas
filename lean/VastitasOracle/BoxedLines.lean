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

open Lean

-- The printer appends string fragments from the left. Matching that shape
-- lets both replayers compare the fragments directly, without normalizing
-- a long chain of UTF-8 array appends for each LLVM line (#1069).
private def fragments (line : String) : Option (List String) := do
  if let some rest := line.dropPrefix? "@c" then
    let [name, rhs] := rest.toString.splitOn " = private constant [" | none
    let [scope, i] := name.splitOn "_" | none
    let [size, bytes] := rhs.splitOn " x i8] c\"" | none
    let value ← bytes.dropSuffix? "\\00\""
    return ["@c", scope ++ "_", i, " = private constant [", size, " x i8] c\"", value.toString, "\\00\""]
  if let some rest := line.dropPrefix? "define internal ptr " then
    let [name, args] := rest.toString.splitOn "(" | none
    let params ← args.dropSuffix? ") {"
    return ["define internal ptr ", name, "(", params.toString, ") ", "{"]
  if let some rest := line.dropPrefix? "  call void " then
    let [name, args] := rest.toString.splitOn "(" | none
    return ["  call void ", name, "(", (← args.dropSuffix? ")").toString, ")"]
  let rest ← line.dropPrefix? "  "
  let [slot, call] := rest.toString.splitOn " = call " | none
  let [callee, args] := call.splitOn "(" | none
  let [abi, name] := callee.splitOn " " | none
  guard (name.startsWith "@vastitas_")
  return ["  ", slot, " = call ", abi, " ", name, "(", (← args.dropSuffix? ")").toString, ")"]

private def lineExpr (line : String) : Expr := Id.run do
  let some (first :: rest) := fragments line | return mkStrLit line
  unless String.join (first :: rest) == line do return mkStrLit line
  return rest.foldl (fun e s => mkApp2 (mkConst ``String.append) e (mkStrLit s)) (mkStrLit first)

/-- The list of the lines, each in the spelling of `lineExpr`. -/
private def linesExpr (lines : List String) : Expr :=
  let type := mkConst ``String
  lines.foldr (fun line rest => mkApp3 (mkConst ``List.cons [.zero]) type (lineExpr line) rest)
    (mkApp (mkConst ``List.nil [.zero]) type)

/-- A piece of a long function has the spelling of the whole section, so that
its theorems compare fragments too (#1156). -/
instance : ToExpr Piece where
  toTypeExpr := mkConst ``Piece
  toExpr p := mkApp3 (mkConst ``Piece.mk) (linesExpr p.globals) (linesExpr p.calls) (linesExpr p.releases)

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

-- The strings are appended in the same places as in the public printer: a line
-- with another shape costs the replay a comparison of its bytes (#1156).
def assemble (f : ExactProgram.Function) (id : Nat) (p : Piece) : List String :=
  let signature := "; boxed (" ++ String.intercalate ", " (f.params.map Kind.name) ++ ") -> " ++ f.output.name
  let params := String.intercalate ", " ((List.range f.params.length).map arg)
  let name := s!"@vq_f{id}"
  [signature] ++ p.globals ++ [s!"define internal ptr {name}({params}) " ++ "{","entry:"] ++
    p.calls ++ f.retains.map (rcCall "retain") ++ p.releases ++ ["  ret " ++ arg f.result,"}"]

theorem single {id : Nat} {f : ExactProgram.Function} {p : Piece} {lines : List String}
    (parts : printOps id f.result f.params.length f.ops = p)
    (framing : assemble f id p = lines) :
    functionsLines [f] id = lines := by
  rw [← framing, ← parts]
  simp only [functionsLines, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rfl

/-- Spell the captured lines exactly, falling back to a single literal for
    any other spelling. The kernel still compares every line with the output
    of `ExactProgram.functionsLines` in the generated `printedChunk` theorem. -/
elab "boxed_lines% " "[" xs:str,* "]" : term =>
  return linesExpr (xs.getElems.toList.map (·.getString))

end VastitasOracle.BoxedLines
