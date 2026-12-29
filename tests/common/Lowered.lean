import tests.common.Packages

/-! The LLVM modules that the kernel prints: their functions and their calls of
the runtime. -/
namespace Vastitas.Test

open Lean (Json)

/-- The LLVM module that the built kernel prints for a request with an entry. -/
structure Lowered where
  ir : String
  /-- The parts of the runtime that the program links. -/
  runtime : Array String
  /-- Original Core symbol of each retained pure function, in link order. -/
  originals : Array Nat := #[]

/-- Lower `request` in the kernel mode that a build uses. -/
def lowered (request : Json) (place : String := by exact here%) : IO Lowered := do
  let response ← kernelWithArgs request #["llvm-build", llvmTriple, llvmLayout] place
  unless response["ok"] == true do Harness.fail place response.compress
  return { ir := ← response["llvm"]["ir"].text place,
           originals := ← (← response["llvm"]["originals"].items place).mapM (·.nat),
           runtime := ← (← response["llvm"]["runtime"].items place).mapM (·.text) }

/-- One call of the geometry runtime: the operation, its constant data, which
starts with the code of the operation, and the registers of the call. -/
structure Primitive where
  name : String
  data : String
  result : String
  arguments : Array String
  deriving Repr

/-- The operations of `VastitasKernel.PrimitiveCall`, in the order of their codes. -/
private def operations :=
  #["descriptor", "baseObject", "origin", "identity", "dimension", "compose", "apply",
   "relativeMap", "relativeCompose", "relativeView", "relativeEqual", "relativePair",
   "relativeIntPoint", "relativeCoefficient", "smoothMap", "smoothCompose", "smoothEqual",
   "smoothIntPoint", "smoothComposite", "smoothApply", "fiberVector", "fiberAt", "fiberEqual",
   "fiberPairing", "fiberComponent", "pullback saved", "pullback recomputed", "differential",
   "linearize", "backward", "transform", "averageAt", "frameEncode vector",
   "frameEncode covector", "frameDecode vector", "frameDecode covector", "frameMatrix",
   "frameTransition", "frameApply", "frameCoapply", "frameCompose", "frameEntry", "frameEqual",
   "annihilates", "actionEntry", "onBranch", "branchDifferential", "branchProjector",
   "jacobianStep", "pack", "packageWitness", "packageField"]

def uses (calls : Array Primitive) (name : String) : Nat := (calls.filter (·.name == name)).size

namespace Lowered

def links (program : Lowered) (part : String) : Bool := program.runtime.contains part

/-- The instructions that call `function`, in the order of the module. -/
def calls (program : Lowered) (function : String) : Array String :=
  program.ir.textLines.filter fun line => line.contains " call " && line.contains s!" @{function}("

def count (program : Lowered) (function : String) : Nat := (program.calls function).size

/-- The text of each function that the program defines besides `main`. A program
with reverse sites keeps every Core function, so the function `vq_f<id>` at the
index `id` has the Core id `id`. The backward functions that the kernel
generates for the sites (#623) follow the source ones. -/
def functions (program : Lowered) : IO (Array String) :=
  ((program.ir.pieces "\ndefine internal ").drop 1).mapM fun text => return (← (text.splitOnce? "\n}\n").must).1

/-- The text of the first constant of a line. -/
private def constant (line : String) : Option String := do
  (← (line.pieces "\"")[1]?).before? "\\00"

/-- The decimal digits of the integer constant that `register` of `function` holds. -/
def integer (program : Lowered) (function register : String) : Option String := do
  let load := s!"  {register} = call ptr @vastitas_int_decimal_v1(ptr "
  let operand ← (← function.textLines.findSome? (·.after? load)).before? ")"
  constant (← program.ir.textLines.find? (·.startsWith s!"{operand} = "))

/-- The calls of the geometry runtime in `text`, a part of the module. -/
def primitives (program : Lowered) (text : String) : IO (Array Primitive) := do
  let lines := program.ir.textLines
  let calls := text.textLines.filter fun line => line.contains " call " && line.contains " @vastitas_primitive_"
  calls.mapM fun line => do
    let (result, call) ← (line.trimmedStart.splitOnce? " = call ").must
    let (_, operands) ← (call.splitOnce? "_v1(ptr @p").must
    let words := (← (operands.before? ")").must).pieces ", "
    let count ← ((← words[1]?.must).after? "i32 ").must
    -- Each argument follows the tag of its type.
    let arguments ← ((words.drop 2).chunks 2).mapM fun pair => do
      return (← ((← pair[1]?.must).splitOnce? " ").must).2
    expect! toString arguments.size == count, line
    let start := s!"@p{← words[0]?.must} = "
    let data ← (constant (← (lines.find? (·.startsWith start)).must)).must
    let code ← (← (data.pieces " ")[0]?.must).toNat?.must
    return { name := ← operations[code]?.must, data, result, arguments }

/-- How many times the program calls the primitive `name`. -/
def uses (program : Lowered) (name : String) : IO Nat := return Test.uses (← program.primitives program.ir) name

end Lowered

/-- The program with the failure code `k` of every `verdict` call replaced by
`2^(k - 1)`. The failures `m` that it shows then name exactly the failed
observations, as the bits of `m`, so two sets of failures never show the
same number. The codes must be exactly `1..=count`, each used once. -/
def failureMask (main : String) (count : Nat) : IO String := do
  let first :: parts := (main.pieces "verdict(").toList | return main
  let mut masked := first
  let mut codes := #[]
  let mut before' := first
  for part in parts do
    masked := masked ++ "verdict("
    if before'.endsWith "fn " then
      -- The helper's definition, not a call.
      masked := masked ++ part
    else
      -- The code is the last argument, before the call's closing parenthesis.
      let mut depth := 1
      let mut comma := none
      let mut close := none
      for (i, c) in part.charOffsets do
        if c == '(' then depth := depth + 1
        else if c == ')' then
          depth := depth - 1
          if depth == 0 then
            close := some i
            break
        else if c == ',' && depth == 1 then comma := some i
      let start := (← comma.must) + 1
      let stop ← close.must
      let code ← (part.cut start stop).trimmed.toNat?.must
      codes := codes.push code
      masked := masked ++ part.cut 0 start ++ s!" {2 ^ (code - 1)}" ++ part.cut stop
    before' := part
  expect! codes.sorted == Array.range' 1 count
  checkedReplace masked "if failures == 0 { 0 } else { 1 }" "failures"

end Vastitas.Test
