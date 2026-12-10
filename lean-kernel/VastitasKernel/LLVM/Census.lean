import VastitasKernel.LLVM.Emission

set_option autoImplicit false

/-! The constructor census of an input that the LLVM preview accepts (#751).

`midir-dump` reports the fully qualified kernel constructors that occur in the
checked storage program: in its source, its lowered resource functions, the
checked statements and value flow of the entry, the numerical and tensor values
of its final context, its coverage origins and the nominal storage operations
of its MidIR module. Derived `Repr` prints each constructor by its full name,
so the census reads those names from the printed values; text of the input
prints as a literal or a quoted name, which `names` skips. A coverage origin
has no `Repr` and is named by its constructor.

The census is an observation for the coverage fixtures, like the dumped tags:
it grants no acceptance. It can only miss a constructor: a value that the
checker uses and then discards, and a type without derived `Repr`, contribute
nothing. A pure program reports the constructors of its source. -/
namespace VastitasKernel.LLVM.Census
open Storage.NumericalCoverage

/-- The constructor of a coverage origin. -/
def originName : Origin → Lean.Name
  | .realizationRun _ => ``Origin.realizationRun
  | .product _ => ``Origin.product
  | .network _ => ``Origin.network
  | .evaluation _ => ``Origin.evaluation
  | .tensor _ => ``Origin.tensor
  | .cached _ => ``Origin.cached
  | .tree _ => ``Origin.tree
  | .adjoint _ => ``Origin.adjoint
  | .pairing _ => ``Origin.pairing

/-- A value printed on one line: without line breaks there is no indentation,
so the text grows linearly with the value. -/
def flat {α : Type} [Repr α] (a : α) : String := (repr a).pretty (1 <<< 40)

private def nameChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '\''

/-- The state of the census scanner over printed text. -/
private structure Scan where
  /-- Inside a string literal. -/
  inString : Bool := false
  /-- The next character is escaped: inside a string, or in a character
  literal such as `'\"'`. -/
  escaped : Bool := false
  /-- The current run follows a backtick: a quoted `Lean.Name`. -/
  quoted : Bool := false
  /-- The current run of name characters, reversed. -/
  run : List Char := []
  /-- The names found so far, reversed. -/
  found : List String := []

private def Scan.flush (s : Scan) : Scan :=
  let word := String.ofList s.run.reverse
  let kept := !s.quoted && word.startsWith "VastitasKernel."
  { s with run := [], quoted := false, found := if kept then word :: s.found else s.found }

private def Scan.step (s : Scan) (c : Char) : Scan :=
  if s.escaped then { s with escaped := false }
  else if s.inString then
    if c == '\\' then { s with escaped := true }
    else if c == '"' then { s with inString := false }
    else s
  else if nameChar c then { s with run := c :: s.run }
  else
    let s := s.flush
    if c == '"' then { s with inString := true }
    else if c == '\\' then { s with escaped := true }
    else if c == '`' then { s with quoted := true }
    else s

/-- Each maximal run of name characters that is a qualified kernel name, in a
derived `Repr` text. Data can print a qualified name only as a string or
character literal or as a quoted `Lean.Name`, so the scanner skips string
literals with their escapes, escaped characters outside them and every run
after a backtick: a constructor name comes only from a printed constructor. -/
def names (text : String) : List String :=
  (text.foldl Scan.step {}).flush.found.reverse

/-- The printed nominal storage operations of a MidIR module. -/
def meanings {p : MidIR.Phase} (m : MidIR.Module p) : List String :=
  m.functions.toList.flatMap fun f => f.blocks.toList.flatMap fun b =>
    b.ops.toList.filterMap fun op => match op.code with
      | .storage _ meanings => some (flat meanings)
      | _ => none

/-- The printed values of the census, and the coverage origins by name. -/
def texts {json : Lean.Json} {header : TargetHeader} : Emission.Output json header → List String × List Lean.Name
  | .storage (req := req) a .. =>
    let e := req.checked.execution a.entry a.selected
    let c := e.checked.context
    ([flat req.input, flat req.checked.lowered.functions, flat e.checked.statements,
      flat c.flow, flat c.numerical, flat c.tensors, flat c.signatures,
      flat c.returnedValue] ++ meanings a.optimized, (origins c).map originName)
  | .exactProgram (req := req) .. | .exactFlow (req := req) .. | .exactLibrary (req := req) ..
  | .lookup (req := req) .. | .binary (req := req) .. | .forwarding (req := req) ..
  | .executable (req := req) .. | .folded (req := req) .. | .dispatch (req := req) ..
  | .finite (req := req) .. => ([flat req.input], [])

/-- The sorted, unique constructor names of an accepted input, or `none` when
the printed values exceed `bound` bytes. Time and memory are linear in the
printed size, which is linear in the size of the checked values. -/
def census {json : Lean.Json} {header : TargetHeader} (output : Emission.Output json header)
    (bound : Nat) : Option (List String) :=
  let (printed, origins) := texts output
  if printed.foldl (fun n t => n + t.utf8ByteSize) 0 > bound then none
  else some ((printed.flatMap names ++ origins.map toString).mergeSort (fun a b => decide (a ≤ b))).eraseDups

end VastitasKernel.LLVM.Census
