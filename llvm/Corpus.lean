import Lean.Elab.Term
import VastitasOracle.ResourceProgram
import VastitasKernel.LLVM.ExactFlowParse
import VastitasOracle.FlowCertificate.Subject
import VastitasOracle.FlowLines

/-! Closed statements about the checked-in LLVM files. Each statement embeds the contents of its
file. The source replay also compares the raw files byte for byte on the fixed target of each sample. -/
namespace Vastitas.LLVMCorpus
open VastitasKernel.LLVM

set_option maxRecDepth 8192

private def ascii (text : String) : List UInt8 := text.toUTF8.data.toList

def header : TargetHeader :=
  ⟨⟨ascii "arm64-apple-darwin27.2.0", by decide⟩,
   ⟨ascii "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32", by decide⟩⟩

def linuxHeader : TargetHeader :=
  ⟨⟨ascii "x86_64-unknown-linux-gnu", by decide⟩,
   ⟨ascii "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128", by decide⟩⟩

/-- Embed raw octets directly so the kernel compares list constructors without
reducing a conversion of the whole UTF-8 string. -/
elab "corpus_bytes " file:str : term => do
  let source := System.FilePath.mk (← readThe Lean.Core.Context).fileName
  let some dir := source.parent | throwError "corpus needs a source directory"
  let bytes ← IO.FS.readBinFile (dir / file.getString)
  return Lean.toExpr bytes.data.toList

/-! ## Programs and libraries

Each model below is written from its source. `retained` proves that the file
holds the canonical print of the model. -/
open ExactFlow (Code Func Op FiniteTable)

/-- The header octets of a file and its body lines, in the pieces of the
printer. Another text than the print of the model fails the elaboration, and
so does a file that these parts do not reproduce. -/
elab "corpus_program " code:term:max file:str : term => do
  let source := System.FilePath.mk (← readThe Lean.Core.Context).fileName
  let some dir := source.parent | throwError "corpus needs a source directory"
  let bytes ← IO.FS.readBinFile (dir / file.getString)
  let some text := String.fromUTF8? bytes | throwError "expected UTF-8 assembly"
  let triple :: layout :: "" :: body := text.splitOn "\n" | throwError "expected a target header"
  let "" :: reversed := body.reverse | throwError "expected a final newline"
  let header := (triple ++ "\n" ++ layout ++ "\n").toUTF8
  let lines := reversed.reverse
  unless header ++ ("\n" ++ String.intercalate "\n" lines ++ "\n").toUTF8 == bytes do
    throwError "LLVM lines did not reproduce the source bytes"
  let rows := lines.toArray.map Lean.Syntax.mkStrLit
  let spelled ← Lean.Elab.Term.elabTerm (← `(flow_lines% (ExactFlow.Code.bodyLines $code) [$rows,*])) none
  Lean.Meta.mkAppM ``Prod.mk #[Lean.toExpr header.data.toList, spelled]

/-- `retained model := "src/file.ll"` proves `model.verified`: the bytes
`model.bytes` of the file are the canonical print of `model`. -/
macro "retained " code:ident " := " file:str : command => do
  let text := Lean.mkIdent (code.getId ++ `text)
  let bytes := Lean.mkIdent (code.getId ++ `bytes)
  let verified := Lean.mkIdent (code.getId ++ `verified)
  `(def $text : List UInt8 × List ExactFlow.Line := corpus_program $code $file
    def $bytes : List UInt8 := ExactFlow.assemble (Prod.fst $text) (Prod.snd $text)
    theorem $verified : $bytes = ExactFlow.Code.print $code :=
      (VastitasOracle.FlowCertificate.printedLines $code (Prod.fst $text) (Prod.snd $text)
        kernel_rfl% kernel_rfl%).symm)

private def program (functions : Array Func) (entry : Nat) (tables : Array FiniteTable := #[]) : Code :=
  ⟨header, functions, some entry, #[], #[], tables, #[]⟩

/-- A function of one block. -/
private def straight (params : List ExactLibrary.Kind) (result : ExactLibrary.Kind) (ops : List Op)
    (slot : Nat) : Func := ⟨result, #[⟨params, ops, .ret slot⟩], none⟩

/-- An entry that returns one of two literals after its condition. -/
private def choose (ops : List Op) (condition : Nat) (yes no : Int) : Func := ⟨.status, #[
  ⟨[], ops, .branch condition ⟨1,[]⟩ ⟨2,[]⟩⟩, ⟨[], [.status yes], .jump ⟨3,[0]⟩⟩,
  ⟨[], [.status no], .jump ⟨3,[0]⟩⟩, ⟨[.status], [], .ret 0⟩], none⟩

private def nat (n : Nat) : Op := .exact (.nat n)
private def int (n : Int) : Op := .exact (.int n)
private def apply (op : VastitasKernel.MidIR.ExactOp) (args : List Nat) : Op := .exact (.apply op args)

def exitStatus : Code := program #[straight [] .status [.status (-(2^128 + 1))] 0] 0
def foldedArithmetic : Code := program #[straight [] .status [.status 10] 0] 0

/-- The selected method returns its argument, and its sibling is constant. -/
def assembledBool : Code := program #[straight [.bool] .bool [] 0,
  choose [.boolean true, .invoke 0 [0]] 1 42 7, straight [.bool] .bool [.boolean false] 1] 1

def assembledComparison : Code :=
  let predicate (a b : Nat) := straight [.int,.int] .bool [.exact (.compare .int .lt a b)] 2
  let entry : Func := ⟨.int, #[
    ⟨[],[int (-(2^128 + 1)), int (-1), .invoke 0 [0,1]],.branch 2 ⟨1,[]⟩ ⟨2,[]⟩⟩,
    ⟨[],[int 42],.jump ⟨3,[0]⟩⟩, ⟨[],[int 7],.jump ⟨3,[0]⟩⟩, ⟨[.int],[],.ret 0⟩], none⟩
  program #[predicate 0 1, entry, predicate 1 0] 1

def boolComparison : Code :=
  let predicate (op : Op) := straight [.bool,.bool] .bool [op] 2
  let weight : Func := ⟨.int, #[
    ⟨[.bool,.bool,.int],[.invoke 0 [0,1]],.branch 3 ⟨1,[2]⟩ ⟨2,[]⟩⟩,
    ⟨[.int],[],.jump ⟨3,[0]⟩⟩, ⟨[],[int 0],.jump ⟨3,[0]⟩⟩, ⟨[.int],[],.ret 0⟩], none⟩
  let add (a b : Nat) := apply (.int .add) [a,b]
  let entry := straight [] .int [
    int (2^128+1), int 0, .exact (.compare .int .lt 0 1), int 0, .exact (.compare .int .gt 0 3),
    int 1, .invoke 1 [2,2,5], int 2, .invoke 1 [2,4,7], add 6 8,
    int 4, .invoke 1 [4,2,10], int 8, .invoke 1 [4,4,12], add 11 13, add 9 14, add 0 15] 16
  program #[predicate (.boolEq 0 1), weight, entry, predicate (.boolNe 0 1)] 2

def boxedProgram : Code := program #[
  straight [.int] .int [] 0,
  straight [.int] .int [.invoke 0 [0], apply (.int .add) [1,0]] 2,
  straight [.int,.nat] .int [apply .intNatDiv [0,1]] 2,
  straight [] .int [int (-(2^128 + 1)), .invoke 1 [0], nat 3, .invoke 2 [1,2]] 3] 3

def orderedCalls : Code :=
  let subtract := fun refs => straight [.int,.int] .int [apply (.int .sub) refs] 2
  let entry := straight [] .int [int 9, int 4, .invoke 0 [0,1], int 3, int 1, .invoke 0 [3,4],
    .invoke 1 [2,5], int 20, apply (.int .add) [6,7]] 8
  program #[subtract [0,1], subtract [0,1], entry, subtract [1,0]] 2

def assembledNegation : Code := program #[
  straight [.int] .int [apply .neg [0]] 1, straight [.int] .int [.invoke 0 [0]] 1,
  straight [] .int [int (2^128 + 43), .invoke 1 [0]] 1, straight [.int] .int [] 0] 2

theorem assembled_negation_result : assembledNegation.entryValue = some (-(2^128 + 43)) := by decide +kernel

def assembledConversion : Code := program #[
  straight [.nat] .int [apply .natToInt [0]] 1,
  straight [] .int [nat (2^128 + 43), .invoke 0 [0]] 1, straight [.nat] .int [int 0] 1] 1

theorem assembled_conversion_result : assembledConversion.entryValue = some (2^128 + 43) := by decide +kernel

/-- Both scalar methods construct the pair in argument order. The assembled
method calls the second projection and its retained sibling calls the first. -/
def selectedProjection : Code :=
  let project := fun field => straight [.pair .int] .int [apply (.project .int field) [0]] 1
  let select := fun target => straight [.int,.int] .int [apply (.pair .int) [0,1], .invoke target [2]] 3
  let entry := straight [] .int [int 7, int 19, .invoke 2 [0,1]] 2
  program #[project true, project false, select 1, entry, select 0] 3

theorem selected_projection_result : selectedProjection.entryValue = some 19 := by decide +kernel

def boxedPairs : Code :=
  let neighbors := straight [.nat] (.pair .nat) [nat 1, apply (.nat .sub) [0,1], apply (.pair .nat) [2,0]] 3
  let swap := straight [.pair .int] (.pair .int)
    [apply (.project .int false) [0], apply (.project .int true) [0], apply (.pair .int) [1,2]] 3
  let split := fun refs => straight [.int] (.pair .int) [int 0, apply (.pair .int) refs] 2
  let entry := straight [] .int [nat (2^128 + 1), .invoke 0 [0], int (-(2^128 + 1)), .invoke 2 [2],
    .invoke 1 [3], apply (.project .nat false) [1], apply (.project .nat true) [1], apply (.nat .sub) [5,6],
    apply (.project .int false) [4], apply (.project .nat true) [1], apply .natToInt [9],
    apply (.int .add) [8,10], apply .natToInt [7], apply (.int .add) [11,12], int 42,
    apply (.int .add) [13,14]] 15
  program #[neighbors, swap, split [0,1], entry, split [1,0]] 3

def singletonPower : Code :=
  let squares := (List.range 8).map fun i => apply (.int .mul) [i,i]
  program #[straight [] .int ([int 3] ++ squares ++ [int 7, apply (.int .div) [8,9]]) 10] 0

/-- The methods of an operator contribution that no call selects. -/
private def unselected : Array Func :=
  #[(.nat,.nat), (.nat,.int), (.int,.nat), (.int,.int)].map fun (left,right) =>
    straight [left,right] .int [int 0] 2
private def addition : Func := straight [.int,.int] .int [apply (.int .add) [0,1]] 2

def borrowedOperator : Code :=
  program (#[addition, straight [] .int [int 40, int 2, .invoke 0 [0,1]] 2] ++ unselected) 1

/-- The entry returns a literal beside functions that keep boxed integers. -/
def uncalledOperator : Code :=
  program (#[straight [] .status [.status 7] 0] ++ unselected ++ #[addition]) 0

/-- A finite function that reads one table with its parameters. -/
private def reader (table arity : Nat) : Func :=
  straight (List.replicate arity .finite) .finite [.lookup table (List.range arity)] arity

namespace OppositeS3

/-- A permutation is its three images. Lexicographic order gives the public
arrow ordinals; ordinary composition applies the right permutation first. -/
private def permutations : List (List Nat) :=
  [[0,1,2], [0,2,1], [1,0,2], [1,2,0], [2,0,1], [2,1,0]]

private def product (g f : List Nat) : Nat := permutations.idxOf (f.map fun i => g[i]!)

private def compose (reversed : Bool) : FiniteTable := ⟨[6,6], permutations.flatMap fun g =>
  permutations.map fun f => if reversed then product f g else product g f⟩

def code : Code :=
  let inverse := permutations.map fun p => permutations.idxOf ([0,1,2].map fun i => p.idxOf i)
  program #[reader 0 2, reader 1 2, choose [.finite 1, .finite 2, .invoke 0 [0,1], .finite 1, .finite 2,
    .invoke 1 [3,4], .finite 3, .lookup 2 [6], .finite 3, .finiteEq 2 8, .finite 4, .finiteEq 5 10,
    .boolAnd 9 11, .finite 4, .finiteEq 7 13, .boolAnd 12 14] 15 42 7] 2
    #[compose true, compose false, ⟨[6], inverse⟩]

end OppositeS3

/-- The arrows have different endpoints but each Hom fiber here has one tag.
Composition selects two specializations and each source branch retains its own join. -/
def finiteIso : Code :=
  let entry : Func := ⟨.status, #[
    ⟨[], [.invoke 0 [], .invoke 1 [], .invoke 2 [1,0], .finite 0, .finiteEq 2 3], .branch 4 ⟨1,[0,1]⟩ ⟨5,[]⟩⟩,
    ⟨[.finite,.finite], [.invoke 3 [0,1], .finite 0, .finiteEq 2 3], .branch 4 ⟨2,[]⟩ ⟨3,[]⟩⟩,
    ⟨[], [.status 42], .jump ⟨4,[0]⟩⟩, ⟨[], [.status 7], .jump ⟨4,[0]⟩⟩, ⟨[.status], [], .jump ⟨6,[0]⟩⟩,
    ⟨[], [.status 9], .jump ⟨6,[0]⟩⟩, ⟨[.status], [], .ret 0⟩], none⟩
  program #[reader 0 0, reader 1 0, reader 2 2, reader 3 2, entry] 4
    #[⟨[],[0]⟩, ⟨[],[0]⟩, ⟨[1,1],[0]⟩, ⟨[1,1],[0]⟩]

/-- Each selected Hom fiber in this example has a single legal ordinal. -/
def finiteKleisli : Code :=
  let extension (first last : Nat) := straight [.finite,.finite] .finite
    [.lookup 0 [first], .finite 0, .lookup 1 [3,2], .lookup 2 [4,last]] 5
  let entry := choose [.invoke 1 [], .finite 0, .invoke 2 [0,1], .finite 0, .invoke 3 [3,0], .finite 0,
    .invoke 4 [5], .finite 0, .finiteEq 0 7, .finite 0, .finiteEq 2 9, .boolAnd 8 10, .finiteEq 4 2,
    .boolAnd 11 12, .finite 0, .finiteEq 6 14, .boolAnd 13 15, .finite 0, .invoke 0 [17], .finite 0,
    .finiteEq 18 19, .boolAnd 16 20] 21 0 1
  program #[reader 0 1, straight [] .finite [.finite 0] 0, extension 1 0, extension 0 1,
    straight [.finite] .finite [.finite 0, .lookup 1 [1,0]] 2, entry] 5
    #[⟨[1],[0]⟩, ⟨[1,1],[0]⟩, ⟨[1,1],[0]⟩]

namespace KleisliCallback

/-- The selected callback returns the nonidentity arrow of C₂. The lifted
argument to bind is evaluated once, before its ordinal is passed to bind. -/
private def withAdapter (applyArrow : List Op) (result : Nat) : Code :=
  let bind := straight [.finite,.finite] .finite [.lookup 0 [1], .finite 1, .lookup 1 [3,2], .lookup 1 [4,0]] 5
  program #[straight [] .finite [.finite 1] 0, bind, straight [.finite] .finite applyArrow result,
    choose [.unit, .finite 1, .unit, .invoke 2 [1], .finite 1, .finiteEq 3 4] 5 42 7] 3
    #[⟨[2],[0,1]⟩, ⟨[2,2],[0,1,1,0]⟩]

def code : Code := withAdapter [.invoke 0 [], .invoke 1 [0,1]] 2

/-- Passing the producer to the forwarding overload binds the erased Fn value
before invoking its selected target and passing its result to bind. -/
def forwarded : Code := withAdapter [.unit, .invoke 0 [], .invoke 1 [0,2]] 3
def forwardedLinux : Code := { forwarded with header := linuxHeader }

end KleisliCallback

/-- The checked category and object specialize the function statically. Its
two runtime parameters are Booleans, and its body returns the first one. -/
def finiteProjection : Code := program #[straight [.bool,.bool] .bool [] 0,
  choose [.boolean true, .boolean false, .invoke 0 [0,1]] 2 42 7] 1

/-- The two invoke specializations call the selected method and lifted lambda respectively.
The last function retains the unselected method. -/
def staticSelection : Code :=
  let unary := straight [.bool] .bool
  program #[straight [] .unit [.unit] 0, unary [] 0, unary [.invoke 1 [0]] 1, unary [.boolean false] 1,
    unary [.invoke 3 [0]] 1, choose [.unit, .unit, .unit, .invoke 0 [], .boolean true, .invoke 2 [4], .unit,
      .boolean true, .invoke 4 [7], .boolean false, .boolEq 8 9, .boolAnd 5 10] 11 42 7,
    unary [.boolean false] 1] 5

/-- The selected and fallback methods compare different full integers with
equal low bytes. Their Boolean constants feed the remaining argument tests. -/
def literalComparison : Code :=
  let method := fun b => straight [.bool] .bool [.boolean b, .boolAnd 0 1] 2
  program #[method true, choose [.boolean true, .invoke 0 [0]] 1 42 7, method false] 1

def structuredLookup : Code := program #[reader 0 3,
  straight [.bool,.bool] .bool [.boolNot 0, .boolOr 2 1] 3,
  choose [.finite 1, .finite 1, .finite 1, .invoke 0 [0,1,2], .lookup 1 [], .finiteEq 3 4, .boolean true,
    .invoke 1 [6,5], .boolean true, .boolean false, .invoke 1 [8,9], .boolNot 10, .boolAnd 7 11] 12 42 7,
  straight [.bool,.bool] .bool [.boolNot 0, .boolNot 1, .boolAnd 2 3] 4] 2
  #[⟨[2,3,2], List.range 12⟩, ⟨[],[9]⟩]

/-- The same function model printed with LLVM 23.1.4's x86-64 Linux target. -/
def structuredLookupLinux : Code := { structuredLookup with header := linuxHeader }

retained exitStatus := "src/exit-status.ll"
retained foldedArithmetic := "src/folded-arithmetic.ll"
retained assembledBool := "src/assembled-bool.ll"
retained assembledComparison := "src/assembled-comparison.ll"
retained boolComparison := "src/bool-comparison.ll"
retained boxedProgram := "src/boxed-program.ll"
retained orderedCalls := "src/ordered-calls.ll"
retained assembledNegation := "src/assembled-negation.ll"
retained assembledConversion := "src/assembled-conversion.ll"
retained selectedProjection := "src/selected-projection.ll"
retained boxedPairs := "src/boxed-pairs.ll"
retained singletonPower := "src/singleton-power.ll"
retained borrowedOperator := "src/borrowed-operator.ll"
retained uncalledOperator := "src/uncalled-operator.ll"
retained OppositeS3.code := "src/opposite-s3.ll"
retained finiteIso := "src/finite-iso.ll"
retained finiteKleisli := "src/finite-kleisli.ll"
retained KleisliCallback.code := "src/kleisli-callback.ll"
retained KleisliCallback.forwarded := "src/kleisli-forward.ll"
retained KleisliCallback.forwardedLinux := "src/kleisli-forward-linux-x86_64.ll"
retained finiteProjection := "src/finite-projection.ll"
retained staticSelection := "src/static-selection.ll"
retained literalComparison := "src/literal-comparison.ll"
retained structuredLookup := "src/structured-lookup.ll"
retained structuredLookupLinux := "src/structured-lookup-linux-x86_64.ll"

/-- A library: a module without an entry. Each public function has the name of
its source. -/
private def library (functions : Array Func) (tables : Array FiniteTable := #[]) : Code :=
  ⟨header, functions, none, #[], #[], tables, #[]⟩

/-- `finite::lookup` at the parameters of the function, in their order. -/
private def lookupFunction (name : String) (arity : Nat) : Func :=
  ⟨.finite, #[⟨List.replicate arity .finite, [.lookup 0 (List.range arity)], .ret arity⟩], some name⟩

def emptyLookup : Code := library #[lookupFunction "empty" 1] #[⟨[0], []⟩]
def unaryTable : Code := library #[lookupFunction "pick" 1] #[⟨[3], [1, 0, 1]⟩]
def closureUnit : Code := library #[lookupFunction "unitAt" 1] #[⟨[2], [1, 2]⟩]
def staticCall : Code := library #[lookupFunction "pick" 1,
  ⟨.finite, #[⟨[.finite], [.invoke 0 [0]], .ret 1⟩], some "forward"⟩] #[⟨[3], [1, 0, 1]⟩]
def composition : Code := library #[lookupFunction "composeArrow" 2] #[⟨[6, 6], [
  0, 1, 2, 3, 4, 5,
  1, 0, 4, 5, 2, 3,
  2, 3, 0, 1, 5, 4,
  3, 2, 5, 4, 0, 1,
  4, 5, 1, 0, 3, 2,
  5, 4, 3, 2, 1, 0]⟩]
def integerPredicate : Code := library #[⟨.bool, #[⟨[.int, .int],
  [.exact (.int 256), .exact (.apply (.int .sub) [0, 2]), .exact (.compare .int .le 3 1)], .ret 4⟩], some "before"⟩]
def boxedArithmetic : Code := library #[⟨.int, #[⟨[.nat, .int],
  [.exact (.nat 5), .exact (.apply (.nat .sub) [0, 2]), .exact (.apply .natIntDiv [3, 1]),
    .exact (.apply (.int .add) [4, 4])], .ret 5⟩], some "quotient"⟩]

retained emptyLookup := "src/empty-lookup.ll"
retained unaryTable := "src/unary-table.ll"
retained closureUnit := "src/closure-unit.ll"
retained staticCall := "src/static-call.ll"
retained composition := "src/s3-composition.ll"
retained integerPredicate := "src/integer-predicate.ll"
retained boxedArithmetic := "src/boxed-arithmetic.ll"

/-! ## Storage programs -/

private def forProgram {bytes : List UInt8} {code : Code}
    (_ : bytes = code.print) : ByteArray := ⟨bytes.toArray⟩

open VastitasKernel.MidIR.StorageEffects (Call)

/-- A storage call whose words are constants. -/
private def call (target : VastitasKernel.MidIR.StorageEffects.Callee) (words : List Nat)
    (tables : List (Nat × Bool) := []) : ExactFlow.StorageCall := ⟨target, words.map .constant, tables, []⟩

/-- The `expect` of the source at `line` and `column` of `main`. -/
private def expects (line column : Nat) (words : List Nat) : ExactFlow.StorageCall :=
  {call .expect words with places := [⟨line, column, ["main"]⟩]}

/-- An entry that performs `calls` in order and returns the status `value`.
Each call stops the program at a failure. -/
private def performing (calls : List ExactFlow.StorageCall) (value : Int := 0)
    (diagonals : Array (List UInt64) := #[]) : Code :=
  let n := calls.length
  let steps : List ExactFlow.Block := calls.zipIdx.map fun (call,i) => ⟨[], [], .invoke call ⟨i + 1, []⟩ ⟨n + 1, []⟩⟩
  let last : List ExactFlow.Block := [⟨[], [.status value], .ret 0⟩, ⟨[], [], .fail⟩]
  { program #[⟨.status, (steps ++ last).toArray, none⟩] 0 with diagonals }

/-- Two coordinate buffers and a standard chart with one complex or real
element in each row. Reconstruct the payloads and the checked copy from the
source fixture independently of its printed module. `line` has the first
`expect` of the source. -/
def affineIdentity (scalar : VastitasKernel.Storage.Scalar) : Code :=
  let (tag, complex, negativeZero, nan, line) : Nat × Bool × Nat × Nat × Nat := match scalar with
    | .f64 => (0, false, 2^63, 9218868437227405378, 28)
    | .complexF64 => (1, true, 2^63, 9218868437227405378, 27)
    | .f32 => (2, false, 2^31, 2139095106, 21)
    | .complexF32 => (3, true, 2^31, 2139095106, 21)
  let view := [0,2,1,2,0]
  let first := [tag,negativeZero,if complex then 1 else 0]
  let second := if complex then [tag,0,nan] else [tag,nan,0]
  performing [call .allocate [0,tag,2], call .allocate [1,tag,2],
    call .store ([0] ++ view ++ [0,0] ++ first), call .store ([0] ++ view ++ [1,0] ++ second),
    call .copy ([0] ++ view ++ [1] ++ view), expects line 5 ([1] ++ view ++ [0,0] ++ first),
    expects (line + 1) 5 ([1] ++ view ++ [1,0] ++ second), call .drop [1], call .drop [0]]

def realIdentity : Code := affineIdentity .f64
def complexIdentity : Code := affineIdentity .complexF64
def real32Identity : Code := affineIdentity .f32
def complex32Identity : Code := affineIdentity .complexF32

retained realIdentity := "src/float-identity.ll"
retained complexIdentity := "src/float-complex-identity.ll"
retained real32Identity := "src/float32-identity.ll"
retained complex32Identity := "src/float32-complex-identity.ll"

/-- Independent schedule for the 1×1 coefficient example. With inputs 2 and
3, the overwrite computes 3. The subsequent accumulation reads alpha from
allocation 3 and computes 4 * 2 * 3 + 2 * 3 = 30. -/
def gemmCoefficients : Code :=
  let atCell := fun (id : Nat) => [id, 0, 1, 1, 1, 0]
  let fill := fun id bits => call .fill (atCell id ++ [0, bits, 0])
  let expect := fun line bits => expects line 5 (atCell 2 ++ [0, 0, 0, bits, 0])
  let matrices := [0] ++ atCell 0 ++ [0] ++ atCell 1 ++ [0] ++ atCell 2
  let unit := 2^52
  let two := 1024 * unit
  let three := two + 2^51
  let half := 1022 * unit
  let thirty := 1027 * unit + 7 * 2^49
  performing (([0,1,2,3].map fun id => call .allocate [id,0,1]) ++
    [fill 0 two, fill 1 three, fill 3 (1025 * unit),
     call .gemm (matrices ++ [0, 1,0,half,0,0,0, 0,0,0,0,0,0]), expect 35 three,
     call .gemm (matrices ++ [1, 2,0,0,0,3,0, 1,0,two,0,0,0]), expect 40 thirty] ++
    ([3,2,1,0].map fun id => call .drop [id]))

retained gemmCoefficients := "src/gemm-coefficients.ll"

/-- A 2×3 matrix with every element 1+2i times a three-element column
with every element 3-4i. The bilinear sum in each row is 33+6i. -/
def tensorColumn : Code :=
  let matrix := [0,0,2,3,2,0]
  let column := [1,0,3,1,3,0]
  let output := [2,0,2,1,2,0]
  let unit := 2^23
  let three := 128 * unit + 2^22
  let minusFour := 2^31 + 129 * unit
  let thirtyThree := 132 * unit + 2^18
  let six := 129 * unit + 2^22
  let expect := fun row column => {call .expect (output ++ [row,0,3,thirtyThree,six]) with
    places := [⟨18, column, ["product", "product"]⟩, ⟨5, 5, ["main"]⟩]}
  performing [call .allocate [0,3,6], call .allocate [1,3,3], call .allocate [2,3,2],
    call .fill (matrix ++ [3,127 * unit,128 * unit]), call .fill (column ++ [3,three,minusFour]),
    call .gemm ([3] ++ matrix ++ [0] ++ column ++ [0] ++ output ++ List.replicate 13 0),
    expect 0 5, expect 1 36, call .drop [2], call .drop [1], call .drop [0]]

retained tensorColumn := "src/tensor-column.ll"

/-- A one-cell binary32 adjoint multiplies 4 by the uniform target weight 3
and divides by the explicit source weight −2. Weights use binary64 bits. -/
def diagonalAdjoint : Code :=
  let cell := fun (id : Nat) => [id,0,1,1,1,0]
  performing (diagonals := #[[0xc000000000000000], [0x4008000000000000]])
    [call .allocate [0,2,1], call .allocate [1,2,1], call .fill (cell 0 ++ [2,0x40800000,0]),
     call .diagonalAdjoint ([2] ++ cell 0 ++ cell 1 ++ [1]) [(0,false),(1,true)],
     expects 17 5 (cell 1 ++ [0,0,2,0xc0c00000,0]), call .drop [0], call .drop [1]]

retained diagonalAdjoint := "src/diagonal-adjoint.ll"

private def branchAlloc (id tag : Nat) : ExactFlow.StorageCall := call .allocate [id,tag,1]
private def branchDrop (id : Nat) : ExactFlow.StorageCall := call .drop [id]
private def branchFill (bits : Nat) : ExactFlow.StorageCall := call .fill [0,0,1,1,1,0,2,bits,0]
private def branchExpect : ExactFlow.StorageCall := expects 15 5 [0,0,1,1,1,0,0,0,2,42,0]

/-- Both arms of each branch keep their calls. Every failure edge leads to the
last block. -/
def storageBranch : Code :=
  let step := fun (call : ExactFlow.StorageCall) (next : Nat) => (⟨[], [], .invoke call ⟨next,[]⟩ ⟨17,[]⟩⟩ : ExactFlow.Block)
  let choose := fun (bit : Bool) (yes no : Nat) => (⟨[], [.boolean bit], .branch 0 ⟨yes,[]⟩ ⟨no,[]⟩⟩ : ExactFlow.Block)
  let goto := fun (next : Nat) => (⟨[], [], .jump ⟨next,[]⟩⟩ : ExactFlow.Block)
  program #[⟨.status, #[
    step (branchAlloc 0 2) 1, choose true 2 10, step (branchAlloc 1 2) 3, step (branchDrop 1) 4,
    choose false 5 7, step (branchFill 17) 6, goto 9, step (branchFill 42) 8, goto 9, goto 14,
    step (branchAlloc 2 0) 11, step (branchDrop 2) 12, step (branchFill 7) 13, goto 14,
    step branchExpect 15, step (branchDrop 0) 16, ⟨[], [.status 42], .ret 0⟩, ⟨[], [], .fail⟩], none⟩] 0

def branchSelected := [branchAlloc 0 2,branchAlloc 1 2,branchDrop 1,branchFill 42,branchExpect,branchDrop 0]

retained storageBranch := "src/storage-branch.ll"

/-- A matrix with room for four elements whose number of rows is a value of the
entry. The tests give the range of that extent, the layout of the allocation and
the element of the read, each before the call that needs it. -/
def storageExtent : Code :=
  let test := fun (kind : VastitasKernel.MidIR.Comparison) (a b : Nat) => Op.exact (.compare .int kind a b)
  let matrix : List (VastitasKernel.MidIR.StorageEffects.Argument Nat) :=
    [.constant 0, .constant 0, .extent 0, .constant 2, .constant 2, .constant 0]
  let one := [0, 0x3ff0000000000000, 0].map VastitasKernel.MidIR.StorageEffects.Argument.constant
  program #[⟨.int, #[
    ⟨[], [nat 2, apply .natToInt [0], int 0, test .le 2 1, int (2^63 - 1), test .le 1 4, .boolAnd 3 5],
      .branch 6 ⟨2,[1]⟩ ⟨1,[]⟩⟩,
    ⟨[], [], .fail (some .extent)⟩,
    ⟨[.int], [int (2^31 - 1), test .le 0 1, int 2, test .le 0 3, int 0, test .eq 0 5, int 2, int 1,
      apply (.int .sub) [7,8], int 2, apply (.int .mul) [9,10], apply (.int .add) [11,0], int 4, test .le 12 13,
      .boolOr 6 14, .boolAnd 4 15, .boolAnd 2 16], .branch 17 ⟨4,[0]⟩ ⟨3,[]⟩⟩,
    ⟨[], [], .fail (some .guard)⟩,
    ⟨[.int], [], .invoke (call .allocate [0,0,4]) ⟨5,[0]⟩ ⟨11,[]⟩⟩,
    ⟨[.int], [], .invoke ⟨.fill, matrix ++ one, [], []⟩ ⟨6,[0]⟩ ⟨11,[]⟩⟩,
    ⟨[.int], [int 2, test .le 1 0], .branch 2 ⟨8,[0]⟩ ⟨7,[]⟩⟩,
    ⟨[], [], .fail (some .guard)⟩,
    ⟨[.int], [], .invoke ⟨.expect, matrix ++ [.constant 1, .constant 1] ++ one, [], [⟨11, 5, ["main"]⟩]⟩ ⟨9,[]⟩ ⟨11,[]⟩⟩,
    ⟨[], [], .invoke (call .drop [0]) ⟨10,[]⟩ ⟨11,[]⟩⟩,
    ⟨[], [int 0], .ret 0⟩, ⟨[], [], .fail⟩], none⟩] 0

retained storageExtent := "src/storage-extent.ll"

/-- Each registry entry obtains its bytes from its own closed proof. -/
def checkedFiles : List (String × ByteArray) :=
  [("exit-status.ll", forProgram exitStatus.verified),
   ("folded-arithmetic.ll", forProgram foldedArithmetic.verified),
   ("assembled-comparison.ll", forProgram assembledComparison.verified),
   ("bool-comparison.ll", forProgram boolComparison.verified),
   ("boxed-program.ll", forProgram boxedProgram.verified),
   ("ordered-calls.ll", forProgram orderedCalls.verified),
   ("assembled-negation.ll", forProgram assembledNegation.verified),
   ("assembled-conversion.ll", forProgram assembledConversion.verified),
   ("boxed-pairs.ll", forProgram boxedPairs.verified),
   ("selected-projection.ll", forProgram selectedProjection.verified),
   ("singleton-power.ll", forProgram singletonPower.verified),
   ("borrowed-operator.ll", forProgram borrowedOperator.verified),
   ("uncalled-operator.ll", forProgram uncalledOperator.verified),
   ("integer-predicate.ll", forProgram integerPredicate.verified),
   ("boxed-arithmetic.ll", forProgram boxedArithmetic.verified),
   ("assembled-bool.ll", forProgram assembledBool.verified),
   ("empty-lookup.ll", forProgram emptyLookup.verified),
   ("unary-table.ll", forProgram unaryTable.verified),
   ("closure-unit.ll", forProgram closureUnit.verified),
   ("gemm-coefficients.ll", forProgram gemmCoefficients.verified),
   ("storage-branch.ll", forProgram storageBranch.verified),
   ("storage-extent.ll", forProgram storageExtent.verified),
   ("diagonal-adjoint.ll", forProgram diagonalAdjoint.verified),
   ("tensor-column.ll", forProgram tensorColumn.verified),
   ("float-identity.ll", forProgram realIdentity.verified),
   ("float-complex-identity.ll", forProgram complexIdentity.verified),
   ("float32-identity.ll", forProgram real32Identity.verified),
   ("float32-complex-identity.ll", forProgram complex32Identity.verified),
   ("opposite-s3.ll", forProgram OppositeS3.code.verified),
   ("finite-iso.ll", forProgram finiteIso.verified),
   ("finite-kleisli.ll", forProgram finiteKleisli.verified),
   ("kleisli-callback.ll", forProgram KleisliCallback.code.verified),
   ("kleisli-forward.ll", forProgram KleisliCallback.forwarded.verified),
   ("kleisli-forward-linux-x86_64.ll", forProgram KleisliCallback.forwardedLinux.verified),
   ("structured-lookup.ll", forProgram structuredLookup.verified),
   ("structured-lookup-linux-x86_64.ll", forProgram structuredLookupLinux.verified),
   ("finite-projection.ll", forProgram finiteProjection.verified),
   ("static-selection.ll", forProgram staticSelection.verified),
   ("literal-comparison.ll", forProgram literalComparison.verified),
   ("s3-composition.ll", forProgram composition.verified),
   ("static-call.ll", forProgram staticCall.verified)]

end Vastitas.LLVMCorpus

open Vastitas.LLVMCorpus VastitasKernel.LLVM in
/-- The reader returns each model, and its entry has the full integer. -/
private def programs : List (String × List UInt8 × ExactFlow.Code × Int) := [
  ("exit-status.ll", exitStatus.bytes, exitStatus, -(2^128 + 1)),
  ("folded-arithmetic.ll", foldedArithmetic.bytes, foldedArithmetic, 10),
  ("assembled-bool.ll", assembledBool.bytes, assembledBool, 42),
  ("assembled-comparison.ll", assembledComparison.bytes, assembledComparison, 42),
  ("bool-comparison.ll", boolComparison.bytes, boolComparison, 2^128 + 10),
  ("boxed-program.ll", boxedProgram.bytes, boxedProgram, (-2 * (2^128 + 1)) / 3),
  ("ordered-calls.ll", orderedCalls.bytes, orderedCalls, 23),
  ("assembled-negation.ll", assembledNegation.bytes, assembledNegation, -(2^128 + 43)),
  ("assembled-conversion.ll", assembledConversion.bytes, assembledConversion, 2^128 + 43),
  ("selected-projection.ll", selectedProjection.bytes, selectedProjection, 19),
  ("boxed-pairs.ll", boxedPairs.bytes, boxedPairs, 42),
  ("singleton-power.ll", singletonPower.bytes, singletonPower, 3^256 / 7),
  ("borrowed-operator.ll", borrowedOperator.bytes, borrowedOperator, 42),
  ("uncalled-operator.ll", uncalledOperator.bytes, uncalledOperator, 7),
  ("opposite-s3.ll", OppositeS3.code.bytes, OppositeS3.code, 42),
  ("finite-iso.ll", finiteIso.bytes, finiteIso, 42),
  ("finite-kleisli.ll", finiteKleisli.bytes, finiteKleisli, 0),
  ("kleisli-callback.ll", KleisliCallback.code.bytes, KleisliCallback.code, 42),
  ("kleisli-forward.ll", KleisliCallback.forwarded.bytes, KleisliCallback.forwarded, 42),
  ("kleisli-forward-linux-x86_64.ll", KleisliCallback.forwardedLinux.bytes, KleisliCallback.forwardedLinux, 42),
  ("structured-lookup.ll", structuredLookup.bytes, structuredLookup, 42),
  ("structured-lookup-linux-x86_64.ll", structuredLookupLinux.bytes, structuredLookupLinux, 42),
  ("finite-projection.ll", finiteProjection.bytes, finiteProjection, 42),
  ("static-selection.ll", staticSelection.bytes, staticSelection, 42),
  ("literal-comparison.ll", literalComparison.bytes, literalComparison, 42)]

open Vastitas.LLVMCorpus VastitasKernel.LLVM in
/-- The reader returns each library, which has no entry, and its last function
has these values. Words outside a table give the missing ordinal. -/
private def libraries : List (String × List UInt8 × ExactFlow.Code ×
    List (List VastitasKernel.Indexed.Core.Semantics.Value × VastitasKernel.Indexed.Core.Semantics.Value)) :=
  let words := fun ws (w : Nat) => (ws.map VastitasKernel.Indexed.Core.Semantics.Value.natural, VastitasKernel.Indexed.Core.Semantics.Value.natural w)
  let missing := 0xffffffff
  [("empty-lookup.ll", emptyLookup.bytes, emptyLookup, [words [0] missing, words [missing] missing]),
   ("unary-table.ll", unaryTable.bytes, unaryTable, [words [0] 1, words [1] 0, words [2] 1, words [3] missing]),
   ("closure-unit.ll", closureUnit.bytes, closureUnit, [words [0] 1, words [1] 2, words [2] missing]),
   ("static-call.ll", staticCall.bytes, staticCall, [words [0] 1, words [1] 0, words [2] 1, words [3] missing]),
   ("s3-composition.ll", composition.bytes, composition,
    [words [1, 2] 4, words [2, 1] 3, words [5, 5] 0, words [6, 0] missing, words [0, 6] missing]),
   ("integer-predicate.ll", integerPredicate.bytes, integerPredicate,
    [([.integer 256, .integer 0], .boolean true), ([.integer (2^128), .integer (2^128 - 257)], .boolean false)]),
   ("boxed-arithmetic.ll", boxedArithmetic.bytes, boxedArithmetic,
    [([.natural (2^64 + 5), .integer (-3)], .integer (2 * (Int.ediv (2^64) (-3)))), ([.natural 3, .integer 7], .integer 0)])]

open Vastitas.LLVMCorpus VastitasKernel.LLVM in
/-- The reader returns each storage program with the calls of its run and its
exit status. The entry of a run that starts and accepts every call gives them. -/
private def storagePrograms : List (String × List UInt8 × ExactFlow.Code × List ExactFlow.StorageCall × UInt8) :=
  let whole := fun (code : ExactFlow.Code) => (code, code.storageCalls, (0 : UInt8))
  [("storage-branch.ll", storageBranch.bytes, storageBranch, branchSelected, 42),
   ("storage-extent.ll", storageExtent.bytes, whole storageExtent),
   ("float-identity.ll", realIdentity.bytes, whole realIdentity),
   ("float-complex-identity.ll", complexIdentity.bytes, whole complexIdentity),
   ("float32-identity.ll", real32Identity.bytes, whole real32Identity),
   ("float32-complex-identity.ll", complex32Identity.bytes, whole complex32Identity),
   ("diagonal-adjoint.ll", diagonalAdjoint.bytes, whole diagonalAdjoint),
   ("tensor-column.ll", tensorColumn.bytes, whole tensorColumn),
   ("gemm-coefficients.ll", gemmCoefficients.bytes, whole gemmCoefficients)]

private def readProgram (text : String) : Option VastitasKernel.LLVM.ExactFlow.Code :=
  VastitasKernel.LLVM.ExactFlow.parse text.toUTF8.data.toList

/-- Edits of a file that the reader refuses. -/
private def damages : List (String × List (String × String)) := [
  ("exit-status.ll", [("sub i32 255, 0", "sub i32 254, 0"), ("sub i32 255, 0", "sub i32 511, 0")]),
  ("assembled-bool.ll", [("call i32 @vq_f0(", "call i32 @vq_f3("), ("[ %b1v0, %e1_3 ]", "[ %b1v0, %e2_3 ]")]),
  ("boxed-pairs.ll", [("call ptr @vastitas_int_pair_second_v1(ptr %b0v4)", "call ptr @vastitas_nat_pair_second_v1(ptr %b0v4)"),
    ("call ptr @vq_f1(ptr %b0v3)", "call ptr @vq_f1(ptr %b0v1)"),
    ("call void @vastitas_release_v1(ptr %b0v4)", "call void @vastitas_retain_v1(ptr %b0v4)")]),
  ("boxed-program.ll", [("call ptr @vq_f2(ptr %b0v1, ptr %b0v2)", "call ptr @vq_f2(ptr %b0v2, ptr %b0v1)"),
    ("  call void @vastitas_retain_v1(ptr %b0v0)\n", ""), ("  call void @vastitas_initialize_v1()\n", ""),
    ("@vq_f2(ptr %b0v1, ptr %b0v2)", "@vq_f3(ptr %b0v1, ptr %b0v2)")]),
  ("bool-comparison.ll", [("icmp eq i32", "icmp ult i32"), ("zext i1", "sext i1"),
    ("zext i1 %cmp0_2", "zext i1 %cmp0_1"), ("to i32", "to i64")]),
  ("assembled-comparison.ll", [("[ %b1v0, %e1_3 ]", "[ %b1v0, %e2_3 ]"), ("icmp ne i32", "icmp eq i32"),
    ("@vq_f0(ptr %b0v0, ptr %b0v1)", "@vq_f0(i32 %b0v0, ptr %b0v1)"),
    ("call void @vastitas_release_v1(ptr %b0v0)", "call void @vastitas_retain_v1(ptr %b0v0)"),
    ("e1_3:\n", "e1_3:\n  call void @vastitas_retain_v1(ptr %b1v0)\n")]),
  ("opposite-s3.ll", [("; table 6\n", "; table 7\n"), ("; table 6\n", ""), ("[7 x i32]", "[6 x i32]"),
    (", 6\n  %in", ", 7\n  %in")]),
  ("static-call.ll", [("; public forward\n", ""), ("; public pick\n", "; public pick\r\n"), ("i32 4294967295]", "i32 0]"), ("  %b0v1 = load i32", "  %b0v1 = load volatile i32"),
    ("call i32 @vq_f0(", "call i32 @vq_f1(")]),
  ("boxed-arithmetic.ll", [("call void @vastitas_release_v1(ptr %b0v2)", "call void @vastitas_retain_v1(ptr %b0v2)"),
    ("define ptr @vq_f0(", "define internal ptr @vq_f0(")])]

/-- Edits of a storage program that the reader refuses: a lost release, an
ignored failure, another table and an attribute. -/
private def storageDamages : List (String × List (String × String)) := [
  ("storage-branch.ll", [("  call void @vstorage_delete(ptr %arena)\n", ""), ("%e0_1, label %e0_17", "%e0_1, label %e0_1"),
    ("e1_10:\n  br label %b10", "e1_10:\n  br label %b2"), ("ret i32 1\n}\ndefine i32 @main", "ret i32 0\n}\ndefine i32 @main")]),
  ("storage-extent.ll", [("refuse(i32 0)\n  ret ptr null", "refuse(i32 0)\n  ret ptr %b0v1"), ("@vq_storage_refuse(i32 0)", "@vq_storage_refuse(i32 2)"),
    ("i64 %extent5_0, i64 2, i64 2, i64 0", "i64 2, i64 2, i64 2, i64 %extent5_0"), ("@vastitas_extent_v1(ptr %b5v0)", "@vastitas_extent_v1(ptr %b4v0)"),
    ("br i1 %cond2, label %e2_4, label %e2_3", "br i1 %cond2, label %e2_4, label %e2_4")]),
  ("diagonal-adjoint.ll", [("ptr @vq_diag1,", "ptr @vq_diag2,"), ("private constant [8", "private global [8"),
    ("\\C0\"", "\\c0\"")]),
  ("tensor-column.ll", [("call i32 @vq_storage_gemm(", "tail call i32 @vq_storage_gemm("),
    ("icmp eq i32 %status5, 0", "icmp eq i32 %status4, 0")])]

def main (args : List String) : IO Unit := do
  let root :: expected := args | throw (IO.userError "expected corpus directory and filenames")
  let files := Vastitas.LLVMCorpus.checkedFiles
  let texts ← programs.mapM fun (name,bytes,code,value) => do
    unless VastitasKernel.LLVM.ExactFlow.parse bytes == some code && code.entryValue == some value do
      throw (IO.userError s!"{name}: another module or full integer")
    return (name,String.fromUTF8! ⟨bytes.toArray⟩)
  let libraryTexts ← libraries.mapM fun (name,bytes,code,points) => do
    unless VastitasKernel.LLVM.ExactFlow.parse bytes == some code && code.entry.isNone do
      throw (IO.userError s!"{name}: another library")
    let last := code.functions.size - 1
    for ((args,value),i) in points.zipIdx do
      unless ((VastitasKernel.LLVM.ExactFlow.invoke code code.functions.size last args).run'
          VastitasKernel.LLVM.ExactFlow.maxWork).toOption == some value do
        throw (IO.userError s!"{name}: another value at point {i}")
    return (name,String.fromUTF8! ⟨bytes.toArray⟩)
  for (name,edits) in damages do
    let some (_,text) := (texts ++ libraryTexts).find? (·.1 == name) | throw (IO.userError s!"{name}: no such program")
    for (old,new) in edits do
      let damaged := text.replace old new
      unless damaged != text && (readProgram damaged).isNone do
        throw (IO.userError s!"{name}: the reader accepted another text for {old}")
  let some (_,boolText) := texts.find? (·.1 == "bool-comparison.ll") | throw (IO.userError "no comparison")
  let some mutated := readProgram (boolText.replace "icmp eq i32" "icmp ne i32")
    | throw (IO.userError "bool-comparison.ll: valid predicate change did not parse")
  unless mutated != Vastitas.LLVMCorpus.boolComparison && mutated.entryValue == some (2^128+7) do
    throw (IO.userError "bool-comparison.ll: predicate change did not change the observed full integer")
  let storageTexts ← storagePrograms.mapM fun (name,bytes,code,calls,status) => do
    -- The one extent of these programs is 2 in the run.
    let some calls := calls.mapM (fun call => (call.site code.diagonals).bind (·.call fun _ => some 2))
      | throw (IO.userError s!"{name}: a call without its tables")
    let some parsed := VastitasKernel.LLVM.ExactFlow.parse bytes | throw (IO.userError s!"{name}: cannot parse the module")
    -- The host fails at the call with the given index.
    let run := fun (failing : Option Nat) (arena : Option Nat) =>
      VastitasOracle.ResourceProgram.process parsed 1 (fun (i : Nat) _ => (i + 1, some i != failing)) arena
    unless decide (parsed = code) && decide (run none (some 0) = some (calls, .success status)) &&
        decide (run none none = some ([], .unavailable)) &&
        (List.range calls.length).all fun i => decide (run (some i) (some 0) = some (calls.take (i + 1), .failed)) do
      throw (IO.userError s!"{name}: another call order, status or arena exit")
    return (name,String.fromUTF8! ⟨bytes.toArray⟩)
  for (name,edits) in storageDamages do
    let some (_,text) := storageTexts.find? (·.1 == name) | throw (IO.userError s!"{name}: no such storage program")
    for (old,new) in edits do
      let damaged := text.replace old new
      unless damaged != text && (readProgram damaged).isNone do
        throw (IO.userError s!"{name}: the reader accepted another text for {old}")
  unless expected.mergeSort == (files.map Prod.fst).mergeSort do
    throw (IO.userError "source fixtures and registered LLVM byte theorems differ")
  for (name, certified) in files do
    let stored ← IO.FS.readBinFile (System.FilePath.mk root / name)
    unless stored == certified do
      throw (IO.userError s!"{name}: stored bytes differ from this file's proved bytes")
