import VastitasKernel.IndexedPrimitiveCalls
import VastitasKernel.LLVM.ExactFlowParse
import VastitasKernel.LLVM.ExactFlowExecution

set_option autoImplicit false

/-! Calls of indexed primitives in LLVM modules (#1018).

A module holds each call as a text that the program decodes at run time. The
compiler accepts only a text that it reads back as the same call, passes only
numbers and indexed values, and prints a module that its own reader returns
unchanged. A changed text, operand, tag or symbol is another module or none.
The compiler evaluates the program before it emits it, and a call whose work
exceeds the budget stops before it runs. -/
namespace VastitasAlgebraTest.PrimitiveCallRegression
open VastitasKernel VastitasKernel.LLVM VastitasKernel.Indexed.Core.Semantics

private def map : AlgebraRuntime.Map :=
  ⟨2, [[⟨[2, 0], 1⟩, ⟨[0, 1], -(3 / 7 : Rat)⟩]], [[⟨[1, 1], 5 / 2⟩], []]⟩

private def rows : List (List AlgebraRuntime.Poly) := [[[⟨[1], 2⟩], []], [[], [⟨[0], -(1 / 3 : Rat)⟩]]]

/-- One call of every constructor. -/
private def calls : List PrimitiveCall :=
  [.descriptor, .baseObject, .origin, .identity, .dimension, .compose, .apply, .relativeMap map, .relativeCompose,
   .relativeView, .relativeEqual, .relativePair, .relativeIntPoint, .relativeCoefficient 3 [1, 0, 2], .smoothMap map,
   .smoothCompose, .smoothEqual, .smoothIntPoint, .smoothComposite, .smoothApply, .fiberVector, .fiberAt, .fiberEqual,
   .fiberPairing, .fiberComponent 4, .pullback .saved, .pullback .recomputed, .differential, .linearize, .backward,
   .transform [[1, -1 / 2], [0, 3]], .averageAt [⟨[1], 1⟩] [] [⟨[0], 1 / 3⟩, ⟨[2], -4⟩],
   .frameEncode false rows, .frameEncode true rows, .frameDecode false rows, .frameDecode true rows,
   .frameMatrix rows [], .frameTransition [] rows, .frameApply, .frameCoapply, .frameCompose, .frameEntry 1 2,
   .frameEqual, .annihilates rows [⟨[1], 1⟩], .actionEntry rows [] 0 3, .onBranch [⟨[1], 1⟩] [],
   .branchDifferential [] [⟨[1], 1⟩], .branchProjector [⟨[0], 1⟩] [] rows 1 0, .jacobianStep 2 rows,
   .pack, .packageWitness, .packageField 5]

#guard calls.all fun call => PrimitiveCall.decode call.encode == some call
#guard (calls.map PrimitiveCall.encode).eraseDups.length == calls.length
#guard (PrimitiveCall.transform [[1, -1 / 2], [0, 3]]).encode == "30 2 2 1 1 -1 2 2 0 1 3 1"

/- Other texts: no call, an unknown tag, integers after the call, missing data,
a length beyond the text, and a negative tag, length or exponent. -/
#guard ["", " ", "52", "32", "38 0", "41 1", "47 0 0 0 1", "51 -1", "0 0", "7 1", "7 1 99999999999 1", "-1", "13 -1 0", "13 1 -2", "24", "0x0", "30 1 1 1"].all
  fun text => (PrimitiveCall.decode text).isNone
/- A denominator of zero reads as the number zero, which prints another text. -/
#guard (PrimitiveCall.decode "30 1 1 1 0").map PrimitiveCall.encode == some "30 1 1 0 1"

/-! The functions that the C adapter calls. -/

/- The adapter pushes the operands in order, so the last one comes first. -/
#guard nativeRun "12" (nativePush (nativeInteger 5) (nativePush (nativeInteger 2) [])) ==
  PrimitiveCall.run .relativeIntPoint [.integer 2, .integer 5]
#guard nativeRun "0" [nativeNatural 3] == some (.object (IndexedRuntime.descriptor 3))
#guard nativeRun "0" [] == none && nativeRun "0" [nativeInteger 3] == none && nativeRun "x" [] == none
#guard nativeBoolean (some (.boolean true)) == 1 && nativeBoolean (some (.boolean false)) == 0 &&
  nativeBoolean (some (.natural 1)) == 2 && nativeBoolean none == 2
#guard nativeNaturalResult (some (.natural 4)) == some 4 && nativeNaturalResult (some (.integer 4)) == none
#guard nativePairResult (some (.pairInt 1 2)) == some (1, 2) && nativePairResult (some (.integer 1)) == none
#guard [PrimitiveRuntimeValue.natural 1, .integer 1, .boolean true, .pairInt 1 2].all
  fun value => nativeIndexedResult (some value) == none
#guard nativeIndexedResult (some (.fiber none)) == some (.fiber none)

/-! Packages. The witness and the fields come back as they went in. A number,
an object or a package is no field, and no call opens another value. -/

private def witness : PrimitiveRuntimeValue := .object (IndexedRuntime.descriptor 2)
private def fields : List PrimitiveRuntimeValue := [.fiber none, .smooth (.primitive map)]
#guard (PrimitiveCall.pack.run (witness :: fields)).any fun package =>
  PrimitiveCall.packageWitness.run [package] == some witness &&
  (PrimitiveCall.packageField 0).run [package, witness] == fields[0]? &&
  (PrimitiveCall.packageField 1).run [package, witness] == fields[1]? &&
  (PrimitiveCall.packageField 2).run [package, witness] == none &&
  (PrimitiveCall.packageField 0).run [package] == none && nativeIndexedResult (some package) == some package
#guard [[], [.natural 2], [witness, .natural 1], [witness, witness], [.fiber none]].all
  fun operands => PrimitiveCall.pack.run operands == none
#guard PrimitiveCall.packageWitness.run [witness] == none

/-! A module: the dimension of `descriptor 3`, as the result of `main`. -/

private def header : TargetHeader :=
  { triple := ⟨"aarch64-apple-darwin".toUTF8.data.toList, by decide⟩
    dataLayout := ⟨"e-m:o-i64:64-n32:64-S128".toUTF8.data.toList, by decide⟩ }

private def program (primitives : Array PrimitiveCall) (ops : List ExactFlow.Op) : ExactFlow.Code :=
  { header, functions := #[{result := .int, blocks := #[⟨[], ops, .ret (ops.length - 1)⟩]}], entry := some 0, outputs := #[], primitives }

private def dimension : ExactFlow.Code := program #[.descriptor, .dimension]
  [.exact (.nat 3), .primitive 0 [.nat] .indexed [0], .primitive 1 [.indexed] .nat [1], .exact (.apply .natToInt [2])]

private def text (code : ExactFlow.Code) : String := String.fromUTF8! ⟨code.print.toArray⟩

#guard dimension.valid && dimension.entryValue == some 3
#guard ExactFlow.parse dimension.print == some dimension
#guard ["@p0 = private constant [2 x i8] c\"0\\00\"", "@p1 = private constant [2 x i8] c\"4\\00\"",
    "declare ptr @vastitas_primitive_indexed_v1(ptr, i32, ...)", "declare ptr @vastitas_primitive_nat_v1(ptr, i32, ...)",
    "call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 1, i32 1, ptr %b0v0)",
    "call ptr (ptr, i32, ...) @vastitas_primitive_nat_v1(ptr @p1, i32 1, i32 6, ptr %b0v1)",
    "call void @vastitas_initialize_primitives_v1()"].all
  fun part => ((text dimension).splitOn part).length == 2

/- Each change gives a module that the reader refuses, or, for another valid
call, a module that differs from the emitted one. -/
#guard [("c\"0\\00\"", "c\"99\\00\""), ("c\"4\\00\"", "c\"-4\\00\""), ("[2 x i8] c\"4", "[3 x i8] c\"4"),
    ("ptr @p0, i32 1, i32 1", "ptr @p2, i32 1, i32 1"), ("ptr @p0, i32 1, i32 1", "ptr @p0, i32 2, i32 1"),
    ("ptr @p0, i32 1, i32 1", "ptr @p0, i32 1, i32 0"), ("ptr @p1, i32 1, i32 6", "ptr @p1, i32 1, i32 1"),
    ("@vastitas_primitive_nat_v1(ptr @p1", "@vastitas_primitive_pair_v1(ptr @p1"),
    ("call void @vastitas_initialize_primitives_v1", "call void @vastitas_initialize_v1"),
    ("ptr %b0v1)", "ptr %b0v0)")].all
  fun (old, new) =>
    let changed := (text dimension).replace old new
    changed != text dimension && (ExactFlow.parse changed.toUTF8.data.toList).isNone
#guard (ExactFlow.parse ((text dimension).replace "c\"4\\00\"" "c\"2\\00\"").toUTF8.data.toList).all (· != dimension)

/- A module without primitives keeps the text and the initializer of before. -/
#guard ((text (program #[] [.exact (.int 0)])).splitOn "primitive").length == 1

/- The index names an entry, operands are numbers or indexed values, and an Int,
a Unit or a pair of Nat is no result of a runtime call. -/
#guard [program #[.descriptor] [.exact (.nat 3), .primitive 1 [.nat] .indexed [0], .exact (.int 0)],
    program #[.descriptor] [.boolean true, .primitive 0 [.bool] .indexed [0], .exact (.int 0)],
    program #[.descriptor] [.exact (.nat 3), .primitive 0 [.int] .indexed [0], .exact (.int 0)],
    program #[.descriptor] [.exact (.nat 3), .primitive 0 [.nat] .int [0]],
    program #[.descriptor] [.exact (.nat 3), .primitive 0 [.nat] .unit [0], .exact (.int 0)],
    program #[.descriptor] [.exact (.nat 3), .primitive 0 [.nat] (.pair .nat) [0], .exact (.int 0)]].all
  fun code => !code.valid

/-! The budget. `twice` composes `x ↦ x² + 1` with itself `n` times, so its
polynomial has degree `2 ^ 2 ^ n`. -/

private def square : AlgebraRuntime.Map := ⟨1, [], [[⟨[2], 1⟩, ⟨[0], 1⟩]]⟩

private def twice (n : Nat) (last : PrimitiveCall) : ExactFlow.Code :=
  program #[.smoothMap square, .smoothCompose, last]
    ([.primitive 0 [] .indexed []] ++
      (List.range n).map (fun i => .primitive 1 [.indexed, .indexed] .indexed [i, i]) ++
      [.primitive 2 [.indexed, .indexed] .bool [n, n], .exact (.int 7)])

#guard (twice 2 .smoothEqual).valid && (twice 2 .smoothEqual).entryValue == some 7
#guard (twice 40 .smoothEqual).valid && match (twice 40 .smoothEqual).evaluate with
  | .error .work => true
  | _ => false

/- The budget also stops a power whose exponent is far beyond it: the work of
each multiplication is charged before the next one (#1018). The coefficient is
large, so few multiplications spend the budget. -/
#guard match (AlgebraBasis.power 1 [⟨[1], (2 : Rat) ^ 6400000⟩] (2 ^ 64)).run 0 with
  | .error (.limit "work") => true
  | _ => false

/- A product with the zero polynomial has no charge, so the budget cannot stop
the powers of zero. Both loops end at the first product that is zero. -/
#guard match (AlgebraBasis.power 1 [] (2 ^ 64)).run 0 with
  | .ok ([], used) => used < 8
  | _ => false
#guard AlgebraRuntime.Poly.pow 1 [] (2 ^ 64) == []
#guard AlgebraRuntime.Poly.pow 1 [] 0 == AlgebraRuntime.Poly.one 1

/- The composite of 61 maps `x ↦ x²` at a point: the exponent is `2 ^ 61`. -/
private def tower (point : Rat) : ExactFlow.Code :=
  program #[.smoothMap ⟨1, [], [[⟨[2], 1⟩]]⟩, .smoothCompose,
      .smoothMap ⟨0, [], [AlgebraRuntime.Poly.const 0 point]⟩, .smoothComposite, .smoothEqual]
    ([.primitive 0 [] .indexed []] ++
      (List.range 60).map (fun i => .primitive 1 [.indexed, .indexed] .indexed [0, i]) ++
      [.primitive 3 [.indexed] .indexed [60], .primitive 2 [] .indexed [],
       .primitive 1 [.indexed, .indexed] .indexed [61, 62],
       .primitive 4 [.indexed, .indexed] .bool [63, 62], .exact (.int 7)])

#guard (tower 0).valid && (tower 0).entryValue == some 7
#guard (tower 1).valid && match (tower 1).evaluate with
  | .error .work => true
  | _ => false

end VastitasAlgebraTest.PrimitiveCallRegression
