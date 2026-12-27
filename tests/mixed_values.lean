import tests.common

/-! Finite values beside exact integers, floating-point scalars, loops and
output statements in one program, and packages, objects and generated
reverse functions in native programs (ADR 0003, part 2). The programs of
the example packages run in `tests/conformance_corpus.lean`. -/
namespace Vastitas.Test.MixedValues

open Lean (Json toJson)
open System (FilePath)

def MANIFEST : String := "app/Vastitas.toml"

def TRIPLE : String := "arm64-apple-macosx"

def LAYOUT : String := "e-m:o-i64:64-n32:64-S128"

/-- Three colors, their cyclic order and a mixing table. -/
def COLORS : String := "indexed finite Color { red; green; blue; }
indexed table next(Color) -> Color { (red) => green; (green) => blue; (blue) => red; }
indexed table mix(Color, Color) -> Color {
    (red, red) => red; (red, green) => blue; (red, blue) => green;
    (green, red) => blue; (green, green) => green; (green, blue) => red;
    (blue, red) => green; (blue, green) => red; (blue, blue) => blue;
}
"

def prints (lines : Array String) : Run :=
  { exits 0 with stdout := String.join (lines.toList.map (· ++ "\n")) }

def run (scratch : Scratch) (source : String) (dependencies : String) : IO Run := do
  scratch.writePackage "app" source dependencies
  scratch.checkBuildAndRun MANIFEST

def module (scratch : Scratch) : IO String := do
  let wire ← scratch.captured MANIFEST currentProtocol
  let response ← kernelWithArgs wire #["llvm-check", TRIPLE, LAYOUT]
  expect! response["ok"] == true, s!"{response.compress}"
  response["llvm"]["ir"].text

@[test] def finite_values_meet_integers_in_arguments_results_and_branches : IO Unit := do
  let scratch ← Scratch.empty "finite and exact values"
  let source := s!"{COLORS}
fn weight(c: Color<>, n: Int) -> Int \{ if c == Color::red \{ n * 2 } else \{ n + 1 } }
fn pick(n: Int) -> Color<> \{
    if n == 0 \{ Color::red } else \{ if n == 1 \{ Color::green } else \{ Color::blue } }
}
fn power(c: Color<>) -> Int \{
    let big = 340282366920938463463374607431768211456;
    if c != Color::blue \{ big * big - big } else \{ -big }
}
fn main() -> StdIO<Int> \{
    StdIO::from_fn(fn(out: &mut StdOut) -> Int
        !\{io.stdout(out)} \{
        let mixed = finite::lookup::<mix>(pick(0), pick(1));
        out.write_line_or_exit(weight(pick(0), 20));
        out.write_line_or_exit(weight(finite::lookup::<next>(pick(7)), 21));
        out.write_line_or_exit(power(mixed));
        out.write_line_or_exit(power(pick(1)));
        out.write_line_or_exit(mixed == pick(5));
        out.write_line_or_exit(pick(1) != Color::green);
        0
    })
}"
  expect! (← run scratch source "") ==
      prints
          #[
            "40",
            "42",
            "-340282366920938463463374607431768211456",
            "115792089237316195423570985008687907852929702298719625575994209400481361428480",
            "true",
            "false"]
  -- The module holds each table once, in the order of its first use.
  let text ← module scratch
  for (sizes, table, cells) in #[("3 3", "@vq_t0", 10), ("3", "@vq_t1", 4)] do
    let data := s!"; table {sizes}\n{table} = private unnamed_addr constant [{cells} x i32] ["
    expect! text.count data == 1, s!"{data}\n{text}"
  expect! !text.contains "@vq_t2", text

/-- A variable of a loop holds no finite value. The body reads finite values
from outside the loop and makes others in each turn. -/
@[test] def a_loop_reads_and_makes_finite_values : IO Unit := do
  let scratch ← Scratch.empty "finite values in loops"
  let source := s!"{COLORS}
fn pick(n: Int) -> Color<> \{
    if n == 0 \{ Color::red } else \{ if n == 1 \{ Color::green } else \{ Color::blue } }
}
fn count(target: Color<>, last: Int) -> Int \{
    let other = finite::lookup::<next>(target);
    let mut found = 0;
    for i in 0..last \{
        let mixed = finite::lookup::<mix>(pick(i), other);
        if mixed == target \{ found = found + i; }
        if mixed == other \{ found = found + 100; }
    }
    found
}
fn main() -> StdIO<Int> \{
    StdIO::from_fn(fn(out: &mut StdOut) -> Int
        !\{io.stdout(out)} \{
        out.write_line_or_exit(count(Color::red, 10));
        out.write_line_or_exit(count(Color::green, 10));
        out.write_line_or_exit(count(Color::blue, 3));
        0
    })
}"
  -- The mixing table is commutative and idempotent, and two different
  -- colors give the third one.
  expect! (← run scratch source "") == prints #["144", "800", "101"]

@[test] def finite_values_select_floating_point_scalars : IO Unit := do
  let scratch ← Scratch.empty "finite and floating-point values"
  scratch.copySources ((← root) / "monad") "monad" #[]
  scratch.copyStdlib #["src/category"] #[]
  let source := s!"use monad::float;
{COLORS}
fn scale(c: Color<>) -> F64<RR> \{ if c == Color::green \{ 0.5 } else \{ 3.0 } }
fn main() -> Int \{
    let half = scale(Color::green);
    let three = scale(finite::lookup::<next>(Color::green));
    let close = float NativeFast \{ half * three == 1.5 && half < three };
    if close \{ 7 } else \{ 1 }
}"
  expect! (← run scratch source r#"monad = { path = "../monad" }"#) == exits 7

/-- The reader of the module accepts only the text that its own printer gives,
and a request whose table differs has another module. -/
@[test] def the_module_follows_its_checked_table : IO Unit := do
  let scratch ← Scratch.empty "finite table of a module"
  let source := s!"{COLORS}
fn main() -> StdIO<Int> \{
    StdIO::from_fn(fn(out: &mut StdOut) -> Int
        !\{io.stdout(out)} \{
        out.write_line_or_exit(finite::lookup::<next>(Color::red) == Color::green);
        0
    })
}"
  expect! (← run scratch source "") == prints #["true"]
  let original ← module scratch
  expect! original.contains "[4 x i32] [i32 1, i32 2, i32 0, i32 4294967295]\n", original
  let changed ← checkedReplace source "(red) => green;" "(red) => blue;"
  expect! (← run scratch changed "") == prints #["false"]
  expect! (← module scratch).contains "[4 x i32] [i32 2, i32 2, i32 0, i32 4294967295]\n"
  -- An altered request is not the checked source.
  let wire ← Place.of (← scratch.captured MANIFEST currentProtocol)
  let text := (← wire.get).compress
  let altered := text.replaceFirst "(red) => blue;" "(red) => red; "
  expect! text != altered
  wire.set (← parseJson altered)
  let response ← kernelWithArgs (← wire.get) #["llvm-check", TRIPLE, LAYOUT]
  assertWireRejected response "E_FINITE_SOURCE"

@[test] def a_function_returns_a_package_and_its_caller_opens_it : IO Unit := do
  let scratch ← Scratch.empty "returned packages"
  let source := "fn line(n: Nat) -> Pointed<CInfScheme, CInfReal> {
    let X: CInfScheme = Affine(CInfReal, n);
    pack { scheme: X, point: origin(X) }
}
fn size(first: Bool) -> Int {
    let chosen = if first { line(3) } else { line(5) };
    unpack chosen as { scheme: X, point: p };
    int(dim(X))
}
fn main() -> Int { size(true) * 10 + size(false) }"
  expect! (← run scratch source "") == exits 35
  let text ← module scratch
  expect! text.contains "declare void @vastitas_initialize_primitives_v1("

end Vastitas.Test.MixedValues
