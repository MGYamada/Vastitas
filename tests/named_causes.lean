import tests.common

/-! A rejection names the value, the type or the condition that it found, and
the way out when a common mistake has one (#1185, #1192, #1193, #1195, #1196,
#1197). Each case is the root file of a package. -/
namespace Vastitas.Test.NamedCauses

open Lean (Json toJson)
open System (FilePath)

def REAL : String := "indexed marker K;
indexed implementation Scalars(K, scalar_base(smooth, real)) capabilities();
indexed global Base(Scalars);
indexed implementation Real(K, linear_descriptor(Base, real)) capabilities();
"

def CATEGORY : String := "indexed schema GroupCategory = finite_category;
indexed finite Site { o; q; }
indexed finite Z2 { e; s; i; }
indexed table source(Z2) -> Site { (e) => o; (s) => o; (i) => q; }
indexed table target(Z2) -> Site { (e) => o; (s) => o; (i) => q; }
indexed table unit(Site) -> Z2 { (o) => e; (q) => i; }
indexed table product(Z2, Z2) -> Z2 where composable(source, target) {
    (e, e) => e; (e, s) => s; (s, e) => s; (s, s) => e; (i, i) => i;
}
indexed instance BZ2 : GroupCategory = finite_graph(Site, Z2, source, target, unit, product);
"

def place (source : String) (marker : String) : IO String := do
  let before := source.cut 0 (← (source.offset? marker).must)
  let line := before.count "\n" + 1
  let column := (← (before.pieces '\n').back?.must).utf8ByteSize + 1
  return s!"main.vast:{line}:{column}: "

/-- The package is rejected at `marker` with exactly this message. -/
def rejected (source : String) (marker : String) (code : String) (message : String)
    : IO String := do
  let s ← Scratch.empty "named causes"
  s.writePackage "app" source ""
  let rendered ← expectCode (← s.checkManifest "app/Vastitas.toml") code
  let expected := s!"{(← place source marker)}{code}: {message}"
  expect! (← rendered.textLines[0]?.must).endsWith expected, s!"expected {expected}\n{rendered}"
  return rendered

def accepted (source : String) : IO Unit := do
  let s ← Scratch.empty "named causes"
  s.writePackage "app" source ""
  success (← s.checkManifest "app/Vastitas.toml")

@[test] def a_function_type_with_a_second_comma_asks_for_parentheses : IO Unit := do
  let help :=
      "expected `>`, found `,`; help: a function type with several inputs has them in parentheses, as in `Fn<(Int, Int), Int>`"
  for ty in #["Fn<Int, Int, Int>", "Fn<Fn<Int, Int>, Int, Int>", "Fn<Int, Fn<Int, Int, Int>>"] do
    let source := s!"fn use_it(f: {ty}) -> Int \{ 0 }\nfn main() -> Int \{ 0 }"
    let end' := if ty.endsWith ">>" then "Int>>" else "Int>)"
    let comma := s!", {end'}"
    let rendered ← rejected source comma "E_PARSE" help
    let s ← Scratch.empty "named causes"
    let path ← s.write "main.vast" source
    let flat ← expectCode (← (← cli).arg "check" |>.arg path |>.output) "E_PARSE"
    expect! flat.textLines.size == rendered.textLines.size
    expect! flat.contains help, flat
  -- The help is for an input list without parentheses only.
  for (ty, comma) in #[("Fn<(Int, Int), Int, Int>", ", Int>)"), ("Fn<Int, Int,>", ",>")] do
    let source := s!"fn use_it(f: {ty}) -> Int \{ 0 }\nfn main() -> Int \{ 0 }"
    discard <| rejected source comma "E_PARSE" "expected `>`, found `,`"
  accepted "fn use_it(f: Fn<(Int, Int), Int>) -> Int { f(1, 2) }\nfn main() -> Int { 0 }"

@[test] def a_resource_call_without_call_names_the_keyword : IO Unit := do
  let functions := "resource fn one(a: Int) -> Unit { value { () } }
resource fn four(a: Int, b: Int, c: Int, d: Int) -> Unit { value { () } }
resource fn made() returns (d: Owned<F64<RR>, 1>) -> Unit { allocate d: F64<RR>[1]; value { () } }
resource fn main() -> Int { let n: Int = value { 1 };
    "
  for (statement, marker, code, message) in #[
    ("one(n) -> ();",
     "();\n    value { 0 }",
     "E_PARSE",
     "expected an identifier, found `(`; help: a resource function is called with `call`, as in `call one(n) -> (…);`"),
    ("four(n, n, n, n) -> ();",
     "n) -> ();",
     "E_ARITY",
     "a realization operation takes at most three arguments; help: a resource function is called with `call`, as in `call four(n, n, n, n) -> (…);`"),
    ("let x = one(n) -> ();",
     "-> ();\n    value { 0 }",
     "E_PARSE",
     "expected `;`, found `->`; help: a resource function with a value is called as in `let x: T = call one(n) -> (…);`"),
    ("made() -> d;",
     "made() -> d;",
     "E_REALIZATION",
     "expected a function of the selected monad::float profile; help: a resource function is called with `call`, as in `call made(…) -> (…);`")] do
    let source := s!"{functions}{statement}\n    value \{ 0 }\n}"
    discard <| rejected source marker code message
  accepted s!"{functions}call one(n) -> (); value \{ 0 } }"

@[test] def an_unknown_resource_name_is_named_and_a_name_of_an_ended_branch_is_located : IO Unit := do
  let source := "resource fn main() -> Int {
    allocate first: F64<RR>[1];
    drop(frist);
    value { 0 }
}"
  let rendered ← rejected source "drop(frist)" "E_RESOURCE_NAME"
      "resource name `frist` is not in scope"
  expect! !rendered.contains "in a branch", rendered
  let source := "resource fn main() -> Int {
    if true { allocate cells: F64<RR>[1]; drop(cells); } else { }
    drop(cells);
    value { 0 }
}"
  let rendered ← rejected source "drop(cells);\n" "E_RESOURCE_NAME"
      "resource name `cells` is not in scope"
  let note :=
      s!"{(← place source "allocate cells")}note: `cells` is bound here, in a branch that has ended"
  expect! rendered.contains note, s!"missing {note}\n{rendered}"

@[test] def a_function_with_the_name_of_an_import_names_its_owner_and_the_use : IO Unit := do
  let rule := "only the exact module defining a generic may add methods"
  let source := "mod field { pub fn rem(a: Int, p: Int) -> Int { a - (a / p) * p } }
use field::rem;
fn rem(a: Int) -> Int { rem(a, 7) }
fn main() -> Int { 0 }"
  let rendered ← rejected source "fn rem(a: Int) " "E_OWNER"
      s!"{rule}; `rem` names `field::rem`, which the module `field` defines; help: give a function of this module another name or import the other one with `as`; a method of the other function needs a `grant` of its module and a `contribution`"
  let note := s!"{(← place source "use field")}note: `rem` is imported here"
  expect! rendered.contains note, s!"missing {note}\n{rendered}"
  accepted
      ((source.replace "use field::rem;" "use field::rem as remainder;").replace "{ rem(a, 7) }"
          "{ remainder(a, 7) }")

@[test] def a_composition_names_the_argument_or_the_objects_that_do_not_fit : IO Unit := do
  let program := fun (g : String) (f : String) =>
    s!"{CATEGORY}fn after(g: {g}, f: {f}) -> Z2<> \{ finite::lookup::<BZ2::composition>(g, f) }\nfn main() -> Int \{ 0 }"
  let loops := "Hom<BZ2, Site::o, Site::o>"
  for (g, f, message) in #[
    ("Z2<>",
     "Z2<>",
     "argument 1 has type `app::Z2`, but the composition of `app::BZ2` takes `Hom<app::BZ2, x, y>`"),
    (loops,
     "Z2<>",
     "argument 2 has type `app::Z2`, but the composition of `app::BZ2` takes `Hom<app::BZ2, x, y>`"),
    (loops,
     "Hom<BZ2, Site::q, Site::q>",
     "the arrows of `app::BZ2` do not compose: argument 1 starts at `o`, but argument 2 ends at `q`")] do
    let source := program g f
    discard <| rejected source "BZ2::composition>(" "E_TYPE" message
  let table :=
      s!"{CATEGORY}fn at(g: Site<>) -> Site<> \{ finite::lookup::<source>(g) }\nfn main() -> Int \{ 0 }"
  discard <| rejected table "source>(g)" "E_TYPE"
      "argument 1 has type `app::Site`, but the table `app::source` takes `app::Z2`"
  accepted ((program loops loops).replace "-> Z2<> {" s!"-> {loops} \{")

@[test] def numerical_rejections_name_the_first_condition_that_fails : IO Unit := do
  let metric := fun (entries : String) =>
    s!"{REAL}resource fn main() -> Int \{
    space v = linear(Real, 2); basis bv = basis(v); involution s = canonical(v);
    metric g = diagonal(bv, s, [{entries}]);
    value \{ 0 }
}"
  for (entries, message) in #[
    ("1, 0", "entry 1 of the diagonal metric is zero; every entry must be nonzero"),
    ("1, 1, 1",
     "a diagonal metric needs one entry for each coordinate: the basis has dimension 2, but the list has length 3")] do
    discard <| rejected (metric entries) "metric g" "E_NUMERICAL_TYPE" message
  accepted (metric "1, 2")
  let other := ((metric "1, 2").replace "resource fn main" "indexed marker C;
indexed implementation Complex(C, linear_descriptor(Base, complex)) capabilities();
resource fn main").replace "involution s = canonical(v);" "space w = linear(Complex, 2); involution s = canonical(w);"
  discard <| rejected other "metric g" "E_NUMERICAL_TYPE"
      "the involution of a metric must have the scalar profile of the space of its basis"
  let space := s!"{REAL}resource fn takes_two(u: Space<Real, 2>) -> Unit \{ value \{ () } }
resource fn main() -> Int \{
    space v = linear(Real, 3);
    call takes_two(v) -> ();
    value \{ 0 }
}"
  discard <| rejected space "call takes_two" "E_NUMERICAL_TYPE"
      "numerical value is a space of dimension 3, but its contract requires dimension 2"
  accepted (space.replace "linear(Real, 3)" "linear(Real, 2)")
  -- (borrow of the output, mode, product, message)
  let gemm := fun (output : String) (product : String) =>
    s!"{REAL}resource fn main() -> Int \{
    space v = linear(Real, 1); basis bv = basis(v);
    space w = linear(Real, 2); basis bw = basis(w);
    allocate c: F64<RR>[2]; allocate d: F64<RR>[1]; allocate e: F64<RR>[1];
    borrow init = write(c, layout(0, 1, 2, 1, false)); fill(init, f64(1)); release(init);
    borrow start = write(e, layout(0, 1, 1, 1, false)); fill(start, f64(1)); release(start);
    borrow r = read(c, layout(0, 1, 1, 1, false)); map a = view(r, bv, bv);
    borrow k = read(c, layout(0, 1, 2, 1, false)); map wide = view(k, bw, bv);
    borrow o = {output}; map m = view(o, bv, bv);
    gemm({product}, NativeFast);
    release(o); release(k); release(r); drop(e); drop(d); drop(c);
    value \{ 0 }
}"
  let (write, both) :=
      ("write(d, layout(0, 1, 1, 1, false))", "read_write(e, layout(0, 1, 1, 1, false))")
  for (output, product, message) in #[
    (write,
     "a, a, m, accumulate",
     "GEMM with `accumulate` also reads its output, but the loan of the output is write-only; it needs `read_write`"),
    (both, "m, a, m, overwrite", "the output of GEMM shares memory with its left input"),
    (both, "a, m, m, overwrite", "the output of GEMM shares memory with its right input")] do
    discard <| rejected (gemm output product) "gemm(" "E_RESOURCE_GEMM" message
  accepted (gemm write "a, a, m, overwrite")
  accepted (gemm both "a, a, m, accumulate")
  -- The bases of the maps decide a wrong shape before the layouts do.
  let rendered ← expectCode (← do
        let s ← Scratch.empty "named causes"
        s.writePackage "app" (gemm write "a, wide, m, overwrite") ""
        s.checkManifest "app/Vastitas.toml") "E_NUMERICAL_TYPE"
  expect! !rendered.contains "disjoint", rendered

end Vastitas.Test.NamedCauses
