import tests.common

/-! The work budget of the identities of a polynomial frame (Stage 4, #759; a
finding of the Stage 4 review). The kernel charges each product of two
entries of `P·Q` and `Q·P` for the steps of the product before it computes
it (`FrameDeclarations.productWork`), so the budget `algebraWork` bounds the
time of the products. The frames here are on `Affine(16)` and within every
other limit; their entries are the 455-term polynomial
`(1 + x0 + … + x11)^3`. When a product of a 455-term polynomial and a
constant was charged 456 units, the first frame was accepted after 14
seconds, and the two frames of
`the_products_of_a_dense_polynomial_frame_end_on_work` took 26 and 74
seconds, on a developer machine. -/
namespace Vastitas.Test.FrameLimits

open Lean (Json toJson)
open System (FilePath)

/-- The dimension of the object of the frames. -/
def N : Nat := 16

/-- The time that one check may take. With the old charge the checks took 14
to 74 seconds on a developer machine, with this one at most 3. -/
def BOUND : Nat := 30000

/-- The message of a frame beyond the work budget. -/
def WORK : String :=
  "E_LIMIT: checking the declared inverse of the frame `frame_limits::b` on `frame_limits::C`: algebraic work limit exceeded"

/-- `(1 + x0 + … + x11)^3`. -/
def cube : String :=
  let sum := (Array.range 12).map (fun i => s!"x{i}")
  s!"(1 + {sum.joined " + "})^3"

/-- `columns(…)` of the `N × N` matrix with `entry(i, j)` in row `i` and
column `j`. -/
partial def columns (entry : Nat → Nat → IO String) : IO String := do
  let columns ← (Array.range N).mapM (fun j => do
        let column ← (Array.range N).mapM (fun i => entry i j)
        return s!"({column.joined ", "})")
  return s!"columns({columns.joined ", "})"

/-- The unipotent frame `P = I + Σ A·E_ij` with its inverse `Q = I − Σ A·E_ij`,
for `(i, j)` in `places`, all in the upper right block, so that `A` meets
`A` in no product. -/
def unipotent (places : Array (Nat × Nat)) : IO (String × String) := do
  expect! places.all (fun (i, j) => i < N / 2 && j >= N / 2)
  let a := cube
  let entry := fun (sign : String) (i : Nat) (j : Nat) =>
    if i == j then "1" else if places.contains (i, j) then s!"{sign}{a}" else "0"
  return ((← columns (fun i j => do return entry "" i j)),
       (← columns (fun i j => do return entry "-1 * " i j)))

/-- The first `count` places of the upper right block, row by row. -/
def block (count : Nat) : Array (Nat × Nat) :=
  ((Array.range (N / 2)).flatMap
          (fun i => (Array.range' (N / 2) (N - N / 2)).map (fun j => (i, j)))).take count

/-- Checks the package with the frame `b: Frame<C> = P inverse = Q` and returns
the output. The check must end within `BOUND`. -/
def check (frame : String × String) : IO Output := do
  let (matrix, inverse) := frame
  prepareStdlibPackage
  let s ← Scratch.empty "frame limits"
  discard <| s.write "Vastitas.toml"
      s!"[package]\nedition = \"2026\"\nname = \"frame_limits\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n\n[dependencies]\nstd = \{ path = {((← root) / "stdlib").toString.quote} }\n"
  let coordinates := (Array.range N).map (fun i => s!"x{i}")
  discard <| s.write "main.vast"
      s!"use std::geometry::smooth::affine::SmoothR;\nuse std::geometry::frame::Frame;\n\
             indexed affine C(SmoothR) = Affine({N})[{coordinates.joined ", "}];\n\
             indexed frame b: Frame<C> = {matrix} inverse = {inverse};\n\
             fn main() -> Int \{ 42 }\n"
  let started ← IO.monoMsNow
  let output ← s.checkManifest "Vastitas.toml"
  expect! ((← IO.monoMsNow) - started) < BOUND,
    s!"the check took {repr ((← IO.monoMsNow) - started)}"
  return output

/-- A unipotent frame with a few large entries is within the budget. With all
64 entries of its upper right block, each of its 128 products of `A` and
the constant 1 is charged 207,936 units, and the frame is beyond the
budget of 8,000,000 units, before the kernel computes most of them. The
old charge accepted it after 14 seconds. -/
@[test] def a_unipotent_frame_is_charged_for_the_products_of_its_large_entries : IO Unit := do
  success (← check (← unipotent (block 8)))
  let error ← expectCode (← check (← unipotent (block 64))) "E_LIMIT"
  expect! error.contains WORK, error
  expect! error.textLines.size == 1, error

/-- Every entry of `P` is `A` and every entry of `Q` is 1, so `P·Q` has 4096
products of `A` and 1. The old charge let `(1 + x0 + … + x9)^3` reach the
comparison (`E_FRAME` after 26 seconds) and stopped the frame of `A` on
work after 74 seconds. The products are now charged beyond the budget
after a few dozen of them. -/
@[test] def the_products_of_a_dense_polynomial_frame_end_on_work : IO Unit := do
  for variables in #[10, 12] do
    let sum := (Array.range variables).map (fun i => s!"x{i}")
    let a := s!"(1 + {sum.joined " + "})^3"
    let error ← expectCode
        (← check ((← columns (fun _ _ => do return a)), (← columns (fun _ _ => do return "1"))))
        "E_LIMIT"
    expect! error.contains WORK, s!"{variables}: {error}"

end Vastitas.Test.FrameLimits
