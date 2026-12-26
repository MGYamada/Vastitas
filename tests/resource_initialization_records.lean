import tests.common

/-! The records that the checker keeps of the writes to one allocation. A
write beyond their limit is an error with the code of the limit, at the
write. A store that continues the run of cells of the last recorded write
extends that record, so that consecutive stores initialize a view of any
length and a cell that no path writes stays uninitialized. -/
namespace Vastitas.Test.ResourceInitializationRecords

open Lean (Json toJson)
open System (FilePath)

/-- `vastitas check` of a package whose root module is `source`. -/
def checked (source : String) : IO Output := do
  let scratch ← Scratch.empty "initialization records"
  discard <| scratch.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname = \"records\"\nversion = \"0.1.0\"\nroot = \"src/main.vast\"\n"
  discard <| scratch.write "src/main.vast" source
  (← manifestCommand "check" (scratch.path / "Vastitas.toml")).output

/-- The first line of the diagnostic of `source`, which the checker rejects. -/
def rejected (source : String) : IO String := do
  let output ← checked source
  expect! !output.success, s!"unexpected acceptance:\n{source}"
  let message ← utf8 output.stderr
  message.textLines[0]?.must

def accepted (source : String) : IO Unit := do
  success (← checked source)

/-- `main.vast:LINE:5`, the place of the first statement that contains `marker`. -/
def lineOf (source : String) (marker : String) : IO String := do
  let line := (← (source.textLines.findIdx? (·.contains marker)).must) + 1
  return s!"main.vast:{line}:5"

def store (cell : Nat) : String := s!"store(w, {cell}, 0, f64_bits(0));"

/-- A function that allocates `cells` cells, writes them through one loan with
`body` and then borrows `layout(offset, rows, 1, rows, false)` for reading. -/
def program (cells : Nat) (body : Array String) (read : Option (Nat × Nat)) : String := Id.run do
  let mut lines :=
      #[
        "resource fn main() -> Int {",
        "    let c: Bool = value { true };",
        s!"    allocate d: F64<RR>[{cells}];",
        s!"    borrow w = write(d, layout(0, {cells}, 1, {cells}, false));"]
  lines := lines ++ body.map (fun line => s!"    {line}")
  lines := lines.push "    release(w);"
  if let some (offset, rows) := read then
    lines := lines.push s!"    borrow r = read(d, layout({8 * offset}, {rows}, 1, {rows}, false));"
    lines := lines.push "    release(r);"
  lines := lines ++ #["    drop(d);", "    value { 0 }", "}"].map id
  return lines.joined "\n" ++ "\n"

def stores (cells : Array Nat) : Array String := cells.map store

def branch (yes : Array Nat) (no : Array Nat) : String :=
  s!"if c \{ {(stores yes).joined " "} } else \{ {(stores no).joined " "} }"

/-- The program of the issue on the cells `spacing * index`: two stores, then
`joins` `if` statements whose arms each store two cells, the second of them
the same in both arms, then `finals` stores. -/
partial def joins (spacing : Nat) (joins : Nat) (finals : Nat) : String := Id.run do
  let cell := fun (index : Nat) => spacing * index
  let mut body := stores #[cell 0, cell 1]
  for k in [0:joins] do
    body :=
        body.push
            (branch #[cell (3 * k + 2), cell (3 * k + 3)] #[cell (3 * k + 3), cell (3 * k + 4)])
  body := body ++ stores ((Array.range finals).map (fun k => cell (3 * joins + 2 + k)))
  return program 80 body none

@[test] def a_write_beyond_the_initialization_records_reports_the_limit : IO Unit := do
  -- With every index doubled no two cells are adjacent and no record merges.
  -- Each join keeps the records of both arms: nine joins leave 4091 nodes,
  -- and five further writes reach the 4096 of the limit.
  accepted (joins 2 9 5)
  let sixth := joins 2 9 6
  let message ← rejected sixth
  expect! message.endsWith
        s!"{(← lineOf sixth
            (store (2 * 34)))}: E_RESOURCE_LIMIT: write initialization metadata budget exceeded: \
             the record of the writes to one allocation holds at most 4096 nodes",
    message
  -- A tenth join is beyond the limit at the join.
  let tenth := joins 2 10 0
  let message ← rejected tenth
  expect! message.endsWith
        s!"{(← lineOf tenth
            (store
                (2 *
                    29)))}: E_RESOURCE_LIMIT: branch join initialization metadata budget exceeded",
    message
  -- The program of the issue stores consecutive cells: its records merge, and
  -- each join after the first leaves the one cell that its arms share.
  accepted (joins 1 9 6)
  accepted (joins 1 20 6)

@[test] def consecutive_single_stores_initialize_a_view_of_any_length : IO Unit := do
  for count in #[255, 256, 1024] do
    accepted (program count (stores (Array.range count)) (some (0, count)))
    accepted (program count (stores (Array.range count).reverse) (some (0, count)))
  -- The expansion of calls admits at most 2040 stores beside the other
  -- statements of this function.
  accepted (program 2040 (stores (Array.range 2040)) (some (0, 2040)))

@[test] def a_cell_that_no_store_writes_stays_uninitialized : IO Unit := do
  for count in #[8, 256, 1024] do
    let missing := count / 2 - 1
    let source :=
        program count (stores ((Array.range count).filter (fun cell => cell != missing)))
            (some (0, count))
    let message ← rejected source
    expect! message.endsWith
          s!"{(← lineOf source
              "borrow r =")}: E_RESOURCE_INIT: requested read region is not initialized at logical row \
                 {missing}, column 0 of the view (physical row {missing}, column 0; \
                 allocation bytes [{8 * missing}, {8 * missing + 8}))",
      message
    -- The cells on either side of the gap are readable.
    let before := stores ((Array.range count).filter (fun cell => cell != missing))
    accepted (program count before (some (0, missing)))
    accepted (program count before (some (missing + 1, count - missing - 1)))

@[test] def stores_in_the_arms_of_an_if_initialize_the_cells_of_both_arms : IO Unit := do
  -- Arms that store the same cells, in either order, initialize them.
  accepted (program 256 #[branch (Array.range 256) (Array.range 256)] (some (0, 256)))
  accepted (program 256 #[branch (Array.range 256) (Array.range 256).reverse] (some (0, 256)))
  -- An arm that continues the stores before the `if` initializes nothing for
  -- the other arm: the cells that both arms write are readable, the others not.
  let mut body := stores (Array.range 100)
  body := body.push (branch (Array.range' 100 156) #[])
  let extended := program 256 body (some (0, 256))
  expect! (← rejected extended).endsWith
        "requested read region is not initialized at logical row 100, column 0 of the \
             view (physical row 100, column 0; allocation bytes [800, 808))",
    extended
  accepted (program 256 body (some (0, 100)))
  -- Arms that store complementary halves initialize no cell of the view.
  let halves := program 256 #[branch (Array.range 128) (Array.range' 128 128)] (some (0, 256))
  expect! (← rejected halves).endsWith
        "requested read region is not initialized at logical row 0, column 0 of the \
             view (physical row 0, column 0; allocation bytes [0, 8))",
    halves
  -- Overlapping arms leave the cells that they share.
  let shared := #[branch (Array.range 200) (Array.range' 50 206)]
  accepted (program 256 shared (some (50, 150)))
  let message ← rejected (program 256 shared (some (49, 151)))
  expect! message.endsWith "at logical row 0, column 0 of the view (physical row 0, column 0; \
             allocation bytes [392, 400))", message

end Vastitas.Test.ResourceInitializationRecords
