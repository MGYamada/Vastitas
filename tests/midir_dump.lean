import tests.common

/-! Bounded, versioned MidIR dumps (#750). The kernel action `midir-dump`
checks a request exactly as `llvm-check` does and returns a canonical dump
of both MidIR phases of the module behind the preview output. Each dump
reads back in the kernel as the same module, validated again. A dump has no
acceptance authority: the action accepts exactly the programs that
`llvm-check` accepts. -/
namespace Vastitas.Test.MidirDump

open Lean (Json toJson)
open System (FilePath)

def TRIPLE : String := "aarch64-apple-darwin"

def LAYOUT : String := "e-m:o-i64:64-n32:64-S128"

def MAX_BYTES : Nat := 64 * 1024 * 1024

def MAX_DEPTH : Nat := 512

/-- A fixed corpus of packages accepted by the LLVM preview, with the nominal
numerical operations that their storage effects must keep. -/
def PACKAGES : Array (String × (Array String)) :=
  #[
    ("core/dependency/answers", #[]),
    ("finite-category", #[]),
    ("finite-functor", #[]),
    ("finite-kleisli", #[]),
    ("finite-monad", #[]),
    ("finite-natural-transformation", #[]),
    ("geometry/smooth-differential", #[]),
    ("float-identity", #["run"]),
    ("float-complex-identity", #["run"]),
    ("storage/payloads", #[]),
    ("storage/failed-expect", #[]),
    ("numerical/numerical", #["product"]),
    ("numerical/numerical-declarations", #[]),
    ("numerical/gemm-coefficients", #["product"]),
    ("numerical/generative-owned-map", #[]),
    ("numerical/linear-transforms", #["product"]),
    ("numerical/vector-cells", #[]),
    ("numerical/vector-evaluation", #["evaluation"]),
    ("numerical/tensor-packing", #["contraction"]),
    ("numerical/cached-tensor-packing", #["cached"]),
    ("numerical/contraction-tree", #["tree"]),
    ("numerical/finite_network", #["network"]),
    ("numerical/diagonal-metrics", #["adjoint", "pairing"])]

/-- Single-file programs for the pure emitters: a table lookup library, an
assembled Bool entry, a literal entry and a boxed integer program. -/
def SOURCES : Array String := #["pub indexed finite A { x; y; }
indexed table swap(A) -> A { (y) => x; (x) => y; }
pub fn pick(a: A<>) -> A<> { finite::lookup::<swap>(a) }", "fn keep(x: Bool) -> Bool { false }
contribution prefer : keep {
    fn keep(x: Bool) requires (HasEq) -> Bool { x }
}
assemble keep { apply prefer; }
fn main() -> Int { if keep(false) { 314 } else { 9 } }", "fn main() -> Int { 42 }", "fn twice(x: Int) -> Int { x + x }
fn main() -> Int { twice(21) - 0 }"]

partial def action (wire : Json) (action : String) : IO Json := do
  kernelWithArgs wire #[action, TRIPLE, LAYOUT]

def packageWire (package : String) : IO Json := do
  let manifest := (← root) / s!"examples/packages/{package}/Vastitas.toml"
  capturedWire (← manifestCommand "check" manifest) currentProtocol

/-- The deepest nesting of arrays and objects in a JSON text, outside strings. -/
partial def depth (text : String) : Nat := Id.run do
  let mut (depth, deepest, string, escaped) := (0, 0, false, false)
  for byte in text.toUTF8.data do
    if string then
      match (escaped, byte) with
      | (true, _) => escaped := false
      | (false, 92) => escaped := true
      | (false, 34) => string := false
      | _ => pure ()
    else
      match byte with
      | 34 => string := true
      | 91 | 123 =>
        depth := depth + 1
        deepest := max deepest depth
      | 93 | 125 => depth := depth - 1
      | _ => pure ()
  return deepest

/-- The constructor name of a derived JSON value: a nullary constructor is a
string, any other an object with one key. -/
def constructor (value : Json) : IO String := do
  match value with
  | .str name => return name
  | .obj fields =>
    let #[name] := fields.keysArray | throw <| IO.userError s!"not a constructor: {value.compress}"
    return name
  | other => throw <| IO.userError s!"not a constructor: {other.compress}"

/-- The operations, terminators and nominal storage operations of a module. -/
structure Shape where
  ops : Std.TreeSet String
  terms : Std.TreeSet String
  meanings : Std.TreeSet String

partial def shape (module : Json) : IO Shape := do
  let mut shape := { ops := {}, terms := {}, meanings := {} : Shape }
  for function in ← module["functions"].items do
    for block in ← function["blocks"].items do
      shape := { shape with terms := shape.terms.insert (← constructor block["term"]) }
      for op in ← block["ops"].items do
        let code := op["code"]
        shape := { shape with ops := shape.ops.insert (← constructor code) }
        if let some meaning := (code.get? "storage").map (·["meaning"]) then
          if !meaning.isNull then
            shape := { shape with meanings := shape.meanings.insert (← constructor meaning) }
  return shape

private def printer := "import json, sys
text = json.dumps(json.load(sys.stdin.buffer), sort_keys=True, separators=(',', ':'), ensure_ascii=False)
sys.stdout.buffer.write(text.encode())"

/-- Both dumps of an accepted program: canonical, versioned, bounded, of the
right phase, deterministic, and carrying the same module identity. -/
def dumps (wire : Json) (label : String) : IO (Shape × Shape) := do
  let checked ← action wire "llvm-check"
  expect! checked["ok"] == true, s!"{label}: {checked.compress}"
  let response ← action wire "midir-dump"
  expect! response["ok"] == true, s!"{label}: {response.compress}"
  expect! (← action wire "midir-dump")["midir"] == response["midir"], s!"{label}: deterministic"
  let mut modules := #[]
  for phase in #["optimization", "execution"] do
    let text ← response["midir"][phase].text
    expect! text.utf8ByteSize <= MAX_BYTES && depth text <= MAX_DEPTH, s!"{label}: {phase} bounds"
    let document ← parseJson text
    -- The canonical print has no whitespace and sorted keys. Python prints it
    -- again, since the kernel shares the printer of this test.
    let printed ← (Command.new "python3").args #["-c", printer] |>.stdin text.toUTF8 |>.output
    success printed
    expect! printed.stdout == text.toUTF8, s!"{label}: {phase} canonical"
    expect! document["format"] == "vastitas-midir", label
    expect! document["version"] == 2, label
    expect! document["phase"] == phase, label
    modules := modules.push document["module"]
  let (optimization, execution) := ((← modules[0]?.must), (← modules[1]?.must))
  for field in #["revision", "env", "entry", "primitives"] do
    expect! (← optimization[field]?.must) == (← execution[field]?.must), s!"{label}: {field}"
  expect! !(← optimization["functions"].items).isEmpty, label
  return ((← shape optimization), (← shape execution))

@[test] def preview_programs_dump_both_midir_phases_and_read_back : IO Unit := do
  expect! (PACKAGES.size, SOURCES.size) == (23, 4)
  for (package, meanings) in PACKAGES do
    let (optimization, execution) ← dumps (← packageWire package) package
    -- The effects of a storage program become invokes.
    let storage := optimization.ops.contains "storage"
    expect! execution.terms.contains "invoke" == storage, package
    -- Finite tags and lookups become ordinals in the execution phase.
    for (tag, ordinal) in #[("finiteTag", "finiteOrdinal"), ("lookupTag", "lookupOrdinal")] do
      expect! optimization.ops.contains tag == execution.ops.contains ordinal, package
    -- Each phase holds only its own operations and terminators.
    for name in #["finiteOrdinal", "lookupOrdinal"] do
      expect! !optimization.ops.contains name, s!"{package}: {name}"
    for name in #["finiteTag", "lookupTag", "storage"] do
      expect! !execution.ops.contains name, s!"{package}: {name}"
    for name in #["invoke", "fail"] do
      expect! !optimization.terms.contains name, s!"{package}: {name}"
    -- Each phase keeps the generated reverse functions of a pullback.
    let reverse := package == "geometry/smooth-differential"
    expect! optimization.ops.contains "pullback" == reverse, package
    expect! execution.ops.contains "pullback" == reverse, package
    let expected := Std.TreeSet.ofArray (meanings.map (fun m => m))
    expect! optimization.meanings == expected, package
  for source in SOURCES do
    let s ← Scratch.empty "midir dump"
    s.writePackage "app" source ""
    let (optimization, execution) ← dumps (← s.captured "app/Vastitas.toml" currentProtocol) source
    expect! optimization.meanings.isEmpty && !execution.terms.contains "invoke", source

@[test] def a_dump_accepts_exactly_what_the_llvm_preview_accepts : IO Unit := do
  -- A program beyond a limit of the preview has no dump, with the preview's
  -- diagnostic.
  let wire ← request beyondTheBlockSlots "main.vast"
  let checked ← action wire "llvm-check"
  let dumped ← action wire "midir-dump"
  expect! checked["ok"] == false
  expect! checked["diagnostics"][0]["code"] == "E_LIMIT"
  expect! dumped["ok"] == false
  expect! dumped["diagnostics"] == checked["diagnostics"]
  expect! (dumped.get? "midir").isNone
  -- A dump is not a request: the kernel reads only the protocol-10 wire.
  let wire ← packageWire "numerical/diagonal-metrics"
  let text ← (← action wire "midir-dump")["midir"]["optimization"].text
  let dump ← parseJson text
  let rejected ← action dump "midir-dump"
  expect! rejected["ok"] == false
  expect! rejected["diagnostics"][0]["code"] == "E_PROTOCOL"

end Vastitas.Test.MidirDump
