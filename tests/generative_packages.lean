import tests.common

namespace Vastitas.Test.GenerativePackages

open Lean (Json toJson)
open System (FilePath)

def REAL : IO String := read "examples/packages/numerical/generative-owned-map/src/real/mod.vast"

def COMPLEX : IO String :=
  read "examples/packages/numerical/generative-owned-map/src/complex/mod.vast"

def fixture (real : String) (complex : String) : IO Scratch := do
  examplePackage "generative owned maps" "examples/packages/numerical/generative-owned-map"
      #[("src/real/mod.vast", real), ("src/complex/mod.vast", complex)]

def command (s : Scratch) (mode : String) : IO Command := do
  s.command mode "Vastitas.toml"

def capture (s : Scratch) : IO Json := do
  s.captured "Vastitas.toml" currentProtocol

def functions (raw : Place) : IO Place := do
  return (← (← (← raw["packages"][0]["modules"].items).findM?
          (fun m => do return (← m["path"].get) == json% ["real"])).must)["resource_functions"]

def function (raw : Place) (name : String) : IO Place := do
  (← (← (← functions raw).items).findM?
      (fun f => do return (← f["name"].get) == Json.str name)).must

def reject (real : String) (expected : String) : IO Unit := do
  let s ← fixture real (← COMPLEX)
  let output ← (← command s "check").output
  expect! !output.success, "invalid package accepted"
  discard <| expectCode output expected

@[test] def owned_packages_preserve_public_contracts_and_reject_forged_wire : IO Unit := do
  let s ← fixture (← REAL) (← COMPLEX)
  success (← (← command s "check").output)
  let raw ← capture s
  let source ← lowered raw
  expect! source.count "vq_storage_allocate" == 2
  expect! source.count "vq_storage_copy" == 0
  expect! !source.links "gemm"
  let forged ← Place.of raw
  (← function forged "create")["results"][0]["type"]["dimension"].set (json% 2)
  discard <| assertRejected (← forged.get) "E_NUMERICAL_TYPE"
  let forged ← Place.of raw
  (← function forged "create")["results"][0]["type"]["source"].set (json% "bw")
  discard <| assertRejected (← forged.get) "E_RESOURCE_NAME"
  let forged ← Place.of raw
  (← function forged "create")["results"][0]["type"]["checked"].set (json% true)
  discard <| assertRejected (← forged.get) "E_PROTOCOL"
  let forged ← Place.of raw
  (← function forged "relay")["parameters"][2]["dimension"].set (json% 4)
  discard <| assertRejected (← forged.get) "E_NUMERICAL_TYPE"
  let forged ← Place.of raw
  (← function forged "relay")["body"][0]["operation"]["space"].set (json% "u")
  discard <| assertRejected (← forged.get) "E_DUPLICATE"
  let forged ← Place.of raw
  (← function forged "relay")["body"][0]["operation"]["allocation"].set (json% 0)
  discard <| assertRejected (← forged.get) "E_PROTOCOL"

@[test] def owned_packages_enforce_affine_scope_and_actual_nominal_arguments : IO Unit := do
  for (before, after, code) in #[
    ("move updated -> moved;",
     "borrow illicit = read(updated, layout(8, 3, 2, 4, false)); move updated -> moved;",
     "E_NUMERICAL_PACKAGE"),
    ("move updated -> moved;",
     "map illicit = owned(updated, layout(8, 3, 2, 4, false), bu, bu); move updated -> moved;",
     "E_NUMERICAL_PACKAGE"),
    ("unpack moved as (w, bw, result);",
     "unpack moved as (w, bw, result); unpack moved as (w2, bw2, result2);",
     "E_NUMERICAL_PACKAGE"),
    ("move updated -> moved;", "move updated -> moved; drop(updated);", "E_RESOURCE_MOVE"),
    ("fill(initialize, f64_bits(4611686018427387904));", "", "E_RESOURCE_INIT"),
    ("release(initialize);", "", "E_RESOURCE_LOAN"),
    ("map boxed = pack(result);",
     "borrow outstanding = read(result); map boxed = pack(result);",
     "E_RESOURCE_LOAN"),
    ("call relay(u, bu, created)",
     "basis wrong = basis(u); call relay(u, wrong, created)",
     "E_NUMERICAL_TYPE"),
    ("returns (boxed: OwnedMapTo<bu, 3>)",
     "returns (boxed: Owned<F64<RR>, 10> initialized [layout(8, 3, 2, 4, false)])",
     "E_NUMERICAL_PACKAGE"),
    ("returns (boxed: OwnedMapTo<bu, 3>)", "returns (result: OwnedMap<bu, bw>)", "E_RESOURCE_NAME"),
    ("unpack moved as (w, bw, result);",
     "if true { unpack moved as (w, bw, result); drop(result); } else { drop(moved); }",
     "E_RESOURCE_NAME"),
    ("call inspect(u, bu, w, bw, result)",
     "call create(u, bu) -> (other); unpack other as (w2, bw2, result2); call inspect(u, bu, w, bw, result2)",
     "E_NUMERICAL_TYPE"),
    ("call inspect(u, bu, w, bw, result)",
     "map repacked = pack(result); unpack repacked as (w2, bw2, result2); call inspect(u, bu, w, bw, result2)",
     "E_NUMERICAL_TYPE")] do
    expect! (← REAL).contains before
    reject ((← REAL).replace before after) code
  -- Opaque storage cannot be erased by a helper contract, including unused bodies.
  let erased :=
      s!"{(← REAL).replace "move updated -> moved;"
          "call erase(updated) -> (); move updated -> moved;"}\nresource fn erase(input: Owned<F64<RR>, 10>) -> Unit \{ drop(input); value \{ () } }"
  reject erased "E_NUMERICAL_PACKAGE"
  -- A hidden derived target requires a richer closed provenance contract.
  let derived :=
      (← REAL).replace "space w = linear(super::profiles::RealSmooth, 3);\n    basis bw = basis(w);"
          "space p = linear(super::profiles::RealSmooth, 3); basis bp = basis(p); space w = dual(p); basis bw = derived(bp, w);"
  reject derived "E_NUMERICAL_PACKAGE"
  let unused :=
      s!"{(← REAL)}\nresource fn unused(u: Space<super::profiles::RealSmooth, 2>, bu: Basis<u>, input: OwnedMapTo<bu, 3>) -> Unit \{ borrow illicit = read(input, layout(8, 3, 2, 4, false)); release(illicit); drop(input); value \{ () } }"
  reject unused "E_NUMERICAL_PACKAGE"

@[test] def owned_packages_build_and_execute_without_openblas : IO Unit := do
  for variant in [0:3] do
    let transform := fun (source : String) (width : Nat) => match variant with
      | 1 => (source.replace s!"layout({width}, 3, 2, 4, false)" s!"layout({width}, 2, 3, 4, true)").replace "[10]" "[12]"
      | 2 => (((((source.replace
                                "<bu, 3>" "<bu, 0>").replace ", 3>" ", 0>").replace ", 3);" ", 0);").replace s!"layout({width}, 3, 2, 4, false)" s!"layout({width}, 0, 2, 4, false)").textLines.filter (fun line => !line.trimmed.startsWith "expect(")).joined "\n"
      | _ => source
    let s ← fixture (transform (← REAL) 8) (transform (← COMPLEX) 16)
    success (← (← command s "build").args #["-o", "program"] |>.output)
    let output ← (Command.new (s.path / "program")).output
    -- The example's entry point returns 0 (#836).
    expect! (← ran output) == exits 0

end Vastitas.Test.GenerativePackages
