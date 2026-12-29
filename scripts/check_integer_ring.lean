import VastitasKernel.ResourceProtocol
import VastitasKernel.IndexedSemantics
import Lean.Elab.Term

/-! The stdlib regression captures the request for the integer-ring package.
The public checker specializes the shared ring equations to ZZ. As in
VastitasPromotion.IndexedFixture, the frontend and the reflection through
Repr are trusted. The theorems concern the indexed evaluator on the reflected
module. Native code has a separate executable regression. -/
namespace Vastitas.Test.IntegerRing
open VastitasKernel VastitasKernel.Indexed.Core VastitasKernel.Indexed.Core.Semantics

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def readModule : IO Module := do
  let some path ← IO.getEnv "VASTITAS_ZZ_REQUEST" | throw <| IO.userError "missing integer-ring request"
  let .ok json := Lean.Json.parse (← IO.FS.readFile path) | throw <| IO.userError "invalid request"
  let .ok a := ResourceSource.Wire.check json false | throw <| IO.userError "checker rejected integer-ring"
  return a.checked.pureProgram.executable.core.module

open Lean Elab Term in
elab "zz_checked%" : term => do
  -- Quote the Span field named end and avoid layout inside nested records.
  let printed := ((reprStr (← readModule)).replace " end :=" " «end» :=").replace "\n" " "
  let stx ← match Lean.Parser.runParserCategory (← getEnv) `term printed with
    | .ok stx => pure stx
    | .error err => throwError "cannot parse Core {err}"
  elabTerm stx (some (mkConst ``VastitasKernel.Indexed.Core.Module))

def checked : Module := zz_checked%

#eval show IO Unit from do
  unless reprStr checked == reprStr (← readModule) && (Typing.checkModule checked false).isOk do
    throw <| IO.userError "the reflected module differs or is ill typed"

def run (name : String) (args : List Int) (fuel : Nat) : Option Value := do
  let f ← checked.functions.find? fun f =>
    f.definition.scope.package.name == "vastitas_algebra" &&
    f.definition.scope.path == ["ring", "ZZ"] && f.definition.name == name
  let activation ← bindArguments f.parameters (args.map Value.integer)
  eval checked fuel activation f.body

theorem zero (k : Nat) : run "zero" [] (k + 2) = some (.integer 0) := rfl
theorem one (k : Nat) : run "one" [] (k + 2) = some (.integer 1) := rfl
theorem neg (x : Int) (k : Nat) : run "neg" [x] (k + 3) = some (.integer (-x)) := rfl
theorem add (x y : Int) (k : Nat) : run "add" [x, y] (k + 3) = some (.integer (x + y)) := rfl
theorem mul (x y : Int) (k : Nat) : run "mul" [x, y] (k + 3) = some (.integer (x * y)) := rfl

-- Additive commutativity need not be a separate runtime check.
theorem add_comm (x y : Int) (k : Nat) :
    run "add" [x, y] (k + 3) = run "add" [y, x] (k + 3) := by
  rw [add, add, Int.add_comm x y]

def laws (x y z : Int) : Bool :=
  ((0 + x == x) && (x + 0 == x) && (-x + x == 0) && (x + -x == 0) &&
    (1 * x == x) && (x * 1 == x)) &&
  (((x + y) + z == x + (y + z)) && ((x * y) * z == x * (y * z)) &&
    (x * (y + z) == x * y + x * z) && ((x + y) * z == x * z + y * z))

-- The bound is on evaluator depth only. All three integers are unrestricted.
theorem evalRing (x y z : Int) (k : Nat) :
    run "Ring" [x, y, z] (k + 32) = some (.boolean (laws x y z)) := rfl

theorem evalCommRing (x y z : Int) (k : Nat) :
    run "CommRing" [x, y, z] (k + 32) = some (.boolean (laws x y z && (x * y == y * x))) := rfl

theorem laws_hold (x y z : Int) : laws x y z = true := by
  simp [laws, Int.add_left_neg, Int.add_right_neg, Int.add_assoc, Int.mul_assoc, Int.mul_add, Int.add_mul]

theorem ZZ_Ring (x y z : Int) (k : Nat) :
    run "Ring" [x, y, z] (k + 32) = some (.boolean true) := by
  rw [evalRing, laws_hold]

theorem ZZ_CommRing (x y z : Int) (k : Nat) :
    run "CommRing" [x, y, z] (k + 32) = some (.boolean true) := by
  rw [evalCommRing, laws_hold, Int.mul_comm x y]
  simp

#print axioms add_comm
#print axioms ZZ_Ring
#print axioms ZZ_CommRing
end Vastitas.Test.IntegerRing
