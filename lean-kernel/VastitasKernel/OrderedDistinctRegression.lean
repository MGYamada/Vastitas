import VastitasKernel.IndexedCore
import VastitasKernel.IndexedPrimitives
import VastitasKernel.RegressionSupport

/-! The sorted duplicate check of declaration IDs (#1037). The kernel evaluates
it: it accepts IDs that differ in any one field, rejects a repeated ID wherever
its copies stand, and agrees with `List.Nodup` on every short list. A
declaration environment rejects an ID repeated within or across its kinds. -/
namespace VastitasKernel.OrderedDistinctRegression
open Namespace

private def owner (source name version : String) (path : List String) (last : String) : Owner :=
  ⟨⟨⟨source, name, version⟩, path⟩, last⟩

private def base : Owner := owner "root" "app" "0.1.0" ["main"] "C"

/-- Each differs from `base` in exactly one field. -/
private def neighbours : List Owner := [
  owner "dep" "app" "0.1.0" ["main"] "C", owner "root" "lib" "0.1.0" ["main"] "C",
  owner "root" "app" "0.2.0" ["main"] "C", owner "root" "app" "0.1.0" ["main", "inner"] "C",
  owner "root" "app" "0.1.0" [] "C", owner "root" "app" "0.1.0" ["main"] "D"]

/-- `n` IDs in descending order of their names. -/
private def many (n : Nat) : List Owner :=
  (List.range n).map fun i => owner "root" "app" "0.1.0" ["main"] s!"C{n - i}"

example : distinctIds [] = true := by decide +kernel
example : distinctIds [base] = true := by decide +kernel
example : distinctIds (base :: neighbours) = true := by decide +kernel
example : distinctIds (neighbours.reverse ++ [base]) = true := by decide +kernel
example : distinctIds (many 200) = true := by decide +kernel
example : distinctIds [base, base] = false := by decide +kernel
example : distinctIds (base :: many 200 ++ [base]) = false := by decide +kernel
example : distinctIds (many 200 ++ [owner "root" "app" "0.1.0" ["main"] "C37"]) = false := by
  decide +kernel
example : distinctIds (neighbours ++ base :: neighbours.take 1) = false := by decide +kernel

/-- Every list of at most `k` IDs drawn from three. -/
private def lists : Nat → List (List Owner)
  | 0 => [[]]
  | k + 1 => [] :: (lists k).flatMap fun l => [base, neighbours[0]!, neighbours[5]!].map (· :: l)

example : (lists 4).all (fun l => distinctIds l == decide l.Nodup) = true := by decide +kernel

open Indexed

private def id (name : String) : DeclId := ⟨⟨⟨"/primitives", "primitives", "1"⟩, []⟩, name⟩
private def family (representation : FamilyRepresentation) : Declaration :=
  .family ⟨[.object (id "Container"), .object (id "Container")], [.sameBase 0 1], representation⟩
private def env : Environment := [
  ⟨id "K", .marker⟩,
  ⟨id "Grid", .implementation (id "K") .affineDescriptor [.origin, .dimension]⟩,
  ⟨id "Container", .classification [] [id "Grid"]⟩,
  ⟨id "Base", .global (id "Grid")⟩,
  ⟨id "Position", family .point⟩ ]
private def origin : PrimitiveBinding := .origin ⟨id "Grid", id "K"⟩ (id "Position") (id "Base")
private def declarations (primitives : List Core.NamedPrimitive) (indexed : Environment := env) :
    Core.Declarations :=
  { indexed, packages := [], primitives }
private def check := RegressionSupport.check "ordered distinct regression failed"

#eval check "distinct declarations" (Core.validDeclarations (declarations [⟨id "Origin", origin⟩]))
#eval check "a primitive cannot repeat an indexed ID"
  (!Core.validDeclarations (declarations [⟨id "Grid", origin⟩]))
#eval check "two primitives cannot share an ID"
  (!Core.validDeclarations (declarations [⟨id "Origin", origin⟩, ⟨id "Origin", origin⟩]))
#eval check "an indexed ID cannot repeat" (!validEnvironment (env ++ [⟨id "K", .marker⟩]))
#eval check "a repeated indexed ID fails the declarations"
  (!Core.validDeclarations (declarations [] (env ++ [⟨id "K", .marker⟩])))

end VastitasKernel.OrderedDistinctRegression
