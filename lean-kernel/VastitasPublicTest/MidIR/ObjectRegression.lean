import VastitasKernel.IndexedPackageSemanticRegression
import VastitasKernel.MidIR.Dump
import VastitasKernel.MidIR.Evaluation
import VastitasKernel.MidIR.PackageLink
import VastitasKernel.MidIR.StraightLine
import VastitasKernel.RegressionSupport

set_option autoImplicit false

/-! Objects and packages in MidIR (#1018).

Each accepted Core module here lowers to one checked MidIR module. Both phases
give the value of the Core evaluator, and the dump reads the module back. The
other cases change the checked module: a second value under one brand, a field
of another package, a brand that a loop repeats, a local object in the result
type and a changed substitution fail validation. These are executable
regressions, not proofs. -/
namespace VastitasPublicTest.MidIR.ObjectRegression

open VastitasKernel VastitasKernel.Indexed VastitasKernel.MidIR

private def check := RegressionSupport.check "MidIR object regression failed"

private def id (name : String) : DeclId := ⟨⟨⟨"/core", "core", "1"⟩, []⟩, name⟩
private def concrete : ObjectType := ⟨id "Grid", id "K"⟩
private def abstractObject : ObjectType := ⟨id "Container", id "K"⟩
private def packed : Application := ⟨id "Pointed", [.domain (id "Container"), .marker (id "K")]⟩
private def object (type : ObjectType) (brand : Nat) : Core.Result := ⟨.object type, some (.local type brand)⟩
private def construct (brand size : Nat) : Core.Term :=
  .primitive (id "construct") [.natural size] (object concrete brand)
private def dimension (value : Core.Term) : Core.Term :=
  .natToInt (.primitive (id "dimension") [value] ⟨.pure .nat, none⟩)
private def integer : Core.Result := ⟨.pure .int, none⟩

private def main (index : Nat) (body : Core.Term) : Core.Function :=
  ⟨index, id "main", [], .pure .int, body, {}⟩

private def moduleOf (functions : List Core.Function) : Core.Module :=
  { Core.Regression.packageFixture with functions, main := some (functions.length - 1) }

/-- A fixture whose one function is the entry, at the symbol 0. -/
private def entryOnly (m : Core.Module) : Core.Module :=
  { m with functions := m.functions.map ({ · with id := 0 }), main := some 0 }

/-- The function takes any `Container`; its callers give a `Grid`. -/
private def measure : Core.Function :=
  ⟨0, id "measure", [⟨5, object abstractObject 5⟩], .pure .int,
    .scope (dimension (.variable 5 (object abstractObject 5))), {}⟩
private def calls : Core.Module := moduleOf [measure, main 1
  (.letE 20 (construct 1 41) (.binary .add
    (.call 0 [.variable 20 (object concrete 1)] [(.local abstractObject 5, .local concrete 1)] integer)
    (.integer 1) integer))]

/-- Two functions that return an object. The result of a call has a brand of its own. -/
private def build : Core.Function :=
  ⟨0, id "build", [⟨5, ⟨.pure .nat, none⟩⟩], .object abstractObject,
    .ascribe (.object abstractObject) (.primitive (id "construct") [.variable 5 ⟨.pure .nat, none⟩] (object concrete 6)), {}⟩
private def returned : Core.Module := moduleOf [build, main 1
  (.letE 20 (.call 0 [.natural 3] [] (object abstractObject 20))
    (.letE 21 (.call 0 [.natural 5] [] (object abstractObject 21))
      (.binary .sub (dimension (.variable 20 (object abstractObject 20)))
        (dimension (.variable 21 (object abstractObject 21))) integer)))]

/-- The arms give two objects, so the join has a third brand. -/
private def joined (take : Bool) : Core.Module := moduleOf [main 0
  (.letE 20 (construct 1 7) (.letE 21 (construct 2 9)
    (.letE 22 (.branch (.boolean take) (.variable 20 (object concrete 1)) (.variable 21 (object concrete 2))
        (object concrete 30))
      (dimension (.variable 22 (object concrete 30))))))]

/-- The arms name one object, and the join keeps its brand. -/
private def kept : Core.Module := moduleOf [main 0
  (.letE 20 (construct 1 7)
    (.letE 22 (.branch (.boolean true) (.variable 20 (object concrete 1)) (.scope (.variable 20 (object concrete 1)))
        (object concrete 1))
      (dimension (.variable 22 (object concrete 1)))))]

private def lower (m : Core.Module) : Option (MidIR.Module .optimization) := do
  let fs := m.functions.toArray
  let links : Links := {
    call := fun i => do CallTarget.ofCore (← fs[i]?) ⟨i, []⟩
    package := m.declarations.package? }
  let mut functions := #[]
  for f in fs do
    functions := functions.push (← lowerLinkedFunction m.declarations.indexed ⟨f.id, []⟩ f links)
  return .mk .null m.declarations.indexed functions m.main m.declarations.primitives m.declarations.packages

private def run {p : Phase} (m : MidIR.Module p) : Option Core.Semantics.Value := do
  let f ← m.functions[← m.entry]?
  Evaluation.invoke m 20 f.target []

private def expected (m : Core.Module) : Option Core.Semantics.Value :=
  m.main.bind fun main => Core.Semantics.eval m 100 (fun _ => none) (.call main [] [] integer)

/-- The accepted module gives `value` in Core and in both phases. -/
private def agrees (m : Core.Module) (value : Int) : Bool := Id.run do
  let .ok checked := Core.Typing.checkModule m true | return false
  let some opt := lower checked.module | return false
  let some exe := opt.execute | return false
  return expected m == some (.integer value) && run opt == some (.integer value) && run exe == some (.integer value) &&
    (Dump.roundTrips opt).isSome && (Dump.roundTrips exe).isSome

private def tags (m : Core.Module) : List String :=
  ((lower m).map fun opt => opt.functions.toList.flatMap fun f =>
    f.blocks.toList.flatMap fun b => b.ops.toList.map (·.code.tag)).getD []

private def reopened := entryOnly Core.PackageSemanticRegression.globalWitnessFixture
private def escaped := entryOnly Core.PackageSemanticRegression.escapedObjectFixture
private def fields := entryOnly Core.PackageSemanticRegression.multipleFieldsFixture

#eval check "a function returns a package that another function opens" (agrees Core.Regression.packageFixture 2)
#eval check "a package is packed again from its opened witness" (agrees reopened 0)
#eval check "an opened object leaves its block" (agrees escaped 41)
#eval check "the fields of a package keep their order" (agrees fields 0)
#eval check "an object argument takes the domain of the parameter" (agrees calls 42 &&
  (tags calls).contains "object.view.v1" && (tags calls).contains "static.call.objects.v1")
#eval check "each call returns its own object" (agrees returned (-2))
#eval check "two objects meet in a third" (agrees (joined true) 7 && agrees (joined false) 9)
#eval check "one object keeps its brand at a join" (agrees kept 7 && !(tags kept).contains "object.view.v1")

/-! Changes of a checked module. -/

private def mapOps (m : MidIR.Module .optimization) (change : Op .optimization → Op .optimization) :
    MidIR.Module .optimization :=
  { m with functions := m.functions.map fun f => { f with blocks := f.blocks.map fun b =>
      { b with ops := b.ops.map change } } }

private def rejects (m : Core.Module) (change : MidIR.Module .optimization → MidIR.Module .optimization) : Bool :=
  match lower m with
  | none => false
  | some opt => opt.execute.isSome && (change opt).execute.isNone

private def recode (change : Opcode .optimization → Opcode .optimization) (m : MidIR.Module .optimization) :=
  mapOps m fun op => { op with code := change op.code }

/- The exit forgets the parameter's brand, after consuming the exact
variable in the source. A view of a second parameter with the same type
is a different computation even when it is well typed. -/
#eval check "the view on return uses the original parameter" (Id.run do
  let x := object abstractObject 5
  let y := object abstractObject 6
  let ident : Core.Function := ⟨0, id "ident", [⟨5, x⟩, ⟨6, y⟩], .object abstractObject,
    .scope (.variable 5 x), {}⟩
  let some opt := lower (moduleOf [ident]) | return false
  let accepts (m : MidIR.Module .optimization) : Bool :=
    m.functions[0]?.any (StraightLine.validateWith (fun _ => none) ident · [])
  let other := mapOps opt fun op =>
    { op with
      code := .view abstractObject (some (.local abstractObject 6)) abstractObject none
      args := [⟨0, 1⟩] }
  let changed := recode (fun
    | .view source before target _ => .view source before target before
    | op => op) opt
  return accepts opt && !accepts other && !accepts changed)

#eval check "a module without its package declarations" (rejects reopened ({ · with packages := [] }))
#eval check "two openings under one brand" (rejects reopened (recode fun
  | .packageWitness a t 70 => .packageWitness a t 60
  | .packageField a t 70 i f => .packageField a t 60 i f
  | code => code))
#eval check "two constructions under one brand" (rejects (joined true) (recode fun
  | .primitive d operands (.object t (some (.local n 2))) => .primitive d operands (.object t (some (.local n 1)))
  | code => code))
#eval check "a field of another position" (rejects fields (recode fun
  | .packageField a t b 0 f => .packageField a t b 1 f
  | code => code))
#eval check "a packed witness of another brand" (rejects reopened (recode fun
  | .pack a t (.local n 60) f => .pack a t (.local n 70) f
  | code => code))
#eval check "a package without a field" (rejects reopened (recode fun
  | .pack a t w _ => .pack a t w []
  | code => code))
#eval check "a call without its substitution" (rejects calls (recode fun
  | .callWith t _ => .call t
  | code => code))
#eval check "a call that names another object" (rejects calls (recode fun
  | .callWith t [(formal, _)] => .callWith t [(formal, .global (id "Base"))]
  | code => code))
#eval check "a view that narrows the domain" (rejects calls (recode fun
  | .view source before type after => .view type before source after
  | code => code))

/-- Two packages, each opened once. The second pair of a witness and a field
comes from the second package. -/
private def twoOpenings : Core.Module :=
  let pack (brand size : Nat) : Core.Term := .letE brand (construct brand size)
    (.pack packed (.variable brand (object concrete brand)) [.primitive (id "origin") [.variable brand (object concrete brand)]
      ⟨.indexed ⟨id "Position", [.object (.local concrete brand), .object (.global (id "Base"))]⟩, none⟩])
  let read (symbol : Nat) : Core.Term := .variable symbol ⟨.package packed, none⟩
  moduleOf [main 0 (.letE 50 (.scope (pack 1 7)) (.letE 51 (.scope (pack 2 9))
    (.unpack 60 [61] (read 50) (.unpack 70 [71] (read 51)
      (.binary .sub (dimension (.variable 60 (object abstractObject 60)))
        (dimension (.variable 70 (object abstractObject 70))) integer)))))]
#eval check "two packages are opened independently" (agrees twoOpenings (-2))
#eval check "a field of a package other than the one of its witness" (Id.run do
  let some opt := lower twoOpenings | return false
  let ops := opt.functions.toList.flatMap fun f => f.blocks.toList.flatMap fun b => b.ops.toList
  let firstOpened (op : Op .optimization) : Option Ref := match op.code with
    | .packageWitness _ _ 60 => op.args.head?
    | _ => none
  let some first := ops.findSome? firstOpened | return false
  let moved := mapOps opt fun op => match op.code, op.args with
    | .packageField _ _ 70 _ _, [_, witness] => { op with args := [first, witness] }
    | _, _ => op
  return opt.execute.isSome && moved.execute.isNone)

#eval check "a local object in the type of the result" (Id.run do
  let env := Core.Regression.packageFixture.declarations.indexed
  let f (result : MidIR.Ty) (value : Nat) : MidIR.Function .optimization := {
    id := ⟨id "build"⟩, coreId := 0, specialization := ⟨0, []⟩, params := #[], result
    blocks := #[⟨#[], #[⟨.natural 2, []⟩,
      ⟨.primitive (id "construct") [.nat] (.object concrete (some (.local concrete 1))), [⟨0, 0⟩]⟩,
      ⟨.view concrete (some (.local concrete 1)) concrete none, [⟨0, 1⟩]⟩], .ret ⟨0⟩ ⟨0, value⟩⟩] }
  return validFunction env (f (.object concrete none) 2) &&
    !validFunction env (f (.object concrete (some (.local concrete 1))) 1))

/-- A loop that constructs an object in every turn. With `outside`, the
construction precedes the loop. -/
private def looping (outside : Bool) : MidIR.Function .optimization :=
  let make : List (Op .optimization) := [⟨.natural 2, []⟩]
  let construction (block : Nat) : Op .optimization :=
    ⟨.primitive (id "construct") [.nat] (.object concrete (some (.local concrete 1))), [⟨block, 0⟩]⟩
  let ops (block : Nat) (here : Bool) := (make ++ if here then [construction block] else []).toArray
  { id := ⟨id "loop"⟩, coreId := 0, specialization := ⟨0, []⟩, params := #[], result := .int, blocks := #[
    ⟨#[], ops 0 outside ++ #[⟨.boolean true, []⟩], .jump ⟨1, ⟨0⟩, [⟨0, if outside then 2 else 1⟩]⟩⟩,
    ⟨#[.bool], #[], .branch ⟨1, 0⟩ ⟨2, ⟨1⟩, []⟩ ⟨3, ⟨1⟩, []⟩⟩,
    ⟨#[], ops 2 (!outside) ++ #[⟨.boolean false, []⟩], .jump ⟨1, ⟨2⟩, [⟨2, if outside then 1 else 2⟩]⟩⟩,
    ⟨#[], #[⟨.integer 0, []⟩], .ret ⟨3⟩ ⟨3, 0⟩⟩] }
#eval check "a brand that a loop repeats" (
  let env := Core.Regression.packageFixture.declarations.indexed
  validFunction env (looping true) && !validFunction env (looping false))

end VastitasPublicTest.MidIR.ObjectRegression
