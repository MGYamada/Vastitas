import cli.Frontend.Declarations
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

/-! Group the declarations of a whole flat unit or of one module. Neither a
file boundary nor the order of an explicit header relative to its bodies
selects a method. -/
namespace Vastitas.Frontend

private def Decl.name : Decl → String
  | .header g => g.name
  | .body f _ => f.name
  | .contract c => c.name

private def Decl.span : Decl → Span
  | .header g => g.span
  | .body f _ => f.span
  | .contract c => c.span

private def Decl.isPublic : Decl → Bool
  | .header g => g.isPublic
  | .body f _ => f.isPublic
  | .contract c => c.isPublic

private def Decl.finite : Decl → Bool
  | .body f _ => !f.binders.isEmpty
  | _ => false

private def Decl.dispatch (fixed : String → Bool) : Decl → Bool
  | .body f _ => !f.requires.isEmpty || f.params.any fun p =>
    match p.ty with
    | .named name => !concreteType name && !fixed name
    | _ => false
  | _ => true

/-- The family header that a method or contract without one stands for. -/
def Signature.header (s : Signature) (isPublic : Bool) : Generic :=
  { name := s.name, params := s.params.map fun p => (p.name, p.span)
    domain := none, span := s.span, isPublic }

def uniqueMain (all : Array Decl) : Except Diagnostic Unit := do
  let mut main := false
  for item in all do
    if let .body f _ := item then
      if f.name == "main" then
        if main then throw ⟨"E_DUPLICATE", "function `main` is defined more than once", f.span⟩
        main := true

/-- `imported` holds the names that `use` binds to something outside. A method
of such a name, or of a qualified one, edits a family that is declared
elsewhere and has no header here.

`bound` holds the names of the abstract types and of the imports of the
module. The names of the integer types of a fixed width are not reserved: a
module whose declaration or import has one of them has no integer type of
that name, and the name is a selector there.

`proposal` tells that the functions are the proposal of a file with macros
or IO. Such a file has no method, so the name of an error type or of the
string type is the type there also where a function of the proposal has the name, and
the kernel refuses that type (`E_TYPE`). Without it the function would be a
method, the file would have no proposal and the error would name a loop. -/
def group (all : Array Decl) (imported : Std.HashSet String := {}) (bound : Std.HashSet String := {})
    (proposal := false) : Except Diagnostic Module := do
  let mut counts : Std.HashMap String (Nat × Bool) := {}
  let mut headers : Std.HashMap String Bool := {}
  for item in all do
    let name := item.name
    let (n, finite) := counts.getD name (0, true)
    counts := counts.insert name (n+1, finite && item.finite)
    if let .header h := item then
      if headers.contains name then
        throw ⟨"E_DUPLICATE", "a function family may have only one explicit domain header", h.span⟩
      headers := headers.insert name h.isPublic
  let fixed := fun name => namedType name &&
    ((proposal && libraryType name) || (!bound.contains name && !counts.contains name))
  let mut inferred : Std.HashMap String Bool := {}
  let mut m : Module := {}
  for item in all do
    let name := item.name
    let external := name.contains "::" || imported.contains name
    let (n, finite) := counts[name]!
    let dispatch := external || (n > 1 && !finite) || item.dispatch fixed
    if dispatch && item.finite then
      throw ⟨"E_TYPE", "finite-indexed methods must belong to a local family of finite-indexed functions", item.span⟩
    if dispatch && !headers.contains name && !external then
      if let some isPublic := inferred[name]? then
        if item.isPublic != isPublic then
          throw ⟨"E_OWNER", "all declarations of an inferred function family must have the same visibility", item.span⟩
      else
        let signature ← match item with
          | .body f _ => pure f.toSignature
          | .contract c => pure c.toSignature
          | .header _ => continue
        inferred := inferred.insert name item.isPublic
        m := { m with generics := m.generics.push (signature.header item.isPublic) }
    else if item.isPublic && headers[name]? == some false then
      throw ⟨"E_OWNER", "a public method cannot widen its private family header", item.span⟩
    match item with
    | .header h => m := { m with generics := m.generics.push h }
    | .contract c =>
      checkSignature c.params c.result c.span fixed
      m := { m with contracts := m.contracts.push c }
    | .body f resultSpan =>
      if dispatch then
        if f.entry != .direct then
          throw ⟨if f.name == "main" then "E_MAIN" else "E_TYPE", "a StdIO declaration cannot be a method", f.span⟩
        checkSignature f.params f.result resultSpan fixed
        unless f.observations.isEmpty do
          throw ⟨"E_MAIN", "an overloaded entrypoint cannot observe results", f.span⟩
        m := { m with methods := m.methods.push f }
      else m := { m with functions := m.functions.push f }
  return m

end Vastitas.Frontend
