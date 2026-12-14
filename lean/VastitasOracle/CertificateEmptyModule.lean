import VastitasKernel.ResourceProtocol

set_option autoImplicit false

namespace VastitasOracle.CertificateEmptyModule
open Lean VastitasKernel VastitasKernel.ResourceSource

/-- The canonical public root module of a package that declares no bodies or imports. -/
def rootRow (location : Json) : Json := Json.mkObj [
  ("functions", .arr #[]), ("generics", .arr #[]), ("imports", .arr #[]), ("methods", .arr #[]),
  ("path", .arr #[]), ("public", .bool true), ("span", location)]

def rootModule (position : Span) : ResourceSource.Module :=
  { pureModule := {
      module := {path := [], isPublic := true, span := position, imports := [], functions := [], generics := [], methods := []}
      declarations := [] }
    functions := [] }

def spanAt (location : Json) := JsonDecode.decodeSpan (Json.mkObj [("span", location)])

private theorem spanOfField {j location : Json} {position : Span} (h : spanAt location = .ok position)
    (found : JsonDecode.field j "span" = .ok location) : JsonDecode.decodeSpan j = .ok position := by
  unfold JsonDecode.decodeSpan
  rw [found]
  exact h

private def metadata (location : Json) : Json := Json.mkObj [
  ("generics", .arr #[]), ("imports", .arr #[]), ("path", .arr #[]), ("public", .bool true),
  ("span", location), ("functions", .arr #[]), ("methods", .arr #[]), ("contributions", .arr #[])]

private theorem envelope (location : Json) (position : Span) (h : spanAt location = .ok position) :
    decodeModuleEnvelope (metadata location) = .ok (rootModule position).pureModule.module := by
  have actual : JsonDecode.decodeSpan (metadata location) = .ok position :=
    spanOfField h (by with_unfolding_all rfl)
  calc
    _ = (do let s ← JsonDecode.decodeSpan (metadata location); pure (rootModule s).pureModule.module) := by rfl
    _ = _ := by rw [actual]; rfl

attribute [local irreducible] decodeModuleEnvelope in
private theorem indexed (location : Json) (position : Span) (h : spanAt location = .ok position) :
    Indexed.Wire.moduleWith (·.mapM Indexed.Wire.function) (rootRow location) =
      .ok (rootModule position).pureModule := by
  conv => lhs; whnf
  rw (config := {transparency := .all}) [envelope location position h]
  with_unfolding_all rfl

attribute [local irreducible] Indexed.Wire.moduleWith in
private theorem decoded (location : Json) (position : Span) (h : spanAt location = .ok position) :
    Wire.module (rootRow location) = .ok (rootModule position) := by
  conv => lhs; whnf
  rw (config := {transparency := .all}) [indexed location position h]
  with_unfolding_all rfl

/-- Reuse the public module decoder's equation. Each package still supplies its own
exact module row, package metadata, dependency list and successfully decoded span. -/
theorem package {j location : Json} {owner : Namespace.PackageId} {deps : List Namespace.Dependency}
    {position : Span} (rows : JsonDecode.array j "modules" = .ok [rootRow location])
    (header : Indexed.Wire.packageMetadata j = .ok ⟨owner, deps, none⟩)
    (span : spanAt location = .ok position) :
    Wire.package j = .ok ⟨owner, deps, [rootModule position], none⟩ := by
  simp [Wire.package, rows, header, decoded location position span, List.mapM_cons, bind, Except.bind, pure,
    Except.pure]

end VastitasOracle.CertificateEmptyModule
