import VastitasKernel.IndexedPrimitiveRegistry
import VastitasKernel.IndexedSource

set_option autoImplicit false

/-! The wire forms of the indexed primitives (#622): one family per wire `op`.

A `PrimitiveFamily` says what the indexed declaration decoder admits for one
op (its exact field names and kinds, in wire order) and how the resolved
arguments make a `PrimitiveBinding`. The decoder
(`IndexedDeclarationProtocol.primitive`) and the resolver
(`IndexedSourceChecker.resolvePrimitive`) read `families`. The frontend has a
table of its own with the spelling of each field, `primitives` in
`cli/Frontend/Indexed.lean`; `scripts/check_primitive_table.py` fails on any
difference between the ops and fields of the two. The stage passes read the
arguments they elaborate (a coordinate, a monomial) back from the source form
through `relativeCoefficientArguments?` and `fiberComponentCoordinate?`, which
use the same `WireName` definitions as the family entries.

`build` receives the arguments in wire order and embeds the placeholders that
the stage passes fill: `relative_coefficient` starts with coordinate `0` and
the empty monomial, `fiber_component` with coordinate `0`, `flat` and
`sharp` with the metric's own ID as the object and empty matrices, the
frame bindings (Stage 4) with every named frame as `FrameRef.placeholder`, and
the spectral observations (Stage 5) with every named spectrum or branch as
`SpectrumRef.placeholder` or `BranchRef.placeholder`, the empty element and
row and column `0`, and `average_at` (Stage 6) with the named average as
`AverageRef.placeholder`.
`resolveFirst` names the fields the resolver resolves before the others, in
that order; the resolver resolves the rest in wire order. The order is
observable: the first name that does not resolve is the one reported, and the
references are recorded in resolution order. `flat` resolves its metric
first, and `sharp` its metric and then its evidence; `MetricFormRegression`
checks both orders. Each `resolveFirst` is duplicate-free and names only
fields of its family, so the resolver resolves each field once;
`IndexedDescriptorRegression` checks it for every family.

A family grants no authority: the binding it builds is audited like any
other, and the all-body audits and the public acceptance path are unchanged. -/
namespace VastitasKernel.Indexed

/-- One field of a wire form. -/
structure WireField where
  name : String
  kind : Source.WireKind
  deriving Repr, Inhabited, DecidableEq, BEq

/-- A wire argument after name resolution. -/
inductive ResolvedArgument where
  | declaration (id : DeclId)
  | objectType (type : ObjectType)
  | coordinate (name : String)
  | polynomial (expression : Source.PolyExpr)
  | pullbackMode (mode : SmoothRuntime.PullbackMode)
  | natural (value : Nat)
  deriving Repr, Inhabited

structure PrimitiveFamily where
  /-- The wire `op`. -/
  op : String
  /-- The exact fields, in wire order. -/
  fields : List WireField
  /-- Fields resolved before the others, in this order. -/
  resolveFirst : List String := []
  /-- The binding from the resolved arguments, in wire order. -/
  build : List ResolvedArgument → Except String PrimitiveBinding

/-- The arguments do not have the family's kinds. `resolvePrimitive` checks
the field names and kinds before it calls `build`, so the resolver never
reaches this; only a direct call of `build` with other arguments does. -/
private def mismatch {α : Type} (op : String) : Except String α :=
  throw s!"the arguments of `{op}` do not match its wire fields"

private def path (name : String) : WireField := ⟨name, .path⟩
private def objectType (name : String) : WireField := ⟨name, .objectType⟩
private def natural (name : String) : WireField := ⟨name, .natural⟩

/-- The placeholder of a frame that a frame binding names (Stage 4): the
frame's own ID as its object and empty matrices. `elaborateFrames` replaces it
with the declaration's object, matrix and inverse. -/
def FrameRef.placeholder (frame : DeclId) : FrameRef := ⟨frame, frame, [], []⟩

/-- The placeholder of an endomorphism (Stage 5): its own ID as its object and
module, no rows, not symmetric. -/
def EndoRef.placeholder (endomorphism : DeclId) : EndoRef := ⟨endomorphism, endomorphism, endomorphism, [], false⟩

/-- The placeholder of a spectrum that a spectral binding names (Stage 5): its
own ID as its endomorphism and empty polynomials. `elaborateSpectral` replaces
it with the declarations' data. -/
def SpectrumRef.placeholder (spectrum : DeclId) : SpectrumRef :=
  ⟨spectrum, EndoRef.placeholder spectrum, [], []⟩

/-- The placeholder of a branch that a spectral binding names (Stage 5): its
own ID as its spectrum, empty polynomials and exponent `0`. `elaborateSpectral`
replaces it with the declarations' data. -/
def BranchRef.placeholder (branch : DeclId) : BranchRef := ⟨branch, SpectrumRef.placeholder branch, [], [], 0⟩

/-- The placeholder of a transition average that `average_at` names (Stage 6):
its own ID as its branch and an empty closed form. `elaborateAverages` is to
replace it with the declarations' data. -/
def AverageRef.placeholder (average : DeclId) : AverageRef := ⟨average, BranchRef.placeholder average, [], []⟩

/-! The op and field names that a stage pass reads back from a source form.
The family entries use these definitions, so a pass reads exactly the fields
that the decoder admits. -/
namespace WireName
/-- `elaborateRelative` reads the coordinate and the monomial of this op. -/
def relativeCoefficient : String := "relative_coefficient"
/-- `elaborateSmooth` reads the coordinate of this op. -/
def fiberComponent : String := "fiber_component"
def coordinate : String := "coordinate"
def monomial : String := "monomial"
/-- `elaborateSpectral` reads the element of these ops (Stage 5). -/
def annihilates : String := "annihilates"
def actionEntry : String := "action_entry"
def element : String := "element"
/-- `elaborateSpectral` reads the basis names of these ops (Stage 5). -/
def branchProjector : String := "branch_projector"
def row : String := "row"
def column : String := "column"
end WireName

/-- The families, Stage 1 first and then the later operations in the
order of the former allow-list. There is no `gradient` operation: a gradient
is an ordinary function that applies `sharp` to a differential. -/
def families : List PrimitiveFamily := [
  /- Objects, points and morphisms. -/
  { op := "descriptor", fields := [path "implementation"],
    build := fun
      | [.declaration implementation] => pure (.descriptor implementation)
      | _ => mismatch "descriptor" },
  { op := "global", fields := [path "declaration"],
    build := fun
      | [.declaration declaration] => pure (.global declaration)
      | _ => mismatch "global" },
  { op := "origin",
    fields := [objectType "domain", path "point_family", path "base_object"],
    build := fun
      | [.objectType domain, .declaration family, .declaration base] => pure (.origin domain family base)
      | _ => mismatch "origin" },
  { op := "identity", fields := [objectType "domain", path "map_family"],
    build := fun
      | [.objectType domain, .declaration family] => pure (.identity domain family)
      | _ => mismatch "identity" },
  -- The wire spells the op of `dim(…)` as `dim` (#778); it binds `.dimension`.
  { op := "dim", fields := [objectType "domain"],
    build := fun
      | [.objectType domain] => pure (.dimension domain)
      | _ => mismatch "dim" },
  { op := "compose", fields := [path "map_family"],
    build := fun
      | [.declaration family] => pure (.compose family)
      | _ => mismatch "compose" },
  { op := "apply", fields := [path "map_family", path "point_family"],
    build := fun
      | [.declaration maps, .declaration points] => pure (.apply maps points)
      | _ => mismatch "apply" },
  /- Relative morphisms over a base (Stage 2). -/
  { op := "relative_compose", fields := [path "family"],
    build := fun
      | [.declaration family] => pure (.relativeCompose family)
      | _ => mismatch "relative_compose" },
  { op := "relative_equal", fields := [path "family"],
    build := fun
      | [.declaration family] => pure (.relativeEqual family)
      | _ => mismatch "relative_equal" },
  { op := "relative_view", fields := [path "family", path "source", path "target"],
    build := fun
      | [.declaration family, .declaration source, .declaration target] =>
          pure (.relativeView family source target)
      | _ => mismatch "relative_view" },
  -- The coordinate index and the monomial are elaborated once objects are known.
  { op := WireName.relativeCoefficient,
    fields := [path "family", path "source", path "target", ⟨WireName.coordinate, .coordinate⟩,
      ⟨WireName.monomial, .polynomial⟩],
    build := fun
      | [.declaration family, .declaration source, .declaration target, .coordinate _, .polynomial _] =>
          pure (.relativeCoefficient family source target 0 [])
      | _ => mismatch WireName.relativeCoefficient },
  { op := "relative_int_point", fields := [path "family", path "object", path "base"],
    build := fun
      | [.declaration family, .declaration object, .declaration base] =>
          pure (.relativeIntPoint family object base)
      | _ => mismatch "relative_int_point" },
  { op := "relative_pair", fields := [path "family", path "fiber"],
    build := fun
      | [.declaration family, .declaration fiber] => pure (.relativePair family fiber)
      | _ => mismatch "relative_pair" },
  /- Smooth maps, fibers, tapes and metrics (Stage 3). -/
  { op := "smooth_compose", fields := [path "family"],
    build := fun
      | [.declaration family] => pure (.smoothCompose family)
      | _ => mismatch "smooth_compose" },
  { op := "smooth_equal", fields := [path "family"],
    build := fun
      | [.declaration family] => pure (.smoothEqual family)
      | _ => mismatch "smooth_equal" },
  { op := "smooth_composite", fields := [path "family"],
    build := fun
      | [.declaration family] => pure (.smoothComposite family)
      | _ => mismatch "smooth_composite" },
  { op := "smooth_int_point", fields := [path "family", path "object", path "point"],
    build := fun
      | [.declaration family, .declaration object, .declaration point] =>
          pure (.smoothIntPoint family object point)
      | _ => mismatch "smooth_int_point" },
  { op := "fiber_vector", fields := [path "family", path "map_family", path "object"],
    build := fun
      | [.declaration family, .declaration smooth, .declaration object] =>
          pure (.fiberVector family smooth object)
      | _ => mismatch "fiber_vector" },
  { op := "fiber_at", fields := [path "family", path "map_family"],
    build := fun
      | [.declaration family, .declaration smooth] => pure (.fiberAt family smooth)
      | _ => mismatch "fiber_at" },
  { op := "fiber_equal", fields := [path "family"],
    build := fun
      | [.declaration family] => pure (.fiberEqual family)
      | _ => mismatch "fiber_equal" },
  -- The coordinate index is elaborated once objects are known.
  { op := WireName.fiberComponent,
    fields := [path "family", path "object", ⟨WireName.coordinate, .coordinate⟩],
    build := fun
      | [.declaration family, .declaration object, .coordinate _] => pure (.fiberComponent family object 0)
      | _ => mismatch WireName.fiberComponent },
  { op := "fiber_pairing", fields := [path "cotangent", path "tangent"],
    build := fun
      | [.declaration cotangent, .declaration tangent] => pure (.fiberPairing cotangent tangent)
      | _ => mismatch "fiber_pairing" },
  { op := "cotangent_pullback",
    fields := [path "map_family", path "cotangent", ⟨"mode", .pullbackMode⟩],
    build := fun
      | [.declaration smooth, .declaration cotangent, .pullbackMode mode] =>
          pure (.cotangentPullback smooth cotangent mode)
      | _ => mismatch "cotangent_pullback" },
  { op := "differential", fields := [path "map_family", path "cotangent", path "line"],
    build := fun
      | [.declaration smooth, .declaration cotangent, .declaration line] =>
          pure (.differential smooth cotangent line)
      | _ => mismatch "differential" },
  { op := "linearize", fields := [path "map_family", path "tape"],
    build := fun
      | [.declaration smooth, .declaration tape] => pure (.linearize smooth tape)
      | _ => mismatch "linearize" },
  { op := "cotangent_backward", fields := [path "tape", path "cotangent"],
    build := fun
      | [.declaration tape, .declaration cotangent] => pure (.cotangentBackward tape cotangent)
      | _ => mismatch "cotangent_backward" },
  -- `flat(tangent, cotangent, using = metric)`: the object and the Gram
  -- matrix are elaborated once the metric is.
  { op := "flat", fields := [path "tangent", path "cotangent", path "metric"],
    resolveFirst := ["metric"],
    build := fun
      | [.declaration tangent, .declaration cotangent, .declaration metric] =>
          pure (.metricFlat metric metric [] tangent cotangent)
      | _ => mismatch "flat" },
  -- `sharp(cotangent, tangent, using = metric, evidence = evidence)`: the
  -- object and both matrices are elaborated once the evidence is.
  { op := "sharp",
    fields := [path "cotangent", path "tangent", path "metric", path "evidence"],
    resolveFirst := ["metric", "evidence"],
    build := fun
      | [.declaration cotangent, .declaration tangent, .declaration metric, .declaration evidence] =>
          pure (.metricSharp metric evidence metric [] [] cotangent tangent)
      | _ => mismatch "sharp" },
  /- Frames (Stage 4). Every frame that a binding names is
  embedded as a placeholder (`FrameRef.placeholder`), and `frame_encode` and
  `frame_decode` start with the variance `tangent` and `frame_vector` with the
  frame's own ID as its object: `elaborateFrames` fills them from the
  declarations once the frames are elaborated. -/
  { op := "frame_encode", fields := [path "fiber", path "coords", path "frame"],
    resolveFirst := ["frame"],
    build := fun
      | [.declaration fiber, .declaration coords, .declaration frame] =>
          pure (.frameEncode .tangent fiber coords (FrameRef.placeholder frame))
      | _ => mismatch "frame_encode" },
  { op := "frame_decode", fields := [path "coords", path "fiber", path "frame"],
    resolveFirst := ["frame"],
    build := fun
      | [.declaration coords, .declaration fiber, .declaration frame] =>
          pure (.frameDecode .tangent coords fiber (FrameRef.placeholder frame))
      | _ => mismatch "frame_decode" },
  { op := "frame_vector", fields := [path "coords", path "map_family", path "frame"],
    resolveFirst := ["frame"],
    build := fun
      | [.declaration coords, .declaration smooth, .declaration frame] =>
          pure (.frameVector coords smooth frame frame)
      | _ => mismatch "frame_vector" },
  { op := "frame_matrix",
    fields := [path "map_family", path "frame_map", path "source", path "target"],
    resolveFirst := ["source", "target"],
    build := fun
      | [.declaration smooth, .declaration map, .declaration source, .declaration target] =>
          pure (.frameMatrix smooth map (FrameRef.placeholder source) (FrameRef.placeholder target))
      | _ => mismatch "frame_matrix" },
  { op := "frame_transition",
    fields := [path "map_family", path "frame_map", path "source", path "target"],
    resolveFirst := ["source", "target"],
    build := fun
      | [.declaration smooth, .declaration map, .declaration source, .declaration target] =>
          pure (.frameTransition smooth map (FrameRef.placeholder source) (FrameRef.placeholder target))
      | _ => mismatch "frame_transition" },
  { op := "frame_apply", fields := [path "frame_map", path "coords"],
    build := fun
      | [.declaration map, .declaration coords] => pure (.frameApply map coords)
      | _ => mismatch "frame_apply" },
  { op := "frame_coapply", fields := [path "frame_map", path "cocoords"],
    build := fun
      | [.declaration map, .declaration cocoords] => pure (.frameCoapply map cocoords)
      | _ => mismatch "frame_coapply" },
  { op := "frame_compose", fields := [path "frame_map"],
    build := fun
      | [.declaration map] => pure (.frameCompose map)
      | _ => mismatch "frame_compose" },
  { op := "frame_pairing", fields := [path "cocoords", path "coords"],
    build := fun
      | [.declaration cocoords, .declaration coords] => pure (.framePairing cocoords coords)
      | _ => mismatch "frame_pairing" },
  { op := "frame_component", fields := [path "family", natural "index"],
    build := fun
      | [.declaration family, .natural index] => pure (.frameComponent family index)
      | _ => mismatch "frame_component" },
  { op := "frame_entry", fields := [path "frame_map", natural "row", natural "column"],
    build := fun
      | [.declaration map, .natural row, .natural column] => pure (.frameEntry map row column)
      | _ => mismatch "frame_entry" },
  { op := "frame_equal", fields := [path "family"],
    build := fun
      | [.declaration family] => pure (.frameEqual family)
      | _ => mismatch "frame_equal" },
  { op := "frame_at", fields := [path "family", path "map_family"],
    build := fun
      | [.declaration family, .declaration smooth] => pure (.frameAt family smooth)
      | _ => mismatch "frame_at" },
  /- Spectral observations (Stage 5). Every spectrum or branch
  that a binding names is embedded as a placeholder (`SpectrumRef.placeholder`,
  `BranchRef.placeholder`), an element as the empty polynomial and a basis name
  as index `0`: `elaborateSpectral` fills them from the declarations once the
  spectral declarations are elaborated. The spectral invariants have no
  family: `trace_power` and `char_coefficient` define declared morphisms. -/
  { op := WireName.annihilates,
    fields := [path "map_family", path "spectrum", ⟨WireName.element, .polynomial⟩],
    resolveFirst := ["spectrum"],
    build := fun
      | [.declaration smooth, .declaration spectrum, .polynomial _] =>
          pure (.annihilates smooth (SpectrumRef.placeholder spectrum) [])
      | _ => mismatch WireName.annihilates },
  { op := WireName.actionEntry,
    fields := [path "map_family", path "spectrum", ⟨WireName.element, .polynomial⟩,
      ⟨WireName.row, .coordinate⟩, ⟨WireName.column, .coordinate⟩],
    resolveFirst := ["spectrum"],
    build := fun
      | [.declaration smooth, .declaration spectrum, .polynomial _, .coordinate _, .coordinate _] =>
          pure (.actionEntry smooth (SpectrumRef.placeholder spectrum) [] 0 0)
      | _ => mismatch WireName.actionEntry },
  { op := "on_branch", fields := [path "map_family", path "line", path "branch"],
    resolveFirst := ["branch"],
    build := fun
      | [.declaration smooth, .declaration line, .declaration branch] =>
          pure (.onBranch smooth line (BranchRef.placeholder branch))
      | _ => mismatch "on_branch" },
  { op := "branch_differential",
    fields := [path "map_family", path "cotangent", path "line", path "branch"],
    resolveFirst := ["branch"],
    build := fun
      | [.declaration smooth, .declaration cotangent, .declaration line, .declaration branch] =>
          pure (.branchDifferential smooth cotangent line (BranchRef.placeholder branch))
      | _ => mismatch "branch_differential" },
  { op := WireName.branchProjector,
    fields := [path "map_family", path "line", path "branch", ⟨WireName.row, .coordinate⟩,
      ⟨WireName.column, .coordinate⟩],
    resolveFirst := ["branch"],
    build := fun
      | [.declaration smooth, .declaration line, .declaration branch, .coordinate _, .coordinate _] =>
          pure (.branchProjector smooth line (BranchRef.placeholder branch) 0 0)
      | _ => mismatch WireName.branchProjector },
  /- Transition averages (Stage 6, #841). The average that the
  binding names is embedded as a placeholder (`AverageRef.placeholder`):
  `elaborateAverages` is to fill it from the declarations. -/
  { op := "average_at", fields := [path "map_family", path "line", path "average"],
    resolveFirst := ["average"],
    build := fun
      | [.declaration smooth, .declaration line, .declaration average] =>
          pure (.averageAt smooth line (AverageRef.placeholder average))
      | _ => mismatch "average_at" } ]

/-- The family of a wire op. -/
def primitiveFamily? (op : String) : Option PrimitiveFamily :=
  families.find? (·.op == op)

/-- The field names of a family, in wire order. -/
def PrimitiveFamily.fieldNames (family : PrimitiveFamily) : List String :=
  family.fields.map (·.name)

/-- The order in which the resolver resolves the fields: `resolveFirst`, then
the rest in wire order. -/
def PrimitiveFamily.resolutionOrder (family : PrimitiveFamily) : List String :=
  family.resolveFirst ++ family.fieldNames.filter (!family.resolveFirst.contains ·)

/-- The coordinate and the monomial of a `relative_coefficient` form, which
`elaborateRelative` elaborates once objects are known. -/
def Source.Primitive.relativeCoefficientArguments? (p : Source.Primitive) :
    Option (String × Source.PolyExpr) := do
  return (← p.coordinate? WireName.relativeCoefficient WireName.coordinate,
    ← p.polynomial? WireName.relativeCoefficient WireName.monomial)

/-- The coordinate of a `fiber_component` form, which `elaborateSmooth`
resolves once objects are known. -/
def Source.Primitive.fiberComponentCoordinate? (p : Source.Primitive) : Option String :=
  p.coordinate? WireName.fiberComponent WireName.coordinate

/-- The element of an `annihilates` or `action_entry` form (Stage 5), which
`elaborateSpectral` expands once the spectrum is elaborated. -/
def Source.Primitive.spectralElement? (p : Source.Primitive) : Option Source.PolyExpr :=
  (p.polynomial? WireName.annihilates WireName.element).orElse fun _ =>
    p.polynomial? WireName.actionEntry WireName.element

/-- The basis names of the row and the column of an `action_entry` or
`branch_projector` form (Stage 5), which `elaborateSpectral` resolves once the
module is elaborated. -/
def Source.Primitive.spectralEntry? (p : Source.Primitive) : Option (String × String) :=
  (do return (← p.coordinate? WireName.actionEntry WireName.row,
      ← p.coordinate? WireName.actionEntry WireName.column)).orElse fun _ => do
    return (← p.coordinate? WireName.branchProjector WireName.row,
      ← p.coordinate? WireName.branchProjector WireName.column)

end VastitasKernel.Indexed
