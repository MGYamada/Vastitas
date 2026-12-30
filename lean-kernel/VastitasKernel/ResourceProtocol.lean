import VastitasKernel.ManifestMetadata
import VastitasKernel.EditSourceFiles
import VastitasKernel.FunctionRevision
import VastitasKernel.ResourceSource
import VastitasKernel.StorageFunctionProtocol
import VastitasKernel.IndexedProtocol

namespace VastitasKernel.ResourceSource.Wire
open Lean JsonDecode

private def size (j : Json) (key : String) : Except String Nat := do
  let value ← j.getObjValAs? Nat key
  if value ≥ 2^64 then throw "resource source integer exceeds 64 bits"
  return value

private def runtimeExtent (j : Json) : Except String RuntimeExtent := do
  match ← str j "kind" with
  | "literal" => fields j ["kind", "value"]; return .literal (← size j "value")
  | "slot" => fields j ["kind", "name"]; return .slot (← str j "name")
  | _ => throw "unknown runtime extent kind"

private def runtimeLayout (j : Json) : Except String RuntimeLayout := do
  fields j ["rows", "columns", "leading", "transposed"]
  return ⟨← runtimeExtent (← field j "rows"), ← runtimeExtent (← field j "columns"),
    ← runtimeExtent (← field j "leading"), ← j.getObjValAs? Bool "transposed"⟩

private def runtimeAction (j : Json) : Except String RuntimeAction := do
  match ← str j "op" with
  | "allocate" =>
    fields j ["op", "owner", "scalar", "elements", "layout"]
    return .allocate (← str j "owner") (← Storage.Wire.scalar (← str j "scalar"))
      (← runtimeExtent (← field j "elements")) (← runtimeLayout (← field j "layout"))
  | "move" => fields j ["op", "source", "target"]; return .move (← str j "source") (← str j "target")
  | "drop" => fields j ["op", "owner"]; return .drop (← str j "owner")
  | "borrow" =>
    fields j ["op", "name", "source", "access"]
    return .borrow (← str j "name") (← str j "source") (← Storage.Wire.access (← str j "access"))
  | "release" => fields j ["op", "loan"]; return .release (← str j "loan")
  | "fill" =>
    fields j ["op", "loan", "value"]
    return .fill (← str j "loan") (← Storage.Wire.literal (← field j "value"))
  | "expect" =>
    fields j ["op", "loan", "row", "column", "value"]
    return .expect (← str j "loan") (← size j "row") (← size j "column")
      (← Storage.Wire.literal (← field j "value"))
  | _ => throw "unknown runtime storage operation"

private def parameter (j : Json) : Except String Parameter := do
  let span ← decodeSpan j
  match ← str j "kind" with
  | "runtime_space" =>
    fields j ["kind", "name", "implementation", "dimension", "span"]
    return .runtimeSpace (← str j "name") (← Indexed.Wire.path (← field j "implementation"))
      (← runtimeExtent (← field j "dimension")) span
  | "runtime_basis" =>
    fields j ["kind", "name", "space", "span"]
    return .runtimeBasis (← str j "name") (← str j "space") span
  | "runtime_map" =>
    fields j ["kind", "name", "source", "target", "access", "initializes", "span"]
    return .runtimeMap (← str j "name") (← str j "source") (← str j "target")
      (← Storage.Wire.access (← str j "access")) (← j.getObjValAs? Bool "initializes") span
  | "value" =>
    fields j ["kind", "name", "type", "span"]
    return .value (← str j "name") (← Indexed.Wire.pureType (← field j "type")) span
  | "owned" =>
    fields j ["kind", "name", "type", "span"]
    return .owned (← str j "name") (← Storage.Functions.Wire.ownedType (← field j "type")) span
  | "borrowed" =>
    fields j ["kind", "name", "scalar", "rows", "columns", "access", "initializes", "span"]
    return .borrowed (← str j "name") (← Storage.Wire.scalar (← str j "scalar"))
      (← size j "rows") (← size j "columns") (← Storage.Wire.access (← str j "access"))
      (← j.getObjValAs? Bool "initializes") span
  | "space" =>
    fields j ["kind", "name", "implementation", "dimension", "span"]
    return .space (← str j "name") (← Indexed.Wire.path (← field j "implementation"))
      (← size j "dimension") span
  | "basis" =>
    fields j ["kind", "name", "space", "span"]
    return .basis (← str j "name") (← str j "space") span
  | "involution" =>
    fields j ["kind", "name", "space", "span"]
    return .involution (← str j "name") (← str j "space") span
  | "dual_space" =>
    fields j ["kind", "name", "parent", "span"]
    return .dualSpace (← str j "name") (← str j "parent") span
  | "conjugate_space" =>
    fields j ["kind", "name", "parent", "involution", "span"]
    return .conjugateSpace (← str j "name") (← str j "parent") (← str j "involution") span
  | "derived_basis" =>
    fields j ["kind", "name", "parent", "space", "span"]
    return .derivedBasis (← str j "name") (← str j "parent") (← str j "space") span
  | "metric" =>
    fields j ["kind", "name", "basis", "involution", "orthonormal", "span"]
    return .metric (← str j "name") (← str j "basis") (← str j "involution")
      (← j.getObjValAs? Bool "orthonormal") span
  | "map" =>
    fields j ["kind", "name", "source", "target", "access", "initializes", "span"]
    return .map (← str j "name") (← str j "source") (← str j "target")
      (← Storage.Wire.access (← str j "access")) (← j.getObjValAs? Bool "initializes") span
  | "vector" =>
    fields j ["kind", "name", "basis", "access", "initializes", "span"]
    return .vector (← str j "name") (← str j "basis") (← Storage.Wire.access (← str j "access"))
      (← j.getObjValAs? Bool "initializes") span
  | "owned_map_to" =>
    fields j ["kind", "name", "source", "dimension", "span"]
    return .ownedMapTo (← str j "name") (← str j "source") (← size j "dimension") span
  | "owned_map" =>
    fields j ["kind", "name", "source", "target", "span"]
    return .ownedMap (← str j "name") (← str j "source") (← str j "target") span
  | _ => throw "unknown resource source parameter kind"

private def action (j : Json) : Except String Action := do
  match ← str j "op" with
  | "allocate" =>
    fields j ["op", "owner", "scalar", "elements"]
    return .allocate (← str j "owner") (← Storage.Wire.scalar (← str j "scalar")) (← size j "elements")
  | "move" => fields j ["op", "source", "target"]; return .move (← str j "source") (← str j "target")
  | "drop" => fields j ["op", "owner"]; return .drop (← str j "owner")
  | "borrow" =>
    fields j ["op", "name", "source", "layout", "access"]
    return .borrow (← str j "name") (← str j "source") (← Storage.Wire.layout (← field j "layout"))
      (← Storage.Wire.access (← str j "access"))
  | "release" => fields j ["op", "loan"]; return .release (← str j "loan")
  | "transpose" => fields j ["op", "loan"]; return .transpose (← str j "loan")
  | "fill" =>
    fields j ["op", "loan", "value"]
    return .fill (← str j "loan") (← Storage.Wire.literal (← field j "value"))
  | "store" | "expect" =>
    fields j ["op", "loan", "row", "column", "value"]
    let operation := if (← str j "op") == "store" then Action.store else Action.expect
    return operation (← str j "loan") (← size j "row") (← size j "column")
      (← Storage.Wire.literal (← field j "value"))
  | "copy" => fields j ["op", "source", "target"]; return .copy (← str j "source") (← str j "target")
  | _ => throw "unknown resource source operation"

private def coefficient (j : Json) : Except String Coefficient := do
  match ← str j "kind" with
  | "literal" => fields j ["kind", "value"]; return .literal (← Storage.Wire.literal (← field j "value"))
  | "loan" => fields j ["kind", "loan"]; return .loan (← str j "loan")
  | _ => throw "unknown numerical coefficient kind"

private def optionalCoefficient (j : Json) (name : String) : Except String (Option Coefficient) :=
  match j.getObjVal? name with
  | .error _ => pure none
  | .ok value => some <$> coefficient value

private def runtimeNumerical (j : Json) : Except String RuntimeNumerical := do
  match ← str j "op" with
  | "space" =>
    fields j ["op", "name", "implementation", "dimension"]
    return .space (← str j "name") (← Indexed.Wire.path (← field j "implementation"))
      (← runtimeExtent (← field j "dimension"))
  | "basis" => fields j ["op", "name", "space"]; return .basis (← str j "name") (← str j "space")
  | "map" =>
    fields j ["op", "name", "loan", "source", "target"]
    return .map (← str j "name") (← str j "loan") (← str j "source") (← str j "target")
  | "gemm" =>
    fields j ["op", "left", "right", "output", "mode", "policy", "alpha", "beta"]
    return .gemm (← str j "left") (← str j "right") (← str j "output")
      (← Storage.Wire.gemmMode (← str j "mode")) (← Storage.Wire.numericalPolicy (← str j "policy"))
      (← optionalCoefficient j "alpha") (← optionalCoefficient j "beta")
  | _ => throw "unknown runtime numerical operation"

private def exactInteger (value : String) : Except String Int :=
  match decimalInt? value with | some integer => pure integer | none => throw "Gram entries require exact decimal integers"

private def gram (j : Json) : Except String Storage.Numerical.Gram := do
  match ← str j "kind" with
  | "identity" => fields j ["kind"]; return .identity
  | "scaled_identity" =>
    fields j ["kind", "entry"]
    return .scaledIdentity (← exactInteger (← str j "entry"))
  | "diagonal" =>
    fields j ["kind", "entries"]
    let entries ← array j "entries"
    if entries.length > 4096 then throw "diagonal Gram data exceeds the 4096-entry bound"
    return .diagonal (← entries.mapM fun entry => do exactInteger (← entry.getStr?))
  | _ => throw "unknown declared Gram representation"

private def transform (j : Json) : Except String (Storage.Numerical.Transform String) := do
  match ← str j "kind" with
  | "dual" =>
    fields j ["kind", "source", "target"]
    return .dual (← str j "source") (← str j "target")
  | "conjugate" =>
    fields j ["kind", "source", "target", "involution"]
    return .conjugate (← str j "source") (← str j "target") (← str j "involution")
  | "adjoint" =>
    fields j ["kind", "source_metric", "target_metric"]
    return .adjoint (← str j "source_metric") (← str j "target_metric")
  | _ => throw "unknown typed map transform"

private def evaluation (j : Json) : Except String (Storage.Numerical.Evaluation String) := do
  match ← str j "kind" with
  | "dual" => fields j ["kind"]; return .dual
  | "hermitian" => fields j ["kind", "metric"]; return .hermitian (← str j "metric")
  | _ => throw "unknown vector evaluation"

private def numericalOperation (j : Json) : Except String NumericalOperation := do
  match ← str j "op" with
  | "space" =>
    fields j ["op", "name", "implementation", "dimension"]
    return .space (← str j "name") (← Indexed.Wire.path (← field j "implementation")) (← size j "dimension")
  | "basis" =>
    fields j ["op", "name", "space"]
    return .basis (← str j "name") (← str j "space")
  | "involution" =>
    fields j ["op", "name", "space"]
    return .involution (← str j "name") (← str j "space")
  | "dual_space" =>
    fields j ["op", "name", "parent"]
    return .dualSpace (← str j "name") (← str j "parent")
  | "conjugate_space" =>
    fields j ["op", "name", "parent", "involution"]
    return .conjugateSpace (← str j "name") (← str j "parent") (← str j "involution")
  | "derived_basis" =>
    fields j ["op", "name", "parent", "space"]
    return .derivedBasis (← str j "name") (← str j "parent") (← str j "space")
  | "metric" =>
    fields j ["op", "name", "basis", "involution", "gram"]
    return .metric (← str j "name") (← str j "basis") (← str j "involution") (← gram (← field j "gram"))
  | "adjoint_into" =>
    fields j ["op", "input", "output", "source_metric", "target_metric", "policy"]
    return .adjointInto (← str j "input") (← str j "output") (← str j "source_metric")
      (← str j "target_metric") (← Storage.Wire.numericalPolicy (← str j "policy"))
  | "hermitian_diagonal" =>
    fields j ["op", "left", "right", "output", "metric", "scratch", "layout", "policy"]
    return .hermitianDiagonal (← str j "left") (← str j "right") (← str j "output") (← str j "metric")
      (← str j "scratch") (← Storage.Wire.layout (← field j "layout")) (← Storage.Wire.numericalPolicy (← str j "policy"))
  | "transform" =>
    fields j ["op", "name", "parent", "operation"]
    return .transform (← str j "name") (← str j "parent") (← transform (← field j "operation"))
  | "map" =>
    fields j ["op", "name", "loan", "source", "target"]
    return .map (← str j "name") (← str j "loan") (← str j "source") (← str j "target")
  | "vector" =>
    fields j ["op", "name", "loan", "basis"]
    return .vector (← str j "name") (← str j "loan") (← str j "basis")
  | "conjugate_vector" =>
    fields j ["op", "name", "parent", "basis", "involution"]
    return .conjugateVector (← str j "name") (← str j "parent") (← str j "basis") (← str j "involution")
  | "evaluate" =>
    fields j ["op", "left", "right", "output", "operation", "mode", "policy", "alpha", "beta"]
    return .evaluate (← str j "left") (← str j "right") (← str j "output") (← evaluation (← field j "operation"))
      (← Storage.Wire.gemmMode (← str j "mode")) (← Storage.Wire.numericalPolicy (← str j "policy"))
      (← optionalCoefficient j "alpha") (← optionalCoefficient j "beta")
  | "owned_map" =>
    fields j ["op", "name", "owner", "layout", "source", "target"]
    return .ownedMap (← str j "name") (← str j "owner") (← Storage.Wire.layout (← field j "layout"))
      (← str j "source") (← str j "target")
  | "pack_map" =>
    fields j ["op", "name", "owner"]
    return .packMap (← str j "name") (← str j "owner")
  | "unpack_map" =>
    fields j ["op", "package", "space", "basis", "owner"]
    return .unpackMap (← str j "package") (← str j "space") (← str j "basis") (← str j "owner")
  | "owned_view" =>
    fields j ["op", "name", "loan", "owner"]
    return .ownedView (← str j "name") (← str j "loan") (← str j "owner")
  | "borrow_owned" =>
    fields j ["op", "name", "owner", "access"]
    return .borrowOwned (← str j "name") (← str j "owner") (← Storage.Wire.access (← str j "access"))
  | "gemm" =>
    fields j ["op", "left", "right", "output", "mode", "policy", "alpha", "beta"]
    return .gemm (← str j "left") (← str j "right") (← str j "output")
      (← Storage.Wire.gemmMode (← str j "mode")) (← Storage.Wire.numericalPolicy (← str j "policy"))
      (← optionalCoefficient j "alpha") (← optionalCoefficient j "beta")
  | _ => throw "unknown numerical source operation"

private def tensorOperation (j : Json) : Except String (Storage.Tensor.Operation String) := do
  match ← str j "op" with
  | "view" =>
    fields j ["op", "name", "loan", "axes", "grouping"]
    let axes ← array j "axes"
    unless 1 ≤ axes.length && axes.length ≤ 3 do throw "tensor requires one to three axes"
    let grouping ← field j "grouping"
    fields grouping ["order", "split"]
    let order ← array grouping "order"
    unless order.length == axes.length do throw "tensor grouping rank differs from axes"
    let order ← order.mapM fun value => do
      let index ← value.getNat?
      if index ≥ 3 then throw "tensor grouping axis exceeds rank bound"
      return index
    return .view (← str j "name") (← str j "loan") (← axes.mapM Json.getStr?) ⟨order, ← size grouping "split"⟩
  | "cached_pack" =>
    fields j ["op", "name", "source", "target"]
    return .cachedPack (← str j "name") (← str j "source") (← str j "target")
  | "cached_contract3" =>
    fields j ["op", "cache", "left", "right", "output", "policy"]
    return .cachedContract3 (← str j "cache") (← str j "left") (← str j "right") (← str j "output")
      (← Storage.Wire.numericalPolicy (← str j "policy"))
  | "pack" =>
    fields j ["op", "source", "target"]
    return .pack (← str j "source") (← str j "target")
  | "contract3" =>
    fields j ["op", "left", "right", "output", "policy"]
    return .contract3 (← str j "left") (← str j "right") (← str j "output")
      (← Storage.Wire.numericalPolicy (← str j "policy"))
  | _ => throw "unknown tensor operation"

private def networkPort (j : Json) : Except String Storage.TensorNetwork.Port := do
  fields j ["occurrence", "role"]
  let role ← match ← str j "role" with
    | "input" => pure Storage.TensorNetwork.Role.input
    | "output" => pure .output
    | _ => throw "network port role must be input (algebraic dual) or output (vector)"
  return ⟨← str j "occurrence", role⟩

private def networkGraph (j : Json) : Except String (Storage.TensorNetwork.Graph String) := do
  fields j ["occurrences", "edges", "inputs", "outputs"]
  let occurrences ← array j "occurrences"
  let edges ← array j "edges"
  let inputs ← array j "inputs"
  let outputs ← array j "outputs"
  unless occurrences.length == 2 && edges.length == 1 && inputs.length == 1 && outputs.length == 1 do
    throw "two-map network requires two occurrences, one edge and explicit input/output boundaries"
  let occurrences ← occurrences.mapM fun node => do
    fields node ["name", "value"]
    return Storage.TensorNetwork.Occurrence.mk (← str node "name") (← str node "value")
  let edges ← edges.mapM fun edge => do
    fields edge ["dual", "primal"]
    return Storage.TensorNetwork.Edge.mk (← networkPort (← field edge "dual")) (← networkPort (← field edge "primal"))
  return ⟨occurrences, edges, ← inputs.mapM networkPort, ← outputs.mapM networkPort⟩

/-- Remove a field before passing the remaining fields to a strict decoder. -/
def without (j : Json) (key : String) : Except String Json := do
  return Json.mkObj ((← j.getObj?).toArray.toList.filter (·.1 != key))

private def treePort (j : Json) : Except String Storage.TensorTree.Port := do
  fields j ["occurrence", "axis"]
  let axis ← size j "axis"
  if axis ≥ 3 then throw "tree port axis exceeds rank-three bound"
  return ⟨← str j "occurrence", axis⟩

private def treeGraph (j : Json) : Except String (Storage.TensorTree.Graph String) := do
  fields j ["occurrences", "edges", "boundary"]
  let occurrences ← array j "occurrences"
  let edges ← array j "edges"
  let boundary ← array j "boundary"
  unless 2 ≤ occurrences.length && occurrences.length ≤ 64 && edges.length + 1 == occurrences.length &&
      (1 ≤ boundary.length && boundary.length ≤ 3) do throw "tree exceeds bounded occurrence/edge/boundary profile"
  let occurrences ← occurrences.mapM fun node => do
    fields node ["name", "value"]
    return Storage.TensorTree.Occurrence.mk (← str node "name") (← str node "value")
  let edges ← edges.mapM fun edge => do
    fields edge ["name", "dual", "primal"]
    return Storage.TensorTree.Edge.mk (← str edge "name") (← treePort (← field edge "dual")) (← treePort (← field edge "primal"))
  return ⟨occurrences, edges, ← boundary.mapM treePort⟩

private def treeStep (j : Json) : Except String (Storage.TensorTree.PlanStep String Action) := do
  match ← str j "kind" with
  | "action" => fields j ["kind", "action"]; return .action (← action (← field j "action"))
  | "view" =>
    fields j ["kind", "name", "loan", "axes", "grouping"]
    let operation ← tensorOperation ((← without j "kind").setObjVal! "op" (.str "view"))
    match operation with
    | .view name loan axes grouping => return .view name loan axes grouping
    | _ => throw "tree tensor construction must be a view"
  | "regroup" => fields j ["kind", "component", "target"]; return .regroup (← str j "component") (← str j "target")
  | "rebind" => fields j ["kind", "component", "view"]; return .rebind (← str j "component") (← str j "view")
  | "join" =>
    fields j ["kind", "name", "edge", "left", "right", "output"]
    return .join (← str j "name") (← str j "edge") (← str j "left") (← str j "right") (← str j "output")
  | _ => throw "unknown explicit tree plan step"

/-- The optional places of the parts of a tree: one span for each part. -/
private def treePlaces (first : Json) (graph : Storage.TensorTree.Graph String) (steps : Nat) :
    Except String (Json × TreePlaces) := do
  let some raw := (first.getObjVal? "places").toOption | return (first, {})
  fields raw ["occurrences", "edges", "boundary", "plan"]
  let spans (key : String) (count : Nat) : Except String (List Span) := do
    let values ← array raw key
    unless values.length == count do throw s!"tree places have another number of {key} than the tree"
    values.mapM fun value => decodeSpan (Json.mkObj [("span", value)])
  return (← without first "places", ⟨← spans "occurrences" graph.occurrences.length,
    ← spans "edges" graph.edges.length, ← spans "boundary" graph.boundary.length, ← spans "plan" steps⟩)

private def realizationPaths (j : Json) (span : Span) :
    Except String (Indexed.Source.Path × List Indexed.Source.Path) := do
  let raw ← array j "arguments"
  if raw.length > 3 then throw "a realization operation takes at most three arguments"
  let callee ← Indexed.Wire.path (← field j "callee")
  let args ← raw.mapM Indexed.Wire.path
  let mut finish := span.start
  let mut place := span
  for p in callee :: args do
    if p.span.start < finish || p.span.start ≥ p.span.end || p.span.end > span.end ||
        p.span.line < place.line || (p.span.line == place.line && p.span.column < place.column) then
      throw "realization paths must occur in source order within their statement"
    finish := p.span.end
    place := p.span
  return (callee, args)

private def numericalRepresentation : Json → Except String FloatRepresentation
  | .str "real32" => pure .real32
  | .str "real64" => pure .real64
  | .str "complex32" => pure .complex32
  | .str "complex64" => pure .complex64
  | _ => throw "unknown numerical representation"

private def statements : Nat → List Json → Except String (List Statement)
  | _, [] => pure []
  | 0, _ :: _ => throw "resource source exceeds decoding depth bound"
  | fuel + 1, first :: rest => do
    let span ← decodeSpan first
    let statement ← match ← str first "kind" with
      | "affine_realization" =>
        fields first ["kind", "callee", "representation", "dimension", "result", "span"]
        let callee ← Indexed.Wire.path (← field first "callee")
        let rep ← numericalRepresentation (← field first "representation")
        let n ← first.getObjValAs? Nat "dimension"
        unless n ≤ Limits.algebraGenerators do throw "affine wrapper exceeds the coordinate limit"
        pure (.affineRealization callee ⟨rep, n, span⟩ (← str first "result"))
      | "realization" =>
        fields first ["kind", "callee", "representation", "arguments", "result", "into", "span"]
        let (callee, arguments) ← realizationPaths first span
        let representation : Option FloatRepresentation ← match ← field first "representation" with
          | .null => pure none
          | value => some <$> numericalRepresentation value
        pure (.realization callee representation arguments (← str first "result") (← first.getObjValAs? Bool "into") span)
      | "runtime" =>
        fields first ["kind", "action", "span"]
        pure (.runtime (← runtimeAction (← field first "action")) span)
      | "runtime_numerical" =>
        fields first ["kind", "operation", "span"]
        pure (.runtimeNumerical (← runtimeNumerical (← field first "operation")) span)
      | "action" =>
        fields first ["kind", "action", "span"]
        pure (.action (← action (← field first "action")) span)
      | "tree" =>
        let plan ← array first "plan"
        unless plan.length ≤ 1024 do throw "tree plan exceeds 1024 explicit steps"
        let graph ← treeGraph (← field first "graph")
        let (first, places) ← treePlaces first graph plan.length
        fields first ["kind", "graph", "output", "policy", "plan", "span"]
        pure (.tree graph (← str first "output")
          (← Storage.Wire.numericalPolicy (← str first "policy")) (← plan.mapM treeStep) places span)
      | "tensor" =>
        fields first ["kind", "operation", "span"]
        pure (.tensor (← tensorOperation (← field first "operation")) span)
      | "network" =>
        fields first ["kind", "graph", "output", "policy", "span"]
        pure (.network (← networkGraph (← field first "graph")) (← str first "output")
          (← Storage.Wire.numericalPolicy (← str first "policy")) span)
      | "numerical" =>
        fields first ["kind", "operation", "span"]
        pure (.numerical (← numericalOperation (← field first "operation")) span)
      | "fill_value" =>
        fields first ["kind", "loan", "value", "span"]
        pure (.write (← str first "loan") none
          (← Indexed.Wire.expression Limits.sourceNesting (← field first "value")) span)
      | "store_value" =>
        fields first ["kind", "loan", "row", "column", "value", "span"]
        pure (.write (← str first "loan") (some (← size first "row", ← size first "column"))
          (← Indexed.Wire.expression Limits.sourceNesting (← field first "value")) span)
      | "load" =>
        fields first ["kind", "name", "type", "loan", "row", "column", "span"]
        pure (.load (← str first "name") (← Indexed.Wire.pureType (← field first "type"))
          (← str first "loan") (← size first "row") (← size first "column") span)
      | "value" =>
        fields first ["kind", "name", "type", "body", "span"]
        pure (.value (← str first "name") (← Indexed.Wire.pureType (← field first "type"))
          (← Indexed.Wire.block Limits.sourceNesting (← field first "body")) span)
      | "call_value" =>
        fields first ["kind", "callee", "arguments", "results", "value", "type", "span"]
        pure (.callValue (← Indexed.Wire.namedPath (← str first "callee") span)
          (← (← array first "arguments").mapM Json.getStr?) (← (← array first "results").mapM Json.getStr?)
          (← str first "value") (← Indexed.Wire.pureType (← field first "type")) span)
      | "branch_value" =>
        fields first ["kind", "condition", "yes", "no", "span"]
        pure (.branchValue (← str first "condition")
          (← statements fuel (← array first "yes")) (← statements fuel (← array first "no")) span)
      | "call" =>
        fields first ["kind", "callee", "arguments", "results", "span"]
        pure (.call (← Indexed.Wire.namedPath (← str first "callee") span)
          (← (← array first "arguments").mapM Json.getStr?)
          (← (← array first "results").mapM Json.getStr?) span)
      | "branch" =>
        fields first ["kind", "condition", "yes", "no", "span"]
        pure (.branch (← first.getObjValAs? Bool "condition")
          (← statements fuel (← array first "yes")) (← statements fuel (← array first "no")) span)
      | _ => throw "unknown resource source statement"
    return statement :: (← statements fuel rest)

private def resultType (j : Json) : Except String (Storage.Functions.ResultType String) := do
  match j.getObjVal? "kind" with
  | .error _ => return .owned (← Storage.Functions.Wire.ownedType j)
  | .ok _ =>
    match ← str j "kind" with
    | "owned_map" =>
      fields j ["kind", "source", "target"]
      return .ownedMap (← str j "source") (← str j "target")
    | "owned_map_to" =>
      fields j ["kind", "source", "dimension"]
      return .ownedMapTo (← str j "source") (← size j "dimension")
    | _ => throw "unknown resource result type"

def function (j : Json) : Except String Function := do
  fields j ["name", "parameters", "results", "body", "value_type", "value_body", "span", "public"]
  let results ← (← array j "results").mapM fun result => do
    fields result ["name", "type"]
    return (← str result "name", ← resultType (← field result "type"))
  return {
    name := ← str j "name", parameters := ← (← array j "parameters").mapM parameter, results,
    body := ← statements 4096 (← array j "body"), valueType := ← Indexed.Wire.pureType (← field j "value_type"),
    valueBody := ← Indexed.Wire.block Limits.sourceNesting (← field j "value_body"),
    isPublic := ← j.getObjValAs? Bool "public", span := ← decodeSpan j }

/-- The optional `observations` of a pure function (#836): a nonempty array of
`{"statement", "label"}` objects, by the function's name, and the function
without them. -/
def observedFunction (j : Json) :
    Except String (Json × Option (String × List Indexed.Core.Observation)) := do
  match j.getObjVal? "observations" with
  | .error _ => return (j, none)
  | .ok value =>
    let entries ← value.getArr?
    if entries.isEmpty then throw "an observation list must not be empty"
    let observations ← entries.toList.mapM fun entry => do
      fields entry ["statement", "label"]
      return ({ statement := ← size entry "statement", label := ← entry.getObjValAs? (Option String) "label" } :
        Indexed.Core.Observation)
    return (← without j "observations", some (← str j "name", observations))

/-- A module without the observations of its functions, and the observations
(#836). The strict decoder of functions then reads the functions without
them. -/
def observedModule (j : Json) :
    Except String (Json × List (String × List Indexed.Core.Observation)) := do
  let functions ← (← array j "functions").mapM observedFunction
  return (j.setObjVal! "functions" (toJson (functions.map (·.1))), functions.filterMap (·.2))

/-- The rows of a module's pure functions as the pure decoder reads them,
without their observations. -/
def functionRows (j : Json) : Except String (List Json) := do
  let (j, _) ← observedModule j
  array (← without j "resource_functions") "functions"

/-- A module whose pure function rows `functions` decodes. -/
def moduleWith (functions : List Json → Except String (List Indexed.FunctionSource.Function))
    (j : Json) : Except String Module := do
  let (j, observations) ← observedModule j
  let pureModule ← Indexed.Wire.moduleWith functions (← without j "resource_functions")
  return ⟨pureModule, ← (← optionalArray j "resource_functions").mapM function, observations⟩

def module (j : Json) : Except String Module :=
  moduleWith (·.mapM Indexed.Wire.function) j

/-- Two decoders that agree on the module's pure function rows decode the
module alike (#1061). -/
theorem moduleWith_congr {F G : List Json → Except String (List Indexed.FunctionSource.Function)}
    {j : Json} (agree : ∀ rows, functionRows j = .ok rows → F rows = G rows) :
    moduleWith F j = moduleWith G j := by
  unfold moduleWith
  unfold functionRows at agree
  cases observed : observedModule j with
  | error e => simp [bind, Except.bind]
  | ok pair =>
    obtain ⟨j', observations⟩ := pair
    cases stripped : without j' "resource_functions" with
    | error e => simp [stripped, bind, Except.bind]
    | ok j'' =>
      have same := Indexed.Wire.moduleWith_congr (F := F) (G := G) (j := j'')
        fun rows found => agree rows (by simp [observed, stripped, found, bind, Except.bind])
      simp [stripped, same, bind, Except.bind]

def package (j : Json) : Except String Package := do
  let modules ← (← array j "modules").mapM module
  let metadata ← Indexed.Wire.packageMetadata j
  return ⟨metadata.id, metadata.dependencies, modules, metadata.geometryCompat⟩

/-- Whether `packages`, with `root`, is the request that the frontend writes
for a flat unit: one package with the identity `flatPackageId`, which is
the root, without dependencies or a `geometry_compat` export, whose one module
is the public root module with the synthetic zero-width span at the origin. -/
def flatRequest (root : String) (packages : List Package) : Bool :=
  match packages with
  | [pkg] => root == flatPackageId.source && pkg.id == flatPackageId && pkg.dependencies.isEmpty &&
      pkg.geometryCompat.isNone &&
      match pkg.modules with
      | [m] => m.pureModule.module.path.isEmpty && m.pureModule.module.isPublic &&
          m.pureModule.module.span == ({} : Span)
      | _ => false
  | _ => false

/-- A request carries a reserved package source (`reservedSource`) as a package,
a dependency target or its root only as the request of a flat unit
(`flatRequest`). Any other use of one is an error (#762). -/
def reservedIdentities (root : String) (packages : List Package) : Except String Unit := do
  let reserved := reservedSource root || packages.any fun pkg =>
    reservedSource pkg.id.source || pkg.dependencies.any (reservedSource ·.target)
  if reserved && !flatRequest root packages then
    throw "a package source that begins with 'vastitas:compat:' is reserved for the compatibility packages of the kernel; a request names one only as the package of a flat unit"

/-- The optional field `legacy_geometry` (#533): absent, or the JSON boolean
`true`, which asks for the compatibility profile of the legacy geometry. -/
private def legacyGeometry (j : Json) : Except String Bool :=
  match j.getObjVal? "legacy_geometry" with
  | .error _ => pure false
  | .ok (.bool true) => pure true
  | .ok _ => throw "the field 'legacy_geometry' must be the JSON boolean true"

/-- The profile that `legacy_geometry` asks for is the program's one
`geometry_compat` export, so no package of the request may have one. -/
private def profileConflict (packages : List Package) : Except String Unit := do
  if let some pkg := packages.find? (·.geometryCompat.isSome) then
    throw s!"the field 'legacy_geometry' supplies the compatibility profile, so the package '{pkg.id.name}' cannot have a 'geometry_compat' export"

/-- The public request header before any package body is decoded. -/
structure RequestFields where
  file : String
  root : String
  legacyGeometry : Bool
  packages : List Json

def requestFields (j : Json) : Except String RequestFields := do
  fields j ["version", "file", "root", "root_source", "packages", "legacy_geometry", "expected_function_revision"]
  let version ← j.getObjValAs? Nat "version"
  if version != currentProtocol then throw s!"expected protocol {currentProtocol}"
  return ⟨← str j "file", ← str j "root", ← legacyGeometry j, ← array j "packages"⟩

def decodeFields (j : Json) : Except String Program := do
  let h ← requestFields j
  return {file := h.file, root := h.root, packages := ← h.packages.mapM package, legacyGeometry := h.legacyGeometry}

def operatorNames (raw : Program) : Except String (List String) := do
  if raw.legacyGeometry then profileConflict raw.packages
  raw.valueFamilies.mapError (·.message)

abbrev physicalFileIndex := ManifestBindings.physicalFileIndex
abbrev manifestFile? := ManifestBindings.manifestFile?

def mismatchedManifest? (layout : PhysicalSources.Layout) (p : Program) : Option Package :=
  if p.root == flatPackageId.source then none else
  let index := physicalFileIndex layout
  p.packages.find? fun pkg =>
    ((manifestFile? layout index pkg.id.source).bind fun file => ManifestMetadata.read? file.text) !=
      some ⟨pkg.id.name, pkg.id.version, currentEdition⟩

/-- Check the manifest of each physical package and the mathematical declarations of its modules. -/
def exactSources (j : Json) (p : Program) : Except String Unit := do
  let layout ← PhysicalSources.layout j
  if let some pkg := mismatchedManifest? layout p then
    throw s!"manifest {toJson pkg.id.source} must declare package.root and match the wire package name, version and package.edition = \"{currentEdition}\""
  ExactModelSource.check layout p

/-- Decode every package and body, check reserved identities and resolve the operator profile. -/
def sourceCandidate (j : Json) : Except String Program := do
  let raw ← decodeFields j
  reservedIdentities raw.root raw.packages
  let names ← operatorNames raw
  return {raw with operatorValues := names}

def program (j : Json) : Except String Program := do
  let p ← sourceCandidate j
  exactSources j p
  return p

theorem checks_of_program {j : Json} {p : Program} (h : program j = .ok p) :
    reservedIdentities p.root p.packages = .ok () ∧ exactSources j p = .ok () := by
  cases hd : decodeFields j with
  | error msg => simp [program, sourceCandidate, hd, bind, Except.bind] at h
  | ok raw =>
    cases hr : reservedIdentities raw.root raw.packages with
    | error msg => simp [program, sourceCandidate, hd, hr, bind, Except.bind] at h
    | ok _ =>
      cases hn : operatorNames raw with
      | error msg => simp [program, sourceCandidate, hd, hr, hn, bind, Except.bind] at h
      | ok names =>
        cases hs : exactSources j {raw with operatorValues := names} with
        | error msg => simp [program, sourceCandidate, hd, hr, hn, hs, bind, Except.bind, pure, Except.pure] at h
        | ok _ =>
          have eq : {raw with operatorValues := names} = p := by
            simpa [program, sourceCandidate, hd, hr, hn, hs, bind, Except.bind, pure, Except.pure] using h
          exact eq ▸ ⟨hr, hs⟩

theorem exactSources_of_program {j : Json} {p : Program} (h : program j = .ok p) :
    exactSources j p = .ok () := (checks_of_program h).2

/-- The namespace work of the body passes that ran: those of the pure program
and, when the program has resource fragments, the passes with them. Without
fragments `ResourceSource.check` reuses the pure program's passes
(`ResourcePure.reuse`), which are charged once (#533). -/
def namespaceUnits {p : Program} {requireMain : Bool} (checked : Checked p requireMain) : Nat :=
  checked.pureProgram.namespaceUnits +
    if p.pureFragments.isEmpty then 0 else
      checked.values.audit.lowered.namespaceWork.val + checked.values.executable.lowered.namespaceWork.val

private def overField (key : String) (change : Json → Json) : Json → Json
  | .obj fields => match fields.get? key with
    | some value => .obj (fields.insert key (change value))
    | none => .obj fields
  | other => other

private def overItems (change : Json → Json) : Json → Json
  | .arr items => .arr (items.map change)
  | other => other

/-- A resource statement without the places of a tree, which only diagnostics
read (`treePlaces`). The arms of a branch hold statements too. -/
private def withoutPlaces : Nat → Json → Json
  | 0, statement => statement
  | fuel + 1, statement =>
    let kind := (str statement "kind").toOption
    if kind == some "tree" then
      match statement with
      | .obj fields => .obj (fields.erase "places")
      | other => other
    else if kind == some "branch" || kind == some "branch_value" then
      let arm := overItems (withoutPlaces fuel)
      overField "yes" arm (overField "no" arm statement)
    else statement

/-- A request without the places of its trees. -/
private def requestWithoutPlaces (json : Json) : Json :=
  let body := overField "body" (overItems (withoutPlaces 4096))
  let module := overField "resource_functions" (overItems body)
  overField "packages" (overItems (overField "modules" (overItems module))) json

/-- Remove only the replay witness; a revision never contains its own witness. -/
def revisionInput (json : Json) : Json :=
  match json with
  | .obj fields => .obj (fields.erase "expected_function_revision")
  | other => other

/-- The part of a revision that a replay compares: all but the places of the
trees in its input. Version 0.1.3 recorded no places, so its revision of an
unchanged program stays acceptable (#1187). -/
def comparedRevision (revision : Json) : Json := overField "input" requestWithoutPlaces revision

def RevisionMatches (json : Json) {p : Program} {requireMain : Bool}
    (checked : Checked p requireMain) : Prop :=
  match json.getObjVal? "expected_function_revision" with
  | .error _ => True
  | .ok expected =>
    let actual := FunctionRevision.artifact (revisionInput json) checked
    FunctionRevision.bounded expected = true ∧ FunctionRevision.bounded actual = true ∧
      (comparedRevision expected).compress = (comparedRevision actual).compress

instance {json : Json} {p : Program} {requireMain : Bool} {checked : Checked p requireMain} :
    Decidable (RevisionMatches json checked) := by unfold RevisionMatches; split <;> infer_instance

/-- Resolve a written implementation, classification or indexed family with the namespace used
by the body checker. The entry carries its physical package and module owner. -/
def definitionEntry? (index : Namespace.Indexed) (owner : Indexed.DeclId) :
    Indexed.Source.Body → Option (Indexed.Source.ResolveM Indexed.Entry)
  | .implementation marker repr caps => some (do
    let markerId ← Indexed.Source.resolveMarker index owner.scope marker
    let representation ← Indexed.Source.resolveRepresentation index owner.scope repr
    return ⟨owner, .implementation markerId representation caps⟩)
  | .classification parents domain => some (do
    let parentIds ← parents.mapM (Indexed.Source.resolveId index owner.scope)
    let implementations ← domain.mapM (Indexed.Source.resolveId index owner.scope)
    return ⟨owner, .classification parentIds implementations⟩)
  | .family family => some (do
    let params ← family.parameters.mapM (Indexed.Source.resolveParameter index owner.scope)
    return ⟨owner, .family ⟨params, family.constraints, family.representation⟩⟩)
  | _ => none

def writtenDefinitionActions {α : Type} (input : Program) (index : Namespace.Indexed)
    (select : Namespace.Indexed → Indexed.DeclId → Indexed.Source.Body → Option (Indexed.Source.ResolveM α)) :
    List (Namespace.Result α) :=
  input.packages.flatMap fun pkg => pkg.modules.flatMap fun m => m.pureModule.declarations.filterMap fun d =>
    let owner := (⟨⟨pkg.id, m.pureModule.module.path⟩, d.name⟩ : Indexed.DeclId)
    (select index owner d.body).map fun action => action.run' []

abbrev writtenDefinitions (input : Program) (index : Namespace.Indexed) :=
  writtenDefinitionActions input index definitionEntry?

def packageShape? (index : Namespace.Indexed) (owner : Indexed.DeclId) :
    Indexed.Source.Body → Option (Indexed.Source.ResolveM Indexed.Core.NamedPackage)
  | .package cases => some (do return ⟨owner, ← cases.mapM (Indexed.Source.resolveShape index owner.scope)⟩)
  | _ => none

def resolvedSublist {α : Type} [BEq α] (actions : List (Namespace.Result α)) (actual : List α) : Bool :=
  match actions.mapM id with
  | .ok entries => entries.isSublist actual
  | .error _ => false

def packageShapesMatch {input : Program} {main : Bool} (checked : Checked input main) : Bool :=
  resolvedSublist (writtenDefinitionActions input checked.pureProgram.compiler.input.body.index packageShape?)
    checked.pureProgram.compiled.core.module.declarations.packages

/-- The finite surface forms with a single persistent entry in the indexed Core
environment. Selecting by constructor avoids building token lists during replay. -/
def finiteBody : Indexed.Source.Body → Bool
  | .finiteCarrier .. | .finiteTable .. | .composableTable ..
  | .categorySchema | .functorSchema | .isoSchema | .natTransSchema | .monadSchema | .kleisliSchema ..
  | .finiteCategory .. | .finiteOpposite .. | .finiteFunctor .. | .finiteIso ..
  | .finiteNatTrans .. | .finiteMonad .. | .finiteKleisli .. => true
  | _ => false

theorem finiteBody_eq_form (d : Indexed.Source.Declaration) :
    finiteBody d.body = (FiniteSourceFiles.form d).isSome := by
  cases h : d.body <;> simp [finiteBody, FiniteSourceFiles.form, h]

def finiteDeclarations (input : Program) : List (Indexed.DeclId × Indexed.Source.Declaration) :=
  input.packages.flatMap fun pkg => pkg.modules.flatMap fun m =>
    m.pureModule.declarations.filterMap fun d =>
      if finiteBody d.body then some (⟨⟨pkg.id, m.pureModule.module.path⟩, d.name⟩, d) else none

/-- Resolve this one declaration using the same nominal projection cache for
the entire input. The resulting entry includes the ordered tags, rows or
instance fields and its declaring owner. -/
def resolveFiniteEntry (index : Namespace.Indexed) (graphs : Indexed.Source.GraphSources)
    (cache : Indexed.Source.ProjectionCache) (owned : Indexed.DeclId × Indexed.Source.Declaration) :
    Namespace.Result Indexed.Entry := do
  let (owner, d) := owned
  let env ← (Indexed.Source.resolveBody index graphs cache owner d.span d.body ⟨[], [], []⟩).run' []
  let [entry] := env.indexed | Namespace.problem d.span "E_MODULE_SOURCE" "expected one finite declaration"
  return entry

def coreFiniteEntries (actual : Indexed.Environment) : Indexed.Environment :=
  actual.filter fun e => match e.declaration with
    | .finiteCarrier .. | .finiteTable .. | .composableTable ..
    | .categorySchema | .functorSchema | .isoSchema | .natTransSchema | .monadSchema | .kleisliSchema ..
    | .finiteCategory .. | .finiteOpposite .. | .finiteFunctor .. | .finiteIso ..
    | .finiteNatTrans .. | .finiteMonad .. | .finiteKleisli .. => true
    | _ => false

def resolveFiniteEntries (index : Namespace.Indexed) (decls : List (Indexed.DeclId × Indexed.Source.Declaration)) :
    Namespace.Result Indexed.Environment := do
  if decls.isEmpty then return []
  let graphs := Indexed.Source.graphSources decls
  let cache ← (Indexed.Source.buildProjectionCache index graphs decls).run' []
  decls.mapM (resolveFiniteEntry index graphs cache)

def finiteEntriesMatch (index : Namespace.Indexed) (decls : List (Indexed.DeclId × Indexed.Source.Declaration))
    (actual : Indexed.Environment) : Bool :=
  match resolveFiniteEntries index decls with
  | .error _ => false
  | .ok entries => entries == coreFiniteEntries actual

/-- Check against the exact final Core consumed by emission. Other kinds of
declarations and synthetic packages may occur between the physical entries. -/
def definitionsMatch {input : Program} {main : Bool} (checked : Checked input main) : Bool :=
  let index := checked.pureProgram.compiler.input.body.index
  let actual := checked.pureProgram.compiled.core.module.declarations.indexed
  resolvedSublist (writtenDefinitions input index) actual &&
    finiteEntriesMatch index (finiteDeclarations input) actual

/-- Look only in the root module of the root package. A dependency or a
nested module may publish a function named main without making the root an executable. -/
def _root_.VastitasKernel.ResourceSource.Program.declaresEntry (p : ResourceSource.Program) : Bool :=
  p.packages.any fun pkg => pkg.id.source == p.root && pkg.modules.any fun m =>
    m.pureModule.module.path.isEmpty && (m.pureModule.functions.any (·.name == "main") ||
      m.functions.any (·.name == "main"))

structure CheckedInput (json : Json) (requireMain : Bool) where
  input : Program
  decoded : program json = .ok input
  checked : Checked input requireMain
  accepted : ResourceSource.check input requireMain = .ok checked
  assemblySource : AssemblySource.Corresponds json checked.pureProgram.authority.headers.assembled.prepared.core.assembly
  editSources : EditSourceFiles.check json input = .ok ()
  definitionEntries : definitionsMatch checked = true
  packageShapes : packageShapesMatch checked = true
  revisionMatches : RevisionMatches json checked
  /-- The price of the request's JSON, in which the compatibility profile of
  `legacy_geometry` has no part, and the checked passes. -/
  namespaceReceipt : Namespace.RequestReceipt input.pureProgram.source.headers.indexed json (namespaceUnits checked)

/-- Continue admission from the exact decoded request so that choosing the
entry rule never requires a second source scan. -/
def checkDecoded {json : Json} {input : Program} (decoded : program json = .ok input)
    (requireMain : Bool) : Except Diagnostic (CheckedInput json requireMain) :=
  match Namespace.checkRequest input.pureProgram.source.headers.indexed json
      (fun _ => ResourceSource.check input requireMain) namespaceUnits with
  | .error diagnostic => .error diagnostic
  | .ok result => do
    let assembly ← AssemblySource.check json result.value.pureProgram.authority.headers.assembled.prepared.core.assembly
    match edits : EditSourceFiles.check json input with
    | .error diagnostic => .error diagnostic
    | .ok () =>
      if definitions : definitionsMatch result.value = true ∧ packageShapesMatch result.value = true then
        if h : RevisionMatches json result.value then
          .ok ⟨input, decoded, result.value, result.accepted, assembly, edits, definitions.1, definitions.2, h, result.receipt⟩
        else .error { code := "E_FUNCTION_REVISION", message := "supplied function revision differs from the checked input or its selected methods" }
      else .error { code := "E_MODULE_SOURCE", message := "source indexed definition differs from the returned Core" }

def check (json : Json) (requireMain : Bool) : Except Diagnostic (CheckedInput json requireMain) :=
  match decoded : program json with
  | .error message => .error {code := "E_PROTOCOL", message}
  | .ok _ => checkDecoded decoded requireMain

theorem check_of_decoded {json : Json} {input : Program} (decoded : program json = .ok input) (main : Bool) :
    check json main = checkDecoded decoded main := by
  unfold check
  split
  · rename_i _ h
    simp [decoded] at h
  · rename_i _ h
    cases Except.ok.inj (h.symm.trans decoded)
    rfl

end VastitasKernel.ResourceSource.Wire
