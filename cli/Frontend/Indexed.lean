import cli.Frontend.Polynomial

/-! `indexed` declarations. The frontend reads their shape and transports it:
every name, law, bound and certificate is checked by the kernel, which receives
the fields in the order written here. -/
namespace Vastitas.Frontend

/-- One argument of an indexed primitive. Its name is the field of the wire. A
selection is written `, keyword = value`, and no value of it is ever chosen by
default. -/
inductive PrimitiveArgument where
  | path (field : String)
  | object (field : String)
  | coordinate (field : String)
  | basis (field : String)
  | polynomial (field : String)
  | natural (field : String)
  | mode (field : String)
  | select (field what : String) (keyword : String := field)
  | element (field what : String)

/-- The kernel's `families` give the operations, the fields and their kinds.
`cli/Frontend/Tests.lean` compares this table with them. The table adds only how
the source spells each argument. -/
def primitives : List (String × List PrimitiveArgument) :=
  let paths := List.map PrimitiveArgument.path
  let frames := [.select "source" "an explicit source frame", .select "target" "an explicit target frame"]
  let frame := [.select "frame" "an explicit frame"]
  let metric := .select "metric" "an explicit metric" "using"
  let branch := [.select "branch" "an explicit branch"]
  let entry := [.basis "row", .basis "column"]
  let element := [.path "map_family", .select "spectrum" "an explicit spectrum",
    .element "element" "an explicit element"]
  [("descriptor", paths ["implementation"]),
   ("global", paths ["declaration"]),
   ("origin", .object "domain" :: paths ["point_family", "base_object"]),
   ("identity", .object "domain" :: paths ["map_family"]),
   ("dim", [.object "domain"]),
   ("compose", paths ["map_family"]),
   ("apply", paths ["map_family", "point_family"]),
   ("relative_compose", paths ["family"]),
   ("relative_equal", paths ["family"]),
   ("relative_view", paths ["family", "source", "target"]),
   ("relative_coefficient",
     paths ["family", "source", "target"] ++ [.coordinate "coordinate", .polynomial "monomial"]),
   ("relative_int_point", paths ["family", "object", "base"]),
   ("relative_pair", paths ["family", "fiber"]),
   ("smooth_compose", paths ["family"]),
   ("smooth_equal", paths ["family"]),
   ("smooth_composite", paths ["family"]),
   ("smooth_int_point", paths ["family", "object", "point"]),
   ("fiber_vector", paths ["family", "map_family", "object"]),
   ("fiber_at", paths ["family", "map_family"]),
   ("fiber_equal", paths ["family"]),
   ("fiber_component", paths ["family", "object"] ++ [.coordinate "coordinate"]),
   ("fiber_pairing", paths ["cotangent", "tangent"]),
   ("cotangent_pullback", paths ["map_family", "cotangent"] ++ [.mode "mode"]),
   ("differential", paths ["map_family", "cotangent", "line"]),
   ("linearize", paths ["map_family", "tape"]),
   ("cotangent_backward", paths ["tape", "cotangent"]),
   ("flat", paths ["tangent", "cotangent"] ++ [metric]),
   ("sharp", paths ["cotangent", "tangent"] ++
     [metric, .select "evidence" "explicit nondegeneracy evidence"]),
   ("frame_encode", paths ["fiber", "coords"] ++ frame),
   ("frame_decode", paths ["coords", "fiber"] ++ frame),
   ("frame_vector", paths ["coords", "map_family"] ++ frame),
   ("frame_matrix", paths ["map_family", "frame_map"] ++ frames),
   ("frame_transition", paths ["map_family", "frame_map"] ++ frames),
   ("frame_apply", paths ["frame_map", "coords"]),
   ("frame_coapply", paths ["frame_map", "cocoords"]),
   ("frame_compose", paths ["frame_map"]),
   ("frame_pairing", paths ["cocoords", "coords"]),
   ("frame_component", [.path "family", .natural "index"]),
   ("frame_entry", [.path "frame_map", .natural "row", .natural "column"]),
   ("frame_equal", paths ["family"]),
   ("frame_at", paths ["family", "map_family"]),
   ("annihilates", element),
   ("action_entry", element ++ entry),
   ("on_branch", paths ["map_family", "line"] ++ branch),
   ("branch_differential", paths ["map_family", "cotangent", "line"] ++ branch),
   ("branch_projector", paths ["map_family", "line"] ++ branch ++ entry),
   ("average_at", paths ["map_family", "line"] ++
     [.select "average" "an explicit transition average"])]

namespace Parser

private def objectType : Parser Node :=
  return .record (← enclosed (pathsFor ["domain", "marker"]))

private def argument (op : String) (first : Bool) (a : PrimitiveArgument) :
    Parser (String × Node) := do
  match a with
  | .select field what key => return (field, ← selection op key what)
  | .element field what =>
    keyword op field what
    return (field, ← polynomial)
  | _ => unless first do discard (expect ",")
  match a with
  | .path field => return (field, .path (← typePath))
  | .object field => return (field, ← objectType)
  | .coordinate field => return (field, .text (← coordinateName))
  | .basis field => return (field, .text (← basisWord op field))
  | .polynomial field => return (field, ← polynomial)
  | .natural field => return (field, .text (← naturalLiteral op field))
  | .mode field =>
    return (field, .text (← choice ["saved", "recomputed"]
      "a cotangent pullback mode is saved or recomputed"))
  | .select field .. | .element field _ => return (field, .null)

/-- The operation is refused before any argument is read. -/
private def primitive : Parser Node := do
  let span := (← peek).span
  let op ← word
  discard (expect "(")
  let some arguments := primitives.lookup op
    | throw ⟨"E_TYPE", "unknown indexed primitive contract", span⟩
  let mut fields := #[]
  for a in arguments do fields := fields.push (← argument op fields.isEmpty a)
  discard (expect ")")
  return .tagged op fields "op"

private def coefficient : Parser Node :=
  return .text (← choice ["real", "complex"] "expected ideal coefficient kind real or complex")

private def representation : Parser Node := do
  let kind ← choice ["affine_descriptor", "scalar_base", "linear_descriptor", "presented_affine", "smooth_affine"]
    "unsupported concrete object representation"
  let fields : Option Fields ← match kind with
    | "scalar_base" => some <$> enclosed do
      let setting ← choice ["scheme", "smooth"] "expected scheme or smooth setting"
      discard (expect ",")
      return #[("setting", .text setting), ("coefficient", ← coefficient)]
    | "linear_descriptor" => some <$> enclosed do
      let base ← typePath
      discard (expect ",")
      return #[("base", .path base), ("coefficient", ← coefficient)]
    | "presented_affine" => some <$> enclosed do
      return #[("field", .text (← choice ["rational"] "presented affine objects use the rational field"))]
    | _ => pure none
  return match fields with
    | some fields => .record #[(kind, .record fields)]
    | none => .text kind

private def parameter : Parser Node := do
  let kind ← choice ["domain", "marker", "natural", "object", "frame"]
    "index parameters use domain, marker, natural, object(Classification), or frame(Family)"
  let fields ← match kind with
    | "object" => enclosed (pathsFor ["domain"])
    | "frame" => enclosed (pathsFor ["family"])
    | _ => pure #[]
  return .tagged kind fields

private def slot : Parser Node := do
  let t ← advance
  unless t.kind == .number do
    throw ⟨"E_PARSE", "constraint slot requires an unsigned integer", t.span⟩
  let value := t.value.toNat!
  unless value < UInt32.size do
    throw ⟨"E_LIMIT", "constraint slot exceeds the supported range", t.span⟩
  return .nat value

private def constraint : Parser Node := do
  let span := (← peek).span
  let kind ← word
  let slots ← enclosed do
    let left ← slot
    if kind == "canonical" then return #[left]
    discard (expect ",")
    return #[left, ← slot]
  let keys ← match kind with
    | "same_object" | "same_base" => pure #["left", "right"]
    | "over" => pure #["object", "marker"]
    | "structural" => pure #["object", "base"]
    | "canonical" => pure #["object"]
    | _ => throw ⟨"E_TYPE", "unknown indexed constraint", span⟩
  return .tagged kind (keys.zip slots)

private def boundIndex : Parser Node := do
  let t ← peek
  if t.kind == .number then
    discard advance
    return .tagged "natural" #[("value", .text t.value)]
  let kind ← word
  if kind == "witness" then return .tagged kind
  let declaration ← enclosed typePath
  unless ["global", "domain", "marker"].contains kind do
    throw ⟨"E_TYPE", "package indices use witness, global(...), domain(...), marker(...), or a natural literal", t.span⟩
  return .tagged kind #[("declaration", .path declaration)]

private def packageCase : Parser Node := do
  discard (expect "case")
  let witness ← objectType
  discard (expect "{")
  let mut fields := #[]
  while !(← consume "}") do
    let family ← typePath
    let indices ← parens boundIndex
    discard (expect ";")
    fields := fields.push (Node.record #[("family", .path family), ("indices", .list indices)])
  return .record #[("witness_type", witness), ("fields", .list fields)]

/-- Members are labels scoped by their carrier, not value or type bindings. -/
private def tag : Parser Node := do
  let t ← identifier
  if t.value.startsWith "__vastitas_" then throw (privateName t.span)
  return .record #[("name", .text t.value), ("span", .span t.span)]

private def smallTuple (item : Parser α) : Parser (Array α) := do
  discard (expect "(")
  let mut items := #[]
  while !(← consume ")") do
    if items.size == 6 then throw ⟨"E_LIMIT", "finite table arity exceeds six", (← peek).span⟩
    items := items.push (← item)
    if ← consume ")" then break
    discard (expect ",")
  return items

private def entries (entry : Parser Node) : Parser Node := do
  discard (expect "{")
  let mut items := #[]
  while !(← consume "}") do
    if items.size == 4096 then throw ⟨"E_LIMIT", "more than 4096 finite entries", (← peek).span⟩
    items := items.push (← entry)
  return .list items

private def schema : Parser Fields := do
  let kind ← choice ["finite_category", "finite_functor", "finite_iso", "finite_nat_trans",
      "finite_monad", "finite_kleisli", "finite_kleisli_triple"]
    "expected finite_category, finite_functor, finite_nat_trans, finite_monad, finite_kleisli or finite_kleisli_triple"
    "E_PARSE"
  let monad ← if kind.startsWith "finite_kleisli" then enclosed (pathsFor ["monad_schema"]) else pure #[]
  return #[("schema_kind", .text kind)] ++ monad

private def finiteInstance : Parser Fields := do
  let kind ← choice ["Opposite", "finite_graph", "finite_functor", "finite_iso", "finite_nat_trans",
      "finite_monad", "finite_kleisli", "finite_kleisli_triple"]
    "expected Opposite<C>, finite_graph, finite_functor, finite_iso, finite_nat_trans, finite_monad, finite_kleisli or finite_kleisli_triple"
    "E_PARSE"
  if kind == "Opposite" then
    discard (expect "<")
    let category ← typePath
    discard (expect ">")
    return #[("opposite", .path category)]
  let (key, fields) := match kind with
    | "finite_graph" => ("graph", ["objects", "arrows", "src", "dst", "ids", "comp"])
    | "finite_functor" => ("functor", ["source", "target", "objects", "arrows"])
    | "finite_iso" => ("iso", ["category", "source", "target", "forward", "inverse"])
    | "finite_nat_trans" => ("transformation", ["source", "target", "components"])
    | "finite_monad" => ("monad", ["category", "functor", "unit", "multiplication"])
    | "finite_kleisli" => ("kleisli", ["monad"])
    | _ => ("kleisli_triple", ["monad"])
  return #[(key, .record (← enclosed (pathsFor fields)))]

private def table : Parser Fields := do
  let inputs ← smallTuple typePath
  discard (expect "->")
  let output ← typePath
  let composable ← if ← consume "where" then
      discard (expect "composable")
      pure #[("composable", .record (← enclosed (pathsFor ["src", "dst"])))]
    else pure #[]
  let rows ← entries do
    let start := (← peek).span
    let key ← smallTuple tag
    discard (expect "=>")
    let value ← tag
    let stop ← expect ";"
    return .record #[("key", .list key), ("value", value), ("span", .span (start.through stop))]
  return composable ++
    #[("inputs", .list (inputs.map .path)), ("output", .path output), ("rows", rows)]

private def familyRepresentations : List String :=
  ["token", "point", "morphism", "relative", "smooth", "cotangent", "tangent", "tape", "metric_form",
   "frame", "frame_vector", "frame_covector", "frame_map", "reading", "physical_metric", "free_module",
   "endomorphism", "spectrum", "branch", "transition_average", "model", "calibration", "dataset",
   "comparison"]

private def family : Parser Fields := do
  let parameters ← parens parameter
  discard (expect "=")
  let representation ← choice familyRepresentations
    "family representation requires token, point, morphism, relative, smooth, cotangent, tangent, tape, metric_form, free_module, endomorphism, spectrum, branch, transition_average, frame, frame_vector, frame_covector, frame_map, reading, physical_metric, model, calibration, dataset or comparison"
  -- Frame arrays and frame maps have no constraints, so they may omit the
  -- clause. Every other family states it.
  let optional := ["frame_vector", "frame_covector", "frame_map"].contains representation
  let constraints ← if optional && !(← atToken "constraints") then pure #[] else do
    discard (expect "constraints")
    parens constraint
  return #[("parameters", .list parameters), ("constraints", .list constraints),
    ("representation", .text representation)]

private def exactGeometry (construction : String) (fields : Fields := #[]) : Node :=
  .tagged construction fields "construction"

private def exactModel (kind : String) : Parser Fields := do
  let t ← peek
  let name ← word
  let fields ← match kind, name with
    | "carrier", "cauchy_qq" => pure #[]
    | "carrier", "complex_pairs" => enclosed (pathsFor ["real_carrier"])
    | "meadow", "real_meadow" => enclosed (pathsFor ["carrier"])
    | "meadow", "complex_meadow" => enclosed (pathsFor ["carrier", "real_model"])
    | _, _ => throw ⟨"E_EXACT_MODEL", s!"unsupported {kind} constructor {name}", t.span⟩
  return #[("definition", exactGeometry name fields)]

private def implementation : Parser Fields := do
  let fields ← enclosed do
    let marker ← typePath
    discard (expect ",")
    return #[("marker", Node.path marker), ("representation", ← representation)]
  discard (expect "capabilities")
  let capabilities ← parens do
    return Node.text (← choice ["origin", "dim"] "unsupported implementation capability")
  return fields.push ("capabilities", .list capabilities)

private def classification : Parser Fields := do
  discard (expect "{")
  let mut fields := #[]
  for key in ["parents", "domain"] do
    discard (expect key)
    fields := fields.push (key, ← pathList)
    discard (expect ";")
  discard (expect "}")
  return fields

private def names (items : Array Token) : Node := .names (items.map (·.value))

private def brackets (item : Parser α) : Parser (Array α) := do
  discard (expect "[")
  commaList "]" item

private def bindings : Parser Node := return .list (← parens binding)

/-- `by(…) inverse(…)` and `via(…) inverse(…)`. -/
private def bothWays (key : String) : Parser Fields := do
  discard (expect key)
  let forward ← bindings
  discard (expect "inverse")
  return #[("forward", forward), ("inverse", ← bindings)]

private def dimensionLiteral (form article : String) : Parser Token := do
  let t ← peek
  discard (digits "E_PARSE" s!"`{form}` needs a dimension, written as an unsigned integer"
    fun n => s!"{article} `{form}` dimension has at most {n} decimal digits")
  return t

/-- `Affine(n)[c, …]`, or `Affine(K, n)[g, …]`, which is sugar for `spec[g, …]
over K`. Without an implementation it is an exact object over a meadow. -/
private def affineSpace (object : Option Path) : Parser (String × Fields) := do
  let start ← expect "Affine"
  let (base, size) ← enclosed do
    let base ← if (← peek).kind == .number then pure none else do
      let base ← typePath
      discard (expect ",")
      pure (some base)
    let t ← dimensionLiteral "Affine" "an"
    let limit := (← get).limits.generators
    if t.value.toNat! > limit then
      throw ⟨"E_LIMIT", s!"`Affine({t.value})` exceeds the limit of {limit} coordinates", t.span⟩
    return (base, t.value)
  let coordinates ← brackets identifier
  let shape := #[("dimension", Node.text size), ("coordinates", names coordinates)]
  match object, base with
  | none, none =>
    throw ⟨"E_EXACT_MODEL", "an exact affine object needs its selected meadow as the first argument", start⟩
  | none, some model =>
    return ("exact_geometry", #[("definition", exactGeometry "affine" (#[("model", .path model)] ++ shape))])
  | some object, none => return ("smooth_affine", #[("implementation", .path object)] ++ shape)
  | some object, some base =>
    -- The algebraic spelling has no wire form of its own, so its dimension is
    -- checked here.
    unless size.toNat! == coordinates.size do
      throw ⟨"E_AFFINE_COORDINATE", s!"Affine({joined base.parts}, {size}) needs {size} coordinates, but {coordinates.size} are given", ← through start⟩
    return ("affine", #[("implementation", .path object), ("generators", names coordinates),
      ("relations", .list #[]), ("base", .path base), ("bindings", .list #[])])

private def affine : Parser (String × Fields) := do
  if ← consume "=" then return ← affineSpace none
  let object ← enclosed typePath
  let head := #[("implementation", Node.path object)]
  discard (expect "=")
  if ← atToken "Affine" then return ← affineSpace (some object)
  if ← consume "localize" then
    let fields ← enclosed do
      let source ← typePath
      discard (expect ",")
      return #[("object", Node.path source), ("element", ← polynomial)]
    discard (expect "inverse")
    return ("affine_localization", head ++ fields.push ("inverse", .text (← identifier).value))
  if ← consume "fiber" then
    let fields ← enclosed (pathsFor ["left", "right"])
    let via ← if ← atToken "via" then .record <$> bothWays "via" else pure .null
    return ("affine_fiber", head ++ fields.push ("via", via))
  discard (expect "spec")
  let generators ← brackets identifier
  let relations ← if ← consume "relations" then parens polynomial else pure #[]
  let mut base := .null
  let mut images := .list #[]
  if ← consume "over" then
    base := .path (← typePath)
    if ← consume "by" then images ← bindings
  return ("affine", head ++ #[("generators", names generators), ("relations", .list relations),
    ("base", base), ("bindings", images)])

private def glued : Parser Fields := do
  let object ← enclosed typePath
  discard (expect "=")
  discard (expect "glue")
  let opens ← pathList
  return #[("implementation", .path object), ("opens", opens)] ++ (← bothWays "by")

private def cover : Parser Fields := do
  discard (expect "=")
  let start ← expect "cover"
  let paths ← parens typePath
  let some object := paths[0]?
    | throw ⟨"E_PARSE", "a cover names its object and then its opens, as in `cover(X, U, V)`", start⟩
  discard (expect "by")
  return #[("object", .path object), ("opens", .list ((paths.extract 1 paths.size).map .path)),
    ("coefficients", .list (← parens polynomial))]

/-- `by(u -> w)`: the witness of a separation or manifold claim. -/
private def witness : Parser (String × Node) := do
  let start ← expect "by"
  let #[w] ← parens binding
    | throw ⟨"E_PARSE", "a witness is one binding `u -> w` of the inverse coordinate of the first open", start⟩
  return ("witness", w)

private def separated : Parser Fields := do
  discard (expect "=")
  discard (expect "separated")
  return (← enclosed (pathsFor ["glued"])).push (← witness)

private def manifold : Parser Fields := do
  discard (expect "=")
  discard (expect "manifold")
  let fields ← enclosed do
    let object ← typePath
    discard (expect ",")
    return #[("glued", Node.path object), ("dimension", .text (← dimensionLiteral "manifold" "a").value)]
  return fields.push (← witness)

private def projective : Parser Fields := do
  discard (expect "=")
  discard (expect "proj")
  let fields ← enclosed (pathsFor ["glued"])
  let homogeneous ← brackets identifier
  let mut charts := #[]
  while ← consume "chart" do
    let chart ← enclosed do
      let chart ← typePath
      discard (expect ",")
      let unit := (← identifier).value
      discard (expect ",")
      return #[("chart", Node.path chart), ("dehomogenized", .text unit), ("image", ← polynomial)]
    discard (expect "inverse")
    charts := charts.push (.record (chart.push ("inverse", ← bindings)))
  return fields ++ #[("homogeneous", names homogeneous), ("charts", .list charts)]

/-- `: Family<X, …> =` of a declaration that lives at a family. -/
private def application : Parser Fields := do
  discard (expect ":")
  let family ← typePath
  discard (expect "<")
  let mut indices := #[Node.path (← typePath)]
  while ← consume "," do indices := indices.push (.path (← typePath))
  discard closeType
  discard (expect "=")
  return #[("family", .path family), ("indices", .list indices)]

private def morphism : Parser (String × Fields) := do
  if ← consume "=" then
    discard (expect "identity")
    return ("exact_geometry", #[("definition", exactGeometry "identity" (← enclosed (pathsFor ["subject"])))])
  let head ← application
  let kind ← choice ["pullback", "identity", "structure", "first", "second", "restrict", "trace_power",
    "char_coefficient"] "a morphism is a pullback, identity or structure map"
  let invariant (subject field : String) := enclosed do
    let object ← typePath
    discard (expect ",")
    return #[(subject, Node.path object), (field, .text (← naturalLiteral kind field))]
  let fields ← match kind with
    | "pullback" => pure #[("images", ← bindings)]
    | "restrict" => enclosed (pathsFor ["morphism"])
    | "trace_power" => invariant "endomorphism" "power"
    | "char_coefficient" => invariant "spectrum" "index"
    | _ => pure #[]
  return ("morphism", head.push ("definition", .tagged kind fields))

private def rows (item : Parser Node) : Parser Node :=
  return .list (← parens (return .list (← parens item)))

private def metric : Parser Fields := do
  let head ← application
  let kind ← choice ["euclidean", "gram"]
    "a metric is `euclidean` or `gram((…), …)` with one row per coordinate"
  let fields ← if kind == "gram" then pure #[("rows", ← rows polynomial)] else pure #[]
  return head.push ("gram", .tagged kind fields)

/-- Parenthesized tuples of polynomials, each of them required to be a tuple. -/
private def tuples (message : String) : Parser Node :=
  return .list (← parens do
    unless ← atToken "(" do throw ⟨"E_PARSE", message, (← peek).span⟩
    return .list (← parens polynomial))

private def frameColumns : Parser Node :=
  return .tagged "columns" #[("columns", ← tuples
    "a frame column is a parenthesized tuple of entries, as in `columns((1, 0), (0, 1))`")]

private def frame : Parser Fields := do
  let head ← application
  let t ← peek
  let columns ← match ← word with
    | "coordinates" =>
      if ← atToken "inverse" then
        throw ⟨"E_PARSE", "the coordinate frame `coordinates` declares no inverse", (← peek).span⟩
      pure (.tagged "coordinates")
    | "columns" => frameColumns
    | "inverse" =>
      throw ⟨"E_PARSE", "a frame declares its `columns(…)` first; `inverse = columns(…)` follows them", t.span⟩
    | _ =>
      throw ⟨"E_TYPE", "a frame is `coordinates` or `columns((…), …)` with one column per coordinate, optionally followed by `inverse = columns((…), …)`", t.span⟩
  let inverse ← if ← consume "inverse" then
      discard (expect "=")
      discard (expect "columns")
      frameColumns
    else pure .null
  return head ++ #[("columns", columns), ("inverse", inverse)]

/-- `coordinate: path` items under the key of the path. -/
private def perCoordinate (key : String) : Parser Node :=
  return .list (← parens do
    let coordinate ← coordinateName
    discard (expect ":")
    return .record #[("coordinate", .text coordinate), (key, .path (← typePath))])

private def physical : Parser Fields := do
  let head ← application
  discard (expect "interpret")
  let fields ← enclosed do
    let metric ← typePath
    let reading ← selection "interpret" "reading" "the reading of its chart"
    discard (expect ",")
    let kind ← choice ["euclidean", "gram", "normalized"]
      "a physical metric interprets `euclidean`, `gram((…), …)` with one row per coordinate, or `normalized(x: scale, …)`"
    let entries ← match kind with
      | "gram" => pure #[("rows", ← rows scaleMonomial)]
      | "normalized" => pure #[("scales", ← perCoordinate "scale")]
      | _ => pure #[]
    let value ← if ← consume "," then
        discard (expect "value")
        discard (expect "=")
        dimension
      else pure .null
    return #[("metric", Node.path metric), ("reading", reading), ("value", value),
      ("entries", .tagged kind entries)]
  return head ++ fields

private def endomorphism : Parser Fields := do
  let head ← application
  discard (expect "rows")
  let rows ← tuples "an endomorphism row is a parenthesized tuple of entries, as in `rows((x, y), (y, -x))`"
  discard (expect "of")
  let module ← typePath
  return head ++ #[("module", .path module), ("rows", rows), ("symmetric", .bool (← consume "symmetric"))]

private def spectrum : Parser Fields := do
  let head ← application
  discard (expect "eigen")
  return head ++ (← enclosed do
    let field ← typePath
    discard (expect ",")
    return #[("endomorphism", Node.path field), ("fiber", .text (← identifier).value)])

private def branch : Parser Fields := do
  let head ← application
  discard (expect "simple")
  return head ++ (← enclosed do
    let spectrum ← typePath
    keyword "simple" "localize" "an explicit localization"
    let localize ← polynomial
    keyword "simple" "witness" "an explicit gap witness"
    let witness ← polynomial
    keyword "simple" "exponent" "an explicit exponent"
    return #[("spectrum", Node.path spectrum), ("localize", localize), ("witness", witness),
      ("exponent", .text (← naturalLiteral "simple" "exponent"))])

private def average : Parser Fields := do
  let head ← application
  let op := "transition_average"
  discard (expect op)
  let fields ← enclosed do
    let branch ← typePath
    keyword op "from" "an explicit source vector"
    let source ← basisWord op "source vector"
    keyword op "to" "an explicit target vector"
    return #[("branch", Node.path branch), ("from", .text source),
      ("to", .text (← basisWord op "target vector"))]
  discard (expect "=")
  unless (← atToken "ratio") && (← secondIs "(") do
    throw ⟨"E_PARSE", "the closed form of `transition_average` is `ratio(N, D)` of two polynomials", (← peek).span⟩
  discard advance
  return head ++ fields ++ (← enclosed do
    let numerator ← polynomial
    discard (expect ",")
    return #[("numerator", numerator), ("denominator", ← polynomial)])

/-- `measured(v, u = w)`: a value and its standard uncertainty. -/
private def measured (op : String) : Parser Fields := do
  unless ← atToken "measured" do
    throw ⟨"E_PARSE", s!"`{op}` needs a measured value: write `measured(v, u = w)`", (← peek).span⟩
  discard advance
  enclosed do
    let value ← rational
    keyword "measured" "u" "an explicit standard uncertainty"
    return #[("value", value), ("uncertainty", ← rational)]

private def model : Parser Fields := do
  let head ← application
  discard (expect "model")
  return head ++ (← enclosed do
    firstKeyword "model" "hamiltonian" "an explicit hamiltonian"
    let hamiltonian ← typePath
    let reading ← selection "model" "reading" "an explicit reading"
    let convention ← selection "model" "convention" "an explicit convention"
    keyword "model" "prepare" "an explicit prepared vector"
    let prepare ← basisWord "model" "prepared vector"
    keyword "model" "observe" "an explicit observed vector"
    let observe ← basisWord "model" "observed vector"
    let predicts ← selection "model" "predicts" "an explicit predicted average"
    keyword "model" "regime" "an explicit regime"
    unless ← consume "assume" do
      throw ⟨"E_PARSE", "the regime of `model` is a recorded assumption: write `regime = assume(\"…\")`", (← peek).span⟩
    return #[("hamiltonian", Node.path hamiltonian), ("reading", reading), ("convention", convention),
      ("prepare", .text prepare), ("observe", .text observe), ("predicts", predicts),
      ("regime", ← enclosed (recordText "model" "regime"))])

private def calibration : Parser Fields := do
  let head ← application
  discard (expect "calibrate")
  return head ++ (← enclosed do
    let mut parameters := #[]
    -- `method =` ends the coordinates.
    while !((← atToken "method") && (← secondIs "=")) do
      let coordinate ← coordinateName
      discard (expect "=")
      parameters := parameters.push
        (Node.record (#[("coordinate", .text coordinate)] ++ (← measured "calibrate")))
      unless ← consume "," do
        throw ⟨"E_PARSE", "`calibrate` needs an explicit method after its coordinates: write `, method = …`", (← peek).span⟩
    firstKeyword "calibrate" "method" "an explicit method"
    let method ← choice ["type_a", "type_b"] "the method of a calibration is `type_a` or `type_b`"
    keyword "calibrate" "reference" "an explicit reference"
    let reference ← recordText "calibrate" "reference"
    keyword "calibrate" "revision" "an explicit revision"
    return #[("parameters", .list parameters), ("method", .text method), ("reference", reference),
      ("revision", ← recordText "calibrate" "revision")])

private def dataPoint : Parser Node := do
  unless ← atToken "(" do
    throw ⟨"E_PARSE", "a point of a dataset is a parenthesized tuple, as in `(x = 1, value = measured(v, u = w))`", (← peek).span⟩
  enclosed do
    let mut coordinates := #[]
    -- A coordinate may be named `value`, since no rational begins with
    -- `measured`.
    while !((← atToken "value") && (← secondIs "=") && (← lookahead 2).value == "measured") do
      let coordinate ← coordinateName
      discard (expect "=")
      coordinates := coordinates.push
        (Node.record #[("coordinate", .text coordinate), ("value", ← rational)])
      unless ← consume "," do
        throw ⟨"E_PARSE", "a point of a dataset ends with its measured value: write `, value = measured(v, u = w)`", (← peek).span⟩
    firstKeyword "measure" "value" "the measured value of each point"
    return .record (#[("coordinates", .list coordinates)] ++ (← measured "measure"))

private def dataset : Parser Fields := do
  let head ← application
  discard (expect "measure")
  return head ++ (← enclosed do
    firstKeyword "measure" "model" "an explicit model"
    let model ← typePath
    let calibration ← selection "measure" "calibration" "an explicit calibration"
    keyword "measure" "coverage" "an explicit coverage factor"
    let coverage ← rational
    keyword "measure" "points" "explicit points"
    let start := (← peek).span
    let points ← brackets dataPoint
    let limit := (← get).limits.points
    if points.size > limit then
      throw ⟨"E_LIMIT", s!"a dataset has at most {limit} points (`datasetPoints`), but this one has {points.size}", ← through start⟩
    return #[("model", Node.path model), ("calibration", calibration), ("coverage", coverage),
      ("points", .list points)])

private def comparison : Parser Fields := do
  let head ← application
  discard (expect "compare")
  return head ++ (← enclosed do
    let dataset ← typePath
    let calibration ← selection "compare" "calibration" "an explicit calibration"
    keyword "compare" "fingerprint" "the recorded fingerprint of its calibration"
    let fingerprint ← recordText "compare" "fingerprint"
    keyword "compare" "verdict" "an explicit verdict"
    return #[("dataset", Node.path dataset), ("calibration", calibration), ("fingerprint", fingerprint),
      ("verdict", .text (← choice ["consistent", "inconsistent"]
        "the verdict of a comparison is `consistent` or `inconsistent`"))])

private def assigned (fields : Parser Fields) : Parser Fields := do
  discard (expect "=")
  fields

/-- The kind on the wire with its fields. Several kinds of the source share one
kind of the wire. -/
private def body (kind : String) (span : Span) : Parser (String × Fields) := do
  let fields (parse : Parser Fields) (wire := kind) := return (wire, ← parse)
  match kind with
  | "finite" => fields do return #[("tags", ← entries do
      let t ← tag
      discard (expect ";")
      return t)]
  | "schema" => fields (assigned schema)
  | "instance" => fields do
    discard (expect ":")
    let schema ← typePath
    return #[("schema", .path schema)] ++ (← assigned finiteInstance)
  | "table" => fields table
  | "marker" | "base_dimension" => fields (pure #[])
  | "carrier" | "meadow" => fields (assigned (exactModel kind)) "exact_geometry"
  | "implementation" => fields implementation
  | "classification" => fields classification
  | "global" => fields (enclosed (pathsFor ["implementation"]))
  | "family" => fields family
  | "package" => fields do
    discard (expect "{")
    let mut cases := #[]
    while !(← consume "}") do cases := cases.push (← packageCase)
    return #[("cases", .list cases)]
  | "primitive" => fields (assigned (return #[("binding", ← primitive)]))
  | "affine" => affine
  | "glued" => fields glued
  | "cover" => fields cover
  | "separated" => fields separated
  | "manifold" => fields manifold
  | "projective" => fields projective
  | "morphism" => morphism
  | "metric" => fields metric
  | "frame" => fields frame
  | "quantity" => fields (assigned (return #[("dimension", ← dimension)]))
  | "reading" => fields do return (← application).push ("quantities", ← perCoordinate "quantity")
  | "scale" => fields (assigned do
    let magnitude ← polynomial
    discard (expect "of")
    return #[("quantity", .path (← typePath)), ("magnitude", magnitude)])
  | "physical" => fields physical "physical_metric"
  | "free_module" => fields do
    let head ← application
    discard (expect "basis")
    return head.push ("basis", names (← parens identifier))
  | "average" => fields average "transition_average"
  | "convention" => fields (assigned (return #[("value", .text (← choice ["hbar_one"]
      "a convention is `hbar_one`, the one convention of the profile"))]))
  | "model" => fields model
  | "calibration" => fields calibration
  | "dataset" => fields dataset
  | "comparison" => fields comparison
  | "endomorphism" => fields endomorphism
  | "spectrum" => fields spectrum
  | "branch" => fields branch
  | "evidence" => fields (assigned do
    let evidence ← choice ["nondegenerate", "riemannian"]
      "evidence is nondegenerate(metric) or riemannian(metric)"
    return (← enclosed (pathsFor ["metric"])).push ("evidence", .text evidence))
  | "iso" => fields (assigned do
    discard (expect "forward")
    let forward ← typePath
    discard (expect "inverse")
    return #[("forward", .path forward), ("inverse", .path (← typePath))])
  | "cartesian" => fields (assigned do
    discard (expect "square")
    let square ← enclosed (pathsFor ["first", "second"])
    discard (expect "through")
    let fiber ← typePath
    discard (expect "inverse")
    return square ++ #[("fiber", .path fiber), ("inverse", .path (← typePath))])
  | _ => throw ⟨"E_TYPE", "unknown indexed declaration kind", span⟩

/-- A slash means division only in a value expression. These kinds end at a
semicolon and hold no nested items. -/
private def refuseDivision : Parser Unit := do
  let c ← get
  let mut token := c.token
  let mut position := c.next
  while token.value != ";" && token.kind != .eof do
    if token.value == "/" then
      throw ⟨"E_UNSUPPORTED", "division is not supported in this indexed declaration", token.span⟩
    (token, position) ← ofExcept (lex c.file position)

def indexedDecl (isPublic : Bool) (spellings : List String) : Parser Indexed := do
  usesIndexed
  let start ← expect "indexed"
  let kind ← word
  if ["quantity", "physical", "model", "average"].contains kind then refuseDivision
  let name ← identifier
  if name.value.startsWith "__vastitas_" then
    throw ⟨"E_RESERVED", "the `__vastitas_` prefix is reserved", name.span⟩
  unless spellings.contains name.value do ofExcept (checkBinding name.value name.span)
  let (wire, fields) ← body kind start
  let stop ← if kind == "finite" || kind == "table" then previous else expect ";"
  return { name := name.value, body := #[("kind", .text wire)] ++ fields, isPublic, span := start.through stop }

end Parser
end Vastitas.Frontend
