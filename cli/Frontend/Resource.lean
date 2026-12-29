import cli.Frontend.ExactFloat
import cli.Frontend.Expressions
import cli.Frontend.Polynomial

/-! `resource fn`: storage, numerical spaces, tensors and networks with explicit
loans. The frontend reads names, numbers and shapes. The kernel derives owners,
aliases, initialization and every numerical contract from them. -/
namespace Vastitas.Frontend

/-- The statements of one block. The kernel's decoder spends one unit of fuel on
each statement, and both arms of an `if` start with what is left after it.
`fuel` is what the block needs. `values` counts its `value` blocks. -/
structure Steps where
  items : Array Node := #[]
  fuel : Nat := 0
  values : Nat := 0

namespace Parser

private def number : Parser Nat := do
  let t ← advance
  unless t.kind == .number do
    throw ⟨"E_PARSE", "expected a nonnegative resource integer", t.span⟩
  let some n := below UInt64.size t.value | throw ⟨"E_RESOURCE_LIMIT", "resource integer exceeds 64 bits", t.span⟩
  return n

private def nat : Parser Node := return .nat (← number)
private def name : Parser Node := return .text (← identifier).value
private def fresh : Parser Node := return .text (← bindingName).value
private def path : Parser Node := return .path (← typePath)

/-- Fields separated by commas, in the order of the source. -/
private def sequence (items : List (String × Parser Node)) : Parser Fields := do
  let mut fields := #[]
  for (key, item) in items do
    unless fields.isEmpty do discard (expect ",")
    fields := fields.push (key, ← item)
  return fields

private def namesFor (keys : List String) : Parser Fields := sequence (keys.map (·, name))

private def call (items : List (String × Parser Node)) : Parser Fields := enclosed (sequence items)

private def angled (item : Parser α) : Parser α := do
  discard (expect "<")
  let value ← item
  discard (expect ">")
  return value

private def boolean : Parser Node := do
  if ← consume "true" then return .bool true
  if ← consume "false" then return .bool false
  throw ⟨"E_RESOURCE_TYPE", "this resource profile requires a literal condition", (← peek).span⟩

private def access (code subject : String) : Parser Node := do
  let t ← peek
  unless ["read", "write", "read_write"].contains t.value do
    throw ⟨code, s!"{subject} requires read, write or read_write", t.span⟩
  return .text (← advance).value

private def runtimeAccess : Parser Node := access "E_RESOURCE_TYPE" "runtime access"

/-- A number, or the name of a runtime value. -/
private def extent : Parser Node := do
  if (← peek).kind == .number then return .tagged "literal" #[("value", ← nat)]
  return .tagged "slot" #[("name", ← name)]

private def layout : Parser Node := do
  discard (expect "layout")
  return .record (← call [("offset", nat), ("rows", nat), ("columns", nat), ("leading", nat),
    ("transposed", boolean)])

private def runtimeLayout : Parser Node := do
  discard (expect "runtime_layout")
  return .record (← call [("rows", extent), ("columns", extent), ("leading", extent),
    ("transposed", boolean)])

/-- The finite representations of edition 2026. A representation does not
authorize storage or select an exact coefficient model. -/
private def representation : Parser (Format × Bool) := do
  let width ← advance
  let format ← match width.value with
    | "F32" => pure binary32
    | "F64" => pure binary64
    | "Complex" => throw ⟨"E_TYPE", "complex storage requires an explicit representation such as `F64<CC>`", width.span⟩
    | _ => throw ⟨"E_TYPE", "expected a numerical representation F32<RR>, F32<CC>, F64<RR> or F64<CC>", width.span⟩
  unless ← consume "<" do
    throw ⟨"E_TYPE", "expected an explicit numerical representation target in angle brackets, RR or CC", width.span⟩
  let target ← advance
  unless ["RR", "CC"].contains target.value do
    throw ⟨"E_TYPE", "a numerical representation target must be RR or CC", target.span⟩
  discard closeType
  return (format, target.value == "CC")

private def scalarOf (f : Format) (complex : Bool) : String :=
  if complex then "complex_" ++ f.real else f.real

private def scalarType : Parser Node := do
  let (format, complex) ← representation
  return .text (scalarOf format complex)

private def realization : Parser Node := do
  let (format, complex) ← representation
  return .text ((if complex then "complex" else "real") ++ (format.real.drop 1).toString)

private def owned : Parser Node := do
  discard (expect "Owned")
  let fields ← angled (sequence [("scalar", scalarType), ("elements", nat)])
  let initialized ← if ← consume "initialized" then
      discard (expect "[")
      commaList "]" layout
    else pure #[]
  return .record (fields.push ("initialized", .list initialized))

/-- The scalar positions of a resource function admit scalars and pairs of
numbers only. The kernel decides where a pair is valid. -/
private def pureType (code message : String) : Parser Node := do
  let start := (← peek).span
  let ty ← ty
  let pure := match ty with
    | .named name => scalar name
    | .real _ | .complex _ => true
    | .pair element => element == "Nat" || element == "Int"
    | _ => false
  unless pure do throw ⟨code, message, ← through start⟩
  return .ty ty

private def parameterTypes := "resource parameters require scalar values, storage, numerical space/basis/map, involution or metric contracts"

private def ownedMap (word : String) : Parser (String × Fields) := do
  discard (expect word)
  if word == "OwnedMapTo" then
    return ("owned_map_to", ← angled (sequence [("source", name), ("dimension", nat)]))
  return ("owned_map", ← angled (namesFor ["source", "target"]))

private def initializes (fields : Fields) : Parser Fields :=
  return fields.push ("initializes", .bool (← consume "initializes"))

private def parameterKind : Parser (String × Fields) := do
  let t ← peek
  let word := t.value
  let of (kind : String) (items : List (String × Parser Node)) : Parser (String × Fields) := do
    discard advance
    return (kind, ← angled (sequence items))
  -- `ReadMap`, `WriteVector`, `ReadWrite`, …
  let loan (mode shape : String) : Parser (String × Fields) := do
    let mode := ("access", Node.text mode)
    let (kind, fields) ← match shape with
      | "Map" => of "map" [("source", fresh), ("target", fresh)]
      | "Vector" => of "vector" [("basis", fresh)]
      | _ => of "borrowed" [("scalar", scalarType), ("rows", nat), ("columns", nat)]
    return (kind, ← initializes (fields.push mode))
  -- A scalar name can also begin an indexed path such as `Nat::T<A>`.
  if scalar word || ["F32", "F64"].contains word then return ("value", #[("type", ← pureType "E_TYPE" parameterTypes)])
  match word with
  | "Owned" => return ("owned", #[("type", ← owned)])
  | "OwnedMap" | "OwnedMapTo" => ownedMap word
  | "RuntimeSpace" => of "runtime_space" [("implementation", path), ("dimension", extent)]
  | "RuntimeBasis" => of "runtime_basis" [("space", fresh)]
  | "RuntimeMap" =>
    let (kind, fields) ← of "runtime_map" [("source", fresh), ("target", fresh), ("access", runtimeAccess)]
    return (kind, ← initializes fields)
  | "Space" => of "space" [("implementation", path), ("dimension", nat)]
  | "Basis" => of "basis" [("space", fresh)]
  | "DualSpace" => of "dual_space" [("parent", fresh)]
  | "Involution" => of "involution" [("space", fresh)]
  | "ConjugateSpace" => of "conjugate_space" [("parent", fresh), ("involution", fresh)]
  | "DerivedBasis" => of "derived_basis" [("parent", fresh), ("space", fresh)]
  | "Metric" | "OrthonormalMetric" =>
    let (kind, fields) ← of "metric" [("basis", fresh), ("involution", fresh)]
    return (kind, fields.push ("orthonormal", .bool (word == "OrthonormalMetric")))
  | "Read" => loan "read" ""
  | "Write" => loan "write" ""
  | "ReadWrite" => loan "read_write" ""
  | "ReadMap" => loan "read" "Map"
  | "WriteMap" => loan "write" "Map"
  | "ReadWriteMap" => loan "read_write" "Map"
  | "ReadVector" => loan "read" "Vector"
  | "WriteVector" => loan "write" "Vector"
  | "ReadWriteVector" => loan "read_write" "Vector"
  | _ => throw ⟨"E_TYPE", parameterTypes, t.span⟩

private def parameter : Parser Node := do
  let name ← bindingName
  discard (expect ":")
  let (kind, fields) ← parameterKind
  return .tagged kind (#[("name", .text name.value)] ++ fields ++ #[("span", .span (← through name.span))])

private def result : Parser Node := do
  let name ← fresh
  discard (expect ":")
  let word := (← peek).value
  let ty ← if word == "OwnedMap" || word == "OwnedMapTo" then
      let (kind, fields) ← ownedMap word
      pure (Node.tagged kind fields)
    else owned
  return .record #[("name", name), ("type", ty)]

/-- One component of a literal: an exact number, or its bits. -/
private def component (format : Format) (complex exact : Bool) : Parser Node := do
  let start := (← peek).span
  if exact then
    let negative ← consume "-"
    unless negative do discard (consume "+")
    let t ← advance
    let span := start.through t.span
    unless t.kind == .number || t.kind == .floating do
      throw ⟨"E_RESOURCE_LITERAL", "expected an exact finite decimal or hex literal; NaN, infinity and signed zero require explicit bits", span⟩
    match format.payload complex negative t.value with
    | .ok bits => return .nat bits
    | .error message => throw ⟨"E_RESOURCE_LITERAL", message, span⟩
  let bits ← number
  if bits ≥ 2 * format.sign then
    throw ⟨"E_RESOURCE_LITERAL", "binary32 payload exceeds 32 bits", ← through start⟩
  return .nat bits

private def literalValue : Parser Node := do
  let t ← advance
  let forms := [binary32, binary64].flatMap fun f =>
    [(f.real, f, false, true), (f.realBits, f, false, false), (f.complex, f, true, true), (f.complexBits, f, true, false)]
  let some (format, complex, exact) := if t.kind == .name then forms.lookup t.value else none
    | throw ⟨"E_TYPE", "expected a real or complex resource literal with explicit precision", t.span⟩
  let part := component format complex exact
  let fields ← call (if complex then [("real", part), ("imaginary", part)] else [("bits", part)])
  return .tagged (scalarOf format complex) fields

private def policy : Parser Node := do
  discard (expect "NativeFast")
  return .text "native_fast"

private def mode (subject : String) : Parser Node := do
  let t ← peek
  unless t.value == "overwrite" || t.value == "accumulate" do
    throw ⟨"E_NUMERICAL_TYPE", s!"{subject} requires overwrite or accumulate", t.span⟩
  return .text (← advance).value

private def coefficient : Parser Node := do
  if ← consume "coefficient" then return .tagged "loan" (← enclosed (namesFor ["loan"]))
  return .tagged "literal" #[("value", ← literalValue)]

/-- `, alpha = …` and `, beta = …`, each at most once and in any order. -/
private def coefficients (subject : String) : Parser Fields := do
  let mut alpha := #[]
  let mut beta := #[]
  while ← consume "," do
    let t ← peek
    unless t.value == "alpha" || t.value == "beta" do
      throw ⟨"E_NUMERICAL_TYPE", "expected alpha or beta coefficient", t.span⟩
    discard advance
    unless (if t.value == "alpha" then alpha else beta).isEmpty do
      throw ⟨"E_DUPLICATE", s!"{subject} coefficient is specified twice", t.span⟩
    discard (expect "=")
    let field := #[(t.value, ← coefficient)]
    if t.value == "alpha" then alpha := field else beta := field
  return alpha ++ beta

/-- `left, right, output, [metric,] mode, NativeFast [, alpha = …]`. -/
private def product (subject : String) (operation : Option (Parser Node)) : Parser Fields := enclosed do
  let mut fields ← namesFor ["left", "right", "output"]
  discard (expect ",")
  if let some operation := operation then fields := fields.push ("operation", ← operation)
  fields := fields.push ("mode", ← mode subject)
  discard (expect ",")
  fields := fields.push ("policy", ← policy)
  return fields ++ (← coefficients subject)

private def operation (op : String) (fields : Fields) : Node := .tagged op fields "op"

private def element : List (String × Parser Node) :=
  [("loan", name), ("row", nat), ("column", nat), ("value", literalValue)]

/-- The operation is known only after the first argument is read. -/
private def simpleAction (prefixed unknown : String) (known : List String) : Parser Node := do
  let word := (← identifier).value
  discard (expect "(")
  let first ← name
  let op := if word.startsWith prefixed then (word.drop prefixed.length).toString else ""
  unless known.contains op do throw ⟨"E_PARSE", unknown, ← previous⟩
  let rest ← match op with
    | "fill" => do
      discard (expect ",")
      pure #[("value", ← literalValue)]
    | "copy" => do
      discard (expect ",")
      pure #[("target", ← name)]
    | "store" | "expect" => do
      discard (expect ",")
      sequence element.tail
    | _ => pure #[]
  discard (expect ")")
  let key := match op with
    | "drop" => "owner"
    | "copy" => "source"
    | _ => "loan"
  return operation op (#[(key, first)] ++ rest)

private def moved : Parser Node := do
  let source ← name
  discard (expect "->")
  return operation "move" #[("source", source), ("target", ← fresh)]

private def allocated (elements : Parser Node) : Parser Fields := do
  let owner ← fresh
  discard (expect ":")
  let scalar ← scalarType
  discard (expect "[")
  let elements ← elements
  discard (expect "]")
  return #[("owner", owner), ("scalar", scalar), ("elements", elements)]

private def action : Parser Node := do
  if ← consume "allocate" then return operation "allocate" (← allocated nat)
  if ← consume "move" then return ← moved
  simpleAction "" "unknown resource operation"
    ["drop", "release", "transpose", "fill", "copy", "store", "expect"]

private def runtimeAction : Parser Node := do
  if ← consume "runtime_allocate" then
    let fields ← allocated extent
    return operation "allocate" (fields.push ("layout", ← runtimeLayout))
  if ← consume "runtime_move" then return ← moved
  if ← consume "runtime_borrow" then
    let name ← fresh
    discard (expect "=")
    let access ← runtimeAccess
    let source ← enclosed (namesFor ["source"])
    return operation "borrow" (#[("name", name)] ++ source ++ #[("access", access)])
  simpleAction "runtime_" "unknown runtime resource operation" ["drop", "release", "fill", "expect"]

/-- `name = word(…)` with the words that the right side can start with. The last
word is the expected one. -/
private def defined (forms : List (String × (Token → Parser (String × Fields)))) : Parser Node := do
  let name ← fresh
  discard (expect "=")
  let t ← peek
  let some (word, form) := (forms.find? (·.1 == t.value)).or forms.getLast? | unreachable!
  discard (expect word)
  let (op, fields) ← form t
  return operation op (#[("name", name)] ++ fields)

private def form (op : String) (items : List (String × Parser Node)) (_ : Token) :
    Parser (String × Fields) :=
  return (op, ← call items)

private def nameForm (op : String) (keys : List String) := form op (keys.map (·, name))

private def runtimeNumerical : Parser Node := do
  if ← consume "runtime_space" then
    return ← defined [("linear", form "space" [("implementation", path), ("dimension", extent)])]
  if ← consume "runtime_basis" then return ← defined [("basis", nameForm "basis" ["space"])]
  if ← consume "runtime_map" then
    return ← defined [("view", nameForm "map" ["loan", "source", "target"])]
  discard (expect "runtime_gemm")
  return operation "gemm" (← product "runtime GEMM" none)

private def gramInteger : Parser Node := do
  let negative ← consume "-"
  let t ← advance
  unless t.kind == .number do
    throw ⟨"E_PARSE", "Gram entries require exact integer literals", t.span⟩
  return .text (if negative then "-" ++ t.value else t.value)

/-- The kernel's decoder reads at most as many entries. -/
private def maxDiagonal := 4096

private def metric (start : Span) : Parser Node := do
  let name ← fresh
  discard (expect "=")
  let kind ← advance
  unless ["orthonormal", "scaled_identity", "diagonal"].contains kind.value do
    throw ⟨"E_PARSE", "metric requires orthonormal, scaled_identity or diagonal data", kind.span⟩
  let fields ← enclosed do
    let fields ← namesFor ["basis", "involution"]
    unless kind.value == "orthonormal" do discard (expect ",")
    let gram ← match kind.value with
      | "orthonormal" => pure (.tagged "identity")
      | "scaled_identity" => pure (.tagged "scaled_identity" #[("entry", ← gramInteger)])
      | _ =>
        discard (expect "[")
        let entries ← commaList "]" gramInteger
        if entries.size > maxDiagonal then
          throw ⟨"E_LIMIT", s!"diagonal metric exceeds the limit of {maxDiagonal} entries", ← through start⟩
        pure (.tagged "diagonal" #[("entries", .list entries)])
    return fields.push ("gram", gram)
  return operation "metric" (#[("name", name)] ++ fields)

/-- `map m = dual(…)`, `conjugate(…)` or `adjoint(…)`. -/
private def transform (kind : String) (keys : List String) (_ : Token) : Parser (String × Fields) := do
  let fields ← enclosed (namesFor ("parent" :: keys))
  return ("transform", #[fields[0]!, ("operation", .tagged kind (fields.extract 1 fields.size))])

private def view (_ : Token) : Parser (String × Fields) := enclosed do
  let fields ← namesFor ["loan", "source"]
  if ← atToken ")" then return ("owned_view", #[fields[0]!, ("owner", fields[1]!.2)])
  discard (expect ",")
  return ("map", fields.push ("target", ← name))

private def numerical : Parser Node := do
  let t ← peek
  match t.value with
  | "unpack" =>
    discard advance
    let package ← name
    discard (expect "as")
    return operation "unpack_map" (#[("package", package)] ++
      (← call [("space", fresh), ("basis", fresh), ("owner", fresh)]))
  | "space" =>
    discard advance
    defined [("dual", nameForm "dual_space" ["parent"]),
      ("conjugate", nameForm "conjugate_space" ["parent", "involution"]),
      ("linear", form "space" [("implementation", path), ("dimension", nat)])]
  | "basis" =>
    discard advance
    defined [("derived", nameForm "derived_basis" ["parent", "space"]), ("basis", nameForm "basis" ["space"])]
  | "involution" =>
    discard advance
    defined [("canonical", nameForm "involution" ["space"])]
  | "metric" =>
    discard advance
    metric t.span
  | "vector" =>
    discard advance
    defined [("conjugate", nameForm "conjugate_vector" ["parent", "basis", "involution"]),
      ("view", nameForm "vector" ["loan", "basis"])]
  | "map" =>
    discard advance
    defined [("dual", transform "dual" ["source", "target"]),
      ("conjugate", transform "conjugate" ["source", "target", "involution"]),
      ("adjoint", transform "adjoint" ["source_metric", "target_metric"]),
      ("pack", nameForm "pack_map" ["owner"]),
      ("owned", form "owned_map" [("owner", name), ("layout", layout), ("source", name), ("target", name)]),
      ("view", view)]
  | "adjoint_into" =>
    discard advance
    return operation "adjoint_into" (← call [("input", name), ("output", name), ("source_metric", name),
      ("target_metric", name), ("policy", policy)])
  | "hermitian_diagonal" =>
    discard advance
    return operation "hermitian_diagonal" (← enclosed do
      let fields ← namesFor ["left", "right", "output", "metric"]
      discard (expect ",")
      discard (expect "scratch")
      let scratch ← call [("scratch", name), ("layout", layout)]
      for word in [",", "overwrite", ","] do discard (expect word)
      return fields ++ scratch ++ #[("policy", ← policy)])
  | "evaluate" =>
    discard advance
    return operation "evaluate" (← product "GEMM" (some (return .tagged "dual")))
  | "hermitian" =>
    discard advance
    return operation "evaluate" (← product "GEMM" (some do
      let metric ← name
      discard (expect ",")
      return .tagged "hermitian" #[("metric", metric)]))
  | _ =>
    discard (expect "gemm")
    return operation "gemm" (← product "GEMM" none)

/-- The kernel's decoder bounds every axis number by the largest rank, for
`view2` too. The kernel checks the permutation. -/
private def maxAxes := 3

private def tensorView : Parser Fields := do
  let start ← expect "tensor"
  let binding ← fresh
  discard (expect "=")
  let rank ← if ← consume "view1" then pure 1
    else if ← consume "view2" then pure 2
    else do
      discard (expect "view3")
      pure 3
  enclosed do
    let loan ← name
    let mut axes := #[]
    for _ in [:rank] do
      discard (expect ",")
      axes := axes.push (← name)
    let mut order := Array.range rank
    let mut split := 1
    unless rank == 1 || (rank == 2 && (← atToken ")")) do
      discard (expect ",")
      discard (expect "axes")
      order ← parens number
      unless order.size == rank do
        throw ⟨"E_TENSOR", "grouping order must contain exactly the declared number of axes", ← previous⟩
      if let some axis := order.find? (· ≥ maxAxes) then
        throw ⟨"E_TENSOR", s!"grouping names axis {axis}; a tensor has at most three axes, numbered from 0", ← through start⟩
      discard (expect ",")
      split ← number
    return #[("name", binding), ("loan", loan), ("axes", .list axes),
      ("grouping", .record #[("order", .list (order.map .nat)), ("split", .nat split)])]

private def tensor : Parser Node := do
  match (← peek).value with
  | "tensor" => return operation "view" (← tensorView)
  | "cache" =>
    discard advance
    defined [("pack3", nameForm "cached_pack" ["source", "target"])]
  | "contract3_cached" =>
    discard advance
    return operation "cached_contract3" (← call [("cache", name), ("left", name), ("right", name),
      ("output", name), ("policy", policy)])
  | "pack3" =>
    discard advance
    return operation "pack" (← enclosed (namesFor ["source", "target"]))
  | _ =>
    discard (expect "contract3")
    return operation "contract3" (← call [("left", name), ("right", name), ("output", name),
      ("policy", policy)])

private def occurrence : Parser Node := do
  let binding ← fresh
  discard (expect "=")
  return .record #[("name", binding), ("value", ← name)]

private def networkPort : Parser Node := do
  let occurrence ← fresh
  discard (expect ".")
  let t ← peek
  unless t.value == "input" || t.value == "output" do
    throw ⟨"E_NETWORK", "expected input (dual) or output (vector) port", t.span⟩
  return .record #[("occurrence", occurrence), ("role", .text (← advance).value)]

private def network : Parser Node := do
  let start ← expect "contract"
  let head ← call [("output", name), ("policy", policy)]
  discard (expect "{")
  let mut occurrences := #[]
  let mut edges := #[]
  let mut inputs := #[]
  let mut outputs := #[]
  let mut count := 0
  while !(← consume "}") do
    let t ← peek
    count := count + 1
    if count > 5 then throw ⟨"E_NETWORK", "two-map network exceeds five declarations", t.span⟩
    match t.value with
    | "occurrence" =>
      discard advance
      occurrences := occurrences.push (← occurrence)
    | "edge" =>
      discard advance
      edges := edges.push (.record (← call [("dual", networkPort), ("primal", networkPort)]))
    | "input" =>
      discard advance
      inputs := inputs.push (← enclosed networkPort)
    | "output" =>
      discard advance
      outputs := outputs.push (← enclosed networkPort)
    | _ => throw ⟨"E_NETWORK", "expected occurrence, edge, input or output boundary", t.span⟩
    discard (expect ";")
  let span ← through start
  unless occurrences.size == 2 && edges.size == 1 && inputs.size == 1 && outputs.size == 1 do
    throw ⟨"E_NETWORK", "two-map network requires two occurrences, one edge and explicit input/output boundaries", span⟩
  let graph := Node.record #[("occurrences", .list occurrences), ("edges", .list edges),
    ("inputs", .list inputs), ("outputs", .list outputs)]
  return .tagged "network" (#[("graph", graph)] ++ head ++ #[("span", .span span)])

private def treePort : Parser Node := do
  let t ← identifier
  discard (expect "[")
  let axis ← number
  discard (expect "]")
  if axis ≥ maxAxes then
    throw ⟨"E_TENSOR_TREE", s!"port names axis {axis}; a tensor has at most three axes, numbered from 0", ← through t.span⟩
  return .record #[("occurrence", .text t.value), ("axis", .nat axis)]

/-- A whole owned map is borrowed without a layout. -/
private def borrow : Parser (Bool × Node) := do
  discard (expect "borrow")
  let binding ← fresh
  discard (expect "=")
  let access ← access "E_TYPE" "borrow"
  let (raw, operation) ← enclosed do
    let source ← name
    if ← consume "," then
      return (true, operation "borrow"
        #[("name", binding), ("source", source), ("layout", ← layout), ("access", access)])
    return (false, operation "borrow_owned" #[("name", binding), ("owner", source), ("access", access)])
  discard (expect ";")
  return (raw, operation)

private def treeStep : Parser Node := do
  let t ← peek
  match t.value with
  | "release" => return .tagged "action" #[("action", ← action)]
  | "tensor" => return .tagged "view" (← tensorView)
  | "regroup" =>
    discard advance
    return .tagged "regroup" (← enclosed (namesFor ["component", "target"]))
  | "rebind" =>
    discard advance
    return .tagged "rebind" (← enclosed (namesFor ["component", "view"]))
  | "join" =>
    discard advance
    let binding ← fresh
    discard (expect "=")
    return .tagged "join" (#[("name", binding)] ++
      (← enclosed (namesFor ["edge", "left", "right", "output"])))
  | _ => throw ⟨"E_TENSOR_TREE", "expected explicit borrow/release/view/regroup/rebind/join tree step", t.span⟩

/-- The wire also carries the place of every declaration and step. The kernel
reads the places for diagnostics only. -/
private def tree : Parser Node := do
  let start ← expect "contract_tree"
  let head ← call [("output", name), ("policy", policy)]
  discard (expect "{")
  let mut occurrences := #[]
  let mut edges := #[]
  let mut boundary := #[]
  let mut count := 0
  while !(← atToken "plan") do
    let t ← peek
    count := count + 1
    if count > 128 then
      throw ⟨"E_TENSOR_TREE", s!"a tree has at most 128 declarations; before this one there are {occurrences.size} occurrences, {edges.size} edges and {boundary.size} boundary ports", t.span⟩
    match t.value with
    | "occurrence" =>
      if occurrences.size ≥ 64 then
        throw ⟨"E_TENSOR_TREE", "a tree has at most 64 occurrences", t.span⟩
      discard advance
      occurrences := occurrences.push (← occurrence, Node.span (← through t.span))
    | "edge" =>
      discard advance
      let binding ← fresh
      discard (expect "=")
      let ports ← call [("dual", treePort), ("primal", treePort)]
      edges := edges.push (Node.record (#[("name", binding)] ++ ports), Node.span (← through t.span))
    | "boundary" =>
      discard advance
      boundary := boundary ++ (← parens do
        let start := (← peek).span
        return (← treePort, Node.span (← through start)))
    | _ => throw ⟨"E_TENSOR_TREE", "expected occurrence, named edge, ordered boundary or explicit plan", t.span⟩
    discard (expect ";")
  unless 2 ≤ occurrences.size do
    throw ⟨"E_TENSOR_TREE", s!"a tree has two to 64 occurrences; found {occurrences.size}", start⟩
  unless edges.size + 1 == occurrences.size do
    let needed := occurrences.size - 1
    throw ⟨"E_TENSOR_TREE", s!"a tree with {occurrences.size} occurrences needs {needed} edge{if needed == 1 then "" else "s"}; found {edges.size}", start⟩
  unless 1 ≤ boundary.size && boundary.size ≤ 3 do
    throw ⟨"E_TENSOR_TREE", s!"the boundary of a tree has one to three ports; found {boundary.size}", start⟩
  discard (expect "plan")
  discard (expect "{")
  let mut plan := #[]
  while !(← consume "}") do
    let t ← peek
    if plan.size ≥ 1024 then throw ⟨"E_TENSOR_TREE", "tree plan exceeds 1024 explicit steps", t.span⟩
    if t.value == "borrow" then
      let (raw, action) ← borrow
      unless raw do
        throw ⟨"E_TENSOR_TREE", "tree loans use explicit raw storage sources and layouts", ← previous⟩
      plan := plan.push (Node.tagged "action" #[("action", action)], Node.span (← through t.span))
    else
      let step ← treeStep
      plan := plan.push (step, Node.span (← through t.span))
      discard (expect ";")
  discard (expect "}")
  let parts := [("occurrences", occurrences), ("edges", edges), ("boundary", boundary)]
  let columns (parts : List (String × Array (Node × Node))) (column : Node × Node → Node) :=
    Node.record (parts.map fun (key, items) => (key, Node.list (items.map column))).toArray
  return .tagged "tree" (#[("graph", columns parts (·.1))] ++ head ++
    #[("plan", .list (plan.map (·.1))), ("places", columns (parts ++ [("plan", plan)]) (·.2)),
      ("span", .span (← through start))])

/-- `path::<F64<RR>>(…)`. A name takes the result. Without one the call writes
into a point that the caller has already named, `-> p`. -/
private def realize (start : Span) (binding : Option Node) : Parser Node := do
  let first ← pathComponent
  let mut callee : Path := ⟨#[first.value], first.span⟩
  while (← atToken "::") && !(← secondIs "<") do
    discard advance
    callee := { callee with parts := callee.parts.push (← pathComponent).value }
    callee := { callee with span := ← through first.span }
  let mut selected := Node.null
  if ← consume "::" then
    discard (expect "<")
    selected ← realization
    discard closeType
  else if ← atToken "(" then
    if (← lookahead 2).value == "<" then
      let fields ← enclosed do
        let representation ← realization
        discard (expect ",")
        let dimension ← number
        let limit := (← get).limits.generators
        if dimension > limit then
          throw ⟨"E_LIMIT", s!"an affine chart has at most {limit} coordinates", ← previous⟩
        discard (consume ",")
        return #[("representation", representation), ("dimension", Node.nat dimension)]
      let stop ← expect ";"
      let some result := binding | throw ⟨"E_REALIZATION", "bind the fresh affine to a name", start⟩
      return .tagged "affine_realization" (#[("callee", .path callee)] ++ fields ++
        #[("result", result), ("span", .span (start.through stop))])
  let arguments ← parens typePath
  let written := s!"{joined callee.parts}({", ".intercalate (arguments.map (joined ·.parts)).toList})"
  if let some extra := arguments[3]? then
    throw ⟨"E_ARITY", s!"a realization operation takes at most three arguments; help: a resource function is called with `call`, as in `call {written} -> (…);`", extra.span⟩
  let result ← match binding with
    | some result =>
      if ← atToken "->" then
        throw ⟨"E_PARSE", s!"expected `;`, found `->`; help: a resource function with a value is called as in `let x: T = call {written} -> (…);`", (← peek).span⟩
      pure result
    | none =>
      discard (expect "->")
      if ← atToken "(" then
        throw ⟨"E_PARSE", s!"expected an identifier, found `(`; help: a resource function is called with `call`, as in `call {written} -> (…);`", (← peek).span⟩
      name
  let stop ← expect ";"
  return .tagged "realization" #[("callee", .path callee), ("representation", selected),
    ("arguments", .list (arguments.map .path)), ("result", result), ("into", .bool binding.isNone),
    ("span", .span (start.through stop))]

/-- Whether a statement is `path::… (…)`, or `name(…) -> p`. The words
`contract` and `contract_tree` begin their own statements, as `value` ends the
body, also where the kernel reads the text. -/
private def realizesInto : Parser Bool := do
  if (← atToken "contract") || (← atToken "contract_tree") then return false
  if ← secondIs "::" then return true
  unless ← secondIs "(" do return false
  let c ← get
  let mut position := (← ofExcept (lex c.file c.next)).2
  repeat
    let (t, next) ← ofExcept (lex c.file position)
    if t.value == ")" then return (← ofExcept (lex c.file next)).1.value == "->"
    if t.value == ";" || t.value == "}" || t.kind == .eof then return false
    position := next
  return false

/-- `call f(a, …) -> (b, …)`. The arguments name existing resources, and the
results introduce new ones. -/
private def callFields : Parser Fields := do
  discard (expect "call")
  let first ← pathComponent
  let callee ← qualified first.value first.span
  let arguments ← parens name
  discard (expect "->")
  return #[("callee", .text (joined callee.parts)), ("arguments", .list arguments),
    ("results", .list (← parens fresh))]

private def runtimeActions : List String :=
  ["runtime_allocate", "runtime_move", "runtime_drop", "runtime_borrow", "runtime_release",
   "runtime_fill", "runtime_expect"]

private def runtimeNumericals : List String :=
  ["runtime_space", "runtime_basis", "runtime_map", "runtime_gemm"]

private def tensorWords : List String := ["tensor", "pack3", "contract3", "cache", "contract3_cached"]

private def numericalWords : List String :=
  ["space", "basis", "map", "gemm", "involution", "metric", "vector", "evaluate", "hermitian",
   "adjoint_into", "hermitian_diagonal", "unpack"]

/-- `statement;` with its span, which ends at the semicolon. -/
private def finish (kind : String) (start : Span) (fields : Fields) : Parser Node := do
  discard (expect ";")
  return .tagged kind (fields.push ("span", .span (← through start)))

/-- A direct `complex(1.0, -2.0)` remains the checked binary64 payload.
An expression such as `complex(x, y)` has the width of the destination. -/
private def literalPayload : Parser Bool := do
  let head := (← peek).value
  unless ← secondIs "(" do return false
  if head != "complex" then
    return ["f32", "f64", "f32_bits", "f64_bits", "complex32", "complex_bits", "complex32_bits"].contains head
  let mut i := 2
  for stop in [",", ")"] do
    if ["-", "+"].contains (← lookahead i).value then i := i + 1
    let t ← lookahead i
    unless (t.kind == .number || t.kind == .floating) && (← lookahead (i+1)).value == stop do
      return false
    i := i + 2
  return (← lookahead i).value == ")"

private def writeCell (start : Span) : Parser (Node × Steps) := do
  let op := (← advance).value
  discard (expect "(")
  let mut fields := #[("loan", ← name)]
  discard (expect ",")
  if op == "store" then
    fields := fields ++ (← sequence [("row", nat), ("column", nat)])
    discard (expect ",")
  if ← literalPayload then
    let action := operation op (fields.push ("value", ← literalValue))
    discard (expect ")")
    return (← finish "action" start #[("action", action)], {})
  let payload ← expressionFragment
  discard (expect ")")
  return (← finish (op ++ "_value") start (fields.push ("value", .expr payload)), {values := 1})

mutual
  private partial def statements : Parser Steps := do
    let mut steps : Steps := {}
    while !(← atToken "}") && !(← atToken "value") do
      let (item, inner) ← statement
      -- Read the size first: a second use of the array would copy it at each push.
      let fuel := max steps.fuel (steps.items.size + 1 + inner.fuel)
      steps := { items := steps.items.push item, fuel, values := steps.values + inner.values }
    return steps

  /-- An arm costs one level of the nesting that types and expressions share. -/
  private partial def arm : Parser Steps := do
    discard (expect "{")
    let limit := (← get).limits.nesting
    if (← get).nesting ≥ limit then
      throw ⟨"E_LIMIT", s!"resource branch nesting exceeds the supported limit of {limit}; branches, types and expressions share this budget", (← peek).span⟩
    let steps ← nested statements
    discard (expect "}")
    return steps

  /-- One statement, and what the statements inside it need. -/
  private partial def statement : Parser (Node × Steps) := do
    let t ← peek
    let start := t.span
    if ← macroInvocation then
      let t ← identifier
      throw (macroError t.value (start.through (← peek).span))
    if t.value == "let" then return ← bound start
    if ← realizesInto then return (← realize start none, {})
    if runtimeActions.contains t.value then
      return (← finish "runtime" start #[("action", ← runtimeAction)], {})
    if runtimeNumericals.contains t.value then
      return (← finish "runtime_numerical" start #[("operation", ← runtimeNumerical)], {})
    if tensorWords.contains t.value then
      return (← finish "tensor" start #[("operation", ← tensor)], {})
    if numericalWords.contains t.value then
      return (← finish "numerical" start #[("operation", ← numerical)], {})
    match t.value with
    | "fill" | "store" => writeCell start
    | "contract_tree" => return (← tree, {})
    | "contract" => return (← network, {})
    | "call" => return (← finish "call" start (← callFields), {})
    | "borrow" =>
      let (raw, operation) ← borrow
      let span := ("span", Node.span (← through start))
      if raw then return (.tagged "action" #[("action", operation), span], {})
      return (.tagged "numerical" #[("operation", operation), span], {})
    | "if" =>
      discard advance
      let literal := (← atToken "true") || (← atToken "false")
      let condition ← if literal then boolean else name
      let yes ← arm
      discard (expect "else")
      let no ← arm
      return (.tagged (if literal then "branch" else "branch_value") #[("condition", condition),
          ("yes", .list yes.items), ("no", .list no.items), ("span", .span (← through start))],
        { fuel := max yes.fuel no.fuel, values := yes.values + no.values })
    | _ => return (← finish "action" start #[("action", ← action)], {})

  private partial def bound (start : Span) : Parser (Node × Steps) := do
    discard (expect "let")
    let name ← fresh
    let noMacro : Parser Unit := do
      if ← macroInvocation then
        let t ← identifier
        throw (macroError t.value (t.span.through (← peek).span))
    if ← consume "=" then
      noMacro
      return (← realize start (some name), {})
    discard (expect ":")
    let ty ← pureType "E_RESOURCE_VALUE" "resource values require a scalar type"
    discard (expect "=")
    noMacro
    if ← consume "load" then
      let args ← enclosed (sequence [("loan", Parser.name), ("row", nat), ("column", nat)])
      return (← finish "load" start (#[("name", name), ("type", ty)] ++ args), {})
    if ← consume "value" then
      let body ← block
      return (← finish "value" start #[("name", name), ("type", ty), ("body", .block body)], { values := 1 })
    return (← finish "call_value" start ((← callFields) ++ #[("value", name), ("type", ty)]), {})
end

/-- The kernel's decoder reads the body with as much fuel. A body beyond it
would be a malformed request, without a place in the source (#704). -/
private def maxStatements := 4096

def resourceDecl (isPublic : Bool) : Parser Resource := do
  let start ← expect "resource"
  discard (expect "fn")
  let name ← fresh
  let parameters ← parens parameter
  let results ← if ← consume "returns" then parens result else pure #[]
  discard (expect "->")
  let ty ← pureType "E_TYPE" "resource results require a scalar, Pair<Nat> or Pair<Int>"
  discard (expect "{")
  let steps ← statements
  discard (expect "value")
  let value ← block
  discard (expect "}")
  let span ← through start
  if steps.fuel > maxStatements then
    throw ⟨"E_RESOURCE_LIMIT", s!"resource function exceeds the limit of {maxStatements} statements", span⟩
  return {
    body := #[("name", name), ("parameters", .list parameters), ("results", .list results),
      ("body", .list steps.items), ("value_type", ty), ("value_body", .block value)]
    values := steps.values + 1
    isPublic, span }

end Parser
end Vastitas.Frontend
