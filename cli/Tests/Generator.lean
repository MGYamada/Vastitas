import cli.Sha256
import cli.Verification.Modules
import Lean.Elab.Command

/-! Tests of the generated proof modules. Every fixture has the modules that
the Python reference wrote for one program (`dump_modules.py`), and the
generators must repeat them byte for byte. A malformed model, trace or request
is an error. -/
namespace Vastitas.Host.Verification.Tests
open Lean Elab Command

/-- The fixtures with a proof of the public source program. -/
private def programs := #["assembled-bool", "binary-lookup", "boxed-library", "branch-flow",
  "entry-status", "finite-lookup", "source-dependency", "source-files", "source-package",
  "source-request", "source-scanned", "source-scanned-single", "source-texts", "source-width",
  "static-call", "storage-extents", "storage-payloads", "unary-lookup"]
/-- The fixtures that end with the certificate of the stage model. -/
private def stages := #["boxed-program", "chunked-program", "package-dependency", "package-rows",
  "package-width"]

private def json (text : String) : Json :=
  match Json.parse text with
  | .ok j => j
  | .error e => panic! e

private def text (j : Json) (key : String) : String := (j.get key).str?.get!
private def items : Json → Array Json
  | .arr items => items
  | _ => #[]

/-- The last strings of each row: the name and the text of a module. -/
private def modulesOf (j : Json) : Array Module := (items j).map fun row =>
  let row := items row
  (row[row.size - 2]!.str?.get!, row[row.size - 1]!.str?.get!)

private def set (j : Json) (key : String) (value : Json) : Json :=
  match j with
  | .obj fields => .obj ((fields.filter (·.1 != key)).push (key,value))
  | other => other

private def failure : Gen α → Option String
  | .error e => some e
  | .ok _ => none

private def fails (x : Gen α) : Bool := (failure x).isSome

private def contains (text part : String) : Bool := (text.splitOn part).length > 1

/-- One replacement in a text that must have the replaced part. -/
private def replaced? (text source target : String) : Option String :=
  match text.splitOn source with
  | first :: second :: rest => some (first ++ target ++ source.intercalate (second :: rest))
  | _ => none
private def replaced (text source target : String) : String := (replaced? text source target).get!

/-- A recorded program and the traces of its files, each with the name under
which the generator opens it. -/
private structure Program where
  publication : Json
  model : Json
  inputs : PhysicalInputs
  sources : Sources
  traces : Array (String × ByteArray)

private def fileName : Json → ByteArray
  | .str name => name.toUTF8
  | bytes => ⟨(items bytes).map (·.nat?.get!.toUInt8)⟩

/-- The physical inputs that the reference recorded. -/
private def recordedInputs (j : Json) : PhysicalInputs :=
  let graph := j.get "graph"
  { entry := (j.get "entry").nat?.get!
    files := (items (j.get "files")).map fun file =>
      { name := fileName (file.get "name"), offset := (file.get "offset").nat?.get!
        text := text file "text" }
    file := text graph "file", root := text graph "root"
    legacyGeometry := graph.get "legacy_geometry" == .bool true
    packages := (items (graph.get "packages")).map fun row =>
      let row := items row
      { path := row[0]!.str?.get!, name := row[1]!.str?.get!, version := row[2]!.str?.get!
        dependencies := (items row[3]!).map fun edge =>
          ((items edge)[0]!.str?.get!, (items edge)[1]!.str?.get!) } }

private def tracesOf (fixture : Json) (inputs : PhysicalInputs) : Array (String × ByteArray) :=
  let rows := #[("manifest_traces", "manifest"), ("scan_traces", "scan")].flatMap fun (key,stem) =>
    (items (fixture.get key)).flatMap fun row =>
      let row := items row
      let name := fileName row[0]!
      (inputs.files.zipIdx.filter (·.1.name == name)).map fun (_,i) =>
        (s!"{stem}{i + 1}", row[1]!.str?.get!.toUTF8)
  match fixture.get "request_trace" with
  | .str trace => rows.push ("requests", trace.toUTF8)
  | _ => rows

private def Program.of (fixture : Json) : Gen Program := do
  let publication := json (text fixture "publication")
  let wire := (publication.get "revision").get "input"
  let inputs ← PhysicalInputs.of wire
  let sources ← Sources.of inputs (fixture.get "manifest" == .bool true) (hasRequest wire)
  return { publication, inputs, sources, model := json (text fixture "model")
           traces := tracesOf fixture inputs }

/-- The modules before the generator returned, and its error. The traces come
in blocks of 1000 bytes. -/
private def Program.run (p : Program) : IO (Array Module × Option String) := do
  let out ← IO.mkRef #[]
  let trace := fun name what => do
    let some (_,bytes) := p.traces.find? (·.1 == name) | fail s!"cannot read a {what}"
    let rest ← IO.mkRef bytes
    Trace.of what <| rest.modifyGet fun b => (b.extract 0 1000, b.extract 1000 b.size)
  let write := fun module => out.modify (·.push module)
  try
    discard <| ((programModules p.sources).run { model := lastModule, trace, write }).run lastModule
    return (← out.get, none)
  catch e => return (← out.get, some (toString e))

/-- The error for the program with one trace changed. -/
private def Program.edited (p : Program) (name : String) (edit : ByteArray → ByteArray) :
    IO (Array Module × Option String) :=
  { p with traces := p.traces.map fun (n,trace) => (n, if n == name then edit trace else trace) }.run

private def Program.authority (p : Program) (model : Json := p.model)
    (ir : String := text (p.publication.get "llvm") "ir") (inputs : PhysicalInputs := p.inputs)
    (texts : Array String := #[]) (triple := "t") (layout := "l") : Gen (Array Module) :=
  authorityModules (p.publication.get "revision") model triple layout ir inputs texts

private def same (label : String) (generated recorded : Array Module) : IO Unit := do
  unless generated.map (·.1) == recorded.map (·.1) do
    fail s!"{label}: the modules are {generated.map (·.1)}, not {recorded.map (·.1)}"
  for ((name,a),(_,b)) in generated.zip recorded do
    unless a == b do
      let rows := ((a.splitOn "\n").zip (b.splitOn "\n")).zipIdx
      let some ((x,y),i) := rows.find? fun ((x,y),_) => x != y | fail s!"{label}: {name} has another length"
      fail s!"{label}: {name} differs in line {i + 1}:\n  {x}\n  {y}"

private def expect (ok : Bool) (message : String) : IO Unit := unless ok do fail message

private def fixtureDir : CommandElabM System.FilePath := do
  let some dir := (System.FilePath.mk (← read).fileName).parent | throwError "no source directory"
  return dir / ".." / ".." / "tests" / "fixtures" / "verification"

private def readFixture (name : String) : CommandElabM Json := do
  let source ← IO.FS.readFile ((← fixtureDir) / s!"{name}.json")
  IO.ofExcept (Json.parse source)

private def readProgram (name : String) : CommandElabM Program := do
  IO.ofExcept (Program.of (← readFixture name))

/-! ## The fixtures -/

/-- Generate every module of a fixture from its publication, model and traces. -/
private def compareFixture (name : String) (fixture : Json) : IO Unit := do
  let full := fixture.get "require_source_program" == .bool true
  let p ← IO.ofExcept (Program.of fixture)
  let texts := (items (fixture.get "source_texts")).map (·.str?.get!)
  expect (p.inputs == recordedInputs (fixture.get "physical_inputs")) s!"{name}: physical inputs"
  expect (!full || p.sources.texts == texts) s!"{name}: source texts"
  let wire := (p.publication.get "revision").get "input"
  let stage ← IO.ofExcept do
    return (← declarationModules wire) ++ (← p.authority (texts := texts)
      (triple := text fixture "target_triple") (layout := text fixture "data_layout"))
  same name stage (modulesOf (fixture.get "modules"))
  let helpers ← IO.ofExcept (helperModules p.model)
  same name helpers (modulesOf (fixture.get "helper_modules"))
  expect ((stage ++ helpers).back?.any (·.1 == lastModule)) s!"{name}: the last module"
  let recorded := fixture.get "certificate"
  let (last,proof,goal) := if full then
      ("SourceProgram", s!"⟨publicSource, {stageProof}⟩", "sourceObligation")
    else (lastModule, stageProof, "obligation")
  expect (text recorded "module" == last && text recorded "proof" == proof &&
    text recorded "goal" == goal && text recorded "text" == certificate proof last goal)
    s!"{name}: certificate"
  if full then
    let (modules,error) ← p.run
    if let some error := error then fail s!"{name}: {error}"
    same name modules (modulesOf (fixture.get "program_modules"))

run_cmd do
  let mut files := #[]
  for entry in ← (← fixtureDir).readDir do
    if entry.path.extension == some "json" then files := files.push entry.path.fileStem.get!
  let expected := programs ++ stages ++ #["observed-declarations"]
  unless files.qsort (· < ·) == expected.qsort (· < ·) do
    throwError "the tests and the fixtures differ: {files}"
  for name in programs ++ stages do
    let fixture ← readFixture name
    unless (fixture.get "require_source_program" == .bool true) == programs.contains name do
      throwError "{name}: other modules"
    compareFixture name fixture

-- A chunk decodes a row without its observations. The package reads the rows
-- and the observations.
run_cmd do
  let fixture ← readFixture "observed-declarations"
  let recorded := modulesOf (fixture.get "modules")
  same "observed-declarations" (← IO.ofExcept
    (declarationModules ((json (text fixture "revision")).get "input"))) recorded
  let some (_,chunk) := recorded.find? (·.1.startsWith "SourceChunk0_") | throwError "no chunk"
  let some (_,package) := recorded.find? (·.1 == "SourcePackage0") | throwError "no package"
  unless contains chunk "(\"observations\", .arr #[" &&
      contains chunk "(Wire.observedFunction fnRow0_0_" && contains package "module_of_rows" &&
      contains package "kernel_decode% (Wire.moduleWith" do throwError "no observations"

-- Sixty functions of one line and `main` fill two chunks of rows and two
-- chunks of printed lines (#1061). The certificate assembles both.
run_cmd do
  let fixture ← readFixture "chunked-program"
  let modules := modulesOf (fixture.get "modules")
  let named := fun stem => (modules.filter (·.1.startsWith stem)).map (·.2)
  let rows := named "SourceChunk0_"
  let size := fun (chunk : String) =>
    ((chunk.splitOn "\n").filter (·.startsWith "def fnRow")).foldl (· + ·.utf8ByteSize) 0
  unless rows.size == 2 && rows.all (fun chunk =>
      size chunk ≤ functionChunkBytes && contains chunk ".Unobserved [") do
    throwError "chunks of rows"
  unless [".residual ", ".module_unobserved ", ".unobserved_append fnChunk0_0Plain fnChunk0_1Plain"].all
      (contains (named "SourcePackage0")[0]!) do throwError "the package of the chunks"
  let ir := text ((json (text fixture "publication")).get "llvm") "ir"
  unless (named "LLVMLines").size == 2 && ir.utf8ByteSize > lineChunkBytes &&
      ["⟨header, ⟨llvmFns0 ++ (llvmFns1)⟩, (some 60), outputs, #[], tables, diagonals⟩",
        "(VastitasOracle.FlowLines.lines_append printedChunk0 kernel_rfl% printedChunk1)",
        "(VastitasOracle.FlowLines.valid_append validChunk0 validChunk1)"].all
        (contains modules.back!.2) do throwError "chunks of lines"

/-! ## Texts -/

#guard packedChars "ab" == "(unpackChars 256 2 25185)"
#guard packedChars "aé" == "(unpackChars 2097152 2 488636513)"
#guard packedChars "" == "(unpackChars 256 0 0)"
#guard Sha256.digest (packedChars (String.ofList (List.replicate 50 '🪐' ++ List.replicate 3 'é'))).toUTF8 ==
  "cd6fa58490ed694da267aa2992eb547f6db54d73967bc0a3540a5b4c935e74d7"
#guard Sha256.digest (packedChars (String.ofList (List.replicate 128 'x'))).toUTF8 == "2e046b197467dbc31cd5c1452cf5a64b2fb598384ea446685ff0a4917b0f8438"
#guard slotNumeral "aλ" == "0x77800062"
#guard slotNumeral "λab界c" == "0x32000000000000754d0003180018800000003bc"
#guard Sha256.digest (slotNumeral (String.join (List.replicate 40 "a界😀"))).toUTF8 ==
  "c92a4fbd2533b48878c8a683f4be1b80c23cb7aa237d99980a6f3dd56b088718"
#guard charsLiteral "a'\"\\\n".toList == r#"['a', '\'', '\"', '\\', '\u000a']"#
#guard leanString "a\"b\\c\n\x7f\u0080λ" == "\"a\\\"b\\\\c\\u000a\\u007f\u0080λ\""
#guard stringLiteral (String.join (List.replicate 6 "0123456789")) ==
  "((\"012345678901234\" ++ \"567890123456789\") ++ (\"012345678901234\" ++ \"567890123456789\"))"
#guard longer "éé" 1 && !longer "éé" 2 && !longer "" 0
#guard (pieces (String.ofList (List.replicate 257 'é')) 128).map (·.length) == #[128, 128, 1]
#guard runs #[3, 3, 9, 1, 1] 6 == #[(0,2), (2,3), (3,5)] && runs #[] 6 == #[]

private def literal (source : String) : Option String := (jsonLiteral (json source)).toOption
#guard literal "340282366920938463463374607431768211457" ==
  some "(toJson (340282366920938463463374607431768211457 : Int))"
#guard literal "\"é🪐\\n\"" == some ".str \"é🪐\\u000a\""
#guard literal "[1, 2.5]" == none && literal "1e3" == none
#guard literal r#"{"z": {}, "a": [[], "x"]}"# ==
  some r#"(Json.mkObj [("a", .arr #[.arr #[], .str "x"]), ("z", (Json.mkObj []))])"#

/-! ## Declarations -/

private def declared (packages : String) : Gen (Array Module) := declarationModules <| json <|
  "{\"version\": 10, \"file\": \"main.vast\", \"root\": \"r\", \"root_source\": {}, \"packages\": " ++
    packages ++ "}"
#guard !fails (declared "[]")
#guard fails (declared "{}")
#guard fails (declared r#"[{"modules": [{"functions": [1.5]}]}]"#)
-- A malformed row keeps its spelling. The kernel rejects it when it evaluates
-- the decoder, which fails the worker of the package.
#guard match declared ("[{\"modules\": [{\"functions\": \"abc\", \"methods\": [" ++
    String.join (List.replicate 9 "{}, ") ++ "7]}]}]") with
  | .ok modules => modules[0]!.1 == "SourcePackage0" &&
    [r#"("functions", .str "abc")"#, "(Json.mkObj []), (toJson (7 : Int))]",
      "kernel_decode% (Wire.package packageRow0)"].all (contains modules[0]!.2)
  | .error _ => false

-- The row of a module without its functions has a limit.
private def namedModule (bytes : Nat) : Gen Unit := checkDeclarations <| json <|
  "{\"packages\": [{\"modules\": [{\"functions\": [], \"path\": \"" ++ "".pushn 'a' bytes ++ "\"}]}]}"
#guard
  let empty := "(Json.mkObj [(\"functions\", .arr #[]), (\"path\", .str \"\")])".utf8ByteSize
  !fails (namedModule (declarationRowBytes - empty)) &&
    (failure (namedModule (declarationRowBytes - empty + 1))).any
      (·.endsWith s!"at most 524288 bytes of Lean text, and one module has {declarationRowBytes + 1}")

/-! ## Models -/

private def spells (term : Json → Gen String) (source expected : String) : Bool :=
  (term (json source)).toOption == some expected
/-- `#guard` goes on after a panic, so a source that is no JSON is not refused. -/
private def rejects (term : Json → Gen String) (sources : List String) : Bool :=
  sources.all fun source => match Json.parse source with
    | .ok j => fails (term j)
    | .error _ => false
/-- Whether every replacement in an accepted model makes it an error. -/
private def rejectsEdits (term : Json → Gen String) (model : String) (edits : List (String × String)) :
    Bool := edits.all fun (source,target) =>
      (replaced? model source target).any fun changed => rejects term [changed]

#guard !rejects flowOp ["this is not JSON"]
#guard !rejectsEdits flowOp r#"["int", "x"]"# [("no such part", "")]

#guard spells flowOp r#"["int", "-7"]"# ".exact (.int (-7))"
#guard failure (flowOp (json r#"["nat", "-1"]"#)) == some "negative natural literal"
#guard rejects flowOp [r#"["nat", "01"]"#, r#"["int", "-0"]"#, r#"["int", "+1"]"#,
  r#"["int", ""]"#, r#"["int", 5]"#, r#"["apply", "int_pow", [0, 1]]"#,
  r#"["apply", "int_add", [0, -1]]"#, r#"["apply", "int_add", [0, true]]"#,
  r#"["apply", "int_add", "01"]"#, r#"["invoke", 1.0, []]"#, r#"["compare", "Int", 0, 1]"#,
  r#"{"op": "nat"}"#]
#guard spells flowOp r#"["apply", "nat_to_int", [0]]"# ".exact (.apply .natToInt [0])"
#guard spells flowOp r#"["compare", "Int", "exact.le.v1", 1, 2]"# ".exact (.compare .int .le 1 2)"
#guard spells flowOp r#"["or", 3, 4]"# ".boolOr 3 4"
-- Every row of the closed tables. The recorded programs reach only some.
#guard [("Int", ".int"), ("Nat", ".nat"), ("Bool", ".bool"), ("Unit", ".unit"),
  ("Pair<Int>", "(.pair .int)"), ("Pair<Nat>", "(.pair .nat)"),
  ("F32<RR>", "(.real .binary32)"), ("F64<RR>", "(.real .binary64)"), ("Finite", ".finite"),
  ("F32<CC>", "(.complex .binary32)"), ("F64<CC>", "(.complex .binary64)"),
  ("Status", ".status")].all fun (name,term) =>
    spells valueKind s!"\"{name}\"" term
#guard [("int_add", "(.int .add)"), ("int_sub", "(.int .sub)"), ("int_mul", "(.int .mul)"),
  ("int_div", "(.int .div)"), ("nat_add", "(.nat .add)"), ("nat_sub", "(.nat .sub)"),
  ("nat_mul", "(.nat .mul)"), ("nat_div", "(.nat .div)"), ("nat_int_div", ".natIntDiv"),
  ("int_nat_div", ".intNatDiv"), ("int_neg", ".neg"), ("nat_to_int", ".natToInt"),
  ("nat_pair", "(.pair .nat)"), ("nat_pair_first", "(.project .nat true)"),
  ("nat_pair_second", "(.project .nat false)"), ("int_pair", "(.pair .int)"),
  ("int_pair_first", "(.project .int true)"), ("int_pair_second", "(.project .int false)")].all
    fun (name,term) => spells flowOp s!"[\"apply\", \"{name}\", [4, 2]]" s!".exact (.apply {term} [4, 2])"
-- The steps on an `IOError`: one for each constructor, the tag and one for each part.
#guard [("fault_unexpected_eof", "(.fault .unexpectedEof)"), ("fault_invalid_utf8", "(.fault .invalidUtf8)"), ("fault_invalid_integer", "(.fault .invalidInteger)"), ("fault_out_of_range", "(.fault .outOfRange)"), ("fault_read_fault", "(.fault .readFault)"), ("fault_write_fault", "(.fault .writeFault)"), ("fault_os", "(.fault .os)"), ("fault_kind", "(.fault .kind)"),
  ("fault_tag", ".faultTag"), ("fault_get_invalid_utf8", "(.faultPart .invalidUtf8)"), ("fault_get_read_fault", "(.faultPart .readFault)"), ("fault_get_write_fault", "(.faultPart .writeFault)"), ("fault_get_os", "(.faultPart .os)"), ("fault_get_kind", "(.faultPart .kind)")].all
    fun (name,term) => spells flowOp s!"[\"apply\", \"{name}\", [3]]" s!".exact (.apply {term} [3])"
#guard spells flowOp r#"["apply", "fault_out_of_range", []]"# ".exact (.apply (.fault .outOfRange) [])"
#guard rejects flowOp [r#"["apply", "fault_eof", []]"#, r#"["apply", "fault_get_out_of_range", [0]]"#,
  r#"["apply", "fault_get", [0]]"#]
#guard spells flowBlock
  r#"{"params": ["IOError"], "ops": [["option", "IOError", "option_some", 0], ["result", "Int", "IOError", "result_err", 0]], "exit": ["ret", 1]}"#
  "⟨[.fault], [.option .fault .some 0, .outcome .int .fault .err 0], .ret 1⟩"
#guard ["eq", "ne", "lt", "le", "gt", "ge"].all fun op =>
  [("Int", ".int"), ("Nat", ".nat")].all fun (sort,term) =>
    spells flowOp s!"[\"compare\", \"{sort}\", \"exact.{op}.v1\", 1, 2]" s!".exact (.compare {term} .{op} 1 2)"
#guard [("[\"unit\"]", ".unit"), ("[\"bool\", false]", ".boolean false"), ("[\"not\", 5]", ".boolNot 5"),
  ("[\"and\", 3, 4]", ".boolAnd 3 4"), ("[\"eq\", 3, 4]", ".boolEq 3 4"),
  ("[\"finite\", 7]", ".finite 7"), ("[\"status\", \"-7\"]", ".status (-7)"), ("[\"finite_eq\", 3, 4]", ".finiteEq 3 4"),
  ("[\"finite_ne\", 3, 4]", ".finiteNe 3 4"), ("[\"lookup\", 2, [0, 1]]", ".lookup 2 [0, 1]"),
  ("[\"ne\", 3, 4]", ".boolNe 3 4"), ("[\"invoke\", 6, [1, 0]]", ".invoke 6 [1, 0]")].all
    fun (source,term) => spells flowOp source term
#guard [("32", "0"), ("32", "4294967295"), ("64", "18446744073709551615")].all fun (width,bits) =>
  spells flowOp s!"[\"real\", \"F{width}<RR>\", \"{bits}\"]" s!".real .binary{width} {bits}"
#guard ["32", "64"].all fun width =>
  spells flowOp s!"[\"real_op\", \"f{width}_neg\", [3]]" s!".realOp .binary{width} .neg [3]" &&
  ["add", "sub", "mul", "div"].all fun op =>
    spells flowOp s!"[\"real_op\", \"f{width}_{op}\", [4, 2]]" s!".realOp .binary{width} (.binary .{op}) [4, 2]"
#guard ["32", "64"].all fun width =>
  spells flowOp s!"[\"real_op\", \"f{width}_complex\", [0, 1]]" s!".realOp .binary{width} .complex [0, 1]" &&
  [("of_int", ".ofInt"), ("floor_int", ".floor"), ("abs", ".abs"),
   ("real_part", "(.component false)"), ("imag_part", "(.component true)")].all fun (name,op) =>
    spells flowOp s!"[\"real_op\", \"f{width}_{name}\", [0]]" s!".realOp .binary{width} (.scalar {op}) [0]"
#guard ["eq", "ne", "lt", "le", "gt", "ge"].all fun op => ["32", "64"].all fun width =>
  spells flowOp s!"[\"real_compare\", \"F{width}<RR>\", \"exact.{op}.v1\", 1, 2]"
    s!".realCompare .binary{width} .{op} 1 2"
#guard [("Nat", ".nat"), ("Int", ".int"), ("Pair<Nat>", "(.pair .nat)"), ("Pair<Int>", "(.pair .int)"),
    ("Option", ".option")].all fun (kind,payload) =>
  [("option_none", ".none"), ("option_some", ".some"), ("option_is_some", ".isSome"), ("option_get", ".get")].all
    fun (name,step) => spells flowOp s!"[\"option\", \"{kind}\", \"{name}\", 3]" s!".option {payload} {step} 3"
#guard rejects flowOp [r#"["option", "Bool", "option_some", 0]"#, r#"["option", "F64<RR>", "option_get", 0]"#,
  r#"["option", "Int", "option_take", 0]"#, r#"["option", "Int", "option_get", [0]]"#,
  r#"["option", "Int", "option_get"]"#]
#guard spells flowBlock r#"{"params": ["Option"], "ops": [["option", "Int", "option_get", 0]], "exit": ["ret", 1]}"#
  "⟨[.option], [.option .int .get 0], .ret 1⟩"
#guard [("vec_new", ".new"), ("vec_push", ".push"), ("vec_len", ".len"), ("vec_get", ".get")].all
  fun (name,step) => spells flowOp s!"[\"vec\", \"Int\", \"{name}\", [3, 4]]" s!".vec .int {step} [3, 4]"
#guard spells flowOp r#"["option", "Vec", "option_get", 2]"# ".option .vec .get 2"
#guard [("result_ok", ".ok"), ("result_err", ".err"), ("result_is_ok", ".isOk"), ("result_get_ok", ".getOk"),
    ("result_get_err", ".getErr")].all fun (name,step) =>
  spells flowOp s!"[\"result\", \"Int\", \"Vec\", \"{name}\", 3]" s!".outcome .int .vec {step} 3"
#guard rejects flowOp [r#"["result", "Bool", "Int", "result_ok", 0]"#, r#"["result", "Int", "Result", "result_ok", 0]"#,
  r#"["result", "Int", "Int", "result_take", 0]"#, r#"["result", "Int", "Int", "result_get_ok", [0]]"#,
  r#"["result", "Int", "result_get_ok", 0]"#]
#guard spells flowBlock
  r#"{"params": ["Result"], "ops": [["result", "Int", "Option", "result_get_err", 0]], "exit": ["ret", 1]}"#
  "⟨[.outcome], [.outcome .int .option .getErr 0], .ret 1⟩"
-- A string literal and the steps on a string.
#guard spells flowOp r#"["string", "ab"]"# ".string \"ab\""
#guard spells flowOp r#"["string", ""]"# ".string \"\""
#guard spells flowOp r#"["string", "a\"b\\"]"# ".string \"a\\\"b\\\\\""
#guard [("text_bytes", ".bytes"), ("text_scalars", ".scalars"), ("text_boundary", ".boundary"), ("text_eq", ".equal"),
    ("text_ne", ".differ")].all fun (name,step) =>
  spells flowOp s!"[\"text\", \"{name}\", [3, 4]]" s!".text {step} [3, 4]"
#guard rejects flowOp [r#"["string", 7]"#, r#"["string"]"#, r#"["text", "text_len", [0]]"#,
  r#"["text", "text_bytes", 0]"#, r#"["text", "text_bytes"]"#]
#guard spells flowBlock
  r#"{"params": ["String"], "ops": [["option", "String", "option_some", 0], ["result", "Int", "String", "result_err", 0]], "exit": ["ret", 1]}"#
  "⟨[.text], [.option .text .some 0, .outcome .int .text .err 0], .ret 1⟩"
#guard rejects flowOp [r#"["vec", "Nat", "vec_len", [0]]"#, r#"["vec", "Int", "vec_pop", [0]]"#,
  r#"["vec", "Int", "vec_len", 0]"#, r#"["vec", "Int", "vec_len"]"#]
#guard spells flowBlock r#"{"params": ["Vec", "Int"], "ops": [["vec", "Int", "vec_get", [0, 1]]], "exit": ["ret", 2]}"#
  "⟨[.vec, .int], [.vec .int .get [0, 1]], .ret 2⟩"
#guard rejects flowOp [r#"["real", "F64<CC>", "1"]"#, r#"["real", "F32<RR>", "4294967296"]"#,
  r#"["real", "F64<RR>", "18446744073709551616"]"#, r#"["real", "F64<RR>", "-1"]"#, r#"["real", "F64<RR>", 1]"#,
  r#"["real_op", "f64_rem", [0, 1]]"#, r#"["real_op", "f64_add", 0]"#,
  r#"["real_compare", "F64<RR>", "exact.cmp.v1", 1, 2]"#, r#"["real_compare", "Int", "exact.eq.v1", 1, 2]"#]
#guard [("allocate", "allocate"), ("drop", "drop"), ("fill", "fill"), ("store", "store"),
  ("expect", "expect"), ("copy", "copy"), ("gemm", "gemm"), ("pack3", "pack3"), ("regroup3", "regroup3"),
  ("diagonal_scale", "diagonalScale"), ("diagonal_adjoint", "diagonalAdjoint"),
  ("diagonal_pair", "diagonalPair")].all fun (name,term) =>
    spells flowBlock ("{\"params\": [], \"ops\": [], \"exit\": " ++
        s!"[\"invoke\", \"{name}\", [1, 18446744073709551615], [[7, true], [0, false]], [], [2, []], [3, [1]]]}")
      s!"⟨[], [], .invoke ⟨.{term}, [.constant 1, .constant 18446744073709551615], [(7, true), (0, false)], []⟩ ⟨2, []⟩ ⟨3, [1]⟩⟩"
#guard spells flowBlock
  r#"{"params": ["Int"], "ops": [], "exit": ["invoke", "allocate", [4, 0, ["extent", 0]], [], [], [2, []], [3, []]]}"#
  "⟨[.int], [], .invoke ⟨.allocate, [.constant 4, .constant 0, .extent 0], [], []⟩ ⟨2, []⟩ ⟨3, []⟩⟩"
#guard spells flowBlock
  r#"{"params": [], "ops": [], "exit": ["invoke", "expect", [], [], [[2, 5, ["check"]], [17, 1, ["a", "main"]]], [2, []], [3, []]]}"#
  "⟨[], [], .invoke ⟨.expect, [], [], [⟨2, 5, [\"check\"]⟩, ⟨17, 1, [\"a\", \"main\"]⟩]⟩ ⟨2, []⟩ ⟨3, []⟩⟩"
#guard ["extent", "guard"].all fun reason =>
  spells flowBlock ("{\"params\": [], \"ops\": [], \"exit\": [\"fail\", \"" ++ reason ++ "\"]}")
    s!"⟨[], [], .fail (some .{reason})⟩"
#guard spells flowBlock r#"{"params": ["Int"], "ops": [], "exit": ["fail"]}"# "⟨[.int], [], .fail⟩"
#guard rejects flowBlock (["[\"invoke\", \"free\", [], [], [], [1, []], [2, []]]",
  "[\"invoke\", \"drop\", [18446744073709551616], [], [], [1, []], [2, []]]",
  "[\"invoke\", \"drop\", [], [[true, 1]], [], [1, []], [2, []]]", "[\"invoke\", \"drop\", [], [], [], [1, []]]",
  "[\"invoke\", \"drop\", [[\"extent\", -1]], [], [], [1, []], [2, []]]",
  "[\"invoke\", \"drop\", [[\"slot\", 0]], [], [], [1, []], [2, []]]",
  "[\"invoke\", \"drop\", [], [], [1, []], [2, []]]", "[\"invoke\", \"expect\", [], [], [[1, 2, \"f\"]], [1, []], [2, []]]",
  "[\"invoke\", \"expect\", [], [], [[1, -2, [\"f\"]]], [1, []], [2, []]]",
  "[\"invoke\", \"expect\", [], [], [[1, 2, [3]]], [1, []], [2, []]]",
  "[\"fail\", 0]", "[\"fail\", \"range\"]", "[\"fail\", \"guard\", 0]"].map fun exit => "{\"params\": [], \"ops\": [], \"exit\": " ++ exit ++ "}")
#guard rejects flowOp [r#"["compare", "Int", "exact.cmp.v1", 1, 2]"#,
  r#"["compare", "Bool", "exact.eq.v1", 1, 2]"#, r#"["bool", 1]"#, r#"["xor", 1, 2]"#,
  r#"["status", 7]"#, r#"["status", "007"]"#]
#guard rejects flowBlock [r#"{"params": ["Int"], "ops": [], "exit": ["jump", [1, [0], 2]]}"#,
  r#"{"params": ["Float"], "ops": [], "exit": ["ret", 0]}"#]
#guard spells flowBlock
  r#"{"params": ["Bool"], "ops": [["bool", true]], "exit": ["branch", 1, [2, []], [3, [1]]]}"#
  "⟨[.bool], [.boolean true], .branch 1 ⟨2, []⟩ ⟨3, [1]⟩⟩"

private def modelWith (field value : String) : Json := json s!"\{\"{field}\": {value}}"
private def sites (outputs : String) : Option String := (outputSites (modelWith "outputs" outputs)).toOption
#guard sites "[[0, null], [2, \"x\"]]" == some "#[(0, none), (2, some \"x\")]"
#guard sites "[]" == some "#[]" && (outputSites (json "{}")).toOption == some "#[]"
#guard ["{}", "[0]", "[[0, 1]]", "[[-1, null]]"].all (sites · == none)
private def tablesOf (tables : String) : Option (Array String) := (flowTables (modelWith "tables" tables)).toOption
#guard tablesOf "[[[2, 1], [0, 3]], [[], [5]]]" == some #["⟨[2, 1], [0, 3]⟩", "⟨[], [5]⟩"]
#guard (flowTables (json "{}")).toOption == some #[]
#guard ["{}", "[[[1]]]", "[[[-1], [0]]]"].all (tablesOf · == none)
private def diagonalsOf (tables : String) : Option String := (flowDiagonals (modelWith "diagonals" tables)).toOption
#guard diagonalsOf "[[1, 18446744073709551615], []]" == some "#[[1, 18446744073709551615], []]"
#guard (flowDiagonals (json "{}")).toOption == some "#[]"
#guard ["{}", "[1]", "[[-1]]", "[[18446744073709551616]]"].all (diagonalsOf · == none)
private def entryOf (entry : String) : Option String := (flowEntry (modelWith "entry" entry)).toOption
#guard entryOf "3" == some "(some 3)" && entryOf "null" == some "none"
#guard ["-1", "\"3\"", "[3]"].all (entryOf · == none) && (flowEntry (json "{}")).toOption == none
-- An exported function has the name of its source function.
#guard spells flowFunction r#"{"result": "Finite", "blocks": [{"params": ["Finite"], "ops": [], "exit": ["ret", 0]}]}"#
  "⟨.finite, #[⟨[.finite], [], .ret 0⟩], none⟩"
#guard spells flowFunction
  r#"{"result": "Int", "blocks": [{"params": ["Int"], "ops": [], "exit": ["ret", 0]}], "exported": "λ.f"}"#
  "⟨.int, #[⟨[.int], [], .ret 0⟩], some \"λ.f\"⟩"
#guard rejects flowFunction [r#"{"result": "Int", "blocks": [], "exported": null}"#,
  r#"{"result": "Int", "blocks": [], "exported": 1}"#]
#guard spells flowSignature r#"{"result": "Bool", "blocks": [{"params": ["Int", "Status"]}, {"params": []}]}"#
  "⟨[.int, .status], .bool⟩"
#guard rejects flowSignature [r#"{"result": "Bool", "blocks": []}"#, r#"{"result": "Real", "blocks": [{"params": []}]}"#]

/-! ## The authority -/

-- The kernel evaluates a program.
#guard match helperModules (json r#"{"kind": "program", "value": "-3"}"#) with
  | .ok #[(name,body)] => name == "FlowEvaluation" &&
    contains body "code.entryValue = some (-3 : Int) := by decide +kernel"
  | _ => false
#guard fails (helperModules (json r#"{"kind": "program", "value": "03"}"#))
-- A library has no entry.
#guard match helperModules (json r#"{"kind": "library", "value": null}"#) with
  | .ok #[(name,body)] => name == "FlowEvaluation" && contains body "code.entry = none := rfl"
  | _ => false

run_cmd do
  let p ← readProgram "boxed-program"
  let ir := text (p.publication.get "llvm") "ir"
  let extra := { p.inputs with files := p.inputs.files.push p.inputs.files[0]! }
  for (result,error) in [(p.authority, none),
      (p.authority (ir := "target triple\n"), some "incomplete printed header"),
      (p.authority (ir := "a\nb\nc\n"), some "noncanonical body delimiters"),
      (p.authority (ir := ir ++ "x"), some "noncanonical body delimiters"),
      (p.authority (model := set p.model "value" (.str "007")), some "invalid integer literal"),
      (p.authority (model := set p.model "entry" (.number "-1")), some "invalid SSA index"),
      (p.authority (model := set p.model "entry" .null), some "a program has an entry, and a library has none"),
      (p.authority (model := set p.model "kind" (.str "library")),
        some "a program has an entry, and a library has none"),
      (p.authority (inputs := extra), some "expected one flat physical input"),
      (p.authority (texts := #["a", "a"]), some "repeated source text")] do
    unless failure result == error do throwError "{failure result} is not {error}"

-- The roots of the export end with the goal of the certificate.
#guard authorityRoots == #["propext", "Classical.choice", "Quot.sound", "Eq.refl", "id",
  "VastitasOracle.FlowCertificate.Valid.mk", "VastitasOracle.FlowCertificate.printedLines",
  "VastitasProof.packageOwners", "VastitasProof.physicalInputs", "VastitasProof.sourceDecoded",
  "VastitasProof.obligation", "VastitasProof.linesChecked", "VastitasProof.typed",
  "VastitasProof.evaluated", "And.intro", "VastitasProof.publicSource", goal]

/-! ## Physical inputs -/

private def package := r#"{"source": "p/Vastitas.toml", "name": "p", "version": "0.1.0", "dependencies": []}"#
private def request := r#"{"file": "p/main.vast", "root": "p", "root_source": {"offset": 30,
  "text": "main", "files": [{"path": "p/Vastitas.toml", "offset": 0, "text": "m"},
  {"path": [112, 47, 255], "offset": 10, "text": "a"}, {"path": "p/main.vast", "offset": 30}]},
  "packages": ["# ++ package ++ "]}"
private def inputsOf (request : String) : Gen PhysicalInputs := PhysicalInputs.of (json request)

#guard match inputsOf request with
  | .ok i => i.entry == 2 && !i.legacyGeometry && i.files.map (·.text) == #["m", "a", "main"] &&
    i.files.map (·.label) == #[some "p/Vastitas.toml", none, some "p/main.vast"]
  | .error _ => false
#guard [("\"offset\": 30}]", "\"offset\": 31, \"text\": \"\"}]", "missing physical entry"),
    ("\"offset\": 10", "\"offset\": -1", "invalid physical source offset"),
    ("\"offset\": 10", "\"offset\": 18446744073709551616", "invalid physical source offset"),
    ("[112, 47, 255]", "[112, 47, 256]", "invalid physical input path"),
    ("[112, 47, 255]", "{}", "invalid physical input path"),
    ("\"text\": \"a\"", "\"text\": 1", "expected a string"),
    ("\"root\": \"p\"", "\"root\": \"p\", \"legacy_geometry\": null", "invalid compatibility profile")].all
  fun (source,target,error) => failure (inputsOf (replaced request source target)) == some error

#guard quiet "resourc indexe\nresOurce" && !quiet "a resource" && !quiet "reindexed"

/-- The inputs of a program with other packages, files or texts. -/
private def sourcesOf (edit : PhysicalInputs → PhysicalInputs) (package := true) (request := false) :
    Gen Sources := do Sources.of (edit (← inputsOf Tests.request)) package request
private def added (name text : String) (inputs : PhysicalInputs) : PhysicalInputs :=
  { inputs with files := inputs.files.push { name := name.toUTF8, offset := 100, text } }
private def filler (count : Nat) := String.ofList (List.replicate count 'q')

#guard match sourcesOf (added "p/again" "a") with
  | .ok s => s.texts == #["a", "main"] && s.manifests == #[some 0, none, none, none]
  | .error _ => false
#guard failure (sourcesOf fun i => { i with packages := i.packages ++ i.packages }) ==
  some "repeated package manifest"
#guard [added "p/Vastitas.toml" "m", fun i => { i with files := i.files.extract 1 3 }].all fun edit =>
  failure (sourcesOf edit) == some "a package manifest must be exactly one physical input"
#guard failure (sourcesOf fun i => { i with files := i.files.extract 0 1 }) ==
  some "a single physical input must be a source text"
-- A text without a trigger counts only with a request, and a flat program has
-- no package walk.
#guard !fails (sourcesOf (added "p/q" (filler scannedBytes)))
#guard !fails (sourcesOf (added "p/q" (filler (scannedBytes - 5))) (request := true))
#guard [(filler (scannedBytes - 4), true), (filler (scannedBytes - 7) ++ "resource", false)].all
  fun (text,request) => (failure (sourcesOf (added "p/q" text) (request := request))).any (·.startsWith
    ("the program is outside the certified source fragment: public source proof scans at most " ++
      s!"{scannedBytes} bytes of texts"))
#guard failure (sourcesOf id (package := false) (request := true)) == some
  ("the program is outside the certified source fragment: public source proof scans exact " ++
    "declarations and realizations only in package programs")

run_cmd do
  for (name,expected) in [("source-request", true), ("storage-payloads", false), ("source-package", false)] do
    unless (← readProgram name).sources.request == expected do throwError "{name}: request"

/-! ## Manifests -/

/-- The terms of three cursors and the definitions that they share, from
`manifest_source.cursor_fields` of the reference. No recorded program has the
geometry, setting and role fields. -/
private def cursors : Gen (Array String × Array String) := do
  let rows := #[r#"{"tableField": ["setting", "scheme"], "inlineTables": ["geometry",
      ["role", ["scheme", "origin"]], ["dependencyPath", ["dep", 3, 6]]], "hasSourceRoot": false,
      "endValue": true, "tables": [[["geometry_compat"], "header"],
        [["geometry_compat", "scheme"], "dotted"]],
      "geometry": [[["scheme", "origin"], ["pkg::origin", 10, 21]],
        [["point"], ["pkg::Point \"q\"", 30, 340282366920938463463374607431768211457]]]}"#,
    r#"{"tableField": "dependencies", "inlineTables": [], "hasSourceRoot": true, "endValue": false,
      "dependency": ["dep", [["dep", 1, 4], ["../dep", 7, 15]]], "name": "app", "version": "0.1.0"}"#,
    r#"{"tableField": ["dependency", ["other", 20, 25]], "inlineTables": [], "hasSourceRoot": true,
      "endValue": false, "dependency": ["other", null], "edition": "2026", "tables": [],
      "geometry": []}"#]
  let terms := rows.zipIdx.mapM fun (row,i) => cursorTerm (json row) (i + 1)
  let (terms,retained) ← terms.run {}
  return (terms,retained.lines)

#guard cursors.toOption == some (#[
  r#"{ tableField := .setting "scheme", inlineTables := [.geometry, .role ["scheme", "origin"], .dependencyPath ⟨"dep", 3, 6⟩], tables := tables1, decls := { geometry := some geometry1 }, endValue := true }"#,
  "{ tableField := .dependencies, inlineTables := [], tables := tables1, decls := { deps := deps2, geometry := some geometry1 }, name := some value_name, version := some value_version, hasSourceRoot := true }",
  r#"{ tableField := .dependency ⟨"other", 20, 25⟩, inlineTables := [], tables := tables3, decls := { deps := deps3, geometry := some geometry3 }, name := some value_name, version := some value_version, edition := some value_edition, hasSourceRoot := true }"#],
  #[r#"def tables1 : Tables := ((({} : Tables).insert ["geometry_compat"] .header).insert ["geometry_compat", "scheme"] .dotted)"#,
  r#"def geometry1 : List (List String × Written) := [(["scheme", "origin"], ⟨"pkg::origin", 10, 21⟩), (["point"], ⟨"pkg::Point \"q\"", 30, 340282366920938463463374607431768211457⟩)]"#,
  r#"def deps2 := ({} : Std.TreeMap String (Option Dependency)).insert "dep" (some ⟨⟨"dep", 1, 4⟩, ⟨"../dep", 7, 15⟩⟩)"#,
  r#"def value_name : String := "app""#,
  r#"def value_version : String := "0.1.0""#,
  "def tables3 : Tables := tables1",
  r#"def deps3 := deps2.insert "other" none"#,
  "def geometry3 : List (List String × Written) := []",
  r#"def value_edition : String := "2026""#])

/-- The error for a cursor with one field changed or added. -/
private def cursorError (key value : String) (retained : Retained := {}) : Option String :=
  let row := json <| r#"{"tableField": "package", "inlineTables": [], "hasSourceRoot": false,"# ++
    r#" "endValue": false}"#
  failure ((cursorTerm (set row key (json value)) 1).run retained)

-- The reference accepts some of these shapes, or has messages of its own.
#guard [("inlineTables", r#"{"root": 1}"#, "unknown manifest field"),
    ("tableField", r#"{"setting": 1, "abc": 2}"#, "unknown manifest field"),
    ("tableField", r#"["setting", 1]"#, "unknown manifest field"),
    ("tableField", "\"other\"", "unknown manifest field"),
    ("dependency", r#"["dep", [["dep", 1, 4], ["dep", 5, 8], 0]]"#, "invalid manifest value or span"),
    ("dependency", r#"["dep", null, 0]"#, "invalid dependency alias"),
    ("dependency", "[1, null]", "invalid dependency alias"),
    ("dependency", r#"["dep", [["dep", 4, 1], ["dep", 5, 8]]]"#, "invalid manifest value or span"),
    ("dependency", r#"["dep", [["dep", -1, 1], ["dep", 5, 8]]]"#, "invalid manifest value or span"),
    ("dependency", r#"["dep", [["dep", 1.0, 2], ["dep", 5, 8]]]"#, "invalid manifest value or span"),
    ("tables", r#"[[["package"], "header", 0]]"#, "unknown manifest table form"),
    ("tables", r#"[[["package"], "other"]]"#, "unknown manifest table form"),
    ("tables", r#"[["package", "header"]]"#, "invalid TOML path"),
    ("tables", "\"ab\"", "unknown manifest table form"),
    ("geometry", r#"[[["a"], ["b", 0, 1], 2]]"#, "invalid TOML path"),
    ("name", "1", "repeated or invalid manifest value"),
    ("hasSourceRoot", "1", "invalid manifest cursor flag"),
    ("extra", "true", "unexpected manifest cursor field")].all fun (key,value,error) =>
  cursorError key value == some error
#guard cursorError "name" "\"a\"" == none
#guard cursorError "name" "\"a\"" { values := [("name", "a")] } ==
  some "repeated or invalid manifest value"

/-- The modules of a generator that reads no trace. -/
private def emitted (generator : Emit Unit) : IO (Array Module) := do
  let out ← IO.mkRef #[]
  let noTrace := fun _ _ => fail "no trace"
  discard <| (generator.run ⟨"Model", noTrace, fun module => out.modify (·.push module)⟩).run "Before"
  out.get

-- `source_program.index_modules` of the reference: paths of several lengths,
-- one that is not UTF-8, and enough manifests for two modules.
run_cmd do
  let path := fun (name : ByteArray) => "/p/".toUTF8 ++ name ++ "Vastitas.toml".toUTF8
  same "lookup" (← emitted (manifestLookup #[(path "b/".toUTF8, 4), (path .empty, 0),
    (path ⟨#[255, 47]⟩, 2), (path "a/".toUTF8, 7)])) #[("ManifestLookup0", "import Before
import VastitasOracle.CertificateManifests
namespace VastitasProof.ManifestLookup
def find0 (key : Nat) : Option Nat := match compare key 0x16c6d6f742e73617469747361562f702f with | .lt => none | .eq => some 0 | .gt => none
def find1 (key : Nat) : Option Nat := match compare key 0x16c6d6f742e73617469747361562f612f702f with | .lt => find0 key | .eq => some 7 | .gt => none
def find3 (key : Nat) : Option Nat := match compare key 0x16c6d6f742e73617469747361562fff2f702f with | .lt => none | .eq => some 2 | .gt => none
def find2 (key : Nat) : Option Nat := match compare key 0x16c6d6f742e73617469747361562f622f702f with | .lt => find1 key | .eq => some 4 | .gt => find3 key
def byPath (owner : String) : Option Nat := let key := VastitasOracle.CertificateManifests.key owner; find2 key
end VastitasProof.ManifestLookup
")]
  let many ← emitted <| manifestLookup <| (Array.range 130).map fun i =>
    (path s!"{1000 + i}/".toUTF8, i)
  unless many.map (fun (name,body) => (name, (body.splitOn "\n").length - 1)) ==
      #[("ManifestLookup0", 132), ("ManifestLookup128", 7)] do throwError "lookup modules"

/-! ## Traces -/

private def linesOf (trace : ByteArray) : Array String :=
  (((String.fromUTF8! trace).splitOn "\n").dropLast).toArray
private def traceOf (lines : Array String) : ByteArray :=
  (String.join (lines.toList.map (· ++ "\n"))).toUTF8

/-- The error of each edit of the lines of a trace. -/
private def rejectsTraces (p : Program) (name : String)
    (cases : List ((Array String → Array String) × String)) : IO Unit := do
  for ((edit,message),i) in cases.zipIdx do
    let (_,error) ← p.edited name fun trace => traceOf (edit (linesOf trace))
    unless error == some message do fail s!"{name}, case {i}: {error}"

private def inLine (i : Nat) (source target : String) (lines : Array String) : Array String :=
  lines.modify i (replaced · source target)
private def inLast (source target : String) (lines : Array String) : Array String :=
  inLine (lines.size - 1) source target lines

run_cmd do
  let p ← readProgram "source-dependency"
  unless p.inputs.files[0]!.text.utf8ByteSize == 101 && p.sources.manifests[0]! == some 1 do
    throwError "another fixture"
  let initial := "invalid initial manifest position"
  let final := "manifest trace must finish at EOF"
  let position := "invalid manifest position"
  let first := fun (line : String) (lines : Array String) => lines.set! 0 line
  rejectsTraces p "manifest1" [
    (first "\"0\"", initial), (first "0.0", initial), (first "-1", initial), (first "102", initial),
    (first "true", initial),
    (inLine 1 "\"stop\":9}" "\"stop\":102}", position),
    (inLine 1 "\"stop\":9}" "\"stop\":\"9\"}", position),
    (inLine 2 "\"stop\":10}" "\"stop\":5}", position),
    (inLine 1 "\"stop\":9}" "\"stop\":0}", "yielding manifest transition must advance"),
    (inLine 1 "\"stop\":9}" "\"stop\":9,\"extra\":0}", "unexpected manifest trace field"),
    (fun lines => lines.set! 1 "[9]", "invalid manifest trace row"),
    (fun lines => lines.extract 0 1, "incomplete manifest cursor trace"),
    (fun _ => #[], "incomplete manifest cursor trace"),
    (fun lines => lines.pop, "incomplete manifest cursor trace"),
    (fun lines => lines.push "", final), (fun lines => lines.push lines.back!, final),
    (inLast "\"stop\":101" "\"stop\":100", position),
    -- The document ends before the physical end of the manifest.
    (fun lines => (inLast "\"stop\":101" "\"stop\":100" lines).eraseIdxIfInBounds (lines.size - 2),
      final),
    (inLast "\"app\"" "\"other\"", "inconsistent final manifest fields"),
    (inLast "\"name\":\"app\"," "", "inconsistent final manifest fields"),
    (inLast "{" "{\"extra\":0,", "unexpected manifest trace field"),
    (fun lines => lines.modify 1 (· ++ "\r"), "carriage return in a manifest trace")]
  let bytes := fun (edit : ByteArray → ByteArray) => do return (← p.edited "manifest1" edit).2
  let ends := fun (trace : ByteArray) => trace.extract 0 (trace.size - 1)
  unless (← bytes ends) == some "manifest trace line without a final newline" &&
      (← bytes (⟨#[48, 10, 255, 10]⟩ ++ ends ·)) == some "manifest trace is not UTF-8" &&
      (← bytes fun trace => traceOf ((linesOf trace).modify 1 (· ++ " {}"))).any
        (·.startsWith "invalid JSON") do
    throwError "malformed bytes"
  let (_,error) ← { p with traces := p.traces.filter (·.1 != "manifest1") }.run
  unless error.any (·.startsWith "cannot read a manifest trace") do throwError "missing trace"
  -- The modules before the malformed proposal are complete.
  let (modules,_) ← p.edited "manifest1" fun trace => traceOf (linesOf trace).pop
  let recorded := modulesOf ((← readFixture "source-dependency").get "program_modules")
  same "partial" modules (recorded.extract 0 modules.size)
  unless modules.map (·.1) ==
      #["SourceText0", "ManifestLookup0", "QuietFiles5", "Manifest1Steps8", "Manifest1Steps16"] do
    throwError "{modules.map (·.1)}"

run_cmd do
  let p ← readProgram "source-scanned-single"
  let field := "unexpected scan trace field"
  rejectsTraces p "scan1" [
    (fun _ => #[], "incomplete scan trace"), (fun lines => lines.pop, "incomplete scan trace"),
    (fun lines => lines.set! 0 "[]", "invalid scan trace row"),
    (fun lines => lines.set! 0 "{}", "invalid scan segment steps"),
    (fun lines => lines.set! 0 "{\"steps\":0}", "invalid scan segment steps"),
    (fun lines => lines.set! 0 "{\"steps\":1}", field),
    (fun lines => lines.set! 0 "{\"steps\":1,\"done\":false}",
      "scan trace must end with its last segment"),
    (fun lines => lines.push "{}", "scan trace must end with its last segment")]

run_cmd do
  let p ← readProgram "source-request"
  let external := "invalid external modules"
  rejectsTraces p "requests" [
    (inLine 0 "true" "1", "request trace differs from the package manifests"),
    (fun lines => lines.swapIfInBounds 0 1, "request trace differs from the package manifests"),
    (inLine 1 "\"entry\":true" "\"entry\":true,\"extra\":0", "unexpected request trace field"),
    (inLine 1 "\"entry\":true" "\"entry\":1", "invalid request entry"),
    (inLine 1 "\"headers\":[124,160" "\"headers\":[160,124", "invalid request keys"),
    (inLine 1 "1072,1109]" "1072,5000]", "invalid request keys"),
    (inLine 1 "\"calls\":[]" "\"calls\":{}", "invalid request keys"),
    (inLine 1 "\"before\":{" "\"before\":{\"extra\":[],", "invalid request tables"),
    (inLine 1 "\"external\":[[\"helpers\"]]" "\"external\":[\"helpers\"]", external),
    (inLine 1 "\"pushed\":[[\"helpers\"]]" "\"pushed\":[[1]]", "invalid scan path"),
    (inLine 1 "\"steps\":12" "\"steps\":0", "invalid scan segment steps"),
    (inLine 1 "\"pos\":285" "\"pos\":2000", "invalid scan position"),
    (inLine 1 "\"steps\":12" "\"steps\":12,\"extra\":0", "unexpected request segment field"),
    (inLine 1 "\"last\":{\"pushed\":[],\"steps\":1}" "\"last\":{\"steps\":1}", "invalid request scan"),
    -- The text `mod b;` of module `helpers` pushes `helpers::b`, whose names
    -- are longer than the text. Only the names after the inherited path come
    -- from the text.
    (inLine 2 "\"external\":[[\"helpers\",\"b\"]]" "\"external\":[[\"other\",\"b\"]]", external),
    (inLine 2 "\"pushed\":[[\"helpers\",\"b\"]]" "\"pushed\":[[\"helpers\"]]", external),
    (inLine 2 "\"pushed\":[[\"helpers\",\"b\"]]" "\"pushed\":[[\"helpers\",\"bbbb\",\"cccc\"]]", external),
    (fun lines => lines.extract 0 3, "invalid request trace row"),
    (fun lines => lines.push lines.back!, "request trace must end with the last physical file")]

/-! ## Batches -/

private def early : Std.HashMap String String := Std.HashMap.ofList [("Early", "Batch")]
#guard batchSource #[
    ("A", "import Oracle.One\nimport Early\nset_option autoImplicit false\nnamespace P\nend P"),
    ("B", "import A\nimport Oracle.Two\nimport Oracle.One\nattribute [local irreducible] f\n"),
    ("C", "import B\nimport Batch\n")] early ==
  "import Oracle.One\nimport Batch\nimport Oracle.Two\n" ++
  "section\nset_option autoImplicit false\nnamespace P\nend P\nend\n" ++
  "section\nattribute [local irreducible] f\nend\nsection\nend\n"

/-- The batches of `count` modules, each of which imports the one before it. -/
private def batchesOf (count : Nat) : Array Module := Id.run do
  let mut batches : Batches := {}
  let mut out := #[]
  for i in [:count] do
    let previous := if i == 0 then "" else s!"import M{i - 1}\n"
    let (next,batch) := batches.push (s!"M{i}", s!"import Oracle\n{previous}theorem t{i} : True := trivial\n")
    batches := next
    out := out ++ batch.toArray
  return out ++ batches.flush.2.toArray

private def sections (start stop : Nat) : String := String.join <| (List.range (stop - start)).map
  fun i => s!"section\ntheorem t{start + i} : True := trivial\nend\n"

-- A later batch imports the earlier batch in place of its modules.
#guard batchesOf 6 == #[("M3", "import Oracle\n" ++ sections 0 4),
  ("M5", "import Oracle\nimport M3\n" ++ sections 4 6)]
#guard (batchesOf modulesPerWorker).size == 1 && batchesOf 0 == #[]

end Vastitas.Host.Verification.Tests
