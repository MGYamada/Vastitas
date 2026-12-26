import tests.common

/-! Nominal realization and the bit-preserving identity on public resource points. -/
namespace Vastitas.Test.NumericalRealization

open Lean (Json toJson)
open System (FilePath)

def MAIN : IO String := read "examples/packages/float-identity/src/main.vast"

def MANIFEST : String := "app/Vastitas.toml"

def COMPLEX : IO String := read "examples/packages/float-complex-identity/src/main.vast"

def fixture (main : String) : IO Scratch := do
  let manifest :=
      ((← read "examples/packages/float-identity/Vastitas.toml").replace "../../../stdlib"
              "../stdlib").replace "src/main.vast" "main.vast"
  stdlibApp "affine identity" manifest main #[]

@[test] def standard_chart_coordinates_are_checked_before_emitting_identity_llvm : IO Unit := do
  let s ← fixture (← MAIN)
  let raw ← s.captured MANIFEST currentProtocol
  let args := #["llvm-check", "x86_64-unknown-linux-gnu", "e-p:64:64"]
  expect! (← kernelWithArgs raw args)["ok"] == true
  for (replacement, token) in #[("Affine(3)[x, y]", "3"), ("Affine(2)[y, x]", "y")] do
    let changed ← Place.of raw
    let source ← checkedReplace (← MAIN) "Affine(2)[x, y]" replacement
    let start := (← (source.offset? replacement).must) + (← (replacement.offset? token).must)
    changed["root_source"]["text"].set source
    for mode in #["llvm-check", "llvm-build"] do
      let result ← kernelWithArgs (← changed.get) #[mode, (← args[1]?.must), (← args[2]?.must)]
      assertWireRejected result "E_AFFINE_SOURCE"
      let original ← (((← MAIN).cut 0 start).pieces '\n').back?.must
      expect! result["diagnostics"][0]["span"]["column"] == toJson (original.utf8ByteSize + 1)
      expect! (result.get? "llvm").isNone

@[test] def a_coordinate_pullback_cannot_impersonate_the_declared_identity_in_llvm : IO Unit := do
  let written := "pullback(x -> x, y -> y)"
  let padded := "identity".wide written.length
  let source ← checkedReplace (← MAIN) "= identity;" s!"= {padded};"
  let s ← fixture source
  let raw ← Place.of (← s.captured MANIFEST currentProtocol)
  let triple := "x86_64-unknown-linux-gnu"
  let layout := "e-p:64:64"
  expect! (← kernelWithArgs (← raw.get) #["llvm-check", triple, layout])["ok"] == true
  let substituted ← checkedReplace source padded written
  let start ← (substituted.offset? written).must
  raw["root_source"]["text"].set substituted
  for mode in #["llvm-check", "llvm-build"] do
    let result ← kernelWithArgs (← raw.get) #[mode, triple, layout]
    assertWireRejected result "E_AFFINE_SOURCE"
    expect! result["diagnostics"][0]["span"]["column"] ==
        toJson ((← ((substituted.cut 0 start).pieces '\n').back?.must).utf8ByteSize + 1)
    expect! (result.get? "llvm").isNone
  -- The genuine map type-checks as a polynomial pullback. The restricted
  -- numerical profile requires the explicit identity construction.
  discard <| s.write "app/main.vast" substituted
  discard <| expectCode (← (← s.command "check" MANIFEST).output) "E_REALIZATION"

def previewBytes (s : Scratch) (triple : String) (layout : String) : IO ByteArray := do
  let output ← (← s.command "check" MANIFEST).args
          #["--llvm-preview", "--target-triple", triple, "--data-layout", layout]
      |>.output
  success output
  return output.stdout

def checkLlvmIdentity (s : Scratch) (scalar : Nat) : IO ByteArray := do
  let bytes ← previewBytes s "x86_64-unknown-linux-gnu" "e-p:64:64"
  let ir ← utf8 bytes
  expect! ir.contains s!"call i32 @vq_storage_allocate(ptr %arena, i64 0, i64 {scalar}, i64 2)"
  expect! ir.count "call i32 @vq_storage_copy(" == 1
  expect! ir.count "call i32 @vq_storage_expect(" == 2
  expect! ir.count "call void @vstorage_delete(ptr %arena)" == 1
  expect! !ir.contains "fastcc" && !ir.contains "inbounds"
  do
    let build ← (← s.command "build" MANIFEST).args #["--llvm-preview", "-o", "llvm-program"]
        |>.output
    success build
    expect! (← ran (← (Command.new (s.path / "llvm-program")).output)) == exits 0
  return bytes

@[test] def cell_payloads_and_coordinates_match_the_physical_source_before_llvm : IO Unit := do
  let s ← fixture (← MAIN)
  let triple := "x86_64-unknown-linux-gnu"
  let layout := "e-p:64:64"
  for (template, narrow, scalar) in #[
    ((← MAIN), false, 0),
    ((← COMPLEX), false, 1),
    ((← MAIN), true, 2),
    ((← COMPLEX), true, 3)] do
    let source :=
        if narrow then
          ((((template.replace
                              "F64<" "F32<").replace "f64_bits" "f32_bits").replace "complex_bits"
                      "complex32_bits").replace "9223372036854775808" "2147483648").replace
              "9218868437227405378" "2139095106"
          else template
    discard <| s.write "app/main.vast" source
    let original ← s.captured MANIFEST currentProtocol
    let baseline ← previewBytes s triple layout
    let zero := if narrow then "2147483648" else "9223372036854775808"
    let subnormal := if narrow then "2147483649" else "9223372036854775809"
    let nan := if narrow then "2139095106" else "9218868437227405378"
    let nextNan := if narrow then "2139095107" else "9218868437227405379"
    let wrong ← Place.of original
    for (before, after) in #[
      (zero, subnormal),
      (nan, nextNan),
      ("expect(result, 1,", "expect(result, 0,")] do
      let changed := source.replaceFirst before after
      expect! changed != source
      wrong["root_source"]["text"].set (toJson changed)
      for mode in #["llvm-check", "llvm-build"] do
        let result ← kernelWithArgs (← wrong.get) #[mode, triple, layout]
        assertWireRejected result "E_RESOURCE_SOURCE"
        let at' ← result["diagnostics"][0]["span"]["line"].nat
        expect! (← changed.textLines[at' - 1]?.must).contains after
        expect! (result.get? "llvm").isNone
    -- Reparse a genuine edit to the store and its corresponding expectation.
    -- The payload is also visible in the storage shim's LLVM operands.
    let genuine ← checkedReplace source zero subnormal
    discard <| s.write "app/main.vast" genuine
    let newBytes ← checkLlvmIdentity s scalar
    expect! newBytes != baseline
    expect! (← utf8 newBytes).contains subnormal

/-- The body of the resource function `name`. -/
def body (wire : Place) (name : String := "main") : IO Place := do
  let modules ← (← wire["packages"].items).flatMapM (·["modules"].items)
  let functions ← modules.flatMapM fun module => do
    let functions := module["resource_functions"]
    if (← functions.get).isArray then functions.items else return #[]
  let found ← functions.findM? fun function => return (← function["name"].get) == .str name
  return (← found.mustOr s!"no resource function {name}")["body"]

@[test] def even_uncalled_cell_statements_keep_their_physical_branch_and_inventory : IO Unit := do
  let source := "resource fn helper() -> Unit {
        allocate x: F32<RR>[1]; borrow w = write(x,layout(0,1,1,1,false));
        if true { fill(w, f32(1)); } else { fill(w, f32(2)); }
        release(w); drop(x); value { () }
    }
    resource fn main() -> Int { value { 0 } }"
  let s ← fixture source
  let raw ← s.captured MANIFEST currentProtocol
  expect! (← kernel raw "check")["ok"] == true
  let swapped ← Place.of raw
  let branch ← (← (← (← body swapped "helper").items).findM? fun s =>
    return (← s["kind"].get) == .str "branch").must
  let left ← branch["yes"].take
  branch["yes"].set (← branch["no"].take)
  branch["no"].set left
  let omitted ← Place.of raw
  let cell := "fill(w, f32(2));"
  omitted["root_source"]["text"].set
      (toJson (← checkedReplace source cell (" ".times cell.utf8ByteSize)))
  for wire in #[swapped, omitted] do
    for mode in #["check", "function-revision", "check-entry"] do
      assertWireRejected (← kernel (← wire.get) mode) "E_RESOURCE_SOURCE"

@[test] def physical_source_binds_realizations_even_when_the_descriptor_is_unused : IO Unit := do
  let source := "use monad::float; use monad::float as other;
        use std::geometry::smooth::affine::SmoothR;
        indexed affine Plane(SmoothR) = Affine(2)[x, y];
        resource fn main() -> Int {
            if true {
                let r = float::realize::<F32<RR>>(Plane, Plane::standard_chart,);
            } else { }
            value { 0 }
        }"
  let s ← fixture source
  let wire ← s.captured MANIFEST currentProtocol
  expect! (← kernel wire "check")["ok"] == true
  for change in #["precision", "callee", "result", "location", "branch", "condition", "omit"] do
    let changed ← Place.of wire
    let branch := (← body changed)[0]
    let site := branch["yes"][0]
    match change with
    | "precision" => site["representation"].set (json% "real64")
    | "callee" => site["callee"]["path"][0].set (json% "other")
    | "result" => site["result"].set (json% "renamed")
    | "location" => site["arguments"][0]["span"]["column"].set (json% 1)
    | "branch" =>
      branch["no"].set (← branch["yes"].take)
      branch["yes"].set (json% [])
    | "condition" => branch["condition"].set (json% false)
    | "omit" => branch["yes"].set (json% [])
    | _ => throw <| IO.userError "unreachable"
    for mode in #["check", "check-entry"] do
      assertWireRejected (← kernel (← changed.get) mode) "E_PROTOCOL"

@[test] def realization_calls_in_an_external_module_keep_their_owner_and_order : IO Unit := do
  let s ← fixture "mod model; resource fn main() -> Int { value { 0 } }"
  let source := "use monad::float;
        use std::geometry::smooth::affine::SmoothR;
        indexed affine Plane(SmoothR) = Affine(2)[x, y];
        pub resource fn first() -> Unit {
            // 数値: this comment contains let fake = float::run(a,b) -> q;
            let a = float::realize::<F32<RR>>(Plane, Plane::standard_chart);
            let b = float :: realize :: < F64 < RR > >(Plane, Plane :: standard_chart,);
            value { () }
        }
        pub resource fn second() -> Unit { value { () } }"
  discard <| s.write "app/model.vast" (source.replace "\n" "\r\n")
  let wire ← s.captured MANIFEST currentProtocol
  expect! (← kernel wire "check")["ok"] == true
  for change in #["order", "function", "visibility", "omit function"] do
    let changed ← Place.of wire
    let module ← (← (← (← changed["packages"].items).flatMapM (fun p => p["modules"].items)).findM?
        (fun m => do return (← m["path"].get) == json% ["model"])).must
    let functions := module["resource_functions"]
    let first ← ((← (← functions.get).items).findIdx? fun (f : Json) => f["name"] == "first").must
    match change with
    | "order" => functions[first]["body"].swap 0 1
    | "function" =>
      let moved ← functions[first]["body"].take
      functions[first]["body"].set (json% [])
      let second ← (← (← functions.items).findM? (fun f => do return (← f["name"].get) == Json.str "second")).must
      second["body"].set moved
    | "visibility" => functions[first]["public"].set (json% false)
    | "omit function" => discard <| functions.remove first
    | _ => throw <| IO.userError "unreachable"
    assertWireRejected (← kernel (← changed.get) "check") "E_PROTOCOL"

@[test] def canonical_realization_runs_into_existing_storage_and_replays_its_revision : IO Unit := do
  let source :=
      (← checkedReplace (← MAIN) "use monad::float;" "use monad::float as fp;").replace "float::"
          "fp::"
  let s ← fixture source
  expect! (← s.checkBuildAndRun MANIFEST) == exits 0
  discard <| checkLlvmIdentity s 0
  let wire ← Place.of (← s.captured MANIFEST currentProtocol)
  let response ← kernel (← wire.get) "function-revision"
  expect! response["ok"] == true, s!"{response.compress}"
  let revision := response["function_revision"]
  let sites ← revision["resource_realizations"]["sites"].items
  let names ← sites.mapM (fun (s : Json) => do
        let id := s["id"]
        expect! id["package"]["source"] == "vastitas:compat:float"
        expect! id["module"] == json% ["float"]
        id["name"].text)
  expect! names == #["realize", "interpret", "point", "point", "run"]
  expect! (← sites[4]?.must)["graph"]["name"] == "idP"
  expect! (← sites[4]?.must)["subject"]["name"] == "Plane"
  expect! revision["resource_realizations"]["charts"][0]["coordinates"] == json% ["x", "y"]
  expect! (← sites[4]?.must)["representation"] == "F64<RR>"
  expect! (← sites[4]?.must)["policy"] == "NativeFast"
  expect! (← sites[4]?.must)["flags"] == "Unavailable"
  let runs ← revision["resource_realizations"]["runs"].items
  expect! runs.size == 1
  expect! (← runs[0]?.must)["source_loan"] != (← runs[0]?.must)["destination_loan"]
  wire["expected_function_revision"].set revision
  expect! (← kernel (← wire.get) "check")["function_revision_matched"] == true
  for (field, value) in #[
    ("graph", Json.null),
    ("flags", json% []),
    ("representation", json% "F32<RR>")] do
    let forged ← Place.of (← wire.get)
    forged["expected_function_revision"]["resource_realizations"]["sites"][4][field].set value
    for mode in #["check", "check-entry"] do
      assertWireRejected (← kernel (← forged.get) mode) "E_FUNCTION_REVISION"

@[test] def real32_identity_preserves_payloads_and_replays_its_precision : IO Unit := do
  let source :=
      ((((← MAIN).replace "F64<RR>" "F32<RR>").replace "f64_bits" "f32_bits").replace
              "9223372036854775808" "2147483648").replace "9218868437227405378" "2139095106"
  let s ← fixture source
  expect! (← s.checkBuildAndRun MANIFEST) == exits 0
  discard <| checkLlvmIdentity s 2
  let wire ← Place.of (← s.captured MANIFEST currentProtocol)
  let response ← kernel (← wire.get) "function-revision"
  expect! response["ok"] == true, s!"{response.compress}"
  let revision := response["function_revision"]
  let sites ← revision["resource_realizations"]["sites"].items
  expect! sites.size == 5
  expect! sites.all (fun (s : Json) => s["representation"] == "F32<RR>")
  expect! (← sites[4]?.must)["flags"] == "Unavailable"
  wire["expected_function_revision"].set revision
  expect! (← kernel (← wire.get) "check")["function_revision_matched"] == true
  wire["expected_function_revision"]["resource_realizations"]["sites"][4]["representation"].set
      (json% "F64<RR>")
  for mode in #["check", "check-entry"] do
    assertWireRejected (← kernel (← wire.get) mode) "E_FUNCTION_REVISION"

@[test] def realization_rejects_wrong_chart_graph_precision_policy_or_live_point : IO Unit := do
  let plane := "indexed affine Plane(SmoothR) = Affine(2)[x, y];"
  let extended ← checkedReplace (← MAIN) plane
      s!"{plane}\nindexed affine Other(SmoothR) = Affine(2)[x, y];"
  let s ← fixture extended
  let cases :=
      #[
        ("Plane::standard_chart", "Other::standard_chart"),
        ("Plane::standard_chart", "Plane::other_chart"),
        ("interpret(idP, r", "interpret(Plane, r"),
        ("realize::<F64<RR>>", "realize::<F64<CC>>"),
        ("realize::<F64<RR>>", "realize::<F32<RR>>"),
        ("NativeFast", "Strict"),
        ("NativeFast", "SafeFloat"),
        ("= identity;", "= pullback(x -> x, y -> y);"),
        ("float::run(e, p) -> q;", "float::run(e, q) -> p;"),
        ("float::run(e, p) -> q;", "release(output); float::run(e, p) -> q;"),
        ("let q = float::point(r, output);", "let q = float::point(r, p);"),
        ("write(outputBuffer, layout(0, 2, 1, 2, false))",
         "write(outputBuffer, layout(0, 1, 2, 1, false))"),
        ("store(init, 1, 0, f64_bits(9218868437227405378));", "")]
  for (from', to) in cases do
    let source ← checkedReplace extended from' to
    discard <| s.write "app/main.vast" source
    let result ← (← s.command "check" MANIFEST).output
    expect! !result.success, s!"accepted {to}"
    expect! result.err.contains "main.vast:", s!"{to}: {repr result}"

@[test] def realization_wire_recomputes_authority_and_rejects_untrusted_targets : IO Unit := do
  let s ← fixture (← MAIN)
  let wire ← s.captured MANIFEST currentProtocol
  for (field, value) in #[
    ("function_id", json% "vastitas:compat:float"),
    ("callee", json% {"path": ["float", "other"], "span": null}),
    ("result", json% "input"),
    ("representation", json% "binary128"),
    ("into", json% true)] do
    let forged ← Place.of wire
    let site ← (← (← (← body forged).items).findM?
        (fun s => do return (← s["kind"].get) == Json.str "realization")).must
    if field == "callee" then
      site[field]["path"].set value["path"]
    else
      site[field].set value
    for mode in #["check", "check-entry"] do
      let response ← kernel (← forged.get) mode
      expect! response["ok"] == false, s!"{field}: {response.compress}"
      expect! (response.get? "lean_source").isNone

@[test] def unused_realization_functions_still_check_point_layout_and_liveness : IO Unit := do
  let source ← checkedReplace (← MAIN) "resource fn main()" "resource fn unused()"
  let s ← fixture source
  for (from', to) in #[
    ("write(outputBuffer, layout(0, 2, 1, 2, false))",
     "write(outputBuffer, layout(0, 1, 2, 1, false))"),
    ("float::run(e, p) -> q;", "release(output); float::run(e, p) -> q;")] do
    let main :=
        (← checkedReplace source from' to) ++ "\nresource fn main() -> Int { value { 0 } }\n"
    discard <| s.write "app/main.vast" main
    for mode in #["check", "check-entry"] do
      let wire ← s.captured MANIFEST currentProtocol
      assertWireRejected (← kernel wire mode) "E_REALIZATION_POINT"

@[test] def reborrowed_point_restores_its_parent_only_after_release : IO Unit := do
  let run := "float::run(e, p) -> q;"
  let child := "borrow child = read(input, layout(0, 2, 1, 2, false));
    let childPoint = float::point(r, child);
    float::run(e, childPoint) -> q;"
  let source ← checkedReplace (← MAIN) run s!"{child}\n    release(child);\n    {run}"
  let s ← fixture source
  expect! (← s.checkBuildAndRun MANIFEST) == exits 0
  discard <| s.write "app/main.vast"
      (← checkedReplace source s!"release(child);\n    {run}" s!"{run}\n    release(child);")
  discard <| expectCode (← s.checkManifest MANIFEST) "E_REALIZATION_POINT"

/-- These words begin other parts of a body, for the kernel's reading of the
text too. After `let` they are names. -/
@[test] def the_path_of_a_realization_without_let_begins_with_no_other_statement : IO Unit := do
  for word in #["value", "contract", "contract_tree"] do
    let import' := s!"use monad::float as {word};"
    let named :=
        (← checkedReplace (← MAIN) "use monad::float;" import').replace "= float::" s!"= {word}::"
    let source ← checkedReplace named "float::run(e, p) -> q;" s!"{word}::run(e, p) -> q;"
    discard <| expectCode (← (← fixture source).checkManifest MANIFEST) "E_PARSE"
    let both ← checkedReplace named import' s!"use monad::float; {import'}"
    success (← (← fixture both).checkManifest MANIFEST)

@[test] def dependency_names_do_not_grant_the_protected_float_identity : IO Unit := do
  let s ← fixture (← MAIN)
  let manifest ← read (s.path / MANIFEST)
  s.writePackage "impostor" "pub mod float { pub resource fn realize() -> Unit { value { () } } }"
      ""
  discard <| s.write MANIFEST (manifest ++ "\nmonad = { path = '../impostor' }\n")
  let wire ← s.captured MANIFEST currentProtocol
  for mode in #["check", "check-entry"] do
    assertWireRejected (← kernel wire mode) "E_REALIZATION"
  let root := wire["root"]
  let forged ← Place.of wire
  let app ← (← (← forged["packages"].items).findM?
      (fun pkg => do return (← pkg["source"].get) == root)).must
  let monad ← (← (← app["dependencies"].items).findM?
      (fun dep => do return (← dep["alias"].get) == Json.str "monad")).must
  monad["target"].set (json% "vastitas:compat:float")
  for mode in #["check", "check-entry"] do
    assertWireRejected (← kernel (← forged.get) mode) "E_PROTOCOL"

@[test] def realization_paths_keep_argument_diagnostics_and_reject_misplaced_spans : IO Unit := do
  let s ← fixture (← MAIN)
  let wire ← s.captured MANIFEST currentProtocol
  discard <| s.write "app/main.vast"
      (← checkedReplace (← MAIN) "Plane::standard_chart" "Plane::wrong_chart")
  let unknown ← Place.of (← s.captured MANIFEST currentProtocol)
  let site ← (← (← (← body unknown).items).findM?
      (fun s => do return (← s["callee"]["path"].get) == json% ["float", "realize"])).must
  let expected ← site["arguments"][1]["span"].get
  for mode in #["check", "check-entry"] do
    let response ← kernel (← unknown.get) mode
    assertWireRejected response "E_REALIZATION_CHART"
    expect! response["diagnostics"][0]["span"] == expected
  for location in #[0, 1] do
    let misplaced ← Place.of wire
    let site ← (← (← (← body misplaced).items).findM?
        (fun s => do return (← s["callee"]["path"].get) == json% ["float", "realize"])).must
    if location == 0 then
      let end' ← (← site["span"]["end"].get).nat
      site["callee"]["span"]["start"].set (toJson (end' + 1))
      site["callee"]["span"]["end"].set (toJson (end' + 2))
    else
      site["arguments"][1]["span"].set (← site["arguments"][0]["span"].get)
    for mode in #["check", "check-entry"] do
      assertWireRejected (← kernel (← misplaced.get) mode) "E_PROTOCOL"

/-- The module without the source places that a failed `expect` reports. The
retained modules come from sources with other line numbers. -/
def withoutPlaces (module : ByteArray) : IO String := do
  let text ← utf8 module
  let lines := text.textLines.filter (fun line => !line.startsWith "@vq_at")
  return lines.joined "\n"

@[test] def affine_wrappers_run_the_same_identity_bytes_at_all_four_representations : IO Unit := do
  let s ← fixture (← MAIN)
  for (repr, template, scalar) in #[
    ("F64<RR>", (← MAIN), 0),
    ("F64<CC>", (← COMPLEX), 1),
    ("F32<RR>", (← MAIN), 2),
    ("F32<CC>", (← COMPLEX), 3)] do
    let canonical :=
        if repr.startsWith "F32" then
          ((((template.replace
                              "F64<" "F32<").replace "f64_bits" "f32_bits").replace "complex_bits"
                      "complex32_bits").replace "9223372036854775808" "2147483648").replace
              "9218868437227405378" "2139095106"
          else template
    discard <| s.write "app/main.vast" canonical
    let bytes ← previewBytes s "x86_64-unknown-linux-gnu" "e-p:64:64"
    let (before, resource) ← (canonical.splitOnce? "resource fn main").must
    -- The report of a failed `expect` names its line, so `main` keeps it.
    let lines := "\n".times (before.count "\n")
    let wrapper :=
        (s!"use monad::float;{lines}resource fn main{resource}".replace
                s!"float::realize::<{repr}>(Plane, Plane::standard_chart)"
                s!"Affine({repr}, 2)").replace "interpret(idP," "interpret(r::identity,"
    discard <| s.write "app/main.vast" wrapper
    expect! (← s.checkBuildAndRun MANIFEST) == exits 0
    expect! (← checkLlvmIdentity s scalar) == bytes, repr
    let retained :=
        #[
          (← IO.FS.readBinFile "llvm/src/float-identity.ll"),
          (← IO.FS.readBinFile "llvm/src/float-complex-identity.ll"),
          (← IO.FS.readBinFile "llvm/src/float32-identity.ll"),
          (← IO.FS.readBinFile "llvm/src/float32-complex-identity.ll")]
    let emitted ← previewBytes s llvmTriple llvmLayout
    expect! (← withoutPlaces emitted) == (← withoutPlaces (← retained[scalar]?.must)), repr
    let wire ← Place.of (← s.captured MANIFEST currentProtocol)
    let response ← kernel (← wire.get) "function-revision"
    let rev := response["function_revision"]
    let site := rev["resource_realizations"]["sites"][0]
    expect! site["constructor"]["name"] == "Affine"
    expect! site["constructor"]["module"] == json% ["geometry"]
    expect! site["id"]["name"] == "realize"
    expect! site["subject"] == site["chart"]
    expect! site["representation"] == repr
    wire["expected_function_revision"].set rev
    expect! (← kernel (← wire.get) "check")["function_revision_matched"] == true
    wire["expected_function_revision"]["resource_realizations"]["sites"][0]["constructor"].set
        site["id"]
    assertWireRejected (← kernel (← wire.get) "check") "E_FUNCTION_REVISION"

@[test] def affine_wrappers_bind_fresh_subjects_constructor_dimension_and_physical_source : IO Unit := do
  let source := "use monad::float;
        resource fn main() -> Int {
            let a = Affine(F32<CC>, 2);
            let b = Affine(F32<CC>, 2,);
            let e = float::interpret(b::identity, b, NativeFast);
            value { 0 }
        }"
  let s ← fixture source
  let wire ← s.captured MANIFEST currentProtocol
  let response ← kernel wire "function-revision"
  expect! response["ok"] == true, s!"{response.compress}"
  let charts ← response["function_revision"]["resource_realizations"]["charts"].items
  expect! charts.size == 2
  expect! (← charts[0]?.must)["subject"] != (← charts[1]?.must)["subject"]
  for (key, value) in #[
    ("dimension", json% 3),
    ("representation", json% "real32"),
    ("result", json% "other")] do
    let forged ← Place.of wire
    (← body
            forged)[0][key].set value
    assertWireRejected (← kernel (← forged.get) "check") "E_PROTOCOL"
  for (from', to, code) in #[
    ("b::identity, b", "a::identity, b", "E_REALIZATION"),
    ("= Affine(", "= foreign(", "E_REALIZATION"),
    ("use monad::float;", "mod Affine {} use monad::float;", "E_REALIZATION"),
    ("F32<CC>, 2", "F32<CC>, 17", "E_LIMIT")] do
    discard <| s.write "app/main.vast" (source.replace from' to)
    discard <| expectCode (← s.checkManifest MANIFEST) code

@[test] def complex_charts_copy_both_components_and_bind_the_full_model_chain : IO Unit := do
  let s ← fixture (← COMPLEX)
  let mut previous := none
  for (rep, source) in #[
    ("F64<CC>", (← COMPLEX)),
    ("F32<CC>",
     ((((← COMPLEX).replace "F64<CC>" "F32<CC>").replace "complex_bits" "complex32_bits").replace
             "9223372036854775808" "2147483648").replace "9218868437227405378" "2139095106")] do
    discard <| s.write "app/main.vast" source
    expect! (← s.checkBuildAndRun MANIFEST) == exits 0
    discard <| checkLlvmIdentity s (if rep == "F32<CC>" then 3 else 1)
    let wire ← Place.of (← s.captured MANIFEST currentProtocol)
    let result ← kernel (← wire.get) "function-revision"
    expect! result["ok"] == true, s!"{result.compress}"
    let revision := result["function_revision"]
    let evidence := revision["resource_realizations"]
    let chart := evidence["charts"][0]
    for (field, name) in #[
      ("subject", "Plane"),
      ("model", "CC"),
      ("carrier", "Pairs"),
      ("real_model", "RR"),
      ("real_carrier", "Cauchy")] do
      expect! chart[field]["name"] == name, field
    expect! chart["coordinates"] == json% ["z", "w"]
    expect! (← evidence["sites"].items).all (fun (site : Json) => site["representation"] == rep)
    expect! evidence["runs"][0]["flags"] == "Unavailable"
    expect! evidence["runs"][0]["graph"]["name"] == "idP"
    if let some old := previous then
      wire["expected_function_revision"].set old
      assertWireRejected (← kernel (← wire.get) "check") "E_FUNCTION_REVISION"
    previous := some revision
    wire["expected_function_revision"].set revision
    wire["expected_function_revision"]["resource_realizations"]["charts"][0]["real_model"].set
        chart["carrier"]
    assertWireRejected (← kernel (← wire.get) "check") "E_FUNCTION_REVISION"

@[test] def complex_identity_rejects_other_objects_models_charts_and_precisions : IO Unit := do
  let extra :=
      "indexed affine Other = Affine(CC, 2)[z, w];\nindexed affine Real = Affine(RR, 2)[z,w];\nindexed morphism otherId = identity(Other);\n"
  let source := (← COMPLEX).replace "resource fn main()" s!"{extra}resource fn main()"
  let s ← fixture source
  for (from', to) in #[
    ("interpret(idP,", "interpret(otherId,"),
    ("Plane::standard_chart", "Other::standard_chart"),
    ("(Plane, Plane::standard_chart)", "(Real, Real::standard_chart)"),
    ("realize::<F64<CC>>", "realize::<F64<RR>>"),
    ("realize::<F64<CC>>", "realize::<F32<CC>>"),
    ("identity(Plane)", "identity(CC)"),
    ("(idP, r, NativeFast)", "(idP, r, strict_profile)")] do
    discard <| s.write "app/main.vast" (← checkedReplace source from' to)
    let output ← s.checkManifest MANIFEST
    expect! !output.success, s!"accepted {to}"
    expect! output.err.contains "main.vast:", s!"{to}: {repr output}"

end Vastitas.Test.NumericalRealization
