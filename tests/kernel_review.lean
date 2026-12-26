import tests.common

/-! Source → diagnostic-code and forged-wire regressions for the v0.1.0-alpha
kernel review (#534, #535, #553, #562, #563). Every case runs the actual
frontend and kernel; captured requests are mutated only to forge inputs that
the frontend never emits. -/
namespace Vastitas.Test.KernelReview

open Lean (Json toJson)
open System (FilePath)

def BASE : String := r#"
pub fn choose(x, y) domain((Int, Int), (Bool, Bool));
fn choose(x: Any, y: Any) -> Int { 0 }
pub abstract type Witness;
pub grant outer : choose to addon delegable { domain (Int, Int); }
pub transfer handoff : choose to addon;
"#

def ADDON : String := r#"
pub delegation inner : base::choose to addon::ops { domain (Int, Int); }
pub contribution fresh : base::choose { fn base::choose(x: Bool, y: Bool) -> Int { 2 } }
pub mod ops {
  pub contribution sum : base::choose { fn base::choose(x: Int, y: Int) -> Int { x + y } }
}
"#

def EVENTS : String :=
  "borrow base::outer as parent { delegate addon::inner as child { apply addon::ops::sum; } } transfer base::handoff; apply addon::fresh;"

def package (source : String) : IO Scratch := do
  let scratch ← Scratch.empty "kernel review"
  discard <| scratch.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname = \"review\"\nversion = \"0.1.0\"\nroot = \"src/main.vast\"\n"
  discard <| scratch.write "src/main.vast" source
  return scratch

def manifest (scratch : Scratch) : FilePath := scratch.path / "Vastitas.toml"

def check (scratch : Scratch) : IO Output := do
  (← manifestCommand "check" (manifest scratch)).output

def rejection (scratch : Scratch) (code : String) : IO String := do
  let output ← check scratch
  let message ← utf8 output.stderr
  expect! !output.success, "unexpected acceptance"
  expect! message.contains s!": {code}: ", message
  return message

def location (source : String) (marker : String) : IO String := do
  let before := source.cut 0 (← (source.offset? marker).must)
  let line := (before.toUTF8.data.filter (fun byte => byte == 10)).size + 1
  let column := (← (before.pieces '\n').back?.must).characters.size + 1
  return s!"main.vast:{line}:{column}"

def assertPrimary (message : String) (source : String) (marker : String) (code : String)
    : IO Unit := do
  let expected := s!"{(← location source marker)}: {code}: "
  expect! (← message.textLines[0]?.must).contains expected, s!"missing {expected}\n{message}"

def assertNote (message : String) (source : String) (marker : String) (note : String)
    : IO Unit := do
  let expected := s!"{(← location source marker)}: note: {note}"
  expect! message.contains expected, s!"missing {expected}\n{message}"

/-- Capture the frontend's actual request for a manifest without running the
kernel; the stub has no acceptance authority. -/
def captured (manifest : FilePath) (version : Nat) : IO Json := do
  capturedWire (← manifestCommand "check" manifest) version

/-- Send raw bytes, as a tampered or truncated request would arrive. -/
def rawKernel (input : ByteArray) : IO Json := do
  let output ← kernelBytes "check" input
  -- Exit status 1 with a JSON answer, never an abort or signal.
  expect! output.code == some 1, s!"{repr output}"
  parseBytes output.stdout

def assertProtocol (response : Json) (fragment : String) : IO Unit := do
  assertWireRejected response "E_PROTOCOL"
  let message ← response["diagnostics"][0]["message"].text
  expect! message.contains fragment, s!"{response.compress}"

@[test] def function_exit_escape_names_each_leaked_owner_and_loan : IO Unit := do
  -- #534: the primary span stays at the value block; notes name the owners.
  let one := "resource fn main() -> Int {\n    allocate data: F64<RR>[1];\n    value { 0 }\n}"
  let message ← rejection (← package one) "E_RESOURCE_ESCAPE"
  assertPrimary message one "{ 0 }" "E_RESOURCE_ESCAPE"
  assertNote message one "allocate data" "leaked owner is `data`, introduced here"
  let two :=
      "resource fn main() -> Int {\n    allocate data: F64<RR>[1];\n    allocate other: F64<RR>[2];\n    allocate kept: F64<RR>[1];\n    drop(kept);\n    value { 0 }\n}"
  let message ← rejection (← package two) "E_RESOURCE_ESCAPE"
  for name in #["data", "other"] do
    assertNote message two s!"allocate {name}" s!"leaked owner is `{name}`, introduced here"
  expect! !message.contains "`kept`", message
  let loan :=
      "resource fn main() -> Int {\n    allocate data: F64<RR>[4];\n    borrow w = write(data, layout(0, 2, 2, 2, false));\n    value { 0 }\n}"
  let message ← rejection (← package loan) "E_RESOURCE_ESCAPE"
  assertNote message loan "borrow w" "escaping loan is `w`, introduced here"
  -- A leaked callee owner is named in the callee.
  let nested :=
      "resource fn helper() -> Unit {\n    allocate hidden: F64<RR>[1];\n    value { () }\n}\nresource fn main() -> Int {\n    call helper() -> ();\n    value { 0 }\n}"
  let message ← rejection (← package nested) "E_RESOURCE_ESCAPE"
  assertNote message nested "allocate hidden" "leaked owner is `hidden`, introduced here"

@[test] def layout_rejection_names_the_failing_condition : IO Unit := do
  -- #535: one case per condition reachable from source.
  for (layout, reason) in #[
    ("8, 2, 2, 2, false",
     "view ends at byte 40, but the allocation has 32 bytes (4 elements of 8 bytes)"),
    ("40, 0, 0, 1, false", "view offset 40 is beyond the allocation's 32 bytes"),
    ("4, 1, 1, 1, false", "view offset 4 is not aligned to 8-byte elements"),
    ("0, 2, 2, 1, false", "leading 1 is smaller than max(1, rows 2)"),
    ("0, 2147483648, 0, 2147483648, false", "rows 2147483648 exceed the native limit 2^31 - 1"),
    ("0, 1, 2147483648, 1, false", "columns 2147483648 exceed the native limit 2^31 - 1"),
    ("0, 1, 1, 2147483648, false", "leading 2147483648 exceeds the native limit 2^31 - 1")] do
    let source :=
        s!"resource fn main() -> Int \{\n    allocate data: F64<RR>[4];\n    borrow w = write(data, layout({layout}));\n    release(w);\n    drop(data);\n    value \{ 0 }\n}"
    let message ← rejection (← package source) "E_RESOURCE_LAYOUT"
    assertPrimary message source "borrow w" "E_RESOURCE_LAYOUT"
    expect! message.contains s!"invalid layout: {reason}", s!"{layout}: {message}"
    assertNote message source "allocate data" "borrowed allocation is `data`, introduced here"

@[test] def wire_numbers_duplicate_keys_nesting_and_encoding_fail_closed : IO Unit := do
  -- #562.1/2: answered with E_PROTOCOL JSON before `Json.parse`.
  for input in #[r#"{"version":1e1000000000}"#, r#"{"version":1e400}"#] do
    assertProtocol (← rawKernel input.toUTF8) "exponent exceeds 2 digits"
  assertProtocol (← rawKernel s!"\{\"version\":{"9".times 65}}".toUTF8) "significant digits"
  for input in #[
    r#"{"version":9,"version":10}"#,
    r#"{"version":10,"version":9}"#,
    r#"{"version":10,"version":10}"#] do
    assertProtocol (← rawKernel input.toUTF8) "duplicate JSON object key 'version'"
  let deep := s!"{"[".times 20000}{"]".times 20000}"
  assertProtocol (← rawKernel deep.toUTF8) "JSON nesting exceeds 16384 levels"
  assertProtocol (← rawKernel ⟨#[0xff, 0xfe]⟩) "invalid UTF-8"
  -- A nested duplicate inside an otherwise accepted actual request.
  let source := "fn main() -> Int { 1 }"
  let request ← request source "duplicate.vast"
  expect! (← kernel request "check")["ok"] == true
  let text := request.compress
  let forged := text.replaceFirst "\"name\":\"main\"" "\"name\":\"main\",\"name\":\"other\""
  expect! forged != text
  assertProtocol (← rawKernel forged.toUTF8) "duplicate JSON object key 'name'"

@[test] def gram_entries_and_literals_require_plain_decimal_digits : IO Unit := do
  -- #562.3: `_` separators are rejected; the unmodified request is accepted.
  let manifest := (← root) / "examples/packages/numerical/diagonal-metrics/Vastitas.toml"
  let raw ← captured manifest currentProtocol
  expect! (← kernel raw "check")["ok"] == true
  for entry in #["2_0", "-4_0", "+2", "", "-"] do
    let forged ← Place.of raw
    let mut changed := false
    for module in ← forged["packages"][0]["modules"].items do
      if (← module["resource_functions"].get).isNull then continue
      for function in ← module["resource_functions"].items do
        for statement in ← function["body"].items do
          if (← statement["operation"]["gram"]["kind"].get) == Json.str "diagonal" && !changed then
            statement["operation"]["gram"]["entries"][0].set (toJson entry)
            changed := true
    expect! changed
    let response ← kernel (← forged.get) "check"
    assertWireRejected response "E_PROTOCOL"

def authority (base : String) (addon : String) (events : String) : IO Scratch := do
  let s ← Scratch.empty "kernel review authority"
  for (name, source, dependencies) in #[
    ("base", base, ""),
    ("addon", addon, "base={path='../base'}"),
    ("app",
     s!"assemble base::choose \{ {events} } fn main() -> Int \{ base::choose(40, 2) + base::choose(true, true) }",
     "base={path='../base'}\naddon={path='../addon'}")] do
    discard <| s.write s!"{name}/Vastitas.toml"
        s!"[package]\nedition = \"2026\"\nname='{name}'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\n{dependencies}\n"
    discard <| s.write s!"{name}/main.vast" source
  return s

/-- Every string list under a declaration path field, by JSON pointer. -/
partial def pathLists (value : Json) (pointer : String) (out : IO.Ref (Array String))
    : IO Unit := do
  match value with
  | .obj fields => for (key, child) in fields do
      let next := s!"{pointer}/{key}"
      if #["target", "grant", "contribution", "delegation", "declaration", "path", "grantee_path"].contains key && child.items?.any (fun items =>
                !items.isEmpty && items.all (·.text?.isSome)) then
        out.set ((← out.get).push next)
      pathLists child next out
  | .arr items => for (index, child) in items.enumerated do
      pathLists child s!"{pointer}/{index}" out
  | _ => pure ()

@[test] def edit_paths_resolve_component_wise : IO Unit := do
  -- #562.4: a component containing `:` is never re-split into a path.
  let s ← authority BASE ADDON EVENTS
  let raw ← captured (s.path / "app/Vastitas.toml") currentProtocol
  expect! (← kernel raw "check")["ok"] == true
  let pointers ← IO.mkRef #[]
  pathLists raw "" pointers
  let declarations :=
      ((← pointers.get).filter (fun pointer => !pointer.contains "/indexed_declarations/")).size
  expect! declarations >= 8, s!"{repr (← pointers.get)}"
  for key in #["/delegation", "/declaration", "/grantee_path"] do
    expect! (← pointers.get).any (·.endsWith key), s!"{key}: {repr (← pointers.get)}"
  for pointer in ← pointers.get do
    let forged ← Place.of raw
    let list ← forged.pointer pointer
    let parts ← (← (← list.get).items).mapM (fun part => part.text)
    let joined ← if parts.size > 1 then
        pure
            (parts.joined "::")
      else
        pure
            s!"self::{(← parts[0]?.must)}"
    list.set (json% [$(joined)])
    let response ← kernel (← forged.get) "check"
    assertWireRejected response "E_PROTOCOL"
    let split ← Place.of raw
    (← split.pointer pointer).set (json% ["a:", ":b"])
    assertWireRejected (← kernel (← split.get) "check") "E_PROTOCOL"

@[test] def grants_and_delegations_require_a_function_family_target : IO Unit := do
  -- #563.1: an explicit kind check, not a failed generic lookup. Grants and
  -- delegations share `lowerGrant`.
  let strayGrant :=
      BASE.replace "pub grant outer : choose to addon"
          "pub grant stray : Witness to addon delegable { domain (Int, Int); }\npub grant outer : choose to addon"
  let strayDelegation :=
      s!"{ADDON}\npub delegation stray : base::Witness to addon::ops \{ domain (Int, Int); }\n"
  for (base, addon) in #[(strayGrant, ADDON), (BASE, strayDelegation)] do
    let output ← (← cli).args #["check", "--manifest-path"]
        |>.arg ((← authority base addon EVENTS).path / "app/Vastitas.toml")
        |>.output
    let message := output.err
    expect! !output.success
    assertFirstCode message "E_TYPE"
    expect! message.contains "E_TYPE: unexpected declaration kind in edit assembly", message

/-- The largest let chain inside the deepest accepted nesting, as source. -/
def nestedChain (depth : Nat) (lets : Nat) : String := Id.run do
  let mut inner := "let v0 = 1;\n"
  for index in [1:lets] do
    inner := inner ++ s!"let v{index} = v{index - 1} + 1;\n"
  inner := inner ++ s!"v{lets - 1}\n"
  for _ in [0:depth] do
    inner := s!"if true \{\n{inner}} else \{ 0 }\n"
  return s!"fn main() -> Int \{\n{inner}}\n"

@[test] def source_check_bounds_precede_llvm_support : IO Unit := do
  -- #563.3: 62 nested branches (the parser bound) and the longest chain that
  -- still fits the 4096-unit body budget; one more let is rejected.
  let scratch ← Scratch.empty "kernel review bounds"
  let accepted ← scratch.write "bound.vast" (nestedChain 62 3907)
  let over ← scratch.write "over.vast" (nestedChain 62 3908)
  let output ← (← cli).arg "check" |>.arg over |>.output
  discard <| expectCode output "E_LIMIT"
  success (← (← cli).arg "check" |>.arg accepted |>.output)
  let diagnostic ← refusedBuild ((← cli).arg "build" |>.arg accepted) (scratch.path / "program")
      "E_LIMIT"
  expect! diagnostic.contains "4096 SSA slots per block"

/-- Add deeper branches than the flat parser permits around a frontend-parsed
let chain. Keep each physical byte and span so the kernel can independently
check and emit this boundary case. All tokens occupy one ASCII line. -/
def nestedIr (depth : Nat) (lets : Nat) : IO Json := do
  let span := fun (start : Nat) (end' : Nat) =>
    json% {"start": $(start), "end": $(end'), "line": 1, "column": $(start + 1)}
  let header := "fn main() -> Int { "
  let flat := (nestedChain 0 lets).replace "\n" " "
  let chain ← ((← (flat.after? header).must).before? "} ").must
  let mut text := header
  let mut openings := #[]
  for _ in [0:depth] do
    let start := text.utf8ByteSize
    text := text ++ "if "
    let cond := text.utf8ByteSize
    text := text ++ "true"
    let condition :=
        json% {"kind": "boolean", "value": true, "span": $(span cond text.utf8ByteSize)}
    text := text ++ ' '.toString
    let open' := text.utf8ByteSize
    text := text ++ "{ "
    openings := openings.push (start, condition, open')
  let padding := " ".times (text.utf8ByteSize - header.utf8ByteSize)
  let request ← Place.of (← request s!"{header}{padding}{chain}}" "bounds.vast")
  let function := (flatModule request)["functions"][0]
  let body ← Place.of (← function["body"].take)
  text := text ++ chain
  for (start, condition, open') in openings.reverse do
    text := text ++ '}'.toString
    body["span"].set (span open' text.utf8ByteSize)
    text := text ++ " else "
    let alternate := text.utf8ByteSize
    text := text ++ "{ "
    let digit := text.utf8ByteSize
    text := text ++ '1'.toString
    let one := json% {"kind": "integer", "value": "1", "span": $(span digit text.utf8ByteSize)}
    text := text ++ " }"
    let result ← Place.of (json% {"kind": "if",
     "condition": $(condition),
     "span": $(span start text.utf8ByteSize),
     "else_branch": {"statements": [],
      "result": $(one),
      "span": $(span alternate text.utf8ByteSize)}})
    result["then_branch"].set (← body.get)
    body.set (json% {"statements": []})
    body["result"].set (← result.get)
    text := text ++ ' '.toString
  text := text ++ '}'.toString
  body["span"].set (span (← (header.offset? '{').must) text.utf8ByteSize)
  function["body"].set (← body.get)
  function["span"].set (span 0 text.utf8ByteSize)
  request["root_source"]["text"].set (toJson text)
  request.get

@[test] def kernel_entry_check_enforces_its_own_nesting_limit : IO Unit := do
  assertWireRejected (← kernel (← nestedIr 128 3710) "check-entry") "E_LIMIT"
  let response ← kernel (← nestedIr 128 3709) "check-entry"
  expect! response["ok"] == true, s!"{response.compress}"
  expect! (response.get? "lean_source").isNone

def reborrowChain (depth : Nat) : IO Scratch := do
  let mut a := ""
  let mut b := ""
  for index in [1:depth + 1] do
    let delegation := fun (to : String) =>
      s!"  pub delegation d{index} : super::choose to review::{to} delegable \{ domain (Int); }\n"
    if index % 2 == 1 then a := a ++ delegation "b" else b := b ++ delegation "a"
  let mut events := "  borrow g0 as l0 {\n"
  for index in [1:depth + 1] do
    let module := if index % 2 == 1 then "a" else "b"
    events := events ++ s!"  delegate {module}::d{index} as l{index} \{\n"
  for _ in [0:depth + 1] do
    events := events ++ "  }\n"
  package
      s!"pub fn choose(x) domain((Int));\nfn choose(x: Any) -> Int \{ 0 }\npub grant g0 : choose to review::a delegable \{ domain (Int); }\npub mod a \{\n{a}}\npub mod b \{\n{b}}\nassemble choose \{\n{events}}\nfn main() -> Int \{ choose(1) }\n"

/-- `count` owner applications of distinct exact contributions, then a seal. -/
def ownerApplications (count : Nat) : IO Scratch := do
  let types := #["Nat", "Int", "Bool", "Unit"]
  let mut source :=
      "pub fn g(a, b, c, d, e) domain((Int, Int, Int, Int, Int));\nfn g(a: Any, b: Any, c: Any, d: Any, e: Any) -> Int { 0 }\n"
  for index in [0:count] do
    let mut rest := index
    let mut params := #[]
    for name in #["a", "b", "c", "d", "e"] do
      params := params.push s!"{name}: {(← types[rest % 4]?.must)}"
      rest := rest / 4
    source :=
        source ++
        s!"contribution c{index} : g \{ fn g({params.joined ", "}) -> Int \{ {index} } }\n"
  let events := String.join ((Array.range count).map (fun index => s!"apply c{index}; ")).toList
  source := source ++ s!"assemble g \{ {events} }\nfn main() -> Int \{ g(1, 2, 3, 4, 5) }\n"
  package source

@[test] def authority_trace_audit_is_budgeted : IO Unit := do
  -- #553: measured positives (64 nested reborrows, about 0.4 s; 256 owner
  -- applications, whose audit is quadratic, not cubic) and a rejection that
  -- previously grew as depth^4 (256 took 74 s).
  success (← check (← reborrowChain 64))
  success (← check (← ownerApplications 256))
  for depth in #[96, 1000] do
    let started ← IO.monoMsNow
    let message ← rejection (← reborrowChain depth) "E_LIMIT"
    expect! message.contains "authority trace audit exceeds the 200000000-unit work budget", message
    expect! ((← IO.monoMsNow) - started) < 30000, s!"{depth}"

/-- An assembly of `events` events: owner applications of one contribution,
then the seal. Applying a contribution again is valid, so the programs
differ only in the number of events. An unused grant to a submodule makes
a request without `legacy_geometry`. -/
def repeatedApplications (events : Nat) (grant : Bool) : String :=
  let grant :=
      if grant then "pub grant spare : g to review::a { domain (Int); }\npub mod a {}\n" else ""
  s!"pub fn g(x) domain((Int));\n{grant}contribution c : g \{ fn g(x: Int) -> Int \{ x } }\n\n  assemble g \{\n{"  apply c;\n".times
      (events - 1)}}\nfn main() -> Int \{ g(42) }\n"

@[test] def assembly_event_limit_is_reported_at_the_assembly : IO Unit := do
  -- #703: the frontend counts the events that the kernel's decoder bounds.
  -- One event over `assemblyEvents` used to fail wire decoding with
  -- `E_PROTOCOL` at the manifest.
  let limits ← parseJson (← read "lean-kernel/compiler-limits.json")
  let limit ← limits["assemblyEvents"].nat
  -- The program without a grant, whose request has `legacy_geometry`, and
  -- the one with a grant share the bound.
  for grant in #[false, true] do
    let largest ← package (repeatedApplications limit grant)
    success (← check largest)
    for events in #[limit + 1, 2 * limit] do
      let source := repeatedApplications events grant
      let message ← rejection (← package source) "E_LIMIT"
      assertPrimary message source "assemble g {" "E_LIMIT"
      expect! message.contains s!"E_LIMIT: assembly exceeds the limit of {limit} events", message
      expect! !message.contains "E_PROTOCOL", message
    -- The kernel keeps its bound for a request that no frontend sends.
    let raw ← captured (manifest largest) currentProtocol
    expect! (raw.get? "legacy_geometry").isSome == (!grant), s!"{raw.compress}"
    expect! (← kernel raw "check")["ok"] == true
    let forged ← Place.of raw
    let assembled ← (← forged["packages"][0]["modules"].items).findM? fun module =>
      return (← module["assembly"].get).isObject
    let events := (← assembled.must)["assembly"]["events"]
    expect! (← events.items).size == limit
    events.insert 0 (← events[0].get)
    assertProtocol (← kernel (← forged.get) "check") "assembly event limit exceeded"

@[test] def forged_method_results_fail_wire_decoding : IO Unit := do
  -- The frontend sends a scalar or a pair type as the result of a method,
  -- also for a type that begins with a scalar name (#702). The decoder
  -- still refuses another type.
  let scratch ← package
      "fn g(x) domain((Int));\nfn g(x: Int) -> Int { x }\nresource fn main() -> Int { value { g(42) } }\n"
  let raw ← captured (manifest scratch) currentProtocol
  expect! (← kernel raw "check")["ok"] == true
  let family :=
      json% {"path": ["Nat", "Family"], "span": $(raw["packages"][0]["modules"][0]["span"])}
  for (result, message) in #[
    (json% {"kind": "indexed_apply", "family": $(family), "arguments": []},
     "expected a scalar or homogeneous Pair type"),
    (json% {"kind": "function", "params": [], "return_type": {"kind": "named", "name": "Int"}},
     "expected a scalar or homogeneous Pair type"),
    (json% {"kind": "named", "name": "Scheme"}, "expected a concrete scalar type")] do
    let forged ← Place.of raw
    let method := forged["packages"][0]["modules"][0]["methods"][0]
    expect! (← method["return_type"].get) == json% {"kind": "named", "name": "Int"}
    method["return_type"].set result
    assertProtocol (← kernel (← forged.get) "check") message

@[test] def dispatch_table_construction_is_budgeted : IO Unit := do
  -- #553: 7776 distinct arity-6 methods; previously O(keys × methods²)
  -- before any other budget applied.
  let choices := #["Nat", "Int", "Bool", "Unit", "Number", "Any"]
  let mut source := "fn g(a, b, c, d, e, f) domain((Int, Int, Int, Int, Int, Int));\n"
  for index in [0:7776] do
    let mut rest := index
    let mut params := #[]
    for name in #["a", "b", "c", "d", "e"] do
      params := params.push s!"{name}: {(← choices[rest % 6]?.must)}"
      rest := rest / 6
    params := params.push "f: Any"
    source := source ++ s!"fn g({params.joined ", "}) -> Int \{ 0 }\n"
  source := source ++ "fn main() -> Int { g(1, 2, 3, 4, 5, 6) }\n"
  let scratch ← Scratch.empty "kernel review dispatch"
  let started ← IO.monoMsNow
  let output ← (← cli).arg "check" |>.arg (← scratch.write "family.vast" source) |>.output
  let message := output.err
  expect! message.contains
        "E_LIMIT: generic 'g': dispatch family exceeds the 16000000-unit table budget",
    message
  expect! ((← IO.monoMsNow) - started) < 60000

end Vastitas.Test.KernelReview
