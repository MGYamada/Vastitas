import tests.common

/-! A resource call whose argument is in another basis than its parameter
requires names the argument, the parameter, the endpoint and both bases
(#684). The names are those of the caller, and each basis has a note at its
declaration. Bases have nominal identity: two bases of one space are
different bases, whatever their dimension.

The arguments are a map, an owned map, an owned-map package, a vector, a
metric and a runtime map. An owned result goes through the check of an
owned map: it has no argument and no parameter, and its notes name the
bases.

The text is presentation only. The tests therefore also pin what stays as it
was: the matching call is accepted, and a rejection that establishes no
basis mismatch keeps the message that states no cause. -/
namespace Vastitas.Test.ResourceCallDiagnostics

open Lean (Json toJson)
open System (FilePath)

def PROFILES : String := "indexed marker RealCoefficients;
indexed implementation SmoothScalar(RealCoefficients, scalar_base(smooth, real)) capabilities();
indexed global SmoothBase(SmoothScalar);
indexed implementation RealSmooth(RealCoefficients, linear_descriptor(SmoothBase, real)) capabilities();
"

/-- The program of the issue: `measured` has the target basis `alternate_basis`,
and `measurement` requires `sensor_basis` at both endpoints. -/
def MAP : String := "
resource fn consume(
    sensor_space: Space<RealSmooth, 1>, basis_arg: Basis<sensor_space>,
    measurement: ReadMap<basis_arg, basis_arg>
) -> Unit {
    value { () }
}

resource fn main() -> Int {
    space sensors = linear(RealSmooth, 1);
    basis sensor_basis = basis(sensors);
    basis alternate_basis = basis(sensors);
    allocate data: F64<RR>[1];
    borrow writer = write(data, layout(0, 1, 1, 1, false));
    fill(writer, f64(1.0));
    release(writer);
    borrow input = read(data, layout(0, 1, 1, 1, false));
    map measured = view(input, sensor_basis, alternate_basis);
    call consume(sensors, sensor_basis, measured) -> ();
    release(input);
    drop(data);
    value { 0 }
}
"

def MAP_VIEW : String := "view(input, sensor_basis, alternate_basis)"

def MAP_CALL : String := "call consume(sensors, sensor_basis, measured) -> ();"

def VECTOR : String := "
resource fn consume(
    sensor_space: Space<RealSmooth, 1>, basis_arg: Basis<sensor_space>,
    sample: ReadVector<basis_arg>
) -> Unit {
    value { () }
}

resource fn main() -> Int {
    space sensors = linear(RealSmooth, 1);
    basis sensor_basis = basis(sensors);
    basis alternate_basis = basis(sensors);
    allocate data: F64<RR>[1];
    borrow writer = write(data, layout(0, 1, 1, 1, false));
    fill(writer, f64(1.0));
    release(writer);
    borrow input = read(data, layout(0, 1, 1, 1, false));
    vector measured = view(input, alternate_basis);
    call consume(sensors, sensor_basis, measured) -> ();
    release(input);
    drop(data);
    value { 0 }
}
"

def OWNED : String := "
resource fn consume(
    sensor_space: Space<RealSmooth, 1>, basis_arg: Basis<sensor_space>,
    measurement: OwnedMap<basis_arg, basis_arg>
) returns (measurement: OwnedMap<basis_arg, basis_arg>) -> Unit {
    value { () }
}

resource fn main() -> Int {
    space sensors = linear(RealSmooth, 1);
    basis sensor_basis = basis(sensors);
    basis alternate_basis = basis(sensors);
    allocate data: F64<RR>[1];
    borrow writer = write(data, layout(0, 1, 1, 1, false));
    fill(writer, f64(1.0));
    release(writer);
    map measured = owned(data, layout(0, 1, 1, 1, false), sensor_basis, alternate_basis);
    call consume(sensors, sensor_basis, measured) -> (returned);
    drop(returned);
    value { 0 }
}
"

/-- `measured` goes from `alternate_basis`, and `boxed` requires a package
whose source basis is `sensor_basis`. -/
def PACKAGE : String := "
resource fn consume(
    sensor_space: Space<RealSmooth, 1>, basis_arg: Basis<sensor_space>,
    boxed: OwnedMapTo<basis_arg, 1>
) returns (boxed: OwnedMapTo<basis_arg, 1>) -> Unit {
    value { () }
}

resource fn main() -> Int {
    space sensors = linear(RealSmooth, 1);
    basis sensor_basis = basis(sensors);
    basis alternate_basis = basis(sensors);
    allocate data: F64<RR>[1];
    borrow writer = write(data, layout(0, 1, 1, 1, false));
    fill(writer, f64(1.0));
    release(writer);
    map measured = owned(data, layout(0, 1, 1, 1, false), alternate_basis, sensor_basis);
    map packed = pack(measured);
    call consume(sensors, sensor_basis, packed) -> (returned);
    drop(returned);
    value { 0 }
}
"

/-- `measured` is a metric on `alternate_basis`, and `form` requires a metric
on `sensor_basis`. -/
def METRIC : String := "
resource fn consume(
    sensor_space: Space<RealSmooth, 1>, basis_arg: Basis<sensor_space>,
    sigma_arg: Involution<sensor_space>, form: Metric<basis_arg, sigma_arg>
) -> Unit {
    value { () }
}

resource fn main() -> Int {
    space sensors = linear(RealSmooth, 1);
    basis sensor_basis = basis(sensors);
    basis alternate_basis = basis(sensors);
    involution sigma = canonical(sensors);
    metric measured = orthonormal(alternate_basis, sigma);
    call consume(sensors, sensor_basis, sigma, measured) -> ();
    value { 0 }
}
"

/-- The body of `produce` makes an owned map to `other_arg`, and its result
type requires `basis_arg` at both endpoints. -/
def RESULT : String := "
resource fn produce(
    sensor_space: Space<RealSmooth, 1>, basis_arg: Basis<sensor_space>,
    other_arg: Basis<sensor_space>
) returns (made: OwnedMap<basis_arg, basis_arg>) -> Unit {
    allocate data: F64<RR>[1];
    borrow writer = write(data, layout(0, 1, 1, 1, false));
    fill(writer, f64(1.0));
    release(writer);
    map made = owned(data, layout(0, 1, 1, 1, false), basis_arg, other_arg);
    value { () }
}

resource fn main() -> Int {
    space sensors = linear(RealSmooth, 1);
    basis sensor_basis = basis(sensors);
    basis alternate_basis = basis(sensors);
    call produce(sensors, sensor_basis, alternate_basis) -> (made);
    drop(made);
    value { 0 }
}
"

def RUNTIME : String := "
resource fn consume(
    n: Nat, sensor_space: RuntimeSpace<RealSmooth, n>, basis_arg: RuntimeBasis<sensor_space>,
    measurement: RuntimeMap<basis_arg, basis_arg, read>
) -> Unit {
    value { () }
}

resource fn main() -> Int {
    let n: Nat = value { 2 };
    let capacity: Nat = value { n * n };
    runtime_space sensors = linear(RealSmooth, n);
    runtime_basis sensor_basis = basis(sensors);
    runtime_basis alternate_basis = basis(sensors);
    runtime_allocate data: F64<RR>[capacity] runtime_layout(n, n, n, false);
    runtime_borrow writer = write(data);
    runtime_fill(writer, f64(1.0));
    runtime_release(writer);
    runtime_borrow input = read(data);
    runtime_map measured = view(input, sensor_basis, alternate_basis);
    call consume(n, sensors, sensor_basis, measured) -> ();
    runtime_release(input);
    runtime_drop(data);
    value { 0 }
}
"

def FALLBACK : String :=
  "E_NUMERICAL_TYPE: numerical argument violates its nominal, shape or live-loan contract"

def program (body : String) : String := s!"{PROFILES}{body}"

/-- `source` after each replacement in turn. A replacement whose target is
absent fails, so that no mutation is silently ineffective. -/
def replaced (source : String) (replacements : Array (String × String)) : IO String := do
  let mut source := source
  for (from', to) in replacements do
    source := (← checkedReplace source from' to)
  return source

def fixture (source : String) : IO Scratch := do
  let scratch ← Scratch.empty "resource call diagnostics"
  discard <| scratch.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname = \"basis_diagnostic\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n"
  discard <| scratch.write "main.vast" source
  return scratch

def run (scratch : Scratch) (mode : String) : IO Output := do
  let mut command ← manifestCommand mode (scratch.path / "Vastitas.toml")
  if mode == "build" then
    command := command.arg "-o" |>.arg (scratch.path / "program")
  command.output

/-- `check` accepts `source`, and the built executable does what `expected`
says. -/
def accepted (source : String) (expected : Run) : IO Unit := do
  let scratch ← fixture source
  success (← run scratch "check")
  success (← run scratch "build")
  let output ← (Command.new (scratch.path / "program")).output
  expect! (← ran output) == expected

/-- Rejects the package under `check` and `build` with the same diagnostics,
makes no executable and returns the rendered diagnostics. No message may
hold an internal symbol in place of a source name. -/
def rejected (scratch : Scratch) : IO String := do
  let mut rendered := #[]
  for mode in #["check", "build"] do
    let output ← run scratch mode
    expect! !output.success, s!"{mode} accepted the program: {repr output}"
    expect! !(← (scratch.path / "program").pathExists)
    rendered := rendered.push (← utf8 output.stderr)
  expect! (← rendered[0]?.must) == (← rendered[1]?.must), "check and build differ"
  assertSourceNames (messageText (← rendered[0]?.must))
  rendered[0]?.must

/-- Rejects `source` as `rejected` rejects a package. -/
def rejection (source : String) : IO String := do
  rejected (← fixture source)

/-- The diagnostics without their `path:line:column: ` locations. -/
def text (rendered : String) : Array String := (messageText rendered).textLines.map id

/-- The place of `marker` in the text `source` of `file`. -/
def locationIn (file : String) (source : String) (marker : String) : IO String := do
  let before := source.cut 0 (← (source.offset? marker).must)
  let line := (before.toUTF8.data.filter (fun byte => byte == 10)).size + 1
  let column := (← (before.pieces '\n').back?.must).characters.size + 1
  return s!"{file}:{line}:{column}: "

def location (source : String) (marker : String) : IO String := do
  locationIn "main.vast" source marker

/-- The first line is `message` at the place of `marker` in `source`. -/
def assertPrimary (rendered : String) (source : String) (marker : String) (message : String)
    : IO Unit := do
  let expected := s!"{(← location source marker)}{message}"
  let first ← rendered.textLines[0]?.must
  expect! first.endsWith expected, s!"expected {expected}\n{rendered}"

/-- Some line is the note `note` at the place of `marker` in `source`. -/
def assertNote (rendered : String) (source : String) (marker : String) (note : String)
    : IO Unit := do
  let expected := s!"{(← location source marker)}note: {note}"
  expect! rendered.textLines.any (·.endsWith expected), s!"missing {expected}\n{rendered}"

/-- No line names a basis by a role of this diagnostic or marks a parameter. -/
def assertNoBasisNames (rendered : String) : IO Unit := do
  let text := messageText rendered
  for absent in #["actual ", "required ", "but requires", "is declared here"] do
    expect! !text.contains absent, s!"{absent.quote} in\n{rendered}"

@[test] def a_map_in_another_target_basis_names_the_argument_the_parameter_and_both_bases : IO Unit := do
  let source := program MAP
  let rendered ← rejection source
  -- The complete text: the call-site and callee context stays, and the two
  -- bases precede the arguments of the call.
  expect! text rendered ==
      #[
        "E_NUMERICAL_TYPE: argument `measured` for parameter `measurement` has target basis `alternate_basis` but requires `sensor_basis`",
        "note: while checking resource function `consume`",
        "note: while checking resource function `main`",
        "note: parameter `measurement` is declared here",
        "note: actual target basis is `alternate_basis`, introduced here",
        "note: required target basis is `sensor_basis`, introduced here",
        "note: call argument is `sensors`, introduced here",
        "note: call argument is `sensor_basis`, introduced here",
        "note: call argument is `measured`, introduced here"]
  assertPrimary rendered source MAP_CALL
      "E_NUMERICAL_TYPE: argument `measured` for parameter `measurement` has target basis `alternate_basis` but requires `sensor_basis`"
  for (marker, note) in #[
    ("resource fn consume", "while checking resource function `consume`"),
    ("measurement: ReadMap", "parameter `measurement` is declared here"),
    ("basis alternate_basis", "actual target basis is `alternate_basis`, introduced here"),
    ("basis sensor_basis", "required target basis is `sensor_basis`, introduced here"),
    ("map measured", "call argument is `measured`, introduced here")] do
    assertNote rendered source marker note

@[test] def the_matching_arguments_are_accepted_and_run : IO Unit := do
  for (body, from', to) in #[
    (MAP, MAP_VIEW, "view(input, sensor_basis, sensor_basis)"),
    (VECTOR, "view(input, alternate_basis)", "view(input, sensor_basis)"),
    (OWNED, "sensor_basis, alternate_basis);", "sensor_basis, sensor_basis);"),
    (PACKAGE, "alternate_basis, sensor_basis);", "sensor_basis, sensor_basis);"),
    (METRIC, "orthonormal(alternate_basis, sigma)", "orthonormal(sensor_basis, sigma)"),
    (RESULT, "basis_arg, other_arg);", "basis_arg, basis_arg);"),
    (RUNTIME, MAP_VIEW, "view(input, sensor_basis, sensor_basis)")] do
    let source ← checkedReplace (program body) from' to
    accepted source (exits 0)

@[test] def the_source_endpoint_and_both_endpoints_are_named_by_their_roles : IO Unit := do
  let source ← checkedReplace (program MAP) MAP_VIEW "view(input, alternate_basis, sensor_basis)"
  let rendered ← rejection source
  assertPrimary rendered source MAP_CALL
      "E_NUMERICAL_TYPE: argument `measured` for parameter `measurement` has source basis `alternate_basis` but requires `sensor_basis`"
  assertNote rendered source "basis alternate_basis"
      "actual source basis is `alternate_basis`, introduced here"
  assertNote rendered source "basis sensor_basis"
      "required source basis is `sensor_basis`, introduced here"
  expect! !rendered.contains "target basis", rendered
  let source ← checkedReplace (program MAP) MAP_VIEW "view(input, alternate_basis, alternate_basis)"
  let rendered ← rejection source
  assertPrimary rendered source MAP_CALL
      "E_NUMERICAL_TYPE: argument `measured` for parameter `measurement` has source basis `alternate_basis` but requires `sensor_basis` and has target basis `alternate_basis` but requires `sensor_basis`"
  for role in #["source", "target"] do
    assertNote rendered source "basis alternate_basis"
        s!"actual {role} basis is `alternate_basis`, introduced here"
    assertNote rendered source "basis sensor_basis"
        s!"required {role} basis is `sensor_basis`, introduced here"

@[test] def each_endpoint_is_compared_with_the_basis_of_its_own_parameter : IO Unit := do
  -- `transfer` goes from `from_basis` to `to_basis`. The caller passes the
  -- bases in that order and a map in the opposite direction, between spaces
  -- of equal dimension.
  let source ← replaced (program MAP)
      #[
        ("basis_arg: Basis<sensor_space>,\n    measurement: ReadMap<basis_arg, basis_arg>",
         "from_basis: Basis<sensor_space>,\n    image: Space<RealSmooth, 1>, to_basis: Basis<image>,\n    transfer: ReadMap<from_basis, to_basis>"),
        ("basis alternate_basis = basis(sensors);",
         "space images = linear(RealSmooth, 1);\n    basis alternate_basis = basis(images);"),
        (MAP_VIEW, "view(input, alternate_basis, sensor_basis)"),
        (MAP_CALL, "call consume(sensors, sensor_basis, images, alternate_basis, measured) -> ();")]
  let rendered ← rejection source
  assertPrimary rendered source "call consume"
      "E_NUMERICAL_TYPE: argument `measured` for parameter `transfer` has source basis `alternate_basis` but requires `sensor_basis` and has target basis `sensor_basis` but requires `alternate_basis`"
  assertNote rendered source "transfer: ReadMap" "parameter `transfer` is declared here"
  -- The map in the direction of the parameter is accepted.
  accepted
      (← checkedReplace source "view(input, alternate_basis, sensor_basis)"
          "view(input, sensor_basis, alternate_basis)") (exits 0)

@[test] def a_caller_with_parameters_names_its_own_parameters : IO Unit := do
  -- The compiler checks `relay` on its own with a different basis for each
  -- `Basis` parameter. The names are those of `relay`, not of `main` and not
  -- of `consume`.
  let source ← replaced (program MAP)
      #[
        (MAP_CALL, "call relay(sensors, sensor_basis, alternate_basis, measured) -> ();"),
        ("resource fn main() -> Int {", "resource fn relay(
    relay_space: Space<RealSmooth, 1>, first: Basis<relay_space>, second: Basis<relay_space>,
    relayed: ReadMap<first, second>
) -> Unit {
    call consume(relay_space, first, relayed) -> ();
    value { () }
}

resource fn main() -> Int {")]
  let rendered ← rejection source
  assertPrimary rendered source "call consume"
      "E_NUMERICAL_TYPE: argument `relayed` for parameter `measurement` has target basis `second` but requires `first`"
  assertNote rendered source "second: Basis" "actual target basis is `second`, introduced here"
  assertNote rendered source "first: Basis" "required target basis is `first`, introduced here"
  for foreign in #["sensor_basis", "alternate_basis", "basis_arg"] do
    expect! !rendered.contains foreign, s!"{foreign} in\n{rendered}"

@[test] def a_call_that_binds_a_scalar_result_names_the_bases_too : IO Unit := do
  let source ← replaced (program MAP)
      #[
        (") -> Unit {\n    value { () }", ") -> Int {\n    value { 7 }"),
        (MAP_CALL, "let seven: Int = call consume(sensors, sensor_basis, measured) -> ();")]
  let rendered ← rejection source
  assertPrimary rendered source "let seven"
      "E_NUMERICAL_TYPE: argument `measured` for parameter `measurement` has target basis `alternate_basis` but requires `sensor_basis`"

@[test] def a_callee_in_another_module_has_its_parameter_note_in_its_own_file : IO Unit := do
  let start ← (MAP.offset? "resource fn main").must
  let (consume, main) := (MAP.cut 0 start, MAP.cut start)
  let helper ← replaced consume.trimmedStart
      #[
        ("resource fn consume", "pub resource fn consume"),
        ("Space<RealSmooth, 1>", "Space<super::RealSmooth, 1>")]
  let main ← checkedReplace main MAP_CALL
      "call helper::consume(sensors, sensor_basis, measured) -> ();"
  let source := s!"mod helper;\n{PROFILES.replace "indexed " "pub indexed "}\n{main}"
  let scratch ← fixture source
  discard <| scratch.write "helper/mod.vast" helper
  let rendered ← rejected scratch
  assertPrimary rendered source "call helper::consume"
      "E_NUMERICAL_TYPE: argument `measured` for parameter `measurement` has target basis `alternate_basis` but requires `sensor_basis`"
  for (marker, note) in #[
    ("resource fn consume", "while checking resource function `consume`"),
    ("measurement: ReadMap", "parameter `measurement` is declared here")] do
    let expected := s!"{(← locationIn "helper/mod.vast" helper marker)}note: {note}"
    expect! rendered.textLines.any (·.endsWith expected), s!"missing {expected}\n{rendered}"
  assertNote rendered source "basis alternate_basis"
      "actual target basis is `alternate_basis`, introduced here"
  assertNote rendered source "basis sensor_basis"
      "required target basis is `sensor_basis`, introduced here"

@[test] def one_map_for_two_parameters_names_the_parameter_that_rejects_it : IO Unit := do
  -- `measured` fits `first` and not `second`. The argument is named by its
  -- position in the call, and the parameter is the one at that position.
  let source ← replaced (program MAP)
      #[
        ("basis_arg: Basis<sensor_space>,\n    measurement: ReadMap<basis_arg, basis_arg>",
         "basis_arg: Basis<sensor_space>, other_arg: Basis<sensor_space>,\n    first: ReadMap<basis_arg, basis_arg>, second: ReadMap<other_arg, other_arg>"),
        (MAP_VIEW, "view(input, sensor_basis, sensor_basis)"),
        (MAP_CALL,
         "call consume(sensors, sensor_basis, alternate_basis, measured, measured) -> ();")]
  let rendered ← rejection source
  assertPrimary rendered source "call consume"
      "E_NUMERICAL_TYPE: argument `measured` for parameter `second` has source basis `sensor_basis` but requires `alternate_basis` and has target basis `sensor_basis` but requires `alternate_basis`"
  assertNote rendered source "second: ReadMap" "parameter `second` is declared here"
  expect! !(messageText rendered).contains "`first`", rendered
  -- Both parameters accept the map when the call passes one basis for both.
  accepted
      (← checkedReplace source
          "call consume(sensors, sensor_basis, alternate_basis, measured, measured)"
          "call consume(sensors, sensor_basis, sensor_basis, measured, measured)") (exits 0)

@[test] def many_call_arguments_do_not_hide_the_bases_or_the_parameter : IO Unit := do
  -- A diagnostic has at most 32 notes. The parameter and the two bases
  -- precede the notes on the 43 arguments of the call.
  let values :=
      String.join ((Array.range 40).map (fun i => s!"    let n{i}: Nat = value \{ 0 };\n")).toList
  let arguments := String.join ((Array.range 40).map (fun i => s!"n{i}, ")).toList
  let parameters := String.join ((Array.range 40).map (fun i => s!"p{i}: Nat, ")).toList
  let source ← replaced (program MAP)
      #[
        ("resource fn consume(\n    sensor_space",
         s!"resource fn consume(\n    {parameters}sensor_space"),
        ("    space sensors", s!"{values}    space sensors"),
        (MAP_CALL, s!"call consume({arguments}sensors, sensor_basis, measured) -> ();")]
  let rendered ← rejection source
  assertPrimary rendered source "call consume"
      "E_NUMERICAL_TYPE: argument `measured` for parameter `measurement` has target basis `alternate_basis` but requires `sensor_basis`"
  for (marker, note) in #[
    ("resource fn consume", "while checking resource function `consume`"),
    ("measurement: ReadMap", "parameter `measurement` is declared here"),
    ("basis alternate_basis", "actual target basis is `alternate_basis`, introduced here"),
    ("basis sensor_basis", "required target basis is `sensor_basis`, introduced here")] do
    assertNote rendered source marker note
  let notes := (rendered.textLines.filter (·.contains ": note: ")).size
  expect! notes == 32, rendered

@[test] def a_vector_in_another_basis_names_both_bases : IO Unit := do
  let source := program VECTOR
  let rendered ← rejection source
  expect! text rendered ==
      #[
        "E_NUMERICAL_TYPE: argument `measured` for parameter `sample` has basis `alternate_basis` but requires `sensor_basis`",
        "note: while checking resource function `consume`",
        "note: while checking resource function `main`",
        "note: parameter `sample` is declared here",
        "note: actual basis is `alternate_basis`, introduced here",
        "note: required basis is `sensor_basis`, introduced here",
        "note: call argument is `sensors`, introduced here",
        "note: call argument is `sensor_basis`, introduced here",
        "note: call argument is `measured`, introduced here"]
  assertPrimary rendered source "call consume"
      "E_NUMERICAL_TYPE: argument `measured` for parameter `sample` has basis `alternate_basis` but requires `sensor_basis`"
  assertNote rendered source "basis alternate_basis"
      "actual basis is `alternate_basis`, introduced here"
  assertNote rendered source "sample: ReadVector" "parameter `sample` is declared here"

@[test] def an_owned_map_in_another_basis_names_both_bases : IO Unit := do
  let source := program OWNED
  let rendered ← rejection source
  assertPrimary rendered source "call consume"
      "E_NUMERICAL_TYPE: argument `measured` for parameter `measurement` has target basis `alternate_basis` but requires `sensor_basis`"
  assertNote rendered source "basis alternate_basis"
      "actual target basis is `alternate_basis`, introduced here"
  assertNote rendered source "basis sensor_basis"
      "required target basis is `sensor_basis`, introduced here"
  assertNote rendered source "measurement: OwnedMap" "parameter `measurement` is declared here"

@[test] def an_owned_map_package_from_another_basis_names_both_bases : IO Unit := do
  let source := program PACKAGE
  let rendered ← rejection source
  assertPrimary rendered source "call consume"
      "E_NUMERICAL_TYPE: argument `packed` for parameter `boxed` has source basis `alternate_basis` but requires `sensor_basis`"
  assertNote rendered source "basis alternate_basis"
      "actual source basis is `alternate_basis`, introduced here"
  assertNote rendered source "basis sensor_basis"
      "required source basis is `sensor_basis`, introduced here"
  assertNote rendered source "boxed: OwnedMapTo" "parameter `boxed` is declared here"
  -- The package hides its target basis, and no note names one.
  expect! !rendered.contains "target basis", rendered

@[test] def a_metric_on_another_basis_names_both_bases : IO Unit := do
  let source := program METRIC
  let rendered ← rejection source
  assertPrimary rendered source "call consume"
      "E_NUMERICAL_TYPE: argument `measured` for parameter `form` has basis `alternate_basis` but requires `sensor_basis`"
  assertNote rendered source "basis alternate_basis"
      "actual basis is `alternate_basis`, introduced here"
  assertNote rendered source "basis sensor_basis"
      "required basis is `sensor_basis`, introduced here"
  assertNote rendered source "form: Metric" "parameter `form` is declared here"

@[test] def an_owned_result_in_another_basis_names_both_bases_at_the_result : IO Unit := do
  -- The same check serves an owned result. It has no argument and no
  -- parameter, so the message speaks of a value and its contract, and the
  -- notes name the bases of the callee.
  let source := program RESULT
  let rendered ← rejection source
  expect! text rendered ==
      #[
        "E_NUMERICAL_TYPE: numerical value has a basis other than the basis that its contract requires",
        "note: while checking resource function `produce`",
        "note: actual target basis is `other_arg`, introduced here",
        "note: required target basis is `basis_arg`, introduced here"]
  assertPrimary rendered source "{ () }"
      "E_NUMERICAL_TYPE: numerical value has a basis other than the basis that its contract requires"
  assertNote rendered source "other_arg: Basis"
      "actual target basis is `other_arg`, introduced here"
  assertNote rendered source "basis_arg: Basis"
      "required target basis is `basis_arg`, introduced here"

@[test] def a_runtime_map_in_another_basis_names_both_bases : IO Unit := do
  let source := program RUNTIME
  let rendered ← rejection source
  expect! text rendered ==
      #[
        "E_RUNTIME_CALL: argument `measured` for parameter `measurement` has target basis `alternate_basis` but requires `sensor_basis`",
        "note: while checking resource function `consume`",
        "note: while checking resource function `main`",
        "note: parameter `measurement` is declared here",
        "note: actual target basis is `alternate_basis`, introduced here",
        "note: required target basis is `sensor_basis`, introduced here",
        "note: call argument is `n`, introduced here",
        "note: call argument is `sensors`, introduced here",
        "note: call argument is `sensor_basis`, introduced here",
        "note: call argument is `measured`, introduced here"]
  assertPrimary rendered source "call consume"
      "E_RUNTIME_CALL: argument `measured` for parameter `measurement` has target basis `alternate_basis` but requires `sensor_basis`"
  assertNote rendered source "runtime_basis alternate_basis"
      "actual target basis is `alternate_basis`, introduced here"
  assertNote rendered source "runtime_basis sensor_basis"
      "required target basis is `sensor_basis`, introduced here"
  assertNote rendered source "measurement: RuntimeMap" "parameter `measurement` is declared here"
  let source ← checkedReplace source MAP_VIEW "view(input, alternate_basis, sensor_basis)"
  let rendered ← rejection source
  assertPrimary rendered source "call consume"
      "E_RUNTIME_CALL: argument `measured` for parameter `measurement` has source basis `alternate_basis` but requires `sensor_basis`"

@[test] def a_rejection_of_another_kind_names_no_basis : IO Unit := do
  -- A basis of another space for `Basis<sensor_space>`: the map has the
  -- bases that the call passes, and the space of the basis differs.
  let otherSpace ← replaced (program MAP)
      #[
        ("basis alternate_basis = basis(sensors);",
         "space others = linear(RealSmooth, 1);\n    basis alternate_basis = basis(others);"),
        (MAP_VIEW, "view(input, alternate_basis, alternate_basis)"),
        (MAP_CALL, "call consume(sensors, alternate_basis, measured) -> ();")]
  -- A map whose loan has ended, in the bases that its parameter requires.
  let stale ← replaced (program MAP)
      #[
        (MAP_VIEW, "view(input, sensor_basis, sensor_basis)"),
        (s!"    {MAP_CALL}\n    release(input);", s!"    release(input);\n    {MAP_CALL}")]
  -- A vector where the parameter requires a map.
  let otherKind ← checkedReplace (program MAP)
      "map measured = view(input, sensor_basis, alternate_basis);"
      "vector measured = view(input, alternate_basis);"
  -- A package to a space of another dimension, from the basis that its
  -- parameter requires.
  let otherDimension ← replaced (program PACKAGE)
      #[
        ("alternate_basis, sensor_basis);", "sensor_basis, sensor_basis);"),
        ("boxed: OwnedMapTo<basis_arg, 1>\n) returns (boxed: OwnedMapTo<basis_arg, 1>)",
         "boxed: OwnedMapTo<basis_arg, 2>\n) returns (boxed: OwnedMapTo<basis_arg, 2>)")]
  -- A metric with other Gram data, on the basis that its parameter requires.
  let otherGram ← replaced (program METRIC)
      #[
        ("form: Metric<basis_arg, sigma_arg>", "form: OrthonormalMetric<basis_arg, sigma_arg>"),
        ("orthonormal(alternate_basis, sigma)", "scaled_identity(sensor_basis, sigma, 2)")]
  let dimension :=
      "E_NUMERICAL_TYPE: numerical value is an owned map into dimension 1, but its contract requires dimension 2"
  let gram :=
      "E_NUMERICAL_TYPE: numerical value is a metric that is not orthonormal, but its contract requires an orthonormal metric"
  for (source, binding, argument, message) in #[
    (otherSpace, "map measured", "measured", FALLBACK),
    (stale, "map measured", "measured", FALLBACK),
    (otherKind, "vector measured", "measured", FALLBACK),
    (otherDimension, "map packed", "packed", dimension),
    (otherGram, "metric measured", "measured", gram)] do
    let rendered ← rejection source
    assertPrimary rendered source "call consume" message
    assertNoBasisNames rendered
    assertNote rendered source "resource fn consume" "while checking resource function `consume`"
    assertNote rendered source binding s!"call argument is `{argument}`, introduced here"
  -- A runtime basis of another space keeps its own diagnostic.
  let source ← replaced (program RUNTIME)
      #[
        ("runtime_basis alternate_basis = basis(sensors);",
         "runtime_space others = linear(RealSmooth, n);\n    runtime_basis alternate_basis = basis(others);"),
        (MAP_VIEW, "view(input, alternate_basis, alternate_basis)"),
        ("call consume(n, sensors, sensor_basis, measured) -> ();",
         "call consume(n, sensors, alternate_basis, measured) -> ();")]
  let rendered ← rejection source
  assertPrimary rendered source "call consume"
      "E_RUNTIME_CALL: RuntimeBasis belongs to a distinct nominal space"
  assertNoBasisNames rendered

end Vastitas.Test.ResourceCallDiagnostics
