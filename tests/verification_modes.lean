import tests.common

/-! Public `check --mode=fast|official` and `build --llvm-preview --mode`
(#282): the flag grammar and the fail-closed boundary of the certified
fragment. The check replays of accepted programs run in the compiler proof
qualification jobs; the native build replays run in the LLVM workflow. -/
namespace Vastitas.Test.VerificationModes

open Lean (Json toJson)
open System (FilePath)

def TARGET : Array String :=
  #["--target-triple", "aarch64-apple-darwin", "--data-layout", "e-m:o-i64:64-n32:64-S128"]

/-- The scan budget shared by the texts with a decoder trigger, and the bytes
of one scan segment (`scannedBytes` and `scanSegmentBytes` in
`cli/Verification`). -/
def SCANNED_BYTES : Nat := 24576

def SCAN_SEGMENT_BYTES : Nat := 8192

private def replaySeconds (name : String) (receipt : Json) : IO Float := do
  let replay ← ((← receipt["phases"].items).find?
      (fun (p : Json) => p["phase"] == name)).mustOr s!"missing {name}"
  replay["wall_seconds"].number

/-- On a slow runner compare the Fast replay with the other phases of the same
receipt. In 47 replays in CI it took 0.36 to 0.50 of their time (#1307). Never
excuse a timeout. -/
private def withinReference (elapsed others : Float) : Bool :=
  0 < others && elapsed < 120 && elapsed ≤ 0.5 * others

@[test] def replay_margin_distinguishes_runner_speed_from_relative_cost : IO Unit := do
  -- An S3 replay on a slow runner, and the same time beside phases of a fast one.
  expect! withinReference 114.91 231.5
  expect! !withinReference 114.91 144.7
  expect! !withinReference 120 300 && !withinReference 105 0
  expect! withinReference 105 210 && !withinReference 105.01 210

/-- Keep the 20% margin (#1073) as the absolute target. Only the Fast replay
has a reference on slow runners (#1252, #1307). -/
def finiteReplayMargin (label : String) (receipt : Json) : IO Unit := do
  let (name, limit) ← match ← receipt["mode"].text with
    | "fast" => pure ("nanoda", 120.0)
    | "official" => pure ("official_export", 240.0)
    | mode => throw <| IO.userError s!"{label}: unexpected proof mode {mode}"
  let elapsed ← replaySeconds name receipt
  let mut total := 0.0
  for phase in ← receipt["phases"].items do total := total + (← phase["wall_seconds"].number)
  let others := total - elapsed
  let target := limit / 1.2
  let ratio := (elapsed / others).decimals 3
  IO.eprintln s!"{label} {name}: {elapsed.decimals 2} s of {limit.decimals 0} s, {(limit - elapsed).decimals 2} s left, target <= {target.decimals 0} s, {ratio}x of the other phases ({others.decimals 1} s)"
  if name == "nanoda" && elapsed > target then
    expect! withinReference elapsed others,
      s!"{label}: the replay cost grew relative to the other phases ({ratio}x, limit 0.50x) or the worker deadline was reached"
    IO.eprintln s!"{label}: slow runner, above the wall target but within 0.50x of the other phases"
    return
  expect! elapsed <= target,
    s!"{label} {name}: this run took {elapsed.decimals 2} s, above the {target.decimals 0} s needed \
         to tolerate a 20% slowdown within {limit.decimals 0} s. Check runner load and replay cost."

/-- Prints the wall time, the exported declarations and each proof worker of
one mode's receipt. -/
def printWorkers (mode : String) (seconds : Float) (receipt : Json) : IO Unit := do
  IO.eprintln s!"{mode}: {seconds.decimals 1} s, {receipt["exported_declarations"].compress} exported declarations, verifier {receipt["verifier"].compress}"
  for phase in ← receipt["phases"].items do
    let memory := (← phase["peak_rss_bytes"].number) / (1 <<< 30 : Nat).toFloat
    IO.eprintln s!"  {← phase["phase"].text}: {(← phase["wall_seconds"].number).decimals 1} s, {memory.decimals 2} GiB peak RSS"

@[test] def mode_flags_require_check_a_target_and_one_known_verifier : IO Unit := do
  let s ← Scratch.empty "verification mode usage"
  discard <| s.write "main.vast" "fn main() -> Int { 2 + 3 }"
  let run := fun (args : Array String) => do (← s.cli).args args |>.output
  for args in #[
    #["check", "main.vast", "--mode=fast"],
    #["check", "main.vast", "--mode=unknown"] ++ TARGET,
    #["check", "main.vast", "--mode"],
    #["check", "main.vast", "--mode=fast", "--mode=official"] ++ TARGET,
    #["check", "main.vast", "--mode=fast", "--llvm-preview"] ++ TARGET,
    #["check", "main.vast", "--mode=fast", "--llvm-proof-input"] ++ TARGET,
    #["check", "main.vast", "--mode=official", "--print-function-revision"] ++ TARGET,
    #["build", "main.vast", "--mode=official", "--llvm-preview", "--expect-function-revision",
      "functions.json", "-o", "main"],
    #["build", "main.vast", "--mode=fast", "--llvm-preview"] ++ TARGET.take 2 ++ #["-o", "main"]] do
    discard <| expectCode (← run args) "E_USAGE"
    expect! !(← (s.path / "main").pathExists)

@[test] def build_modes_need_the_native_llvm_backend : IO Unit := do
  let s ← Scratch.empty "verification mode build"
  discard <| s.write "lib.vast" "fn helper(x: Int) -> Int { x + 1 }"
  discard <| s.write "main.vast" "fn main() -> Int { helper(2) }"
  for mode in #["--mode=fast", "--mode=official"] do
    let output ← (← checkOnlyCompiler).within s.path
        |>.args #["build", "main.vast", "--lib", "lib.vast", "--llvm-preview", mode]
        |>.args #["-o", "main"]
        |>.output
    let stderr ← expectCode output "E_BUILD"
    expect! stderr.contains "lake build", stderr
    expect! (← (pure output.stdout.isEmpty) <&&> (return !(← (s.path / "main").pathExists)))

/-- A program whose finite addition table on `values` values decides `main`. -/
def finiteTable (values : Nat) : String := Id.run do
  let names := (Array.range values).map (fun i => s!"d{i}")
  let mut source :=
      s!"indexed finite D \{ {names.joined "; "}; }\nindexed table plus(D, D) -> D \{\n"
  for (i, a) in names.enumerated do
    for (j, b) in names.enumerated do
      source := source ++ s!"    ({a}, {b}) => d{(i + j) % values};\n"
  source :=
      source ++
      "}\nfn main() -> Int { if finite::lookup::<plus>(D::d5, D::d9) == D::d0 { 0 } else { 1 } }\n"
  return source

/-- The rows of a side of the large tables that the proof jobs of CI prove.
The worker that decodes 22 × 22 rows takes 4.7 GiB. The macOS runner has 7 GB
of memory, and this worker exceeded its 120 seconds there. -/
def largeTable (linux : Nat) : Nat := if System.Platform.isOSX then 16 else linux

/-- `text` followed by `x` up to `size` bytes. -/
def padded (text : String) (size : Nat) : String := s!"{text}{"x".times (size - text.utf8ByteSize)}"

@[test] def primitive_runtime_is_refused_before_oracle_lookup : IO Unit := do
  let s ← Scratch.empty "primitive runtime"
  let unsupported := "no certificate covers the runtime calls of indexed primitives"
  for (name, source, diagnostic) in #[
      ("library", "pub fn space() -> Scheme { Affine(QQ, 2) }", unsupported),
      ("program", "fn main() -> Int { let x = Affine(QQ, 2); 0 }", unsupported),
      ("control", "pub fn answer() -> Int { 42 }", "cannot locate the proof oracle")] do
    s.writePackage name source ""
    for mode in #["--mode=fast", "--mode=official"] do
      let output ← (← s.cli).args #["check", "--manifest-path", s!"{name}/Vastitas.toml", mode]
        |>.args TARGET |>.env "VASTITAS_ORACLE_ROOT" (s.path / "absent") |>.output
      let stderr ← expectCode output "E_VERIFY"
      expect! stderr.contains diagnostic, stderr

/-- The numerical host supplies the cell. The compiled program must use its
actual value, and the proof modes cannot publish the reference response. -/
@[test] def a_numerical_read_is_executed_but_has_no_closed_certificate : IO Unit := do
  let s ← Scratch.empty "verification numerical cell"
  let root ← root
  s.copySources (root / "monad") "monad" #[]
  s.copyStdlib #["src/category"] #[]
  s.writePackage "app" "mod profiles; mod real;
use monad::float;
resource fn main() -> Int {
    let x: F64<RR> = call real::exercise() -> ();
    value { float NativeFast { if x == 1.5 { 42 } else { 0 } } }
}" r#"monad = { path = "../monad" }"#
  let diagonal := root / "examples/packages/numerical/diagonal-metrics/src"
  s.copySources (diagonal / "profiles") "app/profiles" #[]
  let body ← adjointOnly (← read (diagonal / "real/mod.vast"))
  discard <| s.write "app/real/mod.vast" <|
    ((body.replace "-> Unit" "-> F64<RR>").replace "release(ro);" "let x: F64<RR> = load(ro,0,0); release(ro);").replace
      "value { () }" "value { x }"
  let manifest := "app/Vastitas.toml"
  expect! (← s.buildAndRun manifest) == exits 42
  let publication ← (← s.command "check" manifest).arg "--llvm-proof-input" |>.args TARGET |>.output
  success publication
  let proof ← parseBytes publication.stdout
  expect! proof["llvm"]["external_cells"] == true
  for mode in #["--mode=fast", "--mode=official"] do
    let output ← (← s.command "check" manifest).arg mode |>.args TARGET
      |>.env "VASTITAS_ORACLE_ROOT" (s.path / "absent") |>.output
    let stderr ← expectCode output "E_VERIFY"
    expect! stderr.contains "no certificate covers a cell read", stderr

@[test] def build_modes_install_nothing_outside_the_certified_fragment : IO Unit := do
  let s ← Scratch.empty "verification mode native fragment"
  -- Every executable kind of the preview is certified; the declarations of
  -- this finite module are longer than the kernel decodes.
  s.writePackage "app" (finiteTable 28) ""
  discard <| s.write "lib.vast" "fn helper(x: Int) -> Int { x + 1 }"
  -- The kernel scans texts with a trigger up to the scan budget; this one
  -- has a byte more, in a trailing comment.
  discard <| s.write "library.vast"
      (padded "fn main() -> Int { helper(2) }\n// indexed\n//" (SCANNED_BYTES + 1))
  let budget := s!"scans at most {SCANNED_BYTES} bytes of texts"
  -- A primitive runs in the linked Lean runtime, which no certificate covers.
  let primitives := s!"{← root}/examples/packages/geometry/smooth-objects/Vastitas.toml"
  for mode in #["--mode=fast", "--mode=official"] do
    for (input, expected) in #[
      (#["--manifest-path", "app/Vastitas.toml"], "from at most 524288 bytes of Lean text"),
      (#["library.vast", "--lib", "lib.vast"], budget),
      (#["--manifest-path", primitives],
       "no certificate covers the runtime calls of indexed primitives")] do
      let output ← (← s.cli).arg "build"
          |>.args input
          |>.args #["--llvm-preview", mode, "-o", "program"]
          |>.output
      let stderr ← expectCode output "E_VERIFY"
      expect! stderr.contains expected, stderr
      expect! (← (pure output.stdout.isEmpty) <&&> (return !(← (s.path / "program").pathExists)))

/-- Needs the pinned Lean toolchain, the built proof oracle and LLVM 23.1. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def build_modes_prove_the_linked_llvm_bytes_before_installing : IO Unit := do
  let s ← Scratch.empty "verification mode native build"
  let source ← read "llvm/fixtures/BoxedProgram.vast"
  s.writePackage "app" source ""
  for (mode, verifier) in #[
    ("--mode=fast", "nanoda 0.4.19"),
    ("--mode=official", "Lean 4.35.0 leanchecker")] do
    let output ← (← s.cli).args #["build", "--manifest-path", "app/Vastitas.toml"]
        |>.args #["--llvm-preview", mode, "-o", "program"]
        |>.output
    success output
    -- The receipt precedes the line that names the installed executable.
    let stdout ← utf8 output.stdout
    let (receipt, built) ← (stdout.trimmedEnd.splitLast? "\n").must
    expect! built.startsWith "built " && built.endsWith "program", stdout
    let receipt ← parseJson receipt
    expect! receipt["status"] == "passed"
    expect! receipt["verifier"] == verifier
    expect! receipt["official_kernel_checked"] == (mode == "--mode=official")
    expect! receipt["public_source_program_checked"] == true
    expect! receipt["integer_result"] == "-226854911280625642308916404954512140972"
    let path := s.path / "program"
    expect! (← (Command.new path).output).code == some 84
    IO.FS.removeFile path

/-- Needs the pinned Lean toolchain, the built proof oracle and LLVM 23.1. The
S3 opposite program links with the host compiler after the replay. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def build_modes_prove_finite_programs_before_installing : IO Unit := do
  let s ← Scratch.empty "verification mode finite build"
  s.copyStdlib stdlibPackages #[]
  s.writePackage "s3" (← read "llvm/fixtures/opposite-s3/main.vast")
      "std = { path = \"../stdlib\" }"
  for mode in #["--mode=fast", "--mode=official"] do
    let output ← (← s.cli).args #["build", "--manifest-path", "s3/Vastitas.toml"]
        |>.args #["--llvm-preview", mode, "-o", "program"]
        |>.output
    success output
    let stdout ← utf8 output.stdout
    let (receipt, built) ← (stdout.trimmedEnd.splitLast? "\n").must
    expect! built.startsWith "built " && built.endsWith "program", stdout
    let receipt ← parseJson receipt
    expect! receipt["status"] == "passed"
    expect! receipt["endpoint"] == "execution model and complete LLVM bytes"
    expect! receipt["integer_result"] == "42"
    let path := s.path / "program"
    expect! (← (Command.new path).output).code == some 42
    IO.FS.removeFile path

/-- Both modes certify a program whose `main` returns 42. -/
def replay (s : Scratch) (input : Array String) (tokenDependencies := false) : IO Unit := do
  let receipt := fun (mode : String) => do
    let output ← (← s.cli).arg "check"
        |>.args input
        |>.arg s!"--mode={mode}"
        |>.args TARGET
        |>.output
    success output
    let receipt ← parseBytes output.stdout
    expect! receipt["status"] == "passed"
    expect! receipt["integer_result"] == "42"
    expect! receipt["official_kernel_checked"] == (mode == "official")
    expect! receipt["public_source_program_checked"] == true
    return receipt
  let fast ← receipt "fast"
  let official ← receipt "official"
  if tokenDependencies then
    -- Both fixtures import monad::float. The proof input must retain
    -- each token-bearing sibling, including the unused filesystem API.
    let proof ← ((← s.cli).args #["check", "--llvm-proof-input"] |>.args input |>.args TARGET).output
    success proof
    let published ← parseBytes proof.stdout
    let files ← published["revision"]["input"]["effects"]["files"].items
    expect! files.map (fun f => f["path"]) == #[json% ["io"], json% ["fs"], json% ["error"]]
    expect! fast["replayed_dependency_files"] == toJson files.size
    expect! fast["replayed_dependency_files"] == official["replayed_dependency_files"]
    expect! !fast["source_revision_sha256"].isNull
    expect! fast["source_revision_sha256"] != fast["revision_sha256"]
    expect! fast["source_revision_sha256"] == official["source_revision_sha256"]
  for field in #["llvm_sha256", "revision_sha256", "certificate"] do
    expect! !fast[field].isNull, field
    expect! fast[field] == official[field], field

def replayFlow (source : String) : IO Unit := do
  let s ← Scratch.empty "verification output"
  discard <| s.write "main.vast" source
  replay s #["main.vast"]

@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def both_modes_replay_an_entry_without_its_uncalled_loop : IO Unit := do
  replayFlow "fn unused() -> Int { for _ in 0..9 { } 0 }
fn main() -> Int { 42 }"

/-- Every LLVM publication of the preview is certified; a program the preview
does not lower fails in both modes before any proof. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def both_modes_replay_the_module_with_output_calls : IO Unit := do
  replayFlow "fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut, log: &mut StdErr) -> Int !{io.stdout(out), io.stderr(log)} { let x = log.show_or_exit(20 + 22); out.write_line_or_exit(x); x }) }"

@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def both_modes_replay_erased_values_without_output : IO Unit := do
  replayFlow "fn inc(x: Int) -> Int { x + 1 }
fn invoke(f: Fn<Int, Int>, u: Unit) -> Int { f(41) }
fn main() -> Int { let callback = inc; invoke(callback, ()) }"

/-- Macro calls in a function that the ordinary checker reads. The function
type keeps the function with that checker, the kernel expands the calls, and
both modes certify the program of the expansions. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def both_modes_replay_the_expansions_of_macro_calls : IO Unit := do
  replayFlow "fn double(x: Int) -> Int { x + x }
macro quad($x:expr) -> expr { quote { double(double($x)) } }
macro twice($x:expr) -> expr { quote { { let value = $x; value + value } } }
fn f(n: Int, g: Fn<Int, Int>) -> Int { quad!(g(n)) + twice!(n) }
fn main() -> Int { f(3, double) + 12 }"

/-- Early returns of `?`, one after the other, in a branch and in a condition.
The function type keeps each function with the ordinary checker, and both modes
certify the program with the jumps. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def both_modes_replay_early_returns : IO Unit := do
  replayFlow "fn same(x: Int) -> Int { x }
fn check(n: Int) -> Result<Int, Nat> { let g: Fn<Int, Int> = same; if g(n) < 0 { Err(7) } else { Ok(n) } }
fn wide(n: Int) -> Result<Nat, Nat> { let g: Fn<Int, Int> = same; if g(n) < 0 { Err(9) } else { Ok(4) } }
fn f(a: Int, b: Int) -> Result<Int, Nat> {
    let g: Fn<Int, Int> = same;
    let x = check(g(a))? + check(b)?;
    let y = if x > 3 && wide(x - 5)? == 4 { check(x)? } else { 1 };
    Ok(x + y)
}
fn shown(r: Result<Int, Nat>) -> Int { let g: Fn<Int, Int> = same; match r { Ok(v) => g(v), Err(e) => int(e) } }
fn main() -> Int { let g: Fn<Int, Int> = same; g(shown(f(20, 1)) + shown(f(20, -1)) + shown(f(4, 0)) - 16) }"

/-- A string literal with a quote, a line break and a scalar of three bytes,
both comparisons and the three methods. The function type keeps `main` with
the ordinary checker, and the program has no loop. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def both_modes_replay_strings : IO Unit := do
  replayFlow "fn main() -> Int {
    let f: Fn<Int, Int> = fn(x: Int) -> Int { x + 37 };
    let s = \"Aあ\\\"\\n\";
    if s == \"Aあ\\\"\\n\" && s != \"\" && s.is_boundary(1) { f(int(s.byte_len()) - int(s.scalar_len())) + 3 } else { 1 }
}"

/-- The certificate computes with the bits of represented scalars, division
and rounding included. One call per block needs no repeated-call rule. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def both_modes_replay_represented_scalars : IO Unit := do
  let s ← Scratch.empty "verification scalars"
  s.copySources ((← root) / "monad") "monad" #[]
  s.copyStdlib #["src/category"] #[]
  s.writePackage "app" "use monad::float;
fn third(x: F64<RR>) -> F64<RR> { float NativeFast { x / 3.0 } }
fn main() -> Int {
    let single: F32<RR> = 16777216.0;
    float NativeFast { if third(1.0) == 0x1.5555555555555p-2 && single + 1.0 == single { 42 } else { 0 } }
}"
      r#"monad = { path = "../monad" }"#
  replay s #["--manifest-path", "app/Vastitas.toml"] true

/-- A pair of binary32 words goes through a storage cell, survives release
and is projected into arithmetic. Both workers must check the same bytes. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def storage_replays_transferred_scalars_in_both_modes : IO Unit := do
  let s ← Scratch.empty "verification cells"
  s.copySources ((← root) / "monad") "monad" #[]
  s.copyStdlib #["src/category"] #[]
  s.writePackage "app" "use monad::float;
resource fn main() -> Int {
    let x: F32<RR> = value { 20.5 };
    allocate data: F32<CC>[1];
    borrow w = write(data, layout(0, 1, 1, 1, false));
    store(w, 0, 0, complex(x, 21.5));
    release(w);
    borrow r = read(data, layout(0, 1, 1, 1, false));
    let z: F32<CC> = load(r, 0, 0);
    release(r);
    drop(data);
    value { float NativeFast { floor_int(real_part(z) + imag_part(z)) } }
}"
      r#"monad = { path = "../monad" }"#
  replay s #["--manifest-path", "app/Vastitas.toml"] true

/-- Needs the pinned Lean toolchain and the built proof oracle; the compiler
proof jobs of CI run it. The certificate covers a finite table beside
unbounded integers in one module. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def both_modes_replay_finite_values_beside_integers : IO Unit := do
  let s ← Scratch.empty "verification mixed values"
  s.writePackage "app" "indexed finite D { a; b; c; }
indexed table next(D) -> D { (a) => b; (b) => c; (c) => a; }
fn pick(x: D<>, n: Int) -> Int { if finite::lookup::<next>(x) == D::b { n + 1 } else { n * 2 } }
fn main() -> Int {
    pick(D::a, 340282366920938463463374607431768211456) - 340282366920938463463374607431768211415
}"
      ""
  replay s #["--manifest-path", "app/Vastitas.toml"]

@[test] def both_modes_fail_closed_outside_the_llvm_preview : IO Unit := do
  let s ← Scratch.empty "verification mode fragment"
  -- Six squares of 2^64 pass the limit of 4096 bits per executed integer.
  let squares :=
      String.join ((Array.range' 1 7).map
          (fun i => s!"let x{i} = x{i - 1} * x{i - 1}; ")).toList
  let body := s!"let x0 = 18446744073709551616; {squares}if x7 == 0 \{ 0 } else \{ 1 }"
  for source in #[
    s!"fn main() -> Int \{ {body} }",
    s!"resource fn main() -> Int \{ value \{ {body} } }"] do
    s.writePackage "app" source ""
    for mode in #["--mode=fast", "--mode=official"] do
      let output ← (← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml", mode]
          |>.args TARGET
          |>.output
      let stderr ← expectCode output "E_LIMIT"
      expect! stderr.contains "LLVM build limit exceeded", stderr
      expect! output.stdout.isEmpty

/-- The kernel decodes the declarations of a module as one row of at most
524,288 bytes. An addition table on 26 values has a longer row. -/
@[test] def declarations_beyond_the_kernel_bound_fail_before_any_proof : IO Unit := do
  let s ← Scratch.empty "verification mode declaration bound"
  s.writePackage "app" (finiteTable 26) ""
  for mode in #["--mode=fast", "--mode=official"] do
    let output ← (← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml", mode]
        |>.args TARGET
        |>.output
    let stderr ← expectCode output "E_VERIFY"
    expect! stderr.contains "from at most 524288 bytes of Lean text", stderr
    expect! output.stdout.isEmpty

/-- Needs the pinned Lean toolchain and the built proof oracle; the compiler
proof jobs of CI run it. Both modes prove the S3 opposite program and the
closure Monad of the Kleisli example with the standard library. The kernel
checks, runs and prints each complete finite module. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 3600]
def finite_category_programs_prove_their_modules_in_both_modes : IO Unit := do
  let s ← Scratch.empty "verification mode finite"
  s.copyStdlib stdlibPackages #[]
  s.copySources ((← root) / "monad") "monad" #[]
  s.writePackage "s3" (← read "llvm/fixtures/opposite-s3/main.vast")
      "std = { path = \"../stdlib\" }"
  s.writePackage "closure" (← read "examples/packages/finite-kleisli/src/main.vast")
      "std = { path = \"../stdlib\" }\nmonad = { path = \"../monad\" }"
  for (package, value) in #[("s3", "42"), ("closure", "0")] do
    let manifest := s!"{package}/Vastitas.toml"
    let receipt := fun mode => do
      let started ← IO.monoMsNow
      let output ← (← s.cli).args #["check", "--manifest-path", manifest, mode]
          |>.args TARGET
          |>.output
      let seconds := ((← IO.monoMsNow) - started).toFloat / 1000
      success output
      let receipt ← parseBytes output.stdout
      expect! receipt["status"] == "passed", s!"{receipt.compress}"
      expect! receipt["endpoint"] == "execution model and complete LLVM bytes"
      expect! receipt["runtime_abi"] == "hosted i32 exit status"
      expect! receipt["public_source_program_checked"] == true
      expect! receipt["integer_result"] == value
      let label := s!"{package} {mode}"
      printWorkers label seconds receipt
      finiteReplayMargin label receipt
      return receipt
    let fast ← receipt "--mode=fast"
    let official ← receipt "--mode=official"
    expect! official["official_replay"] == true
    for field in #[
      "llvm_sha256",
      "revision_sha256",
      "certificate",
      "bytes",
      "functions",
      "exported_declarations",
      "physical_inputs"] do
      expect! !fast[field].isNull, field
      expect! fast[field] == official[field], field

/-- Needs the pinned Lean toolchain and the built proof oracle; the compiler
proof jobs of CI run it. Both modes prove a signed literal exit status
beyond 64 bits from a flat file, a folded entry and an assembled Bool
dispatch from packages. The kernel compares each status with the value and
prints the complete module. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def entry_and_dispatch_programs_prove_their_modules_in_both_modes : IO Unit := do
  let s ← Scratch.empty "verification mode entry"
  discard <| s.write "main.vast" (← read "llvm/fixtures/ExitStatus.vast")
  s.writePackage "folded" (← read "llvm/fixtures/FoldedArithmetic.vast") ""
  s.writePackage "assembled" (← read "llvm/fixtures/AssembledBool.vast") ""
  for (input, value, functions) in #[
    (#["main.vast"], "-340282366920938463463374607431768211457", 1),
    (#["--manifest-path", "folded/Vastitas.toml"], "10", 1),
    (#["--manifest-path", "assembled/Vastitas.toml"], "42", 3)] do
    let receipt := fun mode => do
      let started ← IO.monoMsNow
      let output ← (← s.cli).arg "check" |>.args input |>.arg mode |>.args TARGET |>.output
      let seconds := ((← IO.monoMsNow) - started).toFloat / 1000
      success output
      let receipt ← parseBytes output.stdout
      expect! receipt["status"] == "passed", s!"{receipt.compress}"
      expect! receipt["endpoint"] == "execution model and complete LLVM bytes"
      expect! receipt["runtime_abi"] == "hosted i32 exit status"
      expect! receipt["public_source_program_checked"] == true
      expect! receipt["integer_result"] == value
      expect! receipt["functions"] == functions
      printWorkers s!"{(← input[input.size - 1]?.must)} {mode}" seconds receipt
      return receipt
    let fast ← receipt "--mode=fast"
    let official ← receipt "--mode=official"
    expect! official["official_replay"] == true
    for field in #[
      "llvm_sha256",
      "revision_sha256",
      "certificate",
      "bytes",
      "functions",
      "exported_declarations",
      "physical_inputs"] do
      expect! !fast[field].isNull, field
      expect! fast[field] == official[field], field

/-- Needs the pinned Lean toolchain and the built proof oracle; the compiler
proof jobs of CI run it. Both modes prove libraries without `main`: a flat
Int function, boxed Nat and Int arithmetic and an Int predicate from
packages, a unary table lookup on an empty carrier, the binary composition
table of S3, and a static call that forwards to a unary table lookup. A
library has no integer result. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def library_programs_prove_their_modules_in_both_modes : IO Unit := do
  let s ← Scratch.empty "verification mode library"
  discard <| s.write "lib.vast" "fn helper(x: Int) -> Int { x + 1 }\n"
  s.writePackage "arithmetic" (← read "llvm/fixtures/BoxedArithmetic.vast") ""
  s.writePackage "predicate" (← read "llvm/fixtures/IntegerPredicate.vast") ""
  -- The retained certificate fixture embeds the original CallComparison source.
  let forward ← parseJson (← read "tests/fixtures/verification/static-call.json")
  s.writePackage "forward" (← forward["source_texts"][0].text) ""
  s.writePackage "empty" (← read "llvm/fixtures/EmptyLookup.vast") ""
  s.writePackage "s3" (← read "llvm/fixtures/S3Composition.vast") ""
  for (input, functions) in #[
    (#["lib.vast"], 1),
    (#["--manifest-path", "arithmetic/Vastitas.toml"], 1),
    (#["--manifest-path", "predicate/Vastitas.toml"], 1),
    (#["--manifest-path", "empty/Vastitas.toml"], 1),
    (#["--manifest-path", "s3/Vastitas.toml"], 1),
    (#["--manifest-path", "forward/Vastitas.toml"], 2)] do
    let receipt := fun mode => do
      let started ← IO.monoMsNow
      let output ← (← s.cli).arg "check" |>.args input |>.arg mode |>.args TARGET |>.output
      let seconds := ((← IO.monoMsNow) - started).toFloat / 1000
      success output
      let receipt ← parseBytes output.stdout
      expect! receipt["status"] == "passed", s!"{receipt.compress}"
      expect! receipt["endpoint"] == "execution model and complete LLVM bytes"
      expect! receipt["public_source_program_checked"] == true
      expect! receipt["integer_result"].isNull, s!"{receipt.compress}"
      expect! receipt["functions"] == functions
      printWorkers s!"{(← input[input.size - 1]?.must)} {mode}" seconds receipt
      return receipt
    let fast ← receipt "--mode=fast"
    let official ← receipt "--mode=official"
    expect! official["official_replay"] == true
    for field in #[
      "llvm_sha256",
      "revision_sha256",
      "certificate",
      "bytes",
      "functions",
      "exported_declarations",
      "physical_inputs"] do
      expect! !fast[field].isNull, field
      expect! fast[field] == official[field], field

/-- A flat library of one Int function with `bindings` additions, about 200
LLVM bytes each. -/
def libraryBindings (bindings : Nat) : String :=
  let body :=
      String.join ((Array.range' 1 bindings).map
          (fun i => s!"    let a{i} = a{i - 1} + {i};\n")).toList
  s!"fn f(a0: Int) -> Int \{\n{body}    a{bindings}\n}\n"

/-- A library whose one function composes two arrows of the cyclic group of
`order` elements as a one-object category, a binary table of `order`
squared entries. -/
def cyclicGroup (order : Nat) : String := Id.run do
  let arrows := (Array.range order).map (fun i => s!"a{i}")
  let ends := String.join (arrows.map (fun a => s!"    ({a}) => o;\n")).toList
  let mut comp := ""
  for i in [0:order] do
    for j in [0:order] do
      comp := comp ++ s!"    (a{i}, a{j}) => a{(i + j) % order};\n"
  return s!"indexed schema GroupCategory = finite_category;\n\
         pub indexed finite Obj \{ o; }\n\
         indexed finite Arr \{ {arrows.joined "; "}; }\n\
         indexed table sourceOf(Arr) -> Obj \{\n{ends}}\n\
         indexed table targetOf(Arr) -> Obj \{\n{ends}}\n\
         indexed table ids(Obj) -> Arr \{ (o) => a0; }\n\
         indexed table comp(Arr, Arr) -> Arr where composable(sourceOf, targetOf) \{\n{comp}}\n\
         pub indexed instance C : GroupCategory = finite_graph(Obj, Arr, sourceOf, targetOf, ids, comp);\n\
         pub fn composeArrow(g: Hom<C, Obj::o, Obj::o>, f: Hom<C, Obj::o, Obj::o>) \
         -> Hom<C, Obj::o, Obj::o> \{\n    finite::lookup::<C::composition>(g, f)\n}\n"

/-- Needs the pinned Lean toolchain and the built proof oracle; the compiler
proof jobs of CI run it. The lines of a library are checked in parts, so
its size has no bound of its own. Both modes prove 80 additions, about
16 KB, and the composition table of the cyclic group of order 20, on macOS of
order 16. Every proof worker stays within its time and memory budget. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def longer_libraries_prove_within_the_worker_limits : IO Unit := do
  let s ← Scratch.empty "verification mode library budget"
  discard <| s.write "lib.vast" (libraryBindings 80)
  s.writePackage "group" (cyclicGroup (largeTable 20)) ""
  for input in #[#["lib.vast"], #["--manifest-path", "group/Vastitas.toml"]] do
    let receipt := fun mode => do
      let started ← IO.monoMsNow
      let output ← (← s.cli).arg "check" |>.args input |>.arg mode |>.args TARGET |>.output
      let seconds := ((← IO.monoMsNow) - started).toFloat / 1000
      success output
      let receipt ← parseBytes output.stdout
      expect! receipt["status"] == "passed", s!"{receipt.compress}"
      expect! receipt["integer_result"].isNull, s!"{receipt.compress}"
      printWorkers s!"{(← input[input.size - 1]?.must)} {mode}" seconds receipt
      return receipt
    let fast ← receipt "--mode=fast"
    let official ← receipt "--mode=official"
    for field in #["llvm_sha256", "revision_sha256", "certificate"] do
      expect! fast[field] == official[field], field

/-- Needs the pinned Lean toolchain and the built proof oracle; the compiler
proof jobs of CI run it. Both modes prove a program with an addition table on
22 values, whose declarations have 380 KB of Lean text, on macOS on 16 values.
Every proof worker stays within its time and memory budget. Larger tables come
close to the memory limit of a worker, so the hosts of CI do not run them. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def a_large_finite_table_proves_within_the_worker_limits : IO Unit := do
  let s ← Scratch.empty "verification mode finite budget"
  let values := largeTable 22
  s.writePackage "app" (finiteTable values) ""
  let receipt := fun mode => do
    let started ← IO.monoMsNow
    let output ← (← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml", mode]
        |>.args TARGET
        |>.output
    let seconds := ((← IO.monoMsNow) - started).toFloat / 1000
    success output
    let receipt ← parseBytes output.stdout
    expect! receipt["status"] == "passed", s!"{receipt.compress}"
    expect! receipt["integer_result"] == "1", s!"{receipt.compress}"
    let label := s!"table of {values} values {mode}"
    printWorkers label seconds receipt
    finiteReplayMargin label receipt
    return receipt
  let fast ← receipt "--mode=fast"
  let official ← receipt "--mode=official"
  for field in #["llvm_sha256", "revision_sha256", "certificate"] do
    expect! fast[field] == official[field], field

/-- Needs the pinned Lean toolchain and the built proof oracle; the compiler
proof jobs of CI run it. Both modes prove two storage programs of the
resources row, owned F64 and complex payloads and a nested literal branch
with a shared join, and two of the tensor row, the complex binary32
matrix-column contraction and the real rank-three packing and contraction
of the book's example. The numerical example selects the diagonal
adjoint without the pairing. The last program reads an extent of its run.
The kernel checks the step graph and prints every byte of each storage module. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 3600]
def storage_programs_prove_their_modules_in_both_modes : IO Unit := do
  let s ← Scratch.empty "verification mode storage"
  let root ← root
  let packing := root / "examples/packages/numerical/tensor-packing/src"
  s.copySources (root / "examples/packages/storage/payloads") "payloads" #[]
  s.writePackage "branch" (← read "llvm/fixtures/StorageBranch.vast") ""
  s.writePackage "extents" (← read "llvm/fixtures/RuntimeMove.vast") ""
  s.copySources (root / "llvm/fixtures/tensor-column") "column" #[]
  -- The proof fixture selects the real half of the packing example (#1071).
  s.writePackage "packing"
      "mod profiles; mod real;\nresource fn main() -> Int {\n    call real::product() -> ();\n    value { 0 }\n}\n"
      ""
  s.copySources (packing / "profiles") "packing/profiles" #[]
  s.copySources (packing / "real") "packing/real" #[]
  let diagonal := root / "examples/packages/numerical/diagonal-metrics/src"
  s.writePackage "adjoint"
      "mod profiles; mod real;\nresource fn main() -> Int {\n    call real::exercise() -> ();\n    value { 0 }\n}\n"
      ""
  s.copySources (diagonal / "profiles") "adjoint/profiles" #[]
  discard <| s.write "adjoint/real/mod.vast" (← adjointOnly (← read (diagonal / "real/mod.vast")))
  let publication ← (← s.command "check" "adjoint/Vastitas.toml").arg "--llvm-proof-input"
      |>.args TARGET
      |>.output
  success publication
  let proof ← parseBytes publication.stdout
  expect! proof["llvm"]["kind"] == "program"
  let ir ← proof["llvm"]["ir"].text
  expect! ir.contains "call i32 @vq_storage_diagonal_adjoint("
  let digest ← sha256 ir.toUTF8
  for (package, value) in #[
    ("payloads", "0"),
    ("branch", "42"),
    ("extents", "0"),
    ("column", "0"),
    ("packing", "0"),
    ("adjoint", "0")] do
    let manifest := s!"{package}/Vastitas.toml"
    let receipt := fun mode => do
      let started ← IO.monoMsNow
      let output ← (← s.cli).args #["check", "--manifest-path", manifest, mode]
          |>.args TARGET
          |>.output
      let seconds := ((← IO.monoMsNow) - started).toFloat / 1000
      success output
      let receipt ← parseBytes output.stdout
      expect! receipt["status"] == "passed", s!"{receipt.compress}"
      expect! receipt["endpoint"] == "execution model and complete LLVM bytes"
      -- The value of an extent is a boxed integer of the program.
      expect! receipt["runtime_abi"] ==
          (if package == "extents" then
            "boxed integer shim v1 and hosted storage runtime calls"
            else "hosted storage runtime calls")
      expect! receipt["public_source_program_checked"] == true
      expect! receipt["integer_result"] == value
      if package == "adjoint" then
        expect! receipt["llvm_sha256"] == digest
      printWorkers s!"{package} {mode}" seconds receipt
      return receipt
    let fast ← receipt "--mode=fast"
    let official ← receipt "--mode=official"
    expect! official["official_replay"] == true
    for field in #[
      "llvm_sha256",
      "revision_sha256",
      "certificate",
      "bytes",
      "exported_declarations",
      "physical_inputs"] do
      expect! !fast[field].isNull, field
      expect! fast[field] == official[field], field

/-- The proofs import the oracle and the kernel library beside it. Without a
usable one the error names what is missing, and no proof worker starts
(#1179). -/
@[test] def an_unbuilt_oracle_is_rejected_before_any_proof_worker : IO Unit := do
  let s ← Scratch.empty "verification mode oracle"
  discard <| s.write "lib.vast" "fn helper(x: Int) -> Int { x + 1 }"
  discard <| s.write "main.vast" "fn main() -> Int { helper(2) }"
  discard <| s.write "lean/.keep" ""
  for (compiled, reasons) in #[
    ("", #["the proof oracle ", "is not built; run `lake -d "]),
    ("lean/.lake/build/lib/lean/VastitasOracle/Capture.olean",
     #["lean-kernel of the proof oracle is not built", "run `lake -d "]),
    ("lean-kernel/.lake/build/lib/lean/VastitasKernel/ExactModelSource.olean",
     #["belongs to another version", "set VASTITAS_ORACLE_ROOT"])] do
    if !compiled.isEmpty then
      discard <| s.write compiled ""
    for mode in #["--mode=fast", "--mode=official"] do
      let output ← (← s.cli).args #["check", "main.vast", "--lib", "lib.vast", mode]
          |>.args TARGET
          |>.env "VASTITAS_ORACLE_ROOT" (s.path / "lean")
          |>.output
      let stderr ← expectCode output "E_VERIFY"
      for reason in reasons do
        expect! stderr.contains reason, stderr
      expect! output.stdout.isEmpty

/-- An oracle that was compiled from other sources can state another certificate
than the one of this version. The capture worker of such an oracle reports
their digest, and the driver starts no proof. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def an_oracle_of_other_sources_is_rejected_after_its_capture : IO Unit := do
  let s ← Scratch.empty "verification mode other oracle"
  discard <| s.write "main.vast" "fn main() -> Int { 2 + 3 }"
  -- The kernel package is this one, and only the capture module differs.
  symlink ((← root) / "lean-kernel") (s.path / "lean-kernel")
  let module := "lean/.lake/build/lib/lean/VastitasOracle/Capture.olean"
  discard <| s.write module ""
  let toolchain ← read "lean-kernel/lean-toolchain"
  for reported in #["(\"oracle\",\"0123456789abcdef\"),", ""] do
    discard <| s.write "Capture.lean" s!"import Lean\nopen Lean\nnamespace VastitasOracle.Capture\n\
                 def run (_ : List String) : IO Unit := IO.println (Json.mkObj [{reported} \
                 (\"kind\",\"program\")]).compress\n"
    let output ← (Command.new "lean").arg s!"+{toolchain.trimmed}"
        |>.args #["Capture.lean", "-o", module]
        |>.within s.path
        |>.output
    expect! output.success, s!"{repr output}"
    for mode in #["--mode=fast", "--mode=official"] do
      let output ← (← s.cli).args #["check", "main.vast", mode]
          |>.args TARGET
          |>.env "VASTITAS_ORACLE_ROOT" (s.path / "lean")
          |>.output
      let stderr ← expectCode output "E_VERIFY"
      expect! stderr.contains "was compiled from other sources than those of this compiler", stderr
      expect! stderr.contains "run `lake -d ", stderr
      expect! output.stdout.isEmpty

/-- The texts with a decoder trigger share one scan budget, so the public
source proof rejects two texts that exceed it together before any proof,
though each alone would fit. -/
@[test] def source_texts_with_triggers_beyond_the_scan_budget_fail_closed_before_any_proof : IO Unit := do
  let s ← Scratch.empty "verification mode triggers"
  let half := SCANNED_BYTES / 2
  -- A trigger in a comment of the library and in a name of the entry, each
  -- padded by a trailing comment.
  discard <| s.write "lib.vast"
      (padded "// a resource\nfn helper(x: Int) -> Int { x + 1 }\n//" half)
  discard <| s.write "main.vast"
      (padded "fn reindexed(x: Int) -> Int { helper(x) }\nfn main() -> Int { reindexed(2) }\n//"
          (half + 1))
  for mode in #["--mode=fast", "--mode=official"] do
    let output ← (← s.cli).args #["check", "main.vast", "--lib", "lib.vast", mode]
        |>.args TARGET
        |>.output
    let stderr ← expectCode output "E_VERIFY"
    expect! stderr.contains "outside the certified source fragment" &&
          stderr.contains s!"scans at most {SCANNED_BYTES} bytes of texts",
      stderr
    expect! output.stdout.isEmpty

/-- A program with exact declarations or realizations has a request, and the
package walk scans every text with it. A package whose texts exceed the scan
budget together fails before any proof, though its library holds no
trigger. (The frontend admits a request only in a package.) -/
@[test] def source_requests_beyond_the_scan_budget_fail_closed_before_any_proof : IO Unit := do
  let s ← Scratch.empty "verification mode requests"
  let entry := s!"mod quiet;\n{(← read "llvm/fixtures/SingleIdentity.vast")}"
  s.writePackage "app" entry ""
  discard <| s.write "app/quiet.vast"
      (padded "// quiet\n//" (SCANNED_BYTES + 1 - entry.utf8ByteSize))
  for mode in #["--mode=fast", "--mode=official"] do
    let output ← (← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml", mode]
        |>.args TARGET
        |>.output
    let stderr ← expectCode output "E_VERIFY"
    expect! stderr.contains "outside the certified source fragment" &&
          stderr.contains s!"scans at most {SCANNED_BYTES} bytes of texts",
      s!"{mode}: {stderr}"
    expect! output.stdout.isEmpty

/-- `program`, a decoder trigger and comment lines, exactly `size` bytes in
all. A function follows each 22 comment lines, about 1 KiB, because the
scan reads a run of comments with the token after it as one step. The
proof of a program's operator names grows with its functions (#1061), so
the text keeps them few and the scan dominates. -/
def scanText (program : String) (size : Nat) : String := Id.run do
  let mut text := s!"{program}// indexed\n"
  for index in [0:999999] do
    let unit :=
        s!"{"// a line of comment text in a scanned file\n".times
            22}fn f{index}(x: Int) -> Int \{ x }\n"
    if text.utf8ByteSize + unit.utf8ByteSize + 2 > size then
      break
    text := text ++ unit
  text := text ++ "//"
  return padded text size

/-- Needs the pinned Lean toolchain and the built proof oracle; the compiler
proof job of CI runs it. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def both_modes_prove_the_same_obligations_and_name_their_checker : IO Unit := do
  let s ← Scratch.empty "verification mode replay"
  discard <| s.write "main.vast" (← read "llvm/fixtures/BoxedProgram.vast")
  let receipt := fun mode => do
    let output ← (← s.cli).args #["check", "main.vast", mode] |>.args TARGET |>.output
    success output
    parseBytes output.stdout
  let fast ← receipt "--mode=fast"
  let official ← receipt "--mode=official"
  -- A repeated check of the same program reruns every proof phase: no cache
  -- hit or digest equality skips a per-build obligation.
  let again ← receipt "--mode=fast"
  let phases := fun (receipt : Json) => do
    (← receipt["phases"].items).mapM (fun (phase : Json) => do
          expect! phase["status"] == "passed", s!"{phase.compress}"
          phase["phase"].text)
  expect! (← phases fast).any (fun phase => phase == "nanoda")
  expect! (← phases fast) == (← phases again)
  -- Both receipts name the versioned Fast coverage ledger they used.
  let ledger ← sha256 (← IO.FS.readBinFile "config/fast-coverage.json")
  let coverage := json% {"version": 1, "sha256": $(ledger)}
  for (receipt, mode, verifier, officialKernel) in #[
    (fast, "fast", "nanoda 0.4.19", false),
    (official, "official", "Lean 4.35.0 leanchecker", true)] do
    expect! receipt["status"] == "passed", s!"{receipt.compress}"
    expect! receipt["mode"] == mode
    expect! receipt["verifier"] == verifier
    expect! receipt["official_kernel_checked"] == officialKernel
    expect! receipt["official_replay"] == officialKernel
    expect! receipt["public_source_program_checked"] == true
    expect! receipt["fast_coverage"] == coverage
    expect! receipt["integer_result"] == "-226854911280625642308916404954512140972"
  -- The two modes seal the same certificate for the same module, revision
  -- and physical input; only the checker that replays it differs.
  for field in #[
    "llvm_sha256",
    "revision_sha256",
    "certificate",
    "bytes",
    "functions",
    "exported_declarations",
    "physical_inputs"] do
    expect! !fast[field].isNull, field
    expect! fast[field] == official[field], field
    expect! fast[field] == again[field], field

/-- Needs the pinned Lean toolchain and the built proof oracle; the compiler
proof job of CI runs it. The capture process also traces the package
manifests up to 1 MiB in all, and a larger manifest has a trace process of
its own (#1029). The app depends on a package that it never calls and
whose root module is one comment; its proof once failed in Lean, with and
without the large manifest (#1032). -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def package_manifests_are_traced_with_the_capture_or_alone : IO Unit := do
  let s ← Scratch.empty "verification manifest traces"
  s.writePackage "app" (← read "llvm/fixtures/BoxedProgram.vast") "dep = { path = \"../dep\" }"
  s.writePackage "dep" "// A dependency.\n" ""
  let receipt := fun () => do
    let output ← (← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml", "--mode=fast"]
        |>.args TARGET
        |>.output
    success output
    let receipt ← parseBytes output.stdout
    expect! receipt["status"] == "passed", s!"{receipt.compress}"
    expect! receipt["public_source_program_checked"] == true
    let phases :=
        (← (← receipt["phases"].items).mapM (fun phase => phase["phase"].text)).filter
            (fun phase => phase == "capture" || phase.startsWith "sourcetrace")
    return (receipt, phases)
  let (small, phases) ← receipt ()
  expect! phases == #["capture"]
  -- One byte over the budget, with a one-line comment before the package
  -- table: the manifest is traced alone, and the proof still covers it.
  let manifest := s.path / "app/Vastitas.toml"
  let text ← read manifest
  let pad := 1 <<<
                      20 + 1 - text.utf8ByteSize - "# \n".utf8ByteSize
  let comment := s!"# {"é".times (pad / 2)}{"x".times (pad % 2)}\n"
  write manifest (comment ++ text)
  expect! (← FilePath.metadata manifest).byteSize.toNat == 1 <<< 20 + 1
  let (large, phases) ← receipt ()
  expect! phases == #["capture", "sourcetrace1"]
  expect! small["llvm_sha256"] == large["llvm_sha256"]
  expect! small["certificate"] != large["certificate"]

/-- Writes a package `app` that depends on `dep` under `dir`, as
`source-dependency` in `tests/fixtures/verification` does. -/
def writeDependency (s : Scratch) (dir : String) : IO Unit := do
  discard <| s.write s!"{dir}/Vastitas.toml"
      "[package]\nedition=\"2026\"\nname=\"app\"\nversion=\"0.1.0\"\nroot=\"main.vast\"\n[dependencies]\ndep={path=\"dep\"}\n"
  discard <| s.write s!"{dir}/main.vast" "pub fn main() -> Int { dep::units::helper(21) }\n"
  discard <| s.write s!"{dir}/dep/Vastitas.toml"
      "[package]\nedition=\"2026\"\nname=\"dep\"\nversion=\"0.1.0\"\nroot=\"main.vast\"\n"
  discard <| s.write s!"{dir}/dep/main.vast" "pub mod units;\n"
  discard <| s.write s!"{dir}/dep/units.vast" "pub fn helper(x: Int) -> Int { x + x }\n"

/-- The request names each file of a package by the package's name and
version and the file's path in the package (#1046), so the same packages
in two directories give the same proof input, byte for byte. -/
@[test] def packages_at_two_locations_give_one_proof_input : IO Unit := do
  let s ← Scratch.empty "verification package location"
  let near := "near"
  let far := "a much longer directory/with spaces and é/near"
  writeDependency s near
  writeDependency s far
  let input := fun (dir : String) => do
    let output ← (← s.cli).args #["check", "--manifest-path", s!"{dir}/Vastitas.toml"]
        |>.arg "--llvm-proof-input"
        |>.args TARGET
        |>.output
    success output
    return output.stdout
  let first ← input near
  expect! first == (← input far)
  let text ← utf8 first
  expect! text.contains r#""root":"app@0.1.0/Vastitas.toml""#, text
  expect! text.contains r#""target":"dep@0.1.0/Vastitas.toml""#, text
  expect! !text.contains s.path.toString, text

/-- Needs the pinned Lean toolchain and the built proof oracle; the compiler
proof job of CI runs it. The same packages in two directories seal one
certificate with the same revision and declarations (#1046). -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def packages_at_two_locations_seal_one_certificate : IO Unit := do
  let s ← Scratch.empty "verification package certificate"
  let near := "near"
  let far := "a much longer directory/with spaces and é/near"
  writeDependency s near
  writeDependency s far
  let receipt := fun (dir : String) => do
    let output ← (← s.cli).args #["check", "--manifest-path", s!"{dir}/Vastitas.toml"]
        |>.arg "--mode=fast"
        |>.args TARGET
        |>.output
    success output
    let receipt ← parseBytes output.stdout
    expect! receipt["status"] == "passed", s!"{receipt.compress}"
    expect! receipt["public_source_program_checked"] == true
    expect! receipt["integer_result"] == "42"
    return receipt
  let (first, second) := ((← receipt near), (← receipt far))
  for field in #[
    "llvm_sha256",
    "revision_sha256",
    "certificate",
    "exported_declarations",
    "physical_inputs"] do
    expect! !first[field].isNull, field
    expect! first[field] == second[field], field

/-- Needs the pinned Lean toolchain and the built proof oracle; the compiler
proof job of CI runs it. The kernel scans the entry and the library, whose
texts contain decoder triggers, in both modes. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def both_modes_scan_texts_with_triggers_in_the_kernel : IO Unit := do
  let s ← Scratch.empty "verification mode scan"
  discard <| s.write "lib.vast" "// a resource library\nfn helper(x: Int) -> Int { x + 1 }\n"
  discard <| s.write "main.vast" "// indexed entry\nfn main() -> Int { helper(41) }\n"
  let receipt := fun mode => do
    let output ← (← s.cli).args #["check", "main.vast", "--lib", "lib.vast", mode]
        |>.args TARGET
        |>.output
    success output
    let receipt ← parseBytes output.stdout
    expect! receipt["status"] == "passed", s!"{receipt.compress}"
    expect! receipt["public_source_program_checked"] == true
    expect! receipt["integer_result"] == "42"
    return receipt
  let fast ← receipt "--mode=fast"
  let official ← receipt "--mode=official"
  for field in #["llvm_sha256", "revision_sha256", "certificate"] do
    expect! fast[field] == official[field], field

/-- Needs the pinned Lean toolchain and the built proof oracle; CI runs it on
Linux for every pull request and on macOS every week (#1038). The kernel
checks the scan of a text with a decoder trigger in segments, so both modes
prove texts of increasing size up to the scan budget and seal one
certificate. A comment longer than a segment is one scan step, so both
modes reject it. A file whose only function is `main` is outside the boxed
fragment, so the rejected text has a helper. Each mode's workers are
printed for the CI log. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def scanned_texts_prove_in_segments_up_to_the_scan_budget : IO Unit := do
  let s ← Scratch.empty "verification mode scan budget"
  for size in #[SCANNED_BYTES / 4, SCANNED_BYTES / 2, SCANNED_BYTES] do
    let name := s!"scan{size}.vast"
    discard <| s.write name (scanText "fn main() -> Int { 0 }\n" size)
    let receipt := fun mode => do
      let started ← IO.monoMsNow
      let output ← (← s.cli).args #["check", name, mode] |>.args TARGET |>.output
      let seconds := ((← IO.monoMsNow) - started).toFloat / 1000
      success output
      let receipt ← parseBytes output.stdout
      expect! receipt["status"] == "passed", s!"{receipt.compress}"
      expect! receipt["public_source_program_checked"] == true
      expect! receipt["integer_result"] == "0"
      printWorkers s!"{name} {mode}" seconds receipt
      return receipt
    let fast ← receipt "--mode=fast"
    let official ← receipt "--mode=official"
    for field in #["llvm_sha256", "revision_sha256", "certificate"] do
      expect! fast[field] == official[field], s!"{name} {field}"
  discard <| s.write "step.vast"
      s!"// indexed\n//{"x".times
          SCAN_SEGMENT_BYTES}\nfn keep(x: Int) -> Int \{ x }\nfn main() -> Int \{ keep(0) }\n"
  for mode in #["--mode=fast", "--mode=official"] do
    let output ← (← s.cli).args #["check", "step.vast", mode] |>.args TARGET |>.output
    let stderr ← expectCode output "E_VERIFY"
    expect! stderr.contains s!"scans at most {SCAN_SEGMENT_BYTES} bytes in one segment", stderr
    expect! output.stdout.isEmpty

/-- A tree of consecutive functions. Internal nodes compose calls to both
children. Return the expected result of passing 1 to the root. -/
private def callTree (first functions : Nat) : String × Nat := Id.run do
  let mut source := ""
  let mut sum := 1
  for i in [0:functions] do
    let left := 2 * i + 1
    let right := left + 1
    let body ←
      if right < functions then
        pure s!"f{first + left}(f{first + right}(x))"
      else if left < functions then
        pure s!"f{first + left}(x)"
      else do
        sum := sum + first + i
        pure s!"x + {first + i}"
    source := source ++ s!"fn f{first + i}(x: Int) -> Int \{ {body} }\n"
  return (source, sum)

/-- The run visits every node in this tree. -/
def oneLineFunctions (functions : Nat) : String :=
  let (source, sum) := callTree 0 functions
  source ++ s!"fn main() -> Int \{ f0(1) - {sum} }\n"

/-- Increase the size of the module separately from the length of one
execution. Both trees must be in the module. A wrong sum selects the
second tree, whose result is strictly positive. -/
private def twoTrees (functions : Nat) : String :=
  let half := functions / 2
  let (left, sum) := callTree 0 half
  let (right, _) := callTree half (functions - half)
  left ++ right ++ s!"fn main() -> Int \{ if f0(1) == {sum} \{ 0 } else \{ f{half}(1) } }\n"

/-- Each function has `bindings` consecutive additions. The entry passes
the result of each call to the next and subtracts the expected sum. -/
def letBindings (functions : Nat) (bindings : Nat) : String := Id.run do
  let mut body := ""
  let mut sum := 0
  for i in [0:bindings] do
    body := body ++ s!"let a{i + 1} = a{i} + {i % 10}; "
    sum := sum + i % 10
  let mut source := ""
  let mut calls := "1"
  for i in [0:functions] do
    source := source ++ s!"fn f{i}(a0: Int) -> Int \{ {body}a{bindings} }\n"
    calls := s!"f{i}({calls})"
  source := source ++ s!"fn main() -> Int \{ {calls} - {1 + functions * sum} }\n"
  return source

def checkFlatCapacity (programs : Array (String × String × Nat)) (officialSeconds : Float)
    : IO Unit := do
  let WORKER_BYTES := 6 <<< 30
  let s ← Scratch.empty "verification mode code size"
  for (name, source, functions) in programs do
    expect! !source.contains "resource" && !source.contains "indexed"
    discard <| s.write name source
    let receipt := fun mode => do
      let started ← IO.monoMsNow
      let output ← (← s.cli).args #["check", name, mode] |>.args TARGET |>.output
      let seconds := ((← IO.monoMsNow) - started).toFloat / 1000
      success output
      let receipt ← parseBytes output.stdout
      expect! receipt["status"] == "passed", s!"{receipt.compress}"
      expect! receipt["public_source_program_checked"] == true
      expect! receipt["integer_result"] == "0"
      expect! receipt["functions"] == functions, name
      expect! receipt["official_kernel_checked"] == (mode == "--mode=official")
      if mode == "--mode=fast" then
        expect! (← receipt["exported_declarations"].nat) > 0
        expect! receipt["checked_declarations"] == receipt["exported_declarations"]
      printWorkers s!"{name} {mode}" seconds receipt
      for phase in ← receipt["phases"].items do
        let label := s!"{name} {mode} {phase["phase"].compress}"
        let wall ← phase["wall_seconds"].number
        let rss ← phase["peak_rss_bytes"].nat
        let limit := if phase["phase"] == "official_export" then officialSeconds else 120.0
        expect! wall <= limit, s!"{label}: {wall} s exceeds {limit} s"
        expect! rss <= WORKER_BYTES, s!"{label}: {rss} bytes exceeds 6 GiB"
      return receipt
    let fast ← receipt "--mode=fast"
    let official ← receipt "--mode=official"
    for field in #["llvm_sha256", "revision_sha256", "certificate"] do
      expect! !fast[field].isNull, s!"{name}: missing {field}"
      expect! fast[field] == official[field], s!"{name} {field}"

/-- Needs the pinned Lean toolchain and the built proof oracle; the Linux
compiler proof job of CI runs it (#1061, #1068). The number of functions
and the statement count of one function grow separately. The 192-binding
case used to exceed the operator simplifier's budget, and the 256-binding
case the memory of a whole-function printer. The reference capacity test
below uses the same assertions for larger modules (#1069). -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 5400]
def flat_programs_prove_within_the_worker_limits_as_code_grows : IO Unit := do
  let mut programs := #[]
  for functions in #[64, 128, 256] do
    programs :=
        programs.push (s!"functions{functions}.vast", oneLineFunctions functions, functions + 1)
  for bindings in #[32, 64, 128, 192, 256] do
    programs := programs.push (s!"bindings{bindings}.vast", letBindings 1 bindings, 2)
  checkFlatCapacity programs 240.0

/-- Reference-host measurements, kept separate from the portable runner
sizes. The whole sealed export must fit the same time and space budget. -/
@[test ignore "needs the pinned proof tools and a reference capacity run" limit 5400]
def flat_programs_prove_beyond_the_original_module_capacity : IO Unit := do
  let straight := oneLineFunctions 520
  let branched := twoTrees 780
  let repeated := letBindings 22 48
  expect! straight.utf8ByteSize == 19572
  expect! branched.utf8ByteSize == 29472
  expect! repeated.utf8ByteSize == 20448
  let programs := #[
    ("functions520.vast", straight, 521),
    ("functions780.vast", branched, 781),
    ("long22.vast", repeated, 23)]
  -- The reference measurements target 120 s even for the replay that has
  -- a longer CLI kill limit (#1073).
  checkFlatCapacity programs 120.0

/-- Count physical inputs independently of the proof receipt. Every manifest
and module in the scratch copy is an input, even when the decoder skips its
text. A request makes the decoder scan all source texts. -/
private def stdlibScan (directory : FilePath) (allSources : Bool) : IO (Nat × Nat) := do
  let mut files := 0
  let mut bytes := 0
  for path in ← directory.walkDir do
    if path.fileName == some "Vastitas.toml" then
      files := files + 1
    else if path.extension == some "vast" then
      files := files + 1
      let text ← read path
      if allSources || text.contains "resource" || text.contains "indexed" then
        bytes := bytes + text.utf8ByteSize
  return (files, bytes)

/-- Needs the pinned Lean toolchain and the built proof oracle; CI runs it on
Linux for every pull request and on macOS every week (#1039). The kernel
scans the standard library modules with a decoder trigger (#282).
The entry also has a trigger. Its comments fill the scan budget exactly
(#1038). Both modes reject a byte more before any proof (#1062) and must
seal the same certificate. The CLI rejects the program when a proof worker
exceeds its 120-second limit. The CI log lists each mode's workers. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def std_dependent_packages_scan_texts_with_triggers_in_the_kernel : IO Unit := do
  let s ← Scratch.empty "verification mode stdlib"
  s.copyStdlib stdlibPackages #[]
  let (files, library) ← stdlibScan (s.path / "stdlib") (allSources := false)
  let program := "fn keep(x: Int) -> Int { x }\nfn twice(x: Int) -> Int { keep(x) + x }\n\
                   fn main() -> Int { twice(21) - 42 }\n"
  let manifest := "std = { path = \"../stdlib\" }"
  s.writePackage "app" (scanText program (SCANNED_BYTES - library + 1)) manifest
  for mode in #["--mode=fast", "--mode=official"] do
    let output ← (← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml", mode]
        |>.args TARGET
        |>.output
    let stderr ← expectCode output "E_VERIFY"
    expect! stderr.contains s!"scans at most {SCANNED_BYTES} bytes of texts", s!"{mode}: {stderr}"
    expect! output.stdout.isEmpty, s!"{mode}: unexpected proof receipt"
  s.writePackage "app" (scanText program (SCANNED_BYTES - library)) manifest
  let receipt := fun mode => do
    let started ← IO.monoMsNow
    let output ← (← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml", mode]
        |>.args TARGET
        |>.output
    let seconds := ((← IO.monoMsNow) - started).toFloat / 1000
    success output
    let receipt ← parseBytes output.stdout
    expect! receipt["status"] == "passed", s!"{receipt.compress}"
    expect! receipt["public_source_program_checked"] == true
    expect! receipt["integer_result"] == "0"
    expect! receipt["physical_inputs"] == toJson (files + 2) -- app/Vastitas.toml and app/main.vast
    printWorkers mode seconds receipt
    return receipt
  let fast ← receipt "--mode=fast"
  let official ← receipt "--mode=official"
  for field in #["llvm_sha256", "revision_sha256", "certificate", "exported_declarations"] do
    expect! fast[field] == official[field], field

/-- The four identity realizations of the numerical row, with the standard
library. Each has a request of exact declarations or realizations, so the
kernel scans every text of the package walk with it, and both modes replay
the same certificate. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 5400]
def numerical_identity_programs_prove_their_modules_in_both_modes : IO Unit := do
  let s ← Scratch.empty "verification mode numerical"
  s.copyStdlib stdlibPackages #[]
  let root ← root
  for (package, source) in #[
    ("real64", "examples/packages/float-identity/src/main.vast"),
    ("complex64", "examples/packages/float-complex-identity/src/main.vast"),
    ("real32", "llvm/fixtures/float32-identity/main.vast"),
    ("complex32", "llvm/fixtures/float32-complex-identity/main.vast")] do
    s.writePackage package (← read (root / source)) "std = { path = \"../stdlib\" }"
    let manifest := s!"{package}/Vastitas.toml"
    let receipt := fun mode => do
      let started ← IO.monoMsNow
      let output ← (← s.cli).args #["check", "--manifest-path", manifest, mode]
          |>.args TARGET
          |>.output
      let seconds := ((← IO.monoMsNow) - started).toFloat / 1000
      success output
      let receipt ← parseBytes output.stdout
      expect! receipt["status"] == "passed", s!"{receipt.compress}"
      expect! receipt["endpoint"] == "execution model and complete LLVM bytes"
      expect! receipt["public_source_program_checked"] == true
      expect! receipt["integer_result"] == "0"
      printWorkers s!"{package} {mode}" seconds receipt
      return receipt
    let fast ← receipt "--mode=fast"
    let official ← receipt "--mode=official"
    expect! official["official_replay"] == true
    for field in #[
      "llvm_sha256",
      "revision_sha256",
      "certificate",
      "bytes",
      "exported_declarations",
      "physical_inputs"] do
      expect! !fast[field].isNull, field
      expect! fast[field] == official[field], field

/-- `program`, then exact declarations after runs of comment lines, exactly
`size` bytes in all. Each declaration joins the program's request. One
follows each 22 comment lines, about 1 KiB, because the scan reads a run of
comments with the token after it as one step. -/
def requestText (program : String) (size : Nat) : String := Id.run do
  let mut text := program
  for index in [0:999999] do
    let unit :=
        s!"{"// a line of comment text in a scanned file\n".times
            22}indexed carrier Pad{index} = cauchy_qq;\n"
    if text.utf8ByteSize + unit.utf8ByteSize + 2 > size then
      break
    text := text ++ unit
  text := text ++ "//"
  return padded text size

/-- A request makes the kernel scan every text of the package walk, so the
standard library and the entry share the scan budget. The complex binary64
identity, padded with exact declarations to fill the budget, proves in both
modes; one byte more fails before any proof. -/
@[test ignore "needs the pinned Lean toolchain and the built proof oracle" limit 1800]
def source_requests_prove_up_to_the_scan_budget : IO Unit := do
  let s ← Scratch.empty "verification mode request budget"
  s.copyStdlib stdlibPackages #[]
  let (files, library) ← stdlibScan (s.path / "stdlib") (allSources := true)
  let identity ← read ((← root) / "examples/packages/float-complex-identity/src/main.vast")
  let manifest := "std = { path = \"../stdlib\" }"
  s.writePackage "app" (requestText identity (SCANNED_BYTES - library + 1)) manifest
  for mode in #["--mode=fast", "--mode=official"] do
    let output ← (← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml", mode]
        |>.args TARGET
        |>.output
    let stderr ← expectCode output "E_VERIFY"
    expect! stderr.contains s!"scans at most {SCANNED_BYTES} bytes of texts", s!"{mode}: {stderr}"
    expect! output.stdout.isEmpty, s!"{mode}: unexpected proof receipt"
  s.writePackage "app" (requestText identity (SCANNED_BYTES - library)) manifest
  let receipt := fun mode => do
    let started ← IO.monoMsNow
    let output ← (← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml", mode]
        |>.args TARGET
        |>.output
    let seconds := ((← IO.monoMsNow) - started).toFloat / 1000
    success output
    let receipt ← parseBytes output.stdout
    expect! receipt["status"] == "passed", s!"{receipt.compress}"
    expect! receipt["public_source_program_checked"] == true
    expect! receipt["integer_result"] == "0"
    expect! receipt["physical_inputs"] == toJson (files + 2) -- app/Vastitas.toml and app/main.vast
    printWorkers mode seconds receipt
    return receipt
  let fast ← receipt "--mode=fast"
  let official ← receipt "--mode=official"
  for field in #[
    "llvm_sha256",
    "revision_sha256",
    "certificate",
    "exported_declarations",
    "physical_inputs"] do
    expect! fast[field] == official[field], field

/-- The certificate binds the files as they are when the proof begins. A
kernel that changes one after its check stands for any other writer. -/
@[test] def a_source_that_changes_after_the_check_gets_no_certificate : IO Unit := do
  for package in #[false, true] do
    let s ← Scratch.empty "verification source change"
    let text := "fn main() -> Int { 2 + 3 }"
    discard <| s.write "main.vast" text
    discard <| s.write "Vastitas.toml"
        "[package]\nedition = \"2026\"\nname = 'app'\nversion = '0.1.0'\nroot = 'main.vast'\n"
    let kernel := s.path / "kernel"
    executable kernel
        s!"#!/bin/sh\n\"{(← kernelPath)}\" \"$@\"\nstatus=$?\nprintf '%s' \"$NEXT\" > main.vast\nexit $status\n"
    for (next, reason) in #[
      ("fn main() -> Int { 3 + 2 }", "source bytes changed"),
      ("fn main() -> Int { 2 + 3 } ", "source bytes changed"),
      ("fn main() -> Int {", "E_PARSE")] do
      discard <| s.write "main.vast" text
      let mut command ← s.cli
      command := command.arg "check"
      if package then
        command := command.args #["--manifest-path", "Vastitas.toml"]
      else
        command := command.arg "main.vast"
      let output ← command.arg "--mode=fast"
          |>.args TARGET
          |>.env "VASTITAS_KERNEL" kernel
          |>.env "NEXT" next
          |>.output
      let stderr ← expectCode output "E_VERIFY"
      expect! stderr.contains reason, stderr

/-- The same for the files that select the modules of a package. -/
@[test] def a_package_that_changes_after_the_check_gets_no_certificate : IO Unit := do
  for (change, reason) in #[
    ("echo '# comment' >> app/Vastitas.toml", "source bytes changed"),
    ("sed 's#\\.\\./dep#../other#' app/Vastitas.toml > new && mv new app/Vastitas.toml",
     "source bytes changed"),
    ("mv other/main.vast dep/main.vast", "source bytes changed"),
    ("mkdir app/inner && cp app/inner.vast app/inner/mod.vast", "ambiguous module"),
    ("rm app/inner.vast", "E_INPUT")] do
    let s ← Scratch.empty "verification package change"
    s.writePackage "app" "mod inner;\nuse dep::two;\nfn main() -> Int { two() + 3 }"
        "dep = { path = '../dep' }"
    discard <| s.write "app/inner.vast" "pub fn unused() -> Int { 1 }"
    s.writePackage "dep" "pub fn two() -> Int { 2 }" ""
    s.writePackage "other" "pub fn two() -> Int { 1 + 1 }" ""
    discard <| s.write "other/Vastitas.toml" (← read (s.path / "dep/Vastitas.toml"))
    let kernel := s.path / "kernel"
    executable kernel
        s!"#!/bin/sh\n\"{(← kernelPath)}\" \"$@\"\nstatus=$?\n\{ {change}; } >&2\nexit $status\n"
    let output ← (← s.command "check" "app/Vastitas.toml").arg "--mode=fast"
        |>.args TARGET
        |>.env "VASTITAS_KERNEL" kernel
        |>.output
    let stderr ← expectCode output "E_VERIFY"
    expect! stderr.contains reason, s!"{change}: {stderr}"

/-- A signal while the files are read again is no failed verification. -/
@[test] def an_interrupted_second_read_is_no_rejection : IO Unit := do
  let s ← Scratch.empty "verification interrupt"
  let main := "fn main() -> Int { 2 + 3 }"
  s.writePackage "small" main ""
  let request ← capturedBytes (← s.command "check" "small/Vastitas.toml")
  let proofInput := (Command.new (← kernelPath)).args
    #["llvm-proof-input", ← TARGET[1]?.must, ← TARGET[3]?.must]
  let response := (← (proofInput.stdin request).output).stdout
  IO.FS.writeBinFile (s.path / "response") response
  -- The answer for the small package makes the frontend's second run the
  -- longest stage. A signal in another stage has the same report.
  let functions :=
      String.join ((Array.range 20000).map
          (fun i => s!"fn f{i}(x: Int) -> Int \{ let y = x + {i}; y * 2 + x }\n")).toList
  s.writePackage "app" s!"{main}\n{functions}" ""
  let kernel := s.path / "kernel"
  executable kernel "#!/bin/sh\ncat > /dev/null\ncat response\n: > answered\n"
  let command := ((← s.command "check" "app/Vastitas.toml").arg "--mode=fast").args TARGET
  let child ← (command.env "VASTITAS_KERNEL" kernel |>.env "VASTITAS_ORACLE_ROOT" (s.path / "absent")).start
  expect! ← eventually 60000 do
    expect! !(← child.ended)
    (s.path / "answered").pathExists
  IO.sleep 100
  sendSignal child.pid "INT"
  let output ← child.finish 60000 "the interrupted check did not end"
  expect! output.code == some 130
  let stderr ← utf8 output.stderr
  expect! stderr == "E_INTERRUPTED: compilation interrupted\n"

end Vastitas.Test.VerificationModes
