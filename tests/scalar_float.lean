import tests.common

/-! Real and complex scalars at the public commands (ADR 0003). Results
against the IEEE 754 arithmetic of the host, the instructions of the module
and of the executable, rejected programs and changed requests. The Lean
regression `VastitasPublicTest.ScalarFloatRegression` changes the Core and
the LLVM text. -/
namespace Vastitas.Test.ScalarFloat

open Lean (Json toJson)
open System (FilePath)

def MANIFEST : String := "app/Vastitas.toml"

def project (source : String) : IO Scratch := do
  let s ← Scratch.empty "scalar float"
  s.copySources ((← root) / "monad") "monad" #[]
  s.copyStdlib #["src/category"] #[]
  s.writePackage "app" source r#"monad = { path = "../monad" }"#
  return s

/-- The bit patterns whose pairs the differential test takes: zeros, ones,
neighbours of a tie, subnormal and extreme values, and a fixed pseudorandom
sequence over all exponents. -/
def samples (width fraction : UInt64) : Array UInt64 := Id.run do
  let sign := 1 <<< (width - 1)
  let one := (1 <<< (width - fraction - 2) - 1) <<< fraction
  let infinity := (1 <<< (width - fraction - 1) - 1) <<< fraction
  let mut bits : Array UInt64 := #[0, 1, 1 <<< fraction - 1, 1 <<< fraction, one, one + 1, one - 1,
    one + 1 <<< (fraction - 1), infinity - 1]
  let mut state : UInt64 := 0x9e3779b97f4a7c15
  while bits.size < 24 do
    state := state ^^^ state <<< 13
    state := state ^^^ state >>> 7
    state := state ^^^ state <<< 17
    let magnitude := state >>> (65 - width)
    if magnitude < infinity then bits := bits.push magnitude
  return bits ++ bits.map (· ||| sign)

/-- The shortest decimal that rounds to the magnitude of a finite value, with
an exponent. It is the first one that lies between the midpoints to the two
neighbours of the value, from the largest power of ten down. -/
def decimal (width fraction magnitude : Nat) : String := Id.run do
  if magnitude == 0 then return "0e0"
  let (exponent, rest) := (magnitude >>> fraction, magnitude % 2 ^ fraction)
  let mantissa := if exponent == 0 then rest else rest + 2 ^ fraction
  -- The value is `4 * mantissa` units of `2 ^ power`.
  let power : Int := max exponent 1 - (2 ^ (width - fraction - 2) - 1) - fraction - 2
  let below := if rest == 0 && exponent > 1 then 1 else 2
  let even := mantissa % 2 == 0
  for step in [0:700] do
    let ten : Int := 310 - step
    -- One unit is `unit / scale` units of `10 ^ ten`.
    let unit := 2 ^ power.toNat * 10 ^ (-ten).toNat
    let scale := 2 ^ (-power).toNat * 10 ^ ten.toNat
    let value := 4 * mantissa * unit
    let digits := (2 * value + scale) / (2 * scale)
    let (low, high) := (value - below * unit, value + 2 * unit)
    let inside := if even then low ≤ digits * scale ∧ digits * scale ≤ high
      else low < digits * scale ∧ digits * scale < high
    if digits > 0 ∧ inside then
      let text := toString digits
      let point := if text.length == 1 then "" else "."
      return s!"{text.take 1}{point}{text.drop 1}e{ten + (text.length - 1 : Nat)}"
  return "no decimal"

/-- One width, with the arithmetic of the host on its bit patterns. -/
structure Binary where
  name : String
  width : Nat
  fraction : Nat
  /-- The sum, the difference, the product, the quotient and the bits of the
  six comparisons. The product stands for a quotient by zero. -/
  compute : UInt64 → UInt64 → Array UInt64 × Nat

def compute [Add α] [Sub α] [Mul α] [Div α] [BEq α] [LT α] [LE α] [DecidableLT α] [DecidableLE α]
    (zero : α) (bits : α → UInt64) (a b : α) : Array UInt64 × Nat :=
  let quotient := if b == zero then a * b else a / b
  let order := #[a == b, a != b, decide (a < b), decide (a ≤ b), decide (b < a), decide (b ≤ a)]
  (#[a + b, a - b, a * b, quotient].map bits, (order.mapIdx fun k holds => holds.toNat <<< k).sum)

def binary64 : Binary :=
  { name := "F64<RR>", width := 64, fraction := 52,
    compute := fun a b => compute 0 Float.toBits (.ofBits a) (.ofBits b) }

def binary32 : Binary :=
  { name := "F32<RR>", width := 32, fraction := 23,
    compute := fun a b => compute 0 (·.toBits.toUInt64) (Float32.ofBits a.toUInt32) (.ofBits b.toUInt32) }

/-- The checks of one width. The host computes each expected value. Each value
meets the ones at the distances `steps`: two halves stay within the limit
on the size of one module. -/
def agreesWithTheHost (type : Binary) (steps : Array Nat) : IO Unit := do
  let sign := 2 ^ (type.width - 1)
  let infinity := (2 ^ (type.width - type.fraction - 1) - 1) * 2 ^ type.fraction
  let literal := fun (x : UInt64) =>
    let text := decimal type.width type.fraction (x.toNat % sign)
    if x.toNat ≥ sign then s!"(-{text})" else text
  let same := fun (call : String) (x : UInt64) =>
    let magnitude := x.toNat % sign
    if magnitude > infinity then s!"nan({call})"
    else if magnitude < infinity then s!"{call} == {literal x}"
    else if x.toNat < sign then s!"{call} == huge()" else s!"{call} == -huge()"
  let values := samples (.ofNat type.width) (.ofNat type.fraction)
  let mut checks := #[]
  for (i, a) in values.enumerated do
    for step in steps do
      let b ← values[(i + step) % values.size]?.must
      let operands := s!"({literal a}, {literal b})"
      let (results, order) := type.compute a b
      for (name, result) in #["sum", "difference", "product", "quotient"].zip results do
        checks := checks.push (same s!"{name}{operands}" result)
      checks := checks.push s!"order{operands} == {order}"
  let mut source := "use monad::float;\n"
  for (name, op) in #[("sum", "+"), ("difference", "-"), ("product", "*"), ("quotient", "/")] do
    source := source ++ s!"fn {name}(a: T, b: T) -> T \{ float NativeFast \{ a {op} b } }\n"
  source := source ++ "fn huge() -> T { float NativeFast { let x: T = 1e38; let y = x * x; y * y * y * y * y } }
fn nan(x: T) -> Bool { float NativeFast { x != x && !(x == x) && !(x <= x) } }
fn bit(holds: Bool, weight: Int) -> Int { if holds { weight } else { 0 } }
fn order(a: T, b: T) -> Int {
    float NativeFast { bit(a == b, 1) + bit(a != b, 2) + bit(a < b, 4) + bit(a <= b, 8) + bit(a > b, 16) + bit(a >= b, 32) }
}\n"
  let groups := checks.chunks 40
  for (i, group) in groups.enumerated do
    source := source ++ s!"fn group{i}() -> Int \{ float NativeFast \{\n    let mut wrong = 0;\n"
    for check in group do
      source := source ++ s!"    if !({check}) \{ wrong = wrong + 1; }\n"
    source := source ++ "    wrong\n} }\n"
  source := source ++ "fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} {\n    let mut wrong = 0;\n"
  for i in [0:groups.size] do
    source := source ++ s!"    wrong = wrong + group{i}();\n"
  source := source ++ "    out.write_line_or_exit(wrong);\n    if wrong == 0 { 0 } else { 1 }\n}) }\n"
  for (hole, text) in #[("T)", s!"{type.name})"), ("T,", s!"{type.name},"), ("-> T ", s!"-> {type.name} "),
      ("x: T ", s!"x: {type.name} ")] do
    source := source.replace hole text
  expect! checks.size > 700, s!"{checks.size}"
  let output ← (← project source).buildAndRun MANIFEST
  expect! output == { exits 0 with stdout := "0\n" }

@[test] def binary64_operations_equal_the_host_on_every_sampled_pair : IO Unit := do
  agreesWithTheHost binary64 #[0, 1, 7]
  agreesWithTheHost binary64 #[19, 24, 31]

@[test] def binary32_operations_equal_the_host_on_every_sampled_pair : IO Unit := do
  agreesWithTheHost binary32 #[0, 1, 7]
  agreesWithTheHost binary32 #[19, 24, 31]

/-- Each function of the program in the executable, with its instructions. -/
def machineCode (program : FilePath) : IO (Array String) := do
  let text ← utf8 (← (Command.new "objdump").arg "-d" |>.arg program |>.output).stdout
  let mut functions : Array String := #[]
  let mut inside := false
  for line in text.textLines do
    if line.endsWith ">:" then
      inside := line.contains "vq_f"
      if inside then
        functions := functions.push ""
    else if inside then
      functions := functions.modify (functions.size - 1) (· ++ line ++ "\n")
  return functions

/-- `a * x + b` with a product whose exact value lies below the last place. A
fused operation would return that part. -/
@[test] def a_product_is_rounded_before_the_sum : IO Unit := do
  let s ← project "use monad::float;
fn wide(a: F64<RR>, x: F64<RR>, b: F64<RR>) -> F64<RR> { float NativeFast { a * x + b } }
fn narrow(a: F32<RR>, x: F32<RR>, b: F32<RR>) -> F32<RR> { float NativeFast { b - a * x } }
fn main() -> Int {
    float NativeFast {
        let a = 0x1.0000002p0;
        let b: F32<RR> = 0x1.0008p0;
        if wide(a, a, -0x1.0000004p0) == 0.0 && narrow(b, b, 0x1.001p0) == 0.0 { 0 } else { 1 }
    }
}"
  let a := Float.ofBits 0x3ff0000002000000
  expect! a * a - (1.0 + Float.scaleB 1.0 (-26)) == 0.0
  -- `a` is `(2^27 + 1) / 2^27`. Its exact square has the part that is lost.
  expect! (2 ^ 27 + 1) ^ 2 == 2 ^ 54 + 2 ^ 28 + 1
  let output ← (← s.command "build" MANIFEST).args #["-o", "program"] |>.output
  success output
  let program := s.path / "program"
  expect! (← ran (← (Command.new program).output)) == exits 0
  let functions ← machineCode program
  let count := fun (names : Array String) => Id.run do
    let mut found := 0
    for function in functions do
      found := found + (function.words.filter (fun word => names.contains word)).size
    return found
  -- One product, one sum or difference, in each of the two functions.
  expect! count #["fmul", "mulsd", "mulss", "vmulsd", "vmulss"] >= 2, s!"{repr functions}"
  let fused := #["fmadd", "fmsub", "fnmadd", "fnmsub", "fmla", "fmls"]
  for function in functions do
    expect! !fused.any (fun name => function.contains name), function

/-- The modeled module has the five instructions of the ADR and no flag,
intrinsic or attribute on them. -/
@[test] def the_module_holds_only_the_admitted_floating_instructions : IO Unit := do
  let manifest := (← root) / "examples/packages/float/Vastitas.toml"
  let output ← (← manifestCommand "check" manifest).args
          #["--llvm-preview", "--target-triple", "aarch64-apple-darwin"]
      |>.args #["--data-layout", "e-m:o-i64:64-n32:64-S128"]
      |>.output
  success output
  let text ← utf8 output.stdout
  let mut seen : Std.TreeSet String := {}
  for line in text.textLines.filter (fun l => l.contains "float" || l.contains "double") do
    let operation := (((line.splitOnce? " = ").map (fun (_, right) => right)).getD line).trimmed
    let words := operation.pieces ' '
    let name ← words[0]?.must
    let next := words[1]?.getD ""
    match name with
    | "fadd" | "fsub" | "fmul" | "fdiv" =>
      expect! next matches "float" | "double", line
      seen := seen.insert name
    | "fcmp" =>
      expect! next matches "oeq" | "une" | "olt" | "ole" | "ogt" | "oge", line
      expect! words[2]? matches some "float" | some "double", line
      seen := seen.insert name
    | "bitcast" | "select" | "phi" | "ret" | "define" => pure ()
    | "type" => expect! line == "%z32 = type { float, float }" || line == "%z64 = type { double, double }", line
    | "insertvalue" => expect! next == "%z32" || next == "%z64", line
    | "declare" | "call" =>
      expect! (name == "call" && operation.contains " @vq_f") ||
        #["f32_of_int","f64_of_int","floor_f32","floor_f64"].any (fun fn => operation.contains s!" @vastitas_{fn}_v1("), line
    | _ => throw <| IO.userError line
  expect! seen.size == 5, s!"{repr seen}"
  for opcode in #["insertvalue %z32", "extractvalue %z64", "scalar.f32_abs", "scalar.f64_complex",
      "call ptr @vastitas_floor_f32_v1", "call double @vastitas_f64_of_int_v1"] do
    expect! text.contains opcode, opcode
  for word in #[
    "fast",
    "contract",
    "llvm.",
    "denormal",
    "strictfp",
    "unsafe-fp-math",
    "fneg",
    "frem"] do
    expect! !text.contains word, word

@[test] def native_fast_belongs_to_the_resolved_float_module : IO Unit := do
  let body := "fn main() -> Int { float NativeFast { if 2.0 + 2.0 == 4.0 { 42 } else { 0 } } }"
  let s ← project ("use monad::float;\n" ++ body)
  expect! (← s.buildAndRun MANIFEST) == exits 42
  -- The defining module also selects its own marker in neg, add, sub, mul and div.
  success (← s.checkManifest "monad/Vastitas.toml")
  for header in #[
      "mod float { pub fn native_fast() -> Unit { () } }",
      "mod other { pub fn native_fast() -> Unit { () } } use other as float;"] do
    discard <| s.write "app/main.vast" (header ++ "\n" ++ body)
    for args in #[#[], #["--native"]] do
      let rejected ← (← s.command "check" MANIFEST).args args |>.output
      expect! (← expectCode rejected "E_TYPE").contains "monad::float::native_fast", rejected.err

@[test] def break_values_use_the_profile_at_the_jump : IO Unit := do
  for jump in #["break 1.0 == 1.0;", "let b = 1.0 == 1.0; break b;",
      "if true { break 1.0 == 1.0; } else { break false; }"] do
    let s ← project s!"use monad::float;
fn main() -> Int \{
    let ok: Bool = loop \{ float NativeFast \{ {jump} } };
    if ok \{ 42 } else \{ 0 }
}"
    expect! (← s.buildAndRun MANIFEST) == exits 42
  for body in #["let b = loop { break 1.0 == 1.0; };",
      "let b = loop { float NativeFast { break true; } }; let c = 1.0 == 1.0;"] do
    let s ← project s!"use monad::float; fn main() -> Int \{ {body} 0 }"
    discard <| expectCode (← s.checkManifest MANIFEST) "E_OPERATOR"

@[test] def statement_float_blocks_update_only_outer_mutable_bindings : IO Unit := do
  let s ← project "use monad::float;
fn main() -> StdIO<Int> {
  StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} {
    let mut y: F64<RR> = 1.0;
    for i in 0..60 {
      float NativeFast {
        y = y * 0.5;
        if y < 1e-3 { out.write_line_or_exit(i); break; }
      }
    }
    float NativeFast { y = y * 0.5; out.write_line_or_exit(y < 0.0005); }
    let small = float NativeFast { y < 0.0005 };
    if small { 42 } else { 0 }
  })
}"
  expect! (← s.buildAndRun MANIFEST) == { exits 42 with stdout := "9\ntrue\n" }
  for (body, code) in #[
      ("float NativeFast { 1.0 } 0", "E_TYPE"),
      ("float NativeFast { let u = 1.0; } let v = u; 0", "E_NAME"),
      ("float NativeFast { y = y * 0.5; } let x = y * y; 0", "E_OPERATOR")] do
    discard <| s.write "app/main.vast"
      s!"use monad::float; fn main() -> Int \{ let mut y = 1.0; {body} }"
    discard <| expectCode (← s.checkManifest MANIFEST) code

@[test] def explicit_conversions_round_once_and_floor_without_a_word_cutoff : IO Unit := do
  let huge := toString (2^1024 : Nat)
  let s ← project <| "use monad::float;
fn down(x: F64<RR>) -> Int { float NativeFast { floor_int(x) } }
fn up(n: Int) -> F64<RR> { float NativeFast { f64_of_int(n) } }
fn main() -> Int {
  float NativeFast {
    let infinity = up(" ++ huge ++ ");
    let nan = infinity - infinity;
    let beyond = -1267650600228229401496703205376;
    let zeroes = down(infinity) == 0 && down(-infinity) == 0 && down(nan) == 0 && down(-0.0) == 0;
    let ties = down(up(9007199254740993)) == 9007199254740992 && down(up(-9007199254740995)) == -9007199254740996;
    let narrow = floor_int(f32_of_int(16777217)) == 16777216 && floor_int(f32_of_int(-16777219)) == -16777220;
    if ties && narrow && zeroes && down(up(beyond)) == beyond && down(-1e-300) == -1 && down(-5.5) == -6 { 42 } else { 1 }
  }
}"
  success (← s.checkManifest MANIFEST)
  expect! (← s.buildAndRun MANIFEST) == exits 42

@[test] def complex_components_keep_width_sign_and_operation_order : IO Unit := do
  for width in #["32","64"] do
    let s ← project <| ("use monad::float;
fn product(a: Z, b: Z) -> Z { float NativeFast { a * b } }
fn quotient(a: Z, b: Z) -> Z { float NativeFast { a / b } }
fn main() -> StdIO<Int> {
  StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} {
    let a: Z = complex(3.0, 4.0);
    let b: Z = complex(0.0, 2.0);
    let zero: Z = complex(0.0, -0.0);
    out.write_line_or_exit(imag_part(zero));
    float NativeFast {
      let q = quotient(a, b);
      let p = product(a, b);
      let mut z = -a;
      for i in 0..2 { z = z + a; }
      let divisor = quotient(a, zero);
      let good = real_part(q) == 2.0 && imag_part(q) == -1.5 && real_part(p) == -8.0 && imag_part(p) == 6.0;
      if good && z == a && p != q && (p - p) == zero && divisor == zero { 42 } else { 1 }
    }
  })
}").replace "Z" ("F" ++ width ++ "<CC>")
    success (← s.checkManifest MANIFEST)
    let bits := if width == "32" then "0x80000000" else "0x8000000000000000"
    expect! (← s.buildAndRun MANIFEST) == {exits 42 with stdout := bits ++ "\n"}

/-- Compute each step on the host at the chosen precision. The intermediates
cross the interface as bits, so a product cannot fuse with a later sum. -/
private def components (t : Binary) (a b c d : UInt64) : Array UInt64 :=
  let op := fun (k : Nat) x y => (t.compute x y).1[k]!
  let add := op 0
  let sub := op 1
  let mul := op 2
  let div := op 3
  let mask := ((1 : UInt64) <<< (t.width - 1).toUInt64) - 1
  let one := (((1 : UInt64) <<< (t.width - t.fraction - 2).toUInt64) - 1) <<< t.fraction.toUInt64
  let scale := div one (add (c &&& mask) (d &&& mask))
  let (x, y, u, v) := (mul a scale, mul b scale, mul c scale, mul d scale)
  let inv := div one (add (mul u u) (mul v v))
  #[sub (mul a c) (mul b d), add (mul a d) (mul b c),
    mul (add (mul x u) (mul y v)) inv, mul (sub (mul y u) (mul x v)) inv]

/-- Compare all bits including the sign of zero. Only the NaN class is
specified for an arithmetic NaN. -/
private def componentBits (t : Binary) (line : String) (expected : UInt64) : Bool := Id.run do
  if !line.startsWith "0x" || line.length != 2 + t.width / 4 then return false
  let mut actual := 0
  for c in line.toList.drop 2 do
    let digit := "0123456789abcdef".toList.idxOf c
    if digit ≥ 16 then return false
    actual := actual * 16 + digit
  let sign := 2 ^ (t.width - 1)
  let inf := (2 ^ (t.width - t.fraction - 1) - 1) * 2 ^ t.fraction
  return actual == expected.toNat || (actual % sign > inf && expected.toNat % sign > inf)

@[test] def complex_products_and_quotients_follow_the_host_at_each_step : IO Unit := do
  for t in #[binary32, binary64] do
    let values := samples t.width.toUInt64 t.fraction.toUInt64
    let sign := 2 ^ (t.width - 1)
    let literals := values.map fun x =>
      let text := decimal t.width t.fraction (x.toNat % sign)
      if x.toNat ≥ sign then s!"(-{text})" else text
    let z := s!"F{t.width}<CC>"
    let functions := "use monad::float;\n" ++
      s!"fn product(a: {z}, b: {z}) -> {z} \{ float NativeFast \{ a * b } }\n" ++
      s!"fn quotient(a: {z}, b: {z}) -> {z} \{ float NativeFast \{ a / b } }\n"
    for fallible in #[false, true] do
      let mut source := functions ++ if fallible then
        "use monad::io::println;\nuse monad::error::exit_status;\n" ++
        "fn run(out: &mut StdOut) -> Result<Int, IOError> !{io.stdout(out)} {\n"
      else
        "fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} {\n"
      let mut expected := #[]
      for i in [:values.size] do
        let j := (17 * i + 28) % values.size
        let (k, l) := if i == 0 then (0,24) else if i == 1 then (8,32)
          else ((7 * i + 1) % values.size, (13 * i + 31) % values.size)
        let arg := fun (x y : Nat) => s!"complex({literals[x]!}, {literals[y]!})"
        let args := s!"({arg i j}, {arg k l})"
        source := source ++ s!"let p{i} = product{args}; let q{i} = quotient{args};\n"
        for item in #[s!"p{i}", s!"q{i}"] do
          for part in #["real_part", "imag_part"] do
            let value := s!"{part}({item})"
            source := source ++ if fallible then "println!(\"{}\", " ++ value ++ ");\n"
              else s!"out.write_line_or_exit({value});\n"
        expected := expected ++ components t values[i]! values[j]! values[k]! values[l]!
      source := source ++ if fallible then
        "Ok(0) }\nfn main() -> StdIO<Int> { bind(StdIO::from_fn(run), exit_status) }"
      else "0 }) }"
      let result ← (← project source).buildAndRun MANIFEST
      let lines := result.stdout.textLines
      expect! result.status == 0 && result.stderr.isEmpty && lines.size == expected.size, s!"{repr result}"
      for i in [:expected.size] do
        expect! componentBits t lines[i]! expected[i]!,
          s!"{z} fallible={fallible} case {i/4} component {i%4}: {lines[i]!} vs {expected[i]!}"

@[test] def operators_need_the_block_and_operands_of_one_type : IO Unit := do
  let outside := "write `float NativeFast { … }` around the expression"
  let flat ← reject "fn f(x: F64<RR>) -> Int { 0 }" "E_UNSUPPORTED" "float.vast"
  expect! flat.contains "--manifest-path", flat
  let cases :=
      #[
        ("fn f() -> F64 { 0 }", "E_UNSUPPORTED", "write `F64<RR>`"),
        ("fn f() -> Int { let y = float NativeFast { 2 * 1.5 }; 0 }", "E_TYPE",
          "a floating-point literal has a point or an exponent"),
        ("fn f(i: Int) -> Int { let y = float NativeFast { i * 1.5 }; 0 }", "E_TYPE",
          "an integer is never converted implicitly"),
        ("fn f(x: F64<RR>) -> F64<RR> { float NativeFast { let mut s = 0.0; while s < x { s = s + 1.0; } s } }",
          "E_TERMINATION", "variable of type `Nat` or `Int`"),
        ("fn f(a: F64<RR>) -> F64<RR> { a + a }", "E_OPERATOR", outside),
        ("fn f(a: F32<RR>) -> Bool { a < a }", "E_OPERATOR", outside),
        ("fn f(a: F64<RR>) -> F64<RR> { -a }", "E_TYPE", outside),
        ("fn f(a: F64<RR>) -> F64<RR> { float NativeFast { float::bind(a, fn(x: F64<RR>) -> F64<RR> { x + x }) } }",
         "E_OPERATOR",
         outside),
        ("fn f(a: F64<RR>) -> F64<RR> { float NativeFast { std::operator::add(a, a) } }",
         "E_OPERATOR",
         "`std::operator::add` is an operator of `Nat` and `Int`"),
        ("fn f(a: F64<RR>, b: F32<RR>) -> F64<RR> { float NativeFast { a + b } }",
         "E_TYPE",
         "expected F64<RR>, found F32<RR>"),
        ("fn f(a: F64<RR>, n: Int) -> F64<RR> { float NativeFast { a * n } }",
         "E_TYPE",
         "expected F64<RR>, found Int"),
        ("fn f(a: F64<RR>) -> Bool { float NativeFast { a == 0 } }",
         "E_TYPE",
         "a floating-point literal has a point or an exponent"),
        ("fn f() -> Int { 1.5 }", "E_TYPE", "expected Int, found F64<RR>"),
        ("fn f() -> F32<RR> { 1e39 }", "E_LITERAL", "too large for F32<RR>"),
        ("fn f() -> F64<RR> { 1.5f64 }", "E_LITERAL", "without a type suffix"),
        ("fn f() -> F64<RR> { .5 }", "E_LITERAL", "write `0.5`"),
        ("fn f(a: F64<CC>) -> Bool { float NativeFast { a < a } }", "E_OPERATOR", "complex operands"),
        ("fn f(a: F32<CC>) -> F64<RR> { real_part(a) }", "E_TYPE", "F32<CC>"),
        ("fn f(a: F32<RR>) -> F32<CC> { a }", "E_TYPE", "F32<CC>"),
        ("fn f(a: F64<RR>) -> F64<CC> { complex(a, 1) }", "E_TYPE", "F64<RR>"),
        ("fn f(a: F64<CC>) -> F64<CC> { a + a }", "E_OPERATOR", outside),
        ("fn f(a: Int) -> F64<RR> { f64_of_int(a) }",
         "E_OPERATOR",
         "write a `float NativeFast { … }` block around the call"),
        ("fn f(a: Nat) -> F64<RR> { float NativeFast { f64_of_int(a) } }", "E_TYPE", "Int"),
        ("fn f(a: F64<CC>) -> Int { float NativeFast { floor_int(a) } }", "E_TYPE", "represented real"),
        ("fn f(a: F64<QQ>) -> Int { 0 }", "E_TYPE", "must be RR or CC"),
        ("fn f(a: F64<RR>) -> F64<RR> { float Strict { a } }",
         "E_UNSUPPORTED",
         "not an executable profile"),
        ("use monad::newmath;\nfn f(a: F64<RR>) -> F64<RR> { float NativeFast { newmath 3 { a } } }",
         "E_UNSUPPORTED",
         "do not nest"),
        ("use monad::newmath;\nfn f(a: F64<RR>) -> F64<RR> { newmath 3 { float NativeFast { a } } }",
         "E_UNSUPPORTED",
         "do not nest"),
        ("fn f(a: F64<RR>) -> Int { let p = pair(a, a); 0 }", "E_TYPE", "Nat or Int")]
  let s ← project ""
  for (function, code, text) in cases do
    discard <| s.write "app/main.vast" s!"use monad::float;\n{function}\nfn main() -> Int \{ 0 }\n"
    let message ← expectCode (← s.checkManifest MANIFEST) code
    expect! message.contains text, s!"{function}: {message}"
  discard <| s.write "app/main.vast" "fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} { out.write_line_or_exit(1.5); 0 }) }"
  expect! (← s.buildAndRun MANIFEST) == {exits 0 with stdout := "0x3ff8000000000000\n"}
  discard <| s.write "app/main.vast" "fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} {
      let x: F32<RR> = -0.0;
      let y = log.show_or_exit(x);
      0
    })
  }"
  expect! (← s.buildAndRun MANIFEST) == {exits 0 with stderr := "x = 0x80000000\n"}

/-- Set the fields of the first record that has the fields `found`. -/
def change (value : Place) (found fields : Json) : IO Bool := do
  let expected := (← found.fields).toArray
  let holds := fun (part : Json) => part.isObject && expected.all fun (name, old) => part.get? name == some old
  let some record ← value.first? holds | return false
  for (name, new) in ← fields.fields do record[name].set new
  return true

/-- Remove the statement that marks the first `float` block whose only operators
are of the kind, or the first one without an operator. -/
def dropMarker (value : Place) (operator : Option String) : IO (Option Json) := do
  let marks := fun (statement : Json) => (statement["name"].text?.getD "").startsWith "$float_"
  let holds := fun (part : Json) => (part["statements"].items?.getD #[]).any marks &&
    #["binary", "unary"].all fun kind =>
      part.compress.contains s!"\"kind\":\"{kind}\"" == (operator == some kind)
  let some block ← value.first? holds | return none
  let statements := block["statements"]
  let i ← ((← (← statements.get).items).findIdx? marks).must
  return some (← statements.remove i)

/-- Put the statement at the start of the first block that has none. -/
def addMarker (value : Place) (marker : Json) : IO Bool := do
  let some block ← value.first? (·["statements"].items? == some #[]) | return false
  block["statements"].push marker
  return true

/-- The kernel reads the literals and the block again from the source text. -/
@[test] def a_changed_literal_operator_or_block_does_not_match_its_source : IO Unit := do
  let s ← project
      "use monad::float; fn unused(operand: F64<RR>) -> Int { 0 } fn kept(value: F64<RR>) -> F64<RR> { float NativeFast { value } } fn main() -> Int { let x: F64<RR> = float NativeFast { 1.5 + 2.5 }; 0 }"
  let original ← s.captured MANIFEST currentProtocol
  expect! (← kernel original "check")["ok"] == true
  let text := original.compress
  expect! text.contains r#""kind":"float""#, text
  for (found, fields, code) in #[
    (json% {"kind": "float"}, json% {"value": "1.25"}, "E_FUNCTION_SOURCE"),
    (json% {"kind": "float"}, json% {"value": "1.50"}, "E_FUNCTION_SOURCE"),
    (json% {"kind": "float"}, json% {"kind": "integer", "value": "15"}, "E_TYPE"),
    (json% {"kind": "binary", "op": "+"}, json% {"op": "-"}, "E_FUNCTION_SOURCE"),
    (json% {"kind": "representation"}, json% {"format": "F16"}, "E_PROTOCOL"),
    (json% {"kind": "representation"}, json% {"target": "CC"}, "E_TYPE"),
    (json% {"name": "operand"},
     json% {"ty": {"kind": "representation", "format": "F64", "target": "CC"}},
     "E_FUNCTION_SOURCE"),
    (json% {"kind": "representation"}, json% {"target": "QQ"}, "E_PROTOCOL"),
    (json% {"name": "operand"},
     json% {"ty": {"kind": "representation", "format": "F32", "target": "RR"}},
     "E_FUNCTION_SOURCE")] do
    let bad ← Place.of original
    expect! (← change bad found fields), s!"{fields.compress}"
    for mode in #["check", "check-entry", "function-revision"] do
      assertWireRejected (← kernel (← bad.get) mode) code
  -- The marker of a block decides whether its operators have a meaning. It
  -- must stand in the request exactly where the source has a block.
  for (operator, code) in #[
    (some "binary", "E_OPERATOR"),
    (some "unary", "E_TYPE"),
    (none, "E_FUNCTION_SOURCE")] do
    let bad ← Place.of original
    let marker ← (← dropMarker bad operator).must
    assertWireRejected (← kernel (← bad.get) "check") code
    let bad ← Place.of original
    expect! (← addMarker bad marker)
    assertWireRejected (← kernel (← bad.get) "check") "E_NAME"

/-- An integer of the source that a request calls a floating-point literal would
be rounded, and here change the result of a comparison. -/
@[test] def an_integer_of_the_source_is_no_floating_point_literal : IO Unit := do
  let s ← project
      "use monad::float; fn main() -> Int { let same: Bool = float NativeFast { 9007199254740993 == 9007199254740992 }; if same { 1 } else { 0 } }"
  let original ← s.captured MANIFEST currentProtocol
  expect! (← kernel original "check")["ok"] == true
  let bad ← Place.of original
  for value in #["9007199254740993", "9007199254740992"] do
    let integer := json% {"kind": "integer", "value": $(value)}
    expect! (← change bad integer (json% {"kind": "float"}))
  for mode in #["check", "check-entry", "function-revision"] do
    assertWireRejected (← kernel (← bad.get) mode) "E_LITERAL"

/-- Changes of representation would lose the payload of a NaN, its sign or
the sign of a zero. The caller has a single reusable slot for all exchanges. -/
@[test] def loaded_values_preserve_each_bit_across_a_copy_and_a_reborrow : IO Unit := do
  for (ty, raw) in #[
      ("F32<RR>", "f32_bits(2143294004)"),
      ("F64<RR>", "f64_bits(9221120237041095220)"),
      ("F32<CC>", "complex32_bits(2147483648, 2143294004)"),
      ("F64<CC>", "complex_bits(9223372036854775808, 9221120237041095220)")] do
    let src := "resource fn main() -> Int {
    allocate data: TYPE[4];
    allocate dest: TYPE[4];
    borrow init = write(data, layout(0, 2, 2, 2, false));
    fill(init, RAW);
    release(init);
    borrow input = read(data, layout(0, 2, 2, 2, true));
    borrow output = write(dest, layout(0, 2, 2, 2, false));
    copy(input, output);
    release(input);
    drop(data);
    release(output);
    borrow parent = read_write(dest, layout(0, 2, 2, 2, false));
    borrow child = read(parent, layout(0, 2, 2, 2, false));
    let x: TYPE = load(child, 1, 0);
    release(child);
    fill(parent, x);
    store(parent, 0, 1, x);
    expect(parent, 0, 1, RAW);
    release(parent);
    drop(dest);
    value { 42 }
}"
    let s ← project <| (src.replace "TYPE" ty).replace "RAW" raw
    let program ← lowered (← s.captured MANIFEST currentProtocol)
    expect! program.ir.count "alloca [16 x i8], align 16" == 1
    expect! program.ir.count "call i32 @vq_storage_exchange(" == 3
    expect! (← s.buildAndRun MANIFEST) == exits 42

/-- The last store fits at exactly 4096 units of expansion. These checks
only print the program. They must never allocate the 800 MB matrix. -/
@[test] def transfer_replay_depends_on_the_schedule_and_stops_at_its_limit : IO Unit := do
  let single := "store(r, 0, 0, f64(2));"
  let source (steps : Nat) (extra : String) :=
    let transfers := String.join ((Array.range steps).map fun i =>
      s!"let x{i}: F64<RR> = load(r,99999999,0); store(r,0,0,x{i});\n").toList
    s!"resource fn main() -> Int \{
      allocate data: F64<RR>[100000000];
      borrow w = write(data, layout(0,100000000,1,100000000,false));
      fill(w, 1.5); release(w);
      borrow r = read_write(data, layout(0,100000000,1,100000000,false));
      {transfers}{extra}
      release(r); drop(data); value \{ 0 }
    }"
  let s ← Scratch.empty "cell expansion limit"
  for (name, steps, extra, accepted) in #[
      ("few", 8, "", true), ("many", 256, "", true), ("limit", 815, single ++ single, true),
      ("over", 816, "", false)] do
    s.writePackage name (source steps extra) ""
    let output ← (← s.command "check" s!"{name}/Vastitas.toml").args
      #["--llvm-preview", "--target-triple", "x86_64-unknown-linux-gnu", "--data-layout", "e-p:64:64"] |>.output
    if accepted then
      success output
      let ir ← utf8 output.stdout
      expect! ir.count "call i32 @vq_storage_exchange(" == 2 * steps + 1
      expect! ir.count "alloca [16 x i8], align 16" == 1
    else
      let message ← expectCode output "E_RESOURCE_LIMIT"
      expect! message.contains "expanded resource calls", message

def cellBranch : String := "use monad::float;
resource fn main() -> Int {
    let a: F32<RR> = value { 10.5 };
    let b: F32<RR> = value { 21.0 };
    let test: Bool = value { true };
    allocate data: F32<CC>[2];
    borrow w = write(data, layout(0, 2, 1, 2, false));
    if test {
        fill(w, complex(b, a));
        store(w, 1, 0, complex(a, b));
    } else {
        fill(w, complex(a, a));
    }
    release(w);
    borrow r = read(data, layout(0, 2, 1, 2, false));
    let z: F32<CC> = load(r, 1, 0);
    release(r);
    drop(data);
    value { float NativeFast { floor_int(real_part(z) + imag_part(z)) } }
}"

@[test] def a_cell_uses_the_selected_write_and_survives_release : IO Unit := do
  for (flag, status) in #[("true",31),("false",21)] do
    let s ← project (cellBranch.replace "value { true }" ("value { " ++ flag ++ " }"))
    success (← s.checkManifest MANIFEST)
    expect! (← s.buildAndRun MANIFEST) == exits status

def cellProgram : String := "resource fn main() -> Int {
    let a: F32<RR> = value { 10.5 };
    let b: F32<RR> = value { 21.0 };
    allocate data: F32<RR>[2];
    borrow w = write(data, layout(0, 2, 1, 2, false));
    fill(w, a);
    store(w, 1, 0, b);
    release(w);
    borrow r = read(data, layout(0, 2, 1, 2, false));
    let x: F32<RR> = load(r, 0, 0);
    release(r);
    drop(data);
    value { 42 }
}"

@[test] def cell_exchanges_need_the_exact_loan_range_and_representation : IO Unit := do
  for (needle, replacement, code) in #[
      ("fill(w, a);", "", "E_RESOURCE_INIT"),
      ("fill(w, a);", "fill(w, 1);", "E_TYPE"),
      ("fill(w, a);", "fill(w, complex(a, b));", "E_TYPE"),
      ("a: F32<RR>", "a: F64<RR>", "E_TYPE"),
      ("x: F32<RR>", "x: F64<RR>", "E_RESOURCE_TYPE"),
      ("x: F32<RR>", "x: Int", "E_RESOURCE_TYPE"),
      ("load(r, 0", "load(r, 2", "E_RESOURCE_BOUNDS"),
      ("store(w, 1", "store(w, 2", "E_RESOURCE_BOUNDS"),
      ("release(w);", "let y: F32<RR> = load(w, 0, 0); release(w);", "E_RESOURCE_ACCESS"),
      ("release(r);", "fill(r, x); release(r);", "E_RESOURCE_ACCESS"),
      ("release(r);", "release(r); let y: F32<RR> = load(r, 0, 0);", "E_RESOURCE_LOAN"),
      ("let x:", "borrow child = read(r, layout(0, 1, 1, 1, false)); let x:", "E_RESOURCE_LOAN")] do
    let s ← project (cellProgram.replace needle replacement)
    discard <| expectCode (← s.checkManifest MANIFEST) code

@[test] def physical_source_pins_each_coordinate_and_payload_expression : IO Unit := do
  let s ← project cellProgram
  let original ← s.captured MANIFEST currentProtocol
  expect! (← kernel original "check")["ok"] == true
  for (needle, fields) in #[
      (json% {"kind": "load", "row": 0}, json% {"row": 1}),
      (json% {"kind": "store_value", "row": 1}, json% {"row": 0})] do
    let bad ← Place.of original
    expect! (← change bad needle fields)
    assertWireRejected (← kernel (← bad.get) "check") "E_RESOURCE_SOURCE"
  let bad ← Place.of original
  let fill ← (← bad.first? (·["kind"] == "fill_value")).must
  expect! (← change fill["value"] (json% {"kind": "variable", "name": "a"}) (json% {"name": "b"}))
  assertWireRejected (← kernel (← bad.get) "check") "E_RESOURCE_SOURCE"

end Vastitas.Test.ScalarFloat
