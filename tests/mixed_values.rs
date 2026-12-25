//! Finite values beside exact integers, floating-point scalars, loops and
//! output statements in one program, and packages, objects and generated
//! reverse functions in native programs (ADR 0003, part 2). The programs of
//! the example packages run in `tests/conformance_corpus.rs`.
mod common;

use common::{CURRENT_PROTOCOL, Run, Scratch, exits, ran};

const MANIFEST: &str = "app/Vastitas.toml";
const TRIPLE: &str = "arm64-apple-macosx";
const LAYOUT: &str = "e-m:o-i64:64-n32:64-S128";

/// Three colors, their cyclic order and a mixing table.
const COLORS: &str = "indexed finite Color { red; green; blue; }
indexed table next(Color) -> Color { (red) => green; (green) => blue; (blue) => red; }
indexed table mix(Color, Color) -> Color {
    (red, red) => red; (red, green) => blue; (red, blue) => green;
    (green, red) => blue; (green, green) => green; (green, blue) => red;
    (blue, red) => green; (blue, green) => red; (blue, blue) => blue;
}
";

fn prints(lines: &[&str]) -> Run {
    Run {
        stdout: lines.iter().map(|line| format!("{line}\n")).collect(),
        ..exits(0)
    }
}

fn run(scratch: &Scratch, source: &str, dependencies: &str) -> Run {
    scratch.write_package("app", source, dependencies);
    scratch.check_build_and_run(MANIFEST)
}

fn module(scratch: &Scratch) -> String {
    let wire = scratch.captured(MANIFEST, CURRENT_PROTOCOL);
    let response = common::kernel_with_args(&wire, &["llvm-check", TRIPLE, LAYOUT]);
    assert_eq!(response["ok"], true, "{response}");
    response["llvm"]["ir"].as_str().unwrap().to_owned()
}

#[test]
fn finite_values_meet_integers_in_arguments_results_and_branches() {
    let scratch = Scratch::empty("finite and exact values");
    let source = format!(
        "{COLORS}
fn weight(c: Color<>, n: Int) -> Int {{ if c == Color::red {{ n * 2 }} else {{ n + 1 }} }}
fn pick(n: Int) -> Color<> {{
    if n == 0 {{ Color::red }} else {{ if n == 1 {{ Color::green }} else {{ Color::blue }} }}
}}
fn power(c: Color<>) -> Int {{
    let big = 340282366920938463463374607431768211456;
    if c != Color::blue {{ big * big - big }} else {{ -big }}
}}
fn main() -> Int {{
    let mixed = finite::lookup::<mix>(pick(0), pick(1));
    println!(weight(pick(0), 20));
    println!(weight(finite::lookup::<next>(pick(7)), 21));
    println!(power(mixed));
    println!(power(pick(1)));
    println!(mixed == pick(5));
    println!(pick(1) != Color::green);
    0
}}"
    );
    assert_eq!(
        run(&scratch, &source, ""),
        prints(&[
            "40",
            "42",
            "-340282366920938463463374607431768211456",
            "115792089237316195423570985008687907852929702298719625575994209400481361428480",
            "true",
            "false",
        ])
    );
    // The module holds each table once, in the order of its first use.
    let text = module(&scratch);
    for (sizes, table, cells) in [("3 3", "@vq_t0", 10), ("3", "@vq_t1", 4)] {
        let data =
            format!("; table {sizes}\n{table} = private unnamed_addr constant [{cells} x i32] [");
        assert_eq!(text.matches(&data).count(), 1, "{data}\n{text}");
    }
    assert!(!text.contains("@vq_t2"), "{text}");
}

/// A variable of a loop holds no finite value. The body reads finite values
/// from outside the loop and makes others in each turn.
#[test]
fn a_loop_reads_and_makes_finite_values() {
    let scratch = Scratch::empty("finite values in loops");
    let source = format!(
        "{COLORS}
fn pick(n: Int) -> Color<> {{
    if n == 0 {{ Color::red }} else {{ if n == 1 {{ Color::green }} else {{ Color::blue }} }}
}}
fn count(target: Color<>, last: Int) -> Int {{
    let other = finite::lookup::<next>(target);
    let mut found = 0;
    for i in 0..last {{
        let mixed = finite::lookup::<mix>(pick(i), other);
        if mixed == target {{ found = found + i; }}
        if mixed == other {{ found = found + 100; }}
    }}
    found
}}
fn main() -> Int {{
    println!(count(Color::red, 10));
    println!(count(Color::green, 10));
    println!(count(Color::blue, 3));
    0
}}"
    );
    // The mixing table is commutative and idempotent, and two different
    // colors give the third one.
    assert_eq!(run(&scratch, &source, ""), prints(&["144", "800", "101"]));
}

#[test]
fn finite_values_select_floating_point_scalars() {
    let scratch = Scratch::empty("finite and floating-point values");
    scratch.copy_sources(&common::root().join("monad"), "monad", &[]);
    scratch.copy_stdlib(&["src/category"], &[]);
    let source = format!(
        "use monad::float;
{COLORS}
fn scale(c: Color<>) -> F64<RR> {{ if c == Color::green {{ 0.5 }} else {{ 3.0 }} }}
fn main() -> Int {{
    let half = scale(Color::green);
    let three = scale(finite::lookup::<next>(Color::green));
    let close = float NativeFast {{ half * three == 1.5 && half < three }};
    if close {{ 7 }} else {{ 1 }}
}}"
    );
    assert_eq!(
        run(&scratch, &source, r#"monad = { path = "../monad" }"#),
        exits(7)
    );
}

/// The reader of the module accepts only the text that its own printer gives,
/// and a request whose table differs has another module.
#[test]
fn the_module_follows_its_checked_table() {
    let scratch = Scratch::empty("finite table of a module");
    let source = format!(
        "{COLORS}
fn main() -> Int {{
    println!(finite::lookup::<next>(Color::red) == Color::green);
    0
}}"
    );
    assert_eq!(run(&scratch, &source, ""), prints(&["true"]));
    let original = module(&scratch);
    assert!(
        original.contains("[4 x i32] [i32 1, i32 2, i32 0, i32 4294967295]\n"),
        "{original}"
    );
    let changed = common::checked_replace(&source, "(red) => green;", "(red) => blue;");
    assert_eq!(run(&scratch, &changed, ""), prints(&["false"]));
    assert!(module(&scratch).contains("[4 x i32] [i32 2, i32 2, i32 0, i32 4294967295]\n"));
    // An altered request is not the checked source.
    let mut wire = scratch.captured(MANIFEST, CURRENT_PROTOCOL);
    let text = serde_json::to_string(&wire).unwrap();
    let altered = text.replacen("(red) => blue;", "(red) => red; ", 1);
    assert_ne!(text, altered);
    wire = serde_json::from_str(&altered).unwrap();
    let response = common::kernel_with_args(&wire, &["llvm-check", TRIPLE, LAYOUT]);
    common::assert_wire_rejected(&response, "E_FINITE_SOURCE");
}

#[test]
fn a_function_returns_a_package_and_its_caller_opens_it() {
    let scratch = Scratch::empty("returned packages");
    let source = "fn line(n: Nat) -> Pointed<CInfScheme, CInfReal> {
    let X: CInfScheme = Affine(CInfReal, n);
    pack { scheme: X, point: origin(X) }
}
fn size(first: Bool) -> Int {
    let chosen = if first { line(3) } else { line(5) };
    unpack chosen as { scheme: X, point: p };
    int(dim(X))
}
fn main() -> Int { size(true) * 10 + size(false) }";
    assert_eq!(run(&scratch, source, ""), exits(35));
    let text = module(&scratch);
    assert!(text.contains("declare void @vastitas_initialize_primitives_v1("));
    let _ = ran;
}
