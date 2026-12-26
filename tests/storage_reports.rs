//! The report of a failed `expect` names the source of the statement and of the
//! calls that led there (#1190), and a schedule passes on no value that it does
//! not use again (#1235).
mod common;

use common::{Scratch, exits, expect_code, success};

fn report(scratch: &Scratch) -> String {
    let run = scratch.check_build_and_run("app/Vastitas.toml");
    assert_eq!((run.status, run.stdout.as_str()), (1, ""), "{}", run.stderr);
    assert_eq!(run.stderr.lines().count(), 1, "{}", run.stderr);
    assert!(run.stderr.contains("E_NATIVE_EXPECT"), "{}", run.stderr);
    let (_, places) = run.stderr.trim_end().split_once("; at ").unwrap();
    places.into()
}

const ENTRY: &str = "resource fn main() -> Int {
    let yes: Bool = value { true };
    let no: Bool = value { false };
    allocate a: F64<RR>[1];
    borrow w = write(a, layout(0, 1, 1, 1, false));
    store(w, 0, 0, f64(1)); release(w);
    borrow r = read(a, layout(0, 1, 1, 1, false));
    // calls
    release(r); drop(a);
    value { 0 }
}
";

#[test]
fn a_failed_expect_names_its_statement_and_the_calls_that_led_there() {
    let cells = "cells: Read<F64<RR>, 1, 1>";
    let scratch = Scratch::empty("places of a failed expect");
    scratch.write_package(
        "dep",
        &format!("pub resource fn holds({cells}) -> Unit {{\n  expect(cells, 0, 0, f64(4));\n  value {{ () }}\n}}"),
        "",
    );
    let main = |calls: &str| {
        let source = format!(
            "mod checks;
resource fn inner({cells}, choose: Bool) -> Unit {{
    if choose {{ expect(cells, 0, 0, f64(1)); }} else {{ expect(cells, 0, 0, f64(2)); }}
    value {{ () }}
}}
resource fn outer({cells}, choose: Bool) -> Unit {{
    call inner(cells, choose) -> ();
    value {{ () }}
}}
{}",
            ENTRY.replace("// calls", calls)
        );
        scratch.write_package("app", &source, "dep = { path = '../dep' }");
        scratch.write(
            "app/checks.vast",
            &format!(
                "pub resource fn same({cells}) -> Unit {{ expect(cells, 0, 0, f64(3)); value {{ () }} }}"
            ),
        );
    };
    main("call outer(r, yes) -> (); expect(r, 0, 0, f64(1));");
    assert_eq!(scratch.check_build_and_run("app/Vastitas.toml"), exits(0));
    // The first call passes, so the report names the second one.
    for (calls, places) in [
        (
            "call outer(r, yes) -> (); call outer(r, no) -> ();",
            "3:55 in inner, called at 7:5 in outer, called at 17:31 in main",
        ),
        (
            "call outer(r, yes) -> (); call checks::same(r) -> ();",
            "1:60 in checks::same, called at 17:31 in main",
        ),
        (
            "if no { call outer(r, no) -> (); } else { call dep::holds(r) -> (); }",
            "2:3 in dep::holds, called at 17:47 in main",
        ),
        ("expect(r, 0, 0, f64(5));", "17:5 in main"),
    ] {
        main(calls);
        assert_eq!(report(&scratch), places, "{calls}");
    }
}

/// A source has more lines than the module has blocks or slots.
#[test]
fn a_report_names_a_line_of_six_digits() {
    let scratch = Scratch::empty("a late line");
    let entry = ENTRY.replace("// calls", "expect(r, 0, 0, f64(2));");
    let late = "\n".repeat(99_992) + &entry;
    scratch.write_package("app", &late, "");
    assert_eq!(report(&scratch), "100000:5 in main");
}

#[test]
fn a_report_has_eight_calls_and_cuts_a_long_name() {
    let scratch = Scratch::empty("limits of a report");
    let long = "f".repeat(200);
    let mut source = format!(
        "resource fn {long}(c: Read<F64<RR>, 1, 1>) -> Unit {{ expect(c, 0, 0, f64(2)); value {{ () }} }}\n"
    );
    let mut callee = long.clone();
    for i in 0..9 {
        source += &format!(
            "resource fn g{i}(c: Read<F64<RR>, 1, 1>) -> Unit {{ call {callee}(c) -> (); value {{ () }} }}\n"
        );
        callee = format!("g{i}");
    }
    source += &ENTRY.replace("// calls", "call g8(r) -> ();");
    scratch.write_package("app", &source, "");
    let calls: String = (0..8)
        .map(|i| format!(", called at {}:50 in g{i}", i + 2))
        .collect();
    assert_eq!(
        report(&scratch),
        format!("1:248 in {}...{calls}", "f".repeat(125))
    );
}

#[test]
fn a_failed_check_of_run_time_extents_names_its_statement() {
    let scratch = Scratch::empty("places with extents");
    scratch.write_package(
        "app",
        "resource fn main() -> Int {
    let n: Nat = value { 2 };
    runtime_allocate a: F64<RR>[n] runtime_layout(n, 1, n, false);
    runtime_borrow w = write(a);
    runtime_fill(w, f64(3));
    runtime_release(w);
    runtime_borrow r = read(a);
    runtime_expect(r, 0, 0, f64(3));
    runtime_expect(r, 1, 0, f64(0));
    runtime_release(r); runtime_drop(a);
    value { 0 }
}",
        "",
    );
    assert_eq!(report(&scratch), "9:5 in main");
}

/// Every extent leaves the program after its last use, so the size of the
/// module grows with the number of the extents and not with its square.
#[test]
fn many_run_time_extents_build_within_the_limits() {
    let scratch = Scratch::empty("many extents");
    let program = |extents: usize| {
        let mut body = String::new();
        for i in 0..extents {
            body += &format!(
                "    let n{i}: Nat = value {{ {} }};
    runtime_allocate a{i}: F64<RR>[n{i}] runtime_layout(n{i}, 1, n{i}, false);
    runtime_borrow w{i} = write(a{i}); runtime_fill(w{i}, f64({i})); runtime_release(w{i});
    runtime_borrow r{i} = read(a{i}); runtime_expect(r{i}, {}, 0, f64({i})); runtime_release(r{i});
    runtime_drop(a{i});\n",
                i % 7 + 1,
                i % 7
            );
        }
        format!("resource fn main() -> Int {{\n{body}    value {{ 0 }}\n}}")
    };
    let mut sizes = vec![];
    for extents in [25, 50, 100, 200] {
        scratch.write_package("app", &program(extents), "");
        let output = scratch
            .cli()
            .args(["check", "--llvm-preview", "--manifest-path"])
            .arg("app/Vastitas.toml")
            .args(["--target-triple", "aarch64-apple-darwin"])
            .args(["--data-layout", "e-m:o-i64:64-n32:64-S128"])
            .output()
            .unwrap();
        success(&output);
        sizes.push(output.stdout.len());
    }
    for pair in sizes.windows(2) {
        assert!(pair[1] < pair[0] * 9 / 4, "{sizes:?}");
    }
    assert_eq!(scratch.check_build_and_run("app/Vastitas.toml"), exits(0));
    // The number of statements has a limit of its own.
    scratch.write_package("app", &program(2000), "");
    expect_code(
        &scratch.check_manifest("app/Vastitas.toml"),
        "E_RESOURCE_LIMIT",
    );
}
