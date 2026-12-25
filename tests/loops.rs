//! Loops of the pure language at the public commands: values, evaluation order,
//! early exits, long runs, refused loops and changed requests. The Lean
//! regression `VastitasPublicTest.LoopRegression` changes the compiled forms.
mod common;

use common::{Run, Scratch, check, cli, exits, native, ran, reject, success};
use serde_json::json;
use std::process::Command;

/// A program that exits with 0 and prints `lines`.
fn prints(lines: &[&str]) -> Run {
    Run {
        stdout: lines.iter().map(|line| format!("{line}\n")).collect(),
        ..exits(0)
    }
}

/// `main` with the statements `body`, which exits with 0.
fn main(body: &str) -> String {
    format!("fn main() -> Int {{ {body} 0 }}")
}

#[test]
fn ranges_run_in_order_over_every_integer_and_evaluate_their_bounds_once() {
    let source = "
fn total(first: Int, last: Int) -> Int {
    let mut sum = 0;
    for k in first..=last { sum = 10 * sum + k; }
    sum
}
fn count(first: Nat, last: Nat) -> Nat {
    let mut result: Nat = 0;
    for _ in first..last { result = result + 1; }
    result
}
fn moved_bound(n: Nat) -> Nat {
    let mut last = n;
    let mut result: Nat = 0;
    for _ in 0..last { last = last + 1; result = result + 1; }
    result
}
fn main() -> Int {
    println!(total(1, 4));
    println!(total(-3, 1));
    println!(total(5, 4));
    println!(total(7, 7));
    println!(count(0, 0));
    println!(count(4, 2));
    println!(count(2, 9));
    println!(moved_bound(5));
    0
}";
    let lines = ["1234", "-32099", "0", "7", "0", "0", "7", "5"];
    native(source, &[], prints(&lines), "ranges.vast");
}

#[test]
fn continue_break_and_nested_loops_leave_the_named_iteration() {
    let source = "
fn skipped(n: Nat) -> Nat {
    let mut sum: Nat = 0;
    for k in 0..n {
        if k == 3 { continue; }
        if k == 7 { break; }
        sum = sum + k;
    }
    sum
}
fn nested() -> Int {
    let mut c = 0;
    for i in 0..3 {
        for j in 0..=2 {
            if i == j { continue; }
            c = c + 1;
            if c == 4 { break; }
        }
        c = c + 100;
    }
    c
}
fn both_leave(n: Int) -> Int {
    let mut c = 0;
    for i in 0..n {
        c = c + i;
        if c > 5 { break; } else { continue; }
    }
    c
}
fn main() -> Int {
    println!(skipped(20));
    println!(skipped(2));
    println!(nested());
    println!(both_leave(10));
    0
}";
    let lines = ["18", "1", "306", "6"];
    native(source, &[], prints(&lines), "leaving.vast");
}

#[test]
fn while_and_loop_count_up_or_down_and_loop_gives_a_value() {
    let source = "
fn ceil_sqrt(n: Nat) -> Nat {
    let mut i: Nat = 0;
    while i < n && i * i < n { i = i + 1; }
    i
}
fn ceil_sqrt_by_loop(n: Nat) -> Nat {
    let mut i: Nat = 0;
    loop {
        if i >= n { break n; }
        if i * i >= n { break i; }
        i = i + 1;
    }
}
fn down(n: Nat) -> Nat {
    let mut i = n;
    let mut steps: Nat = 0;
    while i != 0 { i = i - 1; steps = 1 + steps; }
    steps
}
fn through_zero(n: Int) -> Int {
    let mut i = n;
    while i >= -5 { i = i - 1; }
    i
}
fn main() -> Int {
    println!(ceil_sqrt(0));
    println!(ceil_sqrt(1));
    println!(ceil_sqrt(17));
    println!(ceil_sqrt_by_loop(0));
    println!(ceil_sqrt_by_loop(17));
    println!(down(5));
    println!(through_zero(2));
    println!(through_zero(-9));
    let mut i = 0;
    let found = loop {
        if i >= 9 { break false; }
        i = i + 1;
        if i * i == 36 { break true; }
    };
    println!(found);
    println!(i);
    i = loop { break i + 1; };
    println!(i);
    let mut p = loop { break pair(1, i); };
    p = pair(pair_second(p), pair_first(p));
    println!(p);
    let mut never = 3;
    while never < 0 { never = never + 1; }
    println!(never);
    0
}";
    let lines = [
        "0", "1", "5", "0", "5", "5", "-6", "-9", "true", "6", "7", "(7, 1)", "3",
    ];
    native(source, &[], prints(&lines), "counting.vast");
}

/// The recurrence of issue #1106, modulo 64 and as whole numbers.
#[test]
fn pairs_and_function_values_change_in_a_loop() {
    let source = "
fn advance(p: Pair<Int>) -> Pair<Int> {
    pair(2 * pair_first(p) + pair_second(p), pair_first(p) + pair_second(p))
}
fn reduce(x: Int) -> Int { x - x / 64 * 64 }
fn orbit(n: Nat, seed: Pair<Int>) -> Pair<Int> {
    let mut p = seed;
    for _ in 0..n {
        let next = advance(p);
        p = pair(reduce(pair_first(next)), reduce(pair_second(next)));
    }
    p
}
fn whole(n: Nat, seed: Pair<Int>) -> Pair<Int> {
    let mut p = seed;
    for _ in 0..n { p = advance(p); }
    p
}
fn double(x: Int) -> Int { x * 2 }
fn iterate(f: Fn<(Int), Int>, n: Nat) -> Int {
    let mut x = 1;
    for _ in 0..n { x = f(x); }
    x
}
fn main() -> Int {
    println!(orbit(0, pair(1, 0)));
    println!(orbit(1, pair(1, 0)));
    println!(orbit(16, pair(1, 0)));
    println!(orbit(24, pair(1, 0)));
    println!(orbit(48, pair(1, 0)));
    println!(whole(16, pair(1, 0)));
    println!(iterate(double, 70));
    0
}";
    let lines = [
        "(1, 0)",
        "(2, 1)",
        "(34, 5)",
        "(33, 0)",
        "(1, 0)",
        "(3524578, 2178309)",
        "1180591620717411303424",
    ];
    native(source, &[], prints(&lines), "orbit.vast");
}

#[test]
fn an_if_statement_changes_variables_and_keeps_its_old_meaning_as_a_value() {
    for (body, status) in [
        ("let mut s = 7; if s == 0 { s = 1; } s", 7),
        ("let mut s = 0; if s == 0 { s = 1; } else { s = 2; } s", 1),
        (
            "let mut s = 5; if s == 0 { s = 1; } else if s == 5 { s = 2; } else { s = 3; } s",
            2,
        ),
        (
            "let mut s = 5; if s == 0 { s = 1; } else if s == 4 { s = 2; } s",
            5,
        ),
        ("let mut s = 5; if s == 5 { } else { s = 3; } s", 5),
        // An operator after a complete `if` with values takes the value.
        ("let s = 5; if s == 5 { 9 } else { 2 } - s", 4),
        ("let s = 5; if s == 4 { 9 } else { 2 } + s", 7),
        // After arms without values a new expression begins.
        ("let mut s = 5; if s == 5 { s = -3; } -s", 3),
        ("let mut s = 5; if s == 5 { s = -3; } else { s = 4; } -s", 3),
        ("let mut s = 5; if s == 4 { s = 3; } (s)", 5),
        ("let mut s = 5; if s == 5 { if s == 6 { s = 1; } } s", 5),
        // An arm that ends in a conditional or a `loop` without a value has none.
        (
            "let mut s = 5; if s == 4 { s = 1; } else { loop { s = s + 1; break; } } (s + 1)",
            7,
        ),
        (
            "let mut s = 5; if s == 4 { s = 1; } else { if s < 0 { s = 2; } else { s = -3; } } -s",
            3,
        ),
        (
            "let mut s = 5; if s == 5 { if s < 0 { s = 2; } else { loop { if s >= 5 { break; } s = s + 1; } } } else { } (s)",
            5,
        ),
        // One value in an arm or at a `break` is enough.
        (
            "let s = 5; if s == 4 { 1 } else { if s < 0 { 2 } else { 9 } } - s",
            4,
        ),
        (
            "let s = 5; if s == 4 { 1 } else { loop { break 9; } } - s",
            4,
        ),
    ] {
        native(
            &format!("fn main() -> Int {{ {body} }}"),
            &[],
            exits(status),
            "choice.vast",
        );
    }
}

#[test]
fn contextual_words_are_still_names() {
    let source = "fn step(in: Int, continue: Int) -> Int { in + continue }
fn main() -> Int {
    let break = 1;
    let mut continue = 2;
    continue = step(break, continue);
    println!(continue);
    0
}";
    native(source, &[], prints(&["3"]), "words.vast");
    // `println` is a name wherever no `!` follows it, at every place of a statement.
    let source = "fn double(println: Int) -> Int { let mut out = println; out = out * 2; out }
fn count() -> Int {
    let mut println = 1;
    println = println + 1;
    for i in 0..3 { println = double(println); if println > 9 { println = println - 1; } }
    println
}
fn main() -> Int {
    let mut println = 1;
    println = count();
    println!(println);
    while println > 9 { println = println - 1; }
    println!(println);
    0
}";
    native(source, &[], prints(&["15", "9"]), "println.vast");
}

#[test]
fn a_parameter_that_should_change_needs_a_copy() {
    let source = |parameter: &str, first: &str, name: &str| {
        format!(
            "fn sum({parameter}: Int) -> Int {{ {first}let mut s = 0; while {name} > 0 {{ s = s + {name}; {name} = {name} - 1; }} s }}
fn main() -> Int {{ sum(10) }}"
        )
    };
    let advice = "a parameter does not change; copy it to a variable of another name, such as";
    for (parameter, name, code, repair) in [
        ("mut n", "n", "E_UNSUPPORTED", "`let mut m = n;`"),
        ("n", "n", "E_TYPE", "`let mut m = n;`"),
        ("mut m", "m", "E_UNSUPPORTED", "`let mut k = m;`"),
        ("m", "m", "E_TYPE", "`let mut k = m;`"),
    ] {
        let message = reject(&source(parameter, "", name), code, "parameter.vast");
        assert!(
            message.contains(&format!("{advice} {repair}")),
            "{parameter}: {message}"
        );
    }
    native(
        &source("n", "let mut m = n; ", "m"),
        &[],
        exits(55),
        "parameter.vast",
    );
    // A function value has parameters too, and `mut` is no name for one.
    let source = "fn main() -> Int { let f = fn(mut x: Int) -> Int { x }; f(3) }";
    let message = reject(source, "E_UNSUPPORTED", "parameter.vast");
    assert!(message.contains(advice), "{message}");
    reject(
        "fn f(mut: Int) -> Int { 1 } fn main() -> Int { f(3) }",
        "E_RESERVED",
        "parameter.vast",
    );
}

/// The work of the compiler does not follow the number of iterations, and a
/// long run needs neither a deeper stack nor a number below 4096 bits.
#[test]
fn a_long_loop_builds_like_a_short_one_and_runs_on_a_small_stack() {
    let source = |iterations: u32| {
        format!(
            "fn sum(n: Nat) -> Nat {{ let mut s: Nat = 0; for k in 0..n {{ s = s + k; }} s }}
fn power(n: Nat) -> Nat {{ let mut x: Nat = 1; for _ in 0..n {{ x = x * 2; }} x }}
fn main() -> Int {{ println!(sum({iterations})); println!(power(5000) / power(4990)); println!(power(5000)); 0 }}"
        )
    };
    let scratch = Scratch::empty("long loop");
    let bytes = |iterations| {
        scratch.write("long.vast", &source(iterations));
        let output = scratch
            .cli()
            .args(["check", "--llvm-preview", "--target-triple", "test"])
            .args(["--data-layout", "e-m:e-i64:64", "long.vast"])
            .output()
            .unwrap();
        success(&output);
        String::from_utf8(output.stdout).unwrap()
    };
    let (short, long) = (bytes(1_000_000), bytes(3_000_000));
    assert_eq!(short.lines().count(), long.lines().count());
    assert_eq!(short.len(), long.len());

    success(
        &scratch
            .cli()
            .args(["build", "long.vast", "-o", "long"])
            .output()
            .unwrap(),
    );
    let output = Command::new("/bin/sh")
        .args(["-c", "ulimit -s 256 && exec ./long"])
        .current_dir(&scratch.0)
        .output()
        .unwrap();
    let run = ran(&output);
    assert_eq!(run.status, 0, "{}", run.stderr);
    let lines: Vec<&str> = run.stdout.lines().collect();
    assert_eq!(lines[..2], ["4499998500000", "1024"]);
    // 2^5000 has 1506 decimal digits.
    assert_eq!(lines[2].len(), 1506);
    assert!(lines[2].starts_with("14124670321394260368") && lines[2].ends_with("09376"));
}

#[test]
fn loops_that_shrink_a_number_in_other_steps_end() {
    let source = "
fn gcd(x: Nat, y: Nat) -> Nat {
    let mut a = x;
    let mut b = y;
    while b != 0 { let r = a - a / b * b; a = b; b = r; }
    a
}
fn gcd_int(x: Int, y: Int) -> Int {
    let mut a = x;
    let mut b = y;
    while b != 0 { let r = a - a / b * b; a = b; b = r; }
    a
}
fn root(n: Nat) -> Nat {
    let mut low: Nat = 0;
    let mut high = n + 1;
    while high - low > 1 {
        let two: Nat = 2;
        let middle = (low + high) / two;
        if middle * middle <= n { low = middle; } else { high = middle; }
    }
    low
}
fn first_from(f: Fn<(Int), Bool>, from: Int, to: Int) -> Int {
    let mut low = from;
    let mut high = to;
    while low < high {
        let middle = (low + high) / 2;
        if f(middle) { high = middle; } else { low = middle + 1; }
    }
    low
}
fn digits(n: Nat) -> Nat {
    let mut rest = n;
    let mut sum: Nat = 0;
    while rest > 0 { let ten: Nat = 10; let q = rest / ten; sum = sum + (rest - q * 10); rest = q; }
    sum
}
fn smallest_divisor(n: Nat) -> Nat {
    let mut d: Nat = 2;
    while d * d <= n {
        if n / d * d == n { break; }
        d = d + 1;
    }
    if d * d <= n { d } else { n }
}
fn doublings(n: Nat) -> Nat {
    let mut power: Nat = 1;
    let mut count: Nat = 0;
    while power > 0 && power < n { power = power + power; count = count + 1; }
    count
}
fn pairs_with_sum(sum: Int, last: Int) -> Int {
    let mut i = 0;
    let mut j = last;
    let mut found = 0;
    while i < j {
        if i + j == sum { found = found + 1; i = i + 1; j = j - 1; continue; }
        if i + j < sum { i = i + 1; } else { j = j - 1; }
    }
    found
}
fn cells(rows: Nat, columns: Nat) -> Nat {
    let mut row: Nat = 0;
    let mut column: Nat = 0;
    let mut count: Nat = 0;
    while row < rows {
        if column < columns { column = column + 1; count = count + 1; }
        else { column = 0; row = row + 1; }
    }
    count
}
fn either(x: Nat, y: Nat) -> Nat {
    let mut a = x;
    let mut b = y;
    let mut steps: Nat = 0;
    while a > 0 || b > 0 {
        if a > 0 { a = a - 1; } else { b = b - 2; }
        steps = steps + 1;
    }
    steps
}
fn thirds(n: Int) -> Int {
    let mut i = 0;
    let mut count = 0;
    loop { i = i + 3; if i >= n { break count; } count = count + 1; }
}
fn main() -> Int {
    println!(gcd(1071, 462));
    println!(gcd(0, 5));
    println!(gcd_int(-48, 18));
    println!(gcd_int(48, -18));
    println!(root(10000000000000000000000000000000000000000));
    println!(first_from(fn(x: Int) -> Bool { x * x * x >= -30 }, -100, 100));
    println!(digits(987654321));
    println!(pair(smallest_divisor(91), smallest_divisor(97)));
    println!(doublings(1000));
    println!(pairs_with_sum(10, 20));
    println!(cells(3, 4));
    println!(either(3, 5));
    println!(thirds(10));
    0
}";
    let lines = [
        "21",
        "5",
        "6",
        "6",
        "100000000000000000000",
        "-3",
        "45",
        "(7, 97)",
        "10",
        "5",
        "12",
        "6",
        "3",
    ];
    native(source, &[], prints(&lines), "shrinking.vast");
    // A bound at or below zero, a check after the change, and a check of a
    // sum, a difference, a multiple or a quotient.
    for body in [
        "while n >= 1 { n = n - 1; }",
        "while i != 5 && i < 5 { i = i + 2; }",
        "loop { i = i + 1; if i >= 5 { break; } }",
        "while i + 3 <= n { i = i + 1; }",
        "while i < n - 3 { i = i + 1; }",
        "while 2 * i < n { i = i + 1; }",
        "let two: Nat = 2; while i < n / two { i = i + 1; }",
        "while i * i < n { i = i + 1; }",
        // A `Nat` from outside the loop is not negative either.
        "let k: Nat = 0; while i < n { i = i + k + 1; }",
        "let last: Nat = 9; while i <= last / i { i = i + 1; }",
        "let k: Nat = 3; while k * i < n - k { i = i + 1; if i > k { break; } }",
        "while i < n { if i == 3 { i = i + 2; continue; } i = i + 1; }",
        "while !(i >= n) { i = i + 1; }",
        "while i < n { let next = i + 1; i = next; }",
        "while i < n { n = n - 1; }",
        "while i < n { let k = i; i = n; n = k; }",
    ] {
        let source = main(&format!(
            "let mut i: Nat = 0; let mut n: Nat = 9; {body} println!(i);"
        ));
        success(&check(&source, "shrinking.vast"));
    }
}

#[test]
fn a_loop_without_evidence_names_the_path_that_does_not_progress() {
    let declare = "let mut i: Nat = 0; let mut n: Nat = 9;";
    let other = "help: when you know an upper bound for the number of steps, write `for _ in 0..bound { if done { break; } … }`";
    // The last column says whether the message shows the other form of a loop.
    for (body, place, expected, helps) in [
        // The path of `continue` keeps the counter.
        (
            "while i < 10 { if i == 3 { continue; } i = i + 1; }",
            "continue;",
            "without evidence that `10 - i` got smaller; every path must make it smaller",
            false,
        ),
        (
            "while n >= 1 { if n == 3 { continue; } n = n - 1; }",
            "continue;",
            "without evidence that `n` got smaller",
            false,
        ),
        // The counter starts again, or an inner loop moves it back.
        (
            "while i < 10 { i = i + 1; i = 1; }",
            "}",
            "without evidence that `10 - i` got smaller",
            true,
        ),
        (
            "while i < 10 { i = i + 1; for _ in 0..1 { i = i - 1; } }",
            "}",
            "without evidence that `10 - i` got smaller",
            true,
        ),
        // A natural number stays at zero, so it needs the check `i > 0`.
        (
            "loop { i = i - 1; if n == 0 { break; } }",
            "}",
            "without the check `i > 0`",
            false,
        ),
        (
            "while n >= 0 { n = n - 1; }",
            "}",
            "without the check `n > 0`",
            false,
        ),
        (
            "let mut p: Nat = 1; while p < n { p = p * 2; }",
            "}",
            "a `Nat` stays at zero, so this path can repeat forever when `p` is 0; it must continue only while `p > 0`",
            false,
        ),
        // The value of a divisor from outside the loop is not known.
        (
            "let two: Nat = 2; while n > 0 { n = n / two; }",
            "}",
            "without evidence that `n` got smaller",
            true,
        ),
        (
            "let k: Nat = 0; while i < n { i = i + k; }",
            "}",
            "without evidence that `n - i` got smaller",
            true,
        ),
        // The bound moves with the counter.
        (
            "while i < n { i = i + 1; n = n + 1; }",
            "}",
            "without evidence that `n - i` got smaller",
            true,
        ),
        // Two numbers without an order: each path makes one of them larger.
        (
            "while i < 9 { if n > 0 { i = i - 1; n = n - 1; } else { i = i + 1; n = 5; } }",
            "if n > 0",
            "without evidence that `9 - i` got smaller; every path must make it smaller",
            false,
        ),
        // Newton's method ends, but not by a linear argument.
        (
            "while n * n > 30 { let two: Nat = 2; let m: Nat = 30; n = (n + m / n) / two; }",
            "}",
            "without evidence that `n` got smaller",
            true,
        ),
        ("loop { }", "loop", "this loop has no condition", true),
        (
            "while true { i = i + 1; }",
            "while",
            "this loop has no condition",
            true,
        ),
        (
            "let x = loop { };",
            "loop",
            "this loop has no condition",
            true,
        ),
        // A counter that goes up needs `i < n`, whatever test the loop has.
        (
            "while i != n { i = i + 1; }",
            "}",
            "without the check `i < n`; every path must make it",
            false,
        ),
        (
            "let last = 7; let mut j = 0; loop { if last == j { break; } j = j + 1; }",
            "}",
            "without the check `j < last`",
            false,
        ),
        // Half of an integer below zero is not nearer to zero.
        (
            "let mut j = 27; while j != 1 { j = j / 2; }",
            "}",
            "without the check `j > 1`",
            false,
        ),
        // The integer below zero passes the test `j != 0`.
        (
            "let mut j = 5; while j != 0 { j = j - 1; }",
            "}",
            "without the check `j > 0`",
            false,
        ),
        // The distance of the bounds of a bisection can stay at one.
        (
            "let mut low = 0; let mut high = 9; while low < high { let middle = (low + high) / 2; if middle < 4 { low = middle; } else { high = middle; } }",
            "if middle",
            "without evidence that `high - low` got smaller",
            false,
        ),
    ] {
        let source = main(&format!("{declare} {body}"));
        let message = reject(&source, "E_TERMINATION", "progress.vast");
        assert!(
            message.contains("termination could not be established") && message.contains(expected),
            "{body}: {message}"
        );
        let column: usize = message.split(':').nth(2).unwrap().parse().unwrap();
        assert!(source[column - 1..].starts_with(place), "{body}: {message}");
        assert_eq!(message.contains(other), helps, "{body}: {message}");
    }
    // The compiler tries the first bounds that the conditions give.
    let compared = |count: usize| {
        main(&format!(
            "let mut i = 0; loop {{ {} if i >= 5 {{ break; }} i = i + 1; }}",
            (0..count)
                .map(|k| format!("if i > {} {{ continue; }} ", k + 100))
                .collect::<String>()
        ))
    };
    reject(&compared(10), "E_TERMINATION", "compared.vast");
    let message = reject(&compared(40), "E_LIMIT", "compared.vast");
    assert!(message.contains("tries at most 32 bounds"), "{message}");
    // An unused function needs the same evidence.
    let source = format!("fn unused() -> Int {{ loop {{ }} }} {}", main(""));
    reject(&source, "E_TERMINATION", "unused.vast");
}

#[test]
fn assignments_and_exits_outside_their_rules_are_refused() {
    for (body, code, expected) in [
        (
            "let x = 1; x = 2;",
            "E_TYPE",
            "only a variable that `let mut` declares",
        ),
        ("for i in 0..3 { i = 2; }", "E_TYPE", "cannot assign to 'i'"),
        (
            "let mut x = 1; x = true;",
            "E_TYPE",
            "expected Int, found Bool",
        ),
        ("y = 2;", "E_NAME", "declare it with `let mut y = …;`"),
        (
            "let mut x = 1; x += 2;",
            "E_UNSUPPORTED",
            "write `x = x + …;`",
        ),
        (
            "let mut x = 1; let y = { x = 2; 3 };",
            "E_UNSUPPORTED",
            "inside an expression",
        ),
        (
            "let mut x = 1; let f = fn(a: Int) -> Int { x = a; a };",
            "E_CAPTURE",
            "cannot capture `x`",
        ),
        ("let mut u = ();", "E_TYPE", "a mutable variable holds"),
        (
            "let i = 1; for i in 0..3 { }",
            "E_DUPLICATE",
            "already exists",
        ),
        (
            "for i in 0..3 { } let j = i;",
            "E_NAME",
            "unknown value `i`",
        ),
        (
            "break;",
            "E_UNSUPPORTED",
            "only among the statements of a loop body",
        ),
        (
            "continue;",
            "E_UNSUPPORTED",
            "only among the statements of a loop body",
        ),
        (
            "for i in 0..3 { let x = if i == 1 { break; 1 } else { 2 }; }",
            "E_UNSUPPORTED",
            "only among the statements of a loop body",
        ),
        (
            "for i in 0..3 { break 4; }",
            "E_TYPE",
            "only a `loop` whose value is used",
        ),
        (
            "loop { break 4; }",
            "E_TYPE",
            "only a `loop` whose value is used",
        ),
        (
            "let x = loop { if true { break 1; } break true; };",
            "E_TYPE",
            "expected Int, found Bool",
        ),
        (
            "for i in 0..3 { break; let y = 2; }",
            "E_UNSUPPORTED",
            "never reaches",
        ),
        (
            "let x = 1 + loop { break 2; };",
            "E_UNSUPPORTED",
            "at the end of a block",
        ),
        (
            "let n: Nat = 3; for i in n..int(4) { }",
            "E_TYPE",
            "expected Nat, found Int",
        ),
        (
            "for i in true..false { }",
            "E_TYPE",
            "both be Nat or both be Int",
        ),
        ("for i in 5 { }", "E_UNSUPPORTED", "runs over a range"),
        (
            "for i in (0..3).rev() { }",
            "E_UNSUPPORTED",
            "write `for i in a..b`, use `n - 1 - i` for the reversed order",
        ),
        (
            "for i in (0..=3) { }",
            "E_UNSUPPORTED",
            "takes no parentheses and no methods",
        ),
        (
            "'outer: for i in 0..3 { break 'outer; }",
            "E_UNSUPPORTED",
            "loop labels are not supported; leave the inner loop with `break;`",
        ),
        // In a loop, the words of control begin no assignment and no result.
        (
            "let mut break = 0; for _ in 0..2 { break = break + 1; }",
            "E_PARSE",
            "expected an expression, found `=`",
        ),
        (
            "let mut continue = 0; for _ in 0..2 { continue = continue + 1; }",
            "E_PARSE",
            "expected `;`, found `=`",
        ),
        ("for i in 0..3 { };", "E_PARSE", "remove this `;`"),
        (
            "for i in 0..3 { let x = show!(i); }",
            "E_UNSUPPORTED",
            "top level of `fn main`",
        ),
        (
            "for i in 0..3 { let X = Affine(QQ, 2); }",
            "E_UNSUPPORTED",
            "geometric objects",
        ),
        ("if true { 5 }", "E_PARSE", "expected `else`"),
        ("while let x = 3 { }", "E_UNSUPPORTED", "`while let`"),
        // No declaration can bind these names, so no message advises one.
        ("for = 3;", "E_RESERVED", "`for` is reserved"),
        ("while = 3;", "E_RESERVED", "`while` is reserved"),
        ("unpack = 3;", "E_RESERVED", "`unpack` is reserved"),
        ("self = 3;", "E_RESERVED", "`self` is reserved"),
        (
            "let mut x = show!(3);",
            "E_UNSUPPORTED",
            "bind its value with a `let` statement without `mut` first",
        ),
        (
            "for i in a::b(1)..3 { }",
            "E_PARSE",
            "a path with `::` in an expression requires package input",
        ),
    ] {
        let message = reject(&main(body), code, "rules.vast");
        assert!(message.contains(expected), "{body}: {message}");
    }
}

/// Packages skip the frontend's resolver, so the kernel checks the same rules.
#[test]
fn packages_have_the_same_loops_and_rules() {
    let package = |source: &str| {
        let scratch = Scratch::empty("loop package");
        scratch.write_package("app", source, "");
        scratch
    };
    let accepted =
        package("fn main() -> Int { let mut s = 0; for i in 0..5 { s = s + i; } println!(s); 0 }");
    assert_eq!(accepted.build_and_run("app/Vastitas.toml"), prints(&["10"]));
    for (body, code) in [
        (
            "let mut x = 1; let f = fn(a: Int) -> Int { x = a; a };",
            "E_CAPTURE",
        ),
        ("let x = 1; x = 2;", "E_TYPE"),
        ("y = 2;", "E_NAME"),
        ("let i = 1; for i in 0..3 { }", "E_DUPLICATE"),
        ("for i in 0..3 { } let j = i;", "E_NAME"),
        ("break;", "E_UNSUPPORTED"),
        ("loop { }", "E_TERMINATION"),
    ] {
        let output = package(&main(body)).check_manifest("app/Vastitas.toml");
        common::expect_code(&output, code);
    }
}

/// A resource function has no loop of its own and calls a function that has.
#[test]
fn resource_functions_call_loops_and_contain_none() {
    let source = |value: &str| {
        format!(
            "fn sum(n: Nat) -> Int {{ let mut s = 0; for k in 0..n {{ s = s + int(k); }} s }}
resource fn main() -> Int {{ let total: Int = value {{ sum(5) }}; value {{ {value} }} }}"
        )
    };
    let scratch = Scratch::empty("resource loop");
    scratch.write_package("app", &source("total + 1"), "");
    assert_eq!(scratch.build_and_run("app/Vastitas.toml"), exits(11));
    scratch.write_package("app", &source("let mut t = total; t = t + 1; t"), "");
    let output = scratch.check_manifest("app/Vastitas.toml");
    let message = common::expect_code(&output, "E_UNSUPPORTED");
    assert!(
        message.contains("call a function that has them"),
        "{message}"
    );
}

/// The LLVM module decides whether the modes cover a program. A loop that never
/// repeats leaves no backward edge in it. The module keeps each function of the
/// root package, and a function of a dependency only when another one calls it.
#[test]
fn only_a_loop_that_can_repeat_is_published_as_a_loop() {
    let loops = |scratch: &Scratch, input: &[&str]| {
        let output = scratch
            .cli()
            .args(["check", "--llvm-proof-input", "--target-triple", "test"])
            .args(["--data-layout", "e-m:e-i64:64"])
            .args(input)
            .output()
            .unwrap();
        success(&output);
        let record: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(record["llvm"]["kind"], "program");
        record["llvm"]["loops"].as_bool().unwrap()
    };
    let scratch = Scratch::empty("loop kinds");
    scratch.write("once.vast", &main("let mut s = 1; loop { s = 2; break; }"));
    scratch.write("again.vast", &main("for i in 0..3 { }"));
    assert!(!loops(&scratch, &["once.vast"]));
    assert!(loops(&scratch, &["again.vast"]));
    let uncalled = format!(
        "fn uncalled() -> Int {{ for i in 0..3 {{ }} 0 }} {}",
        main("")
    );
    scratch.write("uncalled.vast", &uncalled);
    assert!(loops(&scratch, &["uncalled.vast"]));
    let library = "pub fn plain(n: Int) -> Int { n + 1 }
pub fn sum(n: Nat) -> Int { let mut s = 0; for k in 0..n { s = s + int(k); } s }";
    scratch.write_package("library", library, "");
    for (call, looping) in [("plain(4)", false), ("sum(4)", true)] {
        let source = format!("fn main() -> Int {{ library::{call} }}");
        scratch.write_package("app", &source, "library = { path = \"../library\" }");
        let found = loops(&scratch, &["--manifest-path", "app/Vastitas.toml"]);
        assert_eq!(found, looping, "{call}");
    }
}

/// The certificates of the verification modes do not cover loops yet.
#[test]
fn verification_modes_refuse_a_loop_before_any_proof() {
    let scratch = Scratch::empty("loop mode");
    scratch.write("loop.vast", &main("for i in 0..3 { }"));
    for mode in ["--mode=fast", "--mode=official"] {
        let output = scratch
            .cli()
            .args(["check", mode, "--target-triple", "test"])
            .args(["--data-layout", "e-m:e-i64:64", "loop.vast"])
            .output()
            .unwrap();
        let message = common::expect_code(&output, "E_VERIFY");
        assert!(
            message.contains("no certificate covers a module with a backward edge, which a loop"),
            "{message}"
        );
    }
}

/// The kernel reads the statements again from the source text.
#[test]
fn a_changed_loop_in_the_request_does_not_match_its_source() {
    let source = "fn main() -> Int { let mut s = 0; for i in 0..=3 { if i == 2 { continue; } s = s + i; } while s < 9 { s = s + 1; } s }";
    let request = common::request(source, "changed.vast");
    assert_eq!(common::kernel(&request, "check")["ok"], true);
    let body = |raw: &serde_json::Value| {
        let mut raw = raw.clone();
        common::flat_module(&mut raw)["functions"][0]["body"].take()
    };
    let changes: &[(&str, serde_json::Value)] = &[
        ("/statements/0/mutable", json!(false)),
        ("/statements/1/inclusive", json!(false)),
        ("/statements/1/name", json!("j")),
        ("/statements/1/kind", json!("while")),
        ("/statements/1/last/value", json!("4")),
        (
            "/statements/1/body/statements/0/then_branch/statements/0/kind",
            json!("break"),
        ),
        ("/statements/1/body/statements/1/name", json!("t")),
        ("/statements/2/condition/op", json!("<=")),
        ("/statements/2/body/statements", json!([])),
        ("/statements/2/span/end", json!(1)),
    ];
    for (path, value) in changes {
        let mut changed = body(&request);
        let place = changed
            .pointer_mut(path)
            .unwrap_or_else(|| panic!("no {path} in the request"));
        assert_ne!(place, value, "{path}");
        *place = value.clone();
        let mut raw = request.clone();
        common::flat_module(&mut raw)["functions"][0]["body"] = changed;
        let response = common::kernel(&raw, "check");
        assert_eq!(response["ok"], false, "{path}: {response}");
    }
    // In a loop, the words of control are the names of no assignment and no
    // result, as in the frontend. Outside a loop they are ordinary names.
    for (source, name, word, ok) in [
        (
            "let mut abcde = 0; for _ in 0..2 { abcde = 1; } 0",
            "abcde",
            "break",
            false,
        ),
        (
            "let mut abcdefgh = 0; loop { abcdefgh = 1; break; } 0",
            "abcdefgh",
            "continue",
            false,
        ),
        (
            "let mut abcde = 0; for _ in 0..2 { let x = { abcde }; } 0",
            "abcde",
            "break",
            false,
        ),
        (
            "let mut abcde = 0; for _ in 0..2 { let x = 1 + abcde; } abcde = 2; abcde",
            "abcde",
            "break",
            true,
        ),
    ] {
        let source = format!("fn main() -> Int {{ {source} }}");
        let request = common::request(&source, "words.vast").to_string();
        let changed: serde_json::Value =
            serde_json::from_str(&request.replace(name, word)).unwrap();
        let response = common::kernel(&changed, "check");
        assert_eq!(response["ok"], ok, "{source}: {response}");
    }
}

/// The operator after a conditional belongs to it when an arm has a value. The
/// kernel accepts no request with the other reading.
#[test]
fn a_conditional_and_a_result_do_not_replace_one_expression() {
    let source = |first: &str, second: &str, rest: &str| {
        format!(
            "fn u() -> Unit {{ () }} fn main() -> Int {{ if true {{ {first} }} else {{ {second} }}{rest} }}"
        )
    };
    let result = |request: &serde_json::Value| {
        common::flat_module(&mut request.clone())["functions"][1]["body"]["result"].take()
    };
    let checked = |body: serde_json::Value, text: &str| {
        let mut raw = common::request(text, "reading.vast");
        common::flat_module(&mut raw)["functions"][1]["body"] = body;
        common::kernel(&raw, "check")
    };
    for (first, second) in [("u()", "u()"), ("u()", ""), ("", "u()")] {
        let whole = source(first, second, " - 3");
        let request = common::request(&whole, "reading.vast");
        let expression = result(&request);
        assert_eq!(expression["kind"], "binary", "{expression}");
        // The same places as a statement and the result `-3`.
        let split = source("", "", " - 3");
        let honest = common::request(&split, "reading.vast");
        let parts = common::flat_module(&mut honest.clone())["functions"][1]["body"].take();
        assert_eq!(parts["statements"][0]["kind"], "if", "{parts}");
        assert_eq!(common::kernel(&honest, "check")["ok"], true);
        let minus = whole.rfind('-').unwrap();
        let shift = whole.len() - split.len();
        let mut body = common::flat_module(&mut request.clone())["functions"][1]["body"].take();
        let mut negative = parts["result"].clone();
        for place in [&["span"][..], &["operand", "span"]] {
            let span = place
                .iter()
                .fold(&mut negative, |node, key| &mut node[*key]);
            for key in ["start", "end", "column"] {
                span[key] = json!(span[key].as_u64().unwrap() + shift as u64);
            }
        }
        assert_eq!(negative["span"]["start"], json!(minus), "{negative}");
        body["statements"] = json!([expression["left"]]);
        body["result"] = negative;
        let response = checked(body, &whole);
        assert_eq!(response["ok"], false, "{first}, {second}: {response}");
        assert!(
            response.to_string().contains("takes its value"),
            "{response}"
        );
        // The other way round, `-` takes no `Unit`.
        let mut body = parts.clone();
        let mut span = body["statements"][0]["span"].clone();
        span["end"] = body["result"]["span"]["end"].clone();
        body["result"] = json!({"kind": "binary", "op": "-", "left": body["statements"][0].take(),
            "right": body["result"]["operand"].take(), "span": span});
        body["statements"] = json!([]);
        let response = checked(body, &split);
        assert_eq!(response["diagnostics"][0]["code"], "E_TYPE", "{response}");
    }
}

#[test]
fn deep_and_large_loop_bodies_stop_at_the_documented_limits() {
    let nested = |depth: usize| {
        main(&format!(
            "let mut c = 0; {}c = c + 1;{}",
            (0..depth)
                .map(|i| format!("for i{i} in 0..2 {{ "))
                .collect::<String>(),
            " }".repeat(depth)
        ))
    };
    native(&nested(10), &[], exits(0), "nested.vast");
    reject(&nested(70), "E_LIMIT", "deep.vast");
    // Every path out of a loop carries all changed variables.
    let wide = |count: usize| {
        let each = |f: &dyn Fn(usize) -> String| (0..count).map(f).collect::<String>();
        main(&format!(
            "{} for i in 0..9 {{ {} }}",
            each(&|k| format!("let mut x{k} = 0; ")),
            each(&|k| format!("if i == {k} {{ x{k} = i; continue; }} "))
        ))
    };
    let output = {
        let scratch = Scratch::empty("wide loop");
        scratch.write("wide.vast", &wide(40));
        cli()
            .arg("check")
            .arg(scratch.0.join("wide.vast"))
            .output()
            .unwrap()
    };
    success(&output);
    reject(&wide(1200), "E_LIMIT", "wide.vast");
}

/// Every pass over a function body enters every place of a loop. A pass that
/// missed one would accept a recursion, a capture or a hidden name there, or
/// leave a lambda without its function.
#[test]
fn every_pass_over_a_body_enters_every_place_of_a_loop() {
    const PLACES: [&str; 13] = [
        "for i in @..3 { }",
        "for i in 0..=@ { }",
        "for i in 0..3 { let q = @; }",
        "let mut j = 0; while j < 3 && @ < 9 { j = j + 1; }",
        "let mut j = 0; while j < 3 { j = j + 1; let q = @; }",
        "loop { let q = @; break; }",
        "let q = loop { break @; };",
        "let mut q = @;",
        "let mut q = 0; q = @;",
        "let mut q = 0; q = loop { let r = @; break r; };",
        "if @ < 9 { let r = 1; }",
        "if true { let r = @; }",
        "if false { } else { let r = @; }",
    ];
    let mut accepted = String::from("fn twice(h: Fn<(Int), Int>, x: Int) -> Int { h(h(x)) }\n");
    for (index, place) in PLACES.iter().enumerate() {
        let recursive = format!(
            "fn f(n: Int) -> Int {{ {} n }} {}",
            place.replace('@', "f(n)"),
            main("")
        );
        let lambda = |value: &str| {
            main(&format!(
                "let y = 1; let g = fn(a: Int) -> Int {{ {} a }}; let z = g(1);",
                place.replace('@', value)
            ))
        };
        let inner = place.replace('@', "{ let g = fn(a: Int) -> Int { a + y }; g(1) }");
        for (source, code) in [
            (recursive, "E_RECURSION"),
            (lambda("y"), "E_CAPTURE"),
            (main(&format!("let y = 1; {inner}")), "E_CAPTURE"),
            (lambda("{ let y = 2; y }"), "E_SHADOW"),
        ] {
            reject(&source, code, "place.vast");
        }
        let lifted = place.replace('@', "{ let g = fn(a: Int) -> Int { a + 1 }; twice(g, x) }");
        accepted += &format!("fn f{index}(x: Int) -> Int {{ {lifted} x + {index} }}\n");
    }
    let calls: Vec<String> = (0..PLACES.len()).map(|i| format!("f{i}(1)")).collect();
    accepted += &format!("fn main() -> Int {{ println!({}); 0 }}", calls.join(" + "));
    // 13 ones and the sum of 0 to 12.
    native(&accepted, &[], prints(&["91"]), "places.vast");
}
