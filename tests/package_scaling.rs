//! The time to read a package grows with its size and not with the square of
//! it. This is a separate test binary, so no concurrent test perturbs the
//! timing. Every input ends in an error of the frontend, so no kernel runs.
mod common;

use common::{Scratch, expect_code};
use std::time::{Duration, Instant};

const MANIFEST: &str =
    "[package]\nedition = \"2026\"\nname = \"app\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n";
const MAIN: &str = "fn main() -> Int { 0 }\n";

/// A manifest and a root module.
type Package = (String, String);

/// Checks that `large` takes less than `factor` times as long as `small`.
#[track_caller]
fn compare(name: &str, code: &str, factor: u32, small: Package, large: Package) {
    let time = |(manifest, main): &Package| {
        let s = Scratch::empty("package scaling");
        s.write("Vastitas.toml", manifest);
        s.write("main.vast", main);
        s.write("dep/Vastitas.toml", &MANIFEST.replace("app", "dep"));
        s.write("dep/main.vast", "fn main() -> Int { println!(1); 0 }");
        let start = Instant::now();
        let output = s.check_manifest("Vastitas.toml");
        let elapsed = start.elapsed();
        expect_code(&output, code);
        elapsed
    };
    // Alternate the measurements and keep the fastest of each.
    let mut fastest = [Duration::MAX; 2];
    for _ in 0..2 {
        for (fastest, package) in fastest.iter_mut().zip([&small, &large]) {
            *fastest = (*fastest).min(time(package));
        }
    }
    eprintln!("{name}: {fastest:?}");
    assert!(fastest[1] < fastest[0] * factor, "{name}: {fastest:?}");
}

/// Four times the size takes four times as long, or sixteen times when each
/// part costs a copy of the parts before it.
#[track_caller]
fn grows(name: &str, code: &str, count: usize, package: impl Fn(usize) -> Package) {
    compare(name, code, 8, package(count), package(4 * count));
}

fn repeat(count: usize, part: impl Fn(usize) -> String) -> String {
    (0..count).map(part).collect()
}

#[test]
fn lists_and_tables_grow_in_place() {
    let manifest = |first: &'static str, part: fn(usize) -> String| {
        move |count| {
            (
                format!("{MANIFEST}{first}{}", repeat(count, part)),
                MAIN.into(),
            )
        }
    };
    let list = |_| "[[a]]\n".into();
    let table = |i| format!("[a.b{i}]\n");
    grows("tables of a list", "E_MANIFEST", 40_000, manifest("", list));
    for (name, first) in [
        ("tables in a table", "[a]\n"),
        ("tables in the last table of a list", "[[a]]\n"),
    ] {
        grows(name, "E_MANIFEST", 20_000, manifest(first, table));
    }
    grows("statements", "E_RESOURCE_LIMIT", 32_768, |count| {
        let statements = "drop(a);".repeat(count);
        let main = format!("resource fn g() -> Int {{ {statements} value {{ 0 }} }}\n{MAIN}");
        (MANIFEST.into(), main)
    });
}

/// The order of the aliases is the worst one for a quicksort that takes the
/// median of the first, the middle and the last item.
#[test]
fn no_order_of_the_dependencies_is_slow() {
    grows("dependencies", "E_INPUT", 30_000, |count| {
        let half = count / 2;
        let mut order = vec![0; count];
        for i in 1..=half {
            if i % 2 == 1 {
                (order[i - 1], order[i]) = (i, half + i);
            }
            order[half + i - 1] = 2 * i;
        }
        let dependencies = repeat(count, |i| {
            format!("d{:07} = {{ path = \"x\" }}\n", order[i])
        });
        (
            format!("{MANIFEST}[dependencies]\n{dependencies}"),
            MAIN.into(),
        )
    });
}

/// Each method of the root module looks for its name among the aliases of the
/// dependencies (#1181). The `println!` of the dependency is an error after
/// every name is resolved.
#[test]
fn many_methods_and_aliases_of_one_dependency_are_not_compared_in_pairs() {
    grows("methods and aliases", "E_UNSUPPORTED", 8_000, |count| {
        let aliases = repeat(count, |i| format!("a{i:05} = {{ path = \"dep\" }}\n"));
        let methods = repeat(count, |i| format!("fn f{i:05}(x: Number) -> Int {{ 0 }}\n"));
        (
            format!("{MANIFEST}[dependencies]\n{aliases}"),
            methods + MAIN,
        )
    });
}

/// The kernel names a role of the geometry by its place in the manifest.
#[test]
fn one_pass_places_every_role_of_the_geometry() {
    let mut geometry = String::from("[geometry_compat]\n");
    for key in ["point", "morphism", "pointed", "compose", "apply"] {
        geometry += &format!("{key} = \"f\"\n");
    }
    for setting in ["scheme", "smooth"] {
        geometry += &format!("[geometry_compat.{setting}]\n");
        for key in [
            "domain",
            "marker",
            "base_object",
            "affine",
            "base",
            "origin",
            "identity",
        ] {
            geometry += &format!("{key} = \"f\"\n");
        }
        geometry += "dimension = \"f\"\n";
    }
    let package = |end: &str| {
        (
            format!("{MANIFEST}{}{end}", "\n".repeat(8 << 20)),
            "fn".into(),
        )
    };
    compare("roles", "E_PARSE", 4, package(""), package(&geometry));
}

/// A `-` before a block starts a search for the end of the block, because the
/// block can belong to `newmath -1 { … }`.
#[test]
fn nested_blocks_are_not_searched_at_each_level() {
    let nested = |open: &str, close: &str| {
        let ones = "1,".repeat(100_000);
        let body = format!("{}f({ones}1){}", open.repeat(60), close.repeat(60));
        (
            MANIFEST.into(),
            format!("fn main() -> Int {{ {body} }}\n}}"),
        )
    };
    let plain = || nested("if a == b { ", " } else { 1 }");
    for (name, open, close) in [
        ("signed operands", "if a == b - 1 { ", " } else { 1 }"),
        (
            "operands of the name",
            "if a == newmath - 1 { ",
            " } else { 1 }",
        ),
        ("signed headers", "newmath -x { ", " }"),
    ] {
        compare(name, "E_PARSE", 4, plain(), nested(open, close));
    }
}
