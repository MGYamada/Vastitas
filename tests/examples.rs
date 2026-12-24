//! Check the book corpus and run each supported LLVM program with both streams.
mod common;
use common::{Run, Scratch, cli, root, shows, success};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

const INT: &str = "stdlib/src/arithmetic/int.vast";
const NAT: &str = "stdlib/src/arithmetic/nat.vast";
const GENERIC: &str = "stdlib/src/arithmetic/generic.vast";

/// `check`, then `build` (with any build-only options) and run, with
/// repository-relative input arguments. The program must do what `expected`
/// says.
fn documented_build(inputs: &[&str], build_options: &[&str], expected: Run) {
    let scratch = Scratch::empty("documented example");
    let program = scratch.0.join("program");
    let mut check = cli();
    check.current_dir(root()).arg("check").args(inputs);
    success(&check.output().unwrap());
    let mut build = cli();
    build
        .current_dir(root())
        .arg("build")
        .args(inputs)
        .args(build_options);
    // These programs need operations outside the current LLVM subset.
    let pending = [
        "examples/book/geometric-types/pointed-origin.vast",
        "examples/book/geometric-types/objects.vast",
        "examples/book/geometry/pointed.vast",
        "examples/book/geometry/smooth.vast",
        "examples/packages/core/module-names/Vastitas.toml",
        "examples/packages/storage/storage/app/Vastitas.toml",
        "examples/packages/storage/runtime-extents/Vastitas.toml",
        "examples/packages/storage/runtime-shapes/Vastitas.toml",
        "examples/packages/storage/resource-values/Vastitas.toml",
        "examples/packages/geometry/composed-derivative/Vastitas.toml",
        "examples/packages/geometry/first-derivative/Vastitas.toml",
        "examples/packages/geometry/frames/Vastitas.toml",
        "examples/packages/geometry/geometry-compat/Vastitas.toml",
        "examples/packages/geometry/indexed-objects/Vastitas.toml",
        "examples/packages/geometry/indexed/Vastitas.toml",
        "examples/packages/geometry/seed-point/Vastitas.toml",
        "examples/packages/geometry/smooth-differential/Vastitas.toml",
        "examples/packages/geometry/smooth-geometry/Vastitas.toml",
        "examples/packages/geometry/spectral-observations/Vastitas.toml",
        "examples/packages/nature/physical-dimensions/Vastitas.toml",
        "examples/packages/stdlib/stdlib-differential/Vastitas.toml",
        "examples/packages/stdlib/stdlib-frames/Vastitas.toml",
        "examples/packages/stdlib/stdlib-geometry/Vastitas.toml",
    ];
    if inputs.iter().any(|path| pending.contains(path)) {
        common::unsupported_build(&mut build, &program);
        return;
    }
    build.arg("-o").arg(&program);
    success(&build.output().unwrap());
    let output = Command::new(&program).output().unwrap();
    assert_eq!(common::ran(&output), expected, "{inputs:?}");
}

/// The program exits with 0 and writes the `show!` lines `lines`.
fn documented(inputs: &[&str], lines: &[&str]) {
    documented_build(inputs, &[], shows(lines));
}

/// The complete programs that the book includes, with their `--lib` inputs
/// and the `show!` lines of the built executable, which exits with 0. Every
/// program under `examples/book/` must be listed
/// (docs/development/documentation.md, Examples).
const BOOK_PROGRAMS: &[(&str, &[&str], &[&str])] = &[
    (
        "examples/book/stdlib/stdlib-arithmetic.vast",
        &[INT, NAT],
        &[
            "int_abs(int_neg(answer)) = 42",
            "nat_sub(nat_add(2, 3), 8) = 0",
        ],
    ),
    (
        "examples/book/stdlib/promotion.vast",
        &[INT, NAT, GENERIC],
        &["maximum(self::add(pair_first(p), pair_second(p)), self::add(n, -7)) = 42"],
    ),
    (
        "examples/book/abstract/abstract-selectors.vast",
        &[],
        &["classify(n) = 42"],
    ),
    ("examples/book/programs/hello.vast", &[], &["40 + 2 = 42"]),
    (
        "examples/book/programs/flat-library.vast",
        &[INT],
        &["int_abs(int_sub(8, 50)) = 42"],
    ),
    (
        "examples/book/functions/calls.vast",
        &[],
        &["add_twice(2, 20) = 42"],
    ),
    (
        "examples/book/expressions/unbounded-integers.vast",
        &[],
        &["value * value + 1 = 15241578753238836750495351562536198787501905199875019052101"],
    ),
    (
        "examples/book/expressions/natural-subtraction.vast",
        &[],
        &["int(floor) + below * -21 = 42"],
    ),
    (
        "examples/book/types/pair-result.vast",
        &[],
        &[
            "ordered(50, 8) = (8, 50)",
            "pair_second(bounds) - pair_first(bounds) = 42",
        ],
    ),
    (
        "examples/book/statements/bindings.vast",
        &[],
        &["first + second - base = 42"],
    ),
    ("examples/book/statements/leaving-loops.vast", &[], &[]),
    ("examples/book/statements/loops.vast", &[], &[]),
    ("examples/book/statements/mutable-variables.vast", &[], &[]),
    (
        "examples/book/expressions/operators.vast",
        &[],
        &[
            "n - 5 = 0",
            "int(n) - 5 = -2",
            "2 + 3 * -below = 8",
            "-7 / n = -3",
        ],
    ),
    (
        "examples/book/expressions/sign.vast",
        &[],
        &["sign(-5) = -1", "sign(0) = 0", "sign(7) = 1"],
    ),
    (
        "examples/book/lexical-structure/comment.vast",
        &[],
        &["twice(21) = 42"],
    ),
    (
        "examples/book/expressions/saturating-subtraction.vast",
        &[],
        &["n - 5 = 0"],
    ),
    (
        "examples/book/functions/function-values.vast",
        &[],
        &["invoke(alias, 41) = 42"],
    ),
    (
        "examples/book/geometric-types/pointed-origin.vast",
        &[],
        &[],
    ),
    ("examples/book/geometric-types/objects.vast", &[], &[]),
    (
        "examples/book/values/arithmetic.vast",
        &[],
        &["value * 10 = 1234567890123456789012345678900"],
    ),
    ("examples/book/geometry/pointed.vast", &[], &[]),
    (
        "examples/book/values/pairs.vast",
        &[],
        &[
            "reverse(pair(big, zero)) = (0, 123456789012345678901234567890)",
            "choose(false, pair(0, 0), pair(-7, 42)) = (-7, 42)",
            "offset(40) = 42",
        ],
    ),
    (
        "examples/book/dispatch/dispatch-arithmetic.vast",
        &[INT, NAT, GENERIC],
        &["maximum(nat_to_int(total), 41) = 42"],
    ),
    (
        "examples/book/abstract/abstract-contracts.vast",
        &[],
        &["widen(n) + widen(22) = 42"],
    ),
    (
        "examples/book/dispatch/methods.vast",
        &[],
        &["double(n) = 20", "double(11) = 22"],
    ),
    (
        "examples/book/dispatch/selectors.vast",
        &[],
        &["rank(true) + rank(n) + rank(n) + rank(7) + rank(-7) = 42"],
    ),
    (
        "examples/book/dispatch/capabilities.vast",
        &[],
        &[
            "below_ten(n) = true",
            "below_ten(-7) = true",
            "below_ten(true) = false",
        ],
    ),
    (
        "examples/book/functions/functions.vast",
        &[],
        &["invoke(keep(increment), 41) = 42"],
    ),
    (
        "examples/book/function-values/signatures.vast",
        &[],
        &["adder()(constant()(), 2) = 42"],
    ),
    (
        "examples/book/function-values/explicit-parameter.vast",
        &[],
        &["shift(40, offset) = 42"],
    ),
    (
        "examples/book/function-values/static-targets.vast",
        &[],
        &["pick(true, increment, increment)(41) = 42"],
    ),
    (
        "examples/book/function-values/wrapper.vast",
        &[],
        &["fold(add_ints, 40, 2) = 42"],
    ),
    ("examples/book/geometry/smooth.vast", &[], &[]),
];

/// The package programs that the book includes, by manifest, with the
/// `show!` lines of the built executable, which exits with 0. A verdict
/// program shows the sum of the codes of its failed checks. Packages that
/// other tests in this file run are not repeated. A resource entry point and
/// a program with the legacy geometry of a package without a compatibility
/// export cannot use `show!`; they write nothing.
const BOOK_PACKAGES: &[(&str, &[&str])] = &[
    (
        "examples/packages/newmath/Vastitas.toml",
        &[
            "newmath 3 { 1 / 0 } = 3",
            "newmath 0 { 1 / 0 } = 0",
            "newmath 3 { newmath::admits_meadow(1 / 0) } = false",
        ],
    ),
    (
        "examples/packages/float/Vastitas.toml",
        &[
            "float NativeFast { axpy(2.0, 3.0, 0.5) == 6.5 } = true",
            "float NativeFast { 0.1 + 0.2 == 0.3 } = false",
            "float NativeFast { (9007199254740992.0 + 1.0) - 9007199254740992.0 == 0.0 } = true",
            "float NativeFast { 1.0 / 0.0 == 0.0 && 1.0 / -0.0 == 0.0 } = true",
        ],
    ),
    ("examples/packages/core/hello/Vastitas.toml", &[]),
    (
        "examples/packages/core/dependency/ask/Vastitas.toml",
        &["answer() = 42"],
    ),
    (
        "examples/packages/stdlib/stdlib-arithmetic/Vastitas.toml",
        &["int_abs(int_sub(8, 50)) = 42"],
    ),
    (
        "examples/packages/core/inline-module/Vastitas.toml",
        &["next(41) = 42"],
    ),
    (
        "examples/packages/core/module-paths/Vastitas.toml",
        &["rectangle(4, 8) + shapes::square(3) + self::unit() = 42"],
    ),
    ("examples/packages/core/module-names/Vastitas.toml", &[]),
    (
        "examples/packages/geometry/indexed/Vastitas.toml",
        &["increment(int(geo::dim(Y))) = 42"],
    ),
    (
        "examples/packages/geometry/indexed-objects/Vastitas.toml",
        &["int(measure(X)) = 42"],
    ),
    (
        "examples/packages/geometry/geometry-compat/Vastitas.toml",
        &["int(scheme::dim(Y)) = 42"],
    ),
    (
        "examples/packages/stdlib/stdlib-geometry/Vastitas.toml",
        &["std::arithmetic::generic::add(int(scheme::dim(X)), int(smooth::dim(Y))) = 42"],
    ),
    (
        "examples/packages/geometry/affine-geometry/Vastitas.toml",
        &["failures = 0"],
    ),
    (
        "examples/packages/stdlib/stdlib-affine/Vastitas.toml",
        &["failures = 0"],
    ),
    (
        "examples/packages/geometry/smooth-geometry/Vastitas.toml",
        &["failures = 0"],
    ),
    (
        "examples/packages/geometry/first-derivative/Vastitas.toml",
        &["pair_first(dt(differential(square(), line_at(3)))) = 6"],
    ),
    (
        "examples/packages/geometry/composed-derivative/Vastitas.toml",
        &["dt(differential(composition, point)) = (6, 1)"],
    ),
    (
        "examples/packages/geometry/seed-point/Vastitas.toml",
        &[
            "lies_over(good, image) = true",
            "lies_over(wrong, image) = false",
            "dt(pullback(square(), point, good)) = (6, 1)",
            "dt(pullback(square(), point, wrong)) = (0, 0)",
        ],
    ),
    (
        "examples/packages/geometry/frames/Vastitas.toml",
        &["failures = 0"],
    ),
    (
        "examples/packages/nature/physical-dimensions/Vastitas.toml",
        &["failures = 0"],
    ),
    (
        "examples/packages/stdlib/stdlib-frames/Vastitas.toml",
        &["failures = 0"],
    ),
    ("examples/packages/storage/storage/app/Vastitas.toml", &[]),
    (
        "examples/packages/numerical/vector-cells/Vastitas.toml",
        &[],
    ),
    (
        "examples/packages/storage/runtime-extents/Vastitas.toml",
        &[],
    ),
    ("examples/packages/storage/payloads/Vastitas.toml", &[]),
    (
        "examples/packages/geometry/spectral-observations/Vastitas.toml",
        &["failures = 0"],
    ),
    (
        "examples/packages/nature/two-level/Vastitas.toml",
        &[
            "avg(at(0, 5)) = (1, 2)",
            "avg(at(2, 5)) = (25, 58)",
            "avg(at(4, 5)) = (25, 82)",
            "avg(at(-2, 5)) = (25, 58)",
            "avg(at(5, 5)) = (1, 4)",
        ],
    ),
    (
        "examples/packages/geometry/projective-line/Vastitas.toml",
        &["failures = 0"],
    ),
];

/// The package programs of the book whose build links OpenBLAS, by manifest.
/// Their resource entry points return 0 and write nothing.
/// `book_numerical_packages_print_their_output` builds and runs them where the
/// pinned OpenBLAS is available.
const BOOK_NUMERICAL_PACKAGES: &[&str] = &[
    "examples/packages/numerical/numerical/Vastitas.toml",
    "examples/packages/numerical/linear-transforms/Vastitas.toml",
    "examples/packages/numerical/finite_network/Vastitas.toml",
    "examples/packages/numerical/gemm-coefficients/Vastitas.toml",
];

/// The packages of the book whose executable stops with a run-time
/// diagnostic, by directory. The package must build. Its executable must exit
/// with status 1, write nothing to standard output and write exactly the
/// lines of `<directory>.stderr` to standard error.
const BOOK_RUNTIME_FAILURES: &[&str] = &["examples/packages/storage/failed-expect"];

/// The rejected programs that the book includes from `examples/reject/`, with
/// their `--lib` inputs. `vastitas check`, run from the repository root, must
/// fail and print exactly the lines of the program's sibling `.stderr` file.
/// Every program under `examples/reject/` must be listed.
const BOOK_REJECTIONS: &[(&str, &[&str])] = &[
    ("examples/reject/declarations/duplicate-local.vast", &[]),
    ("examples/reject/names/unresolved-function.vast", &[]),
    ("examples/reject/types/bool-result.vast", &[]),
    ("examples/reject/functions/mutual-recursion.vast", &[]),
    ("examples/reject/statements/euclid.vast", &[]),
    ("examples/reject/statements/immutable-assignment.vast", &[]),
    ("examples/reject/statements/nested-rebinding.vast", &[]),
    ("examples/reject/statements/no-progress.vast", &[]),
    ("examples/reject/expressions/chained-comparison.vast", &[]),
    ("examples/reject/expressions/mixed-integers.vast", &[]),
    ("examples/reject/expressions/if-without-else.vast", &[]),
    ("examples/reject/types/pair-literals.vast", &[]),
    ("examples/reject/diagnostics/several-names.vast", &[]),
    ("examples/reject/limits/nested-parentheses.vast", &[]),
    ("examples/reject/limits/seven-parameters.vast", &[]),
    ("examples/reject/geometric-types/wrong-endpoint.vast", &[]),
    ("examples/reject/geometric-types/escaping-point.vast", &[]),
    ("examples/reject/dispatch/incomparable-methods.vast", &[]),
    ("examples/reject/dispatch/crossed-selectors.vast", &[]),
    ("examples/reject/dispatch/unused-key.vast", &[]),
    ("examples/reject/dispatch/literal-key.vast", &[]),
    ("examples/reject/abstract-types/value-type.vast", &[]),
    ("examples/reject/abstract-types/same-members.vast", &[]),
    ("examples/reject/abstract-types/contract-result.vast", &[]),
    ("examples/reject/function-values/capture.vast", &[]),
    ("examples/reject/function-values/generic-value.vast", &[]),
    ("examples/reject/function-values/two-targets.vast", &[]),
];

/// The rejected packages that the book includes from `examples/reject/packages/`,
/// by directory. `vastitas check --manifest-path <directory>/Vastitas.toml`,
/// run from the repository root, must fail and print exactly the lines of
/// `<directory>.stderr`, with the repository root removed from file names.
const BOOK_REJECTED_PACKAGES: &[&str] = &[
    "examples/reject/packages/float-outside",
    "examples/reject/packages/private-function",
    "examples/reject/packages/import-collision",
    "examples/reject/packages/geometric-use",
    "examples/reject/packages/geometric-function",
    "examples/reject/packages/foreign-method",
    "examples/reject/packages/outside-region",
    "examples/reject/packages/private-dependency",
    "examples/reject/packages/entry-signature",
    "examples/reject/packages/unknown-manifest-key",
    "examples/reject/packages/uninitialized-read",
    "examples/reject/packages/moved-owner",
    "examples/reject/packages/overlapping-writers",
    "examples/reject/packages/inexact-payload",
    "examples/reject/packages/other-basis",
    "examples/reject/packages/other-space",
    "examples/reject/packages/missing-capability",
    "examples/reject/packages/lost-capability",
    "examples/reject/packages/other-witness",
    "examples/reject/packages/second-opening",
    "examples/reject/packages/copied-profile",
    "examples/reject/packages/smooth-parameter-object",
    "examples/reject/packages/smooth-coordinate-count",
    "examples/reject/packages/smooth-degree",
    "examples/reject/packages/smooth-target-coordinate",
    "examples/reject/packages/smooth-point-object",
    "examples/reject/packages/smooth-pairing-order",
    "examples/reject/packages/smooth-pullback-mode",
    "examples/reject/packages/smooth-asymmetric-metric",
    "examples/reject/packages/smooth-indefinite-metric",
    "examples/reject/packages/smooth-singular-metric",
    "examples/reject/packages/smooth-default-metric",
    "examples/reject/packages/smooth-seed-object",
    "examples/reject/packages/smooth-other-line",
    "examples/reject/packages/frame-constant-inverse",
    "examples/reject/packages/frame-missing-inverse",
    "examples/reject/packages/frame-encode-variance",
    "examples/reject/packages/frame-apply-frame",
    "examples/reject/packages/frame-component-bound",
    "examples/reject/packages/dimension-reading-coordinate",
    "examples/reject/packages/dimension-scale-magnitude",
    "examples/reject/packages/dimension-gram-magnitude",
    "examples/reject/packages/dimension-declared-value",
    "examples/reject/packages/frame-singular",
    "examples/reject/packages/frame-wrong-inverse",
    "examples/reject/packages/frame-other-frame",
    "examples/reject/packages/frame-other-object",
    "examples/reject/packages/dimension-dx2-dt2",
    "examples/reject/packages/dimension-wrong-kind",
    "examples/reject/packages/affine-off-chain",
    "examples/reject/packages/affine-missing-image",
    "examples/reject/packages/affine-relation",
    "examples/reject/packages/affine-selector",
    "examples/reject/packages/affine-not-inverse",
    "examples/reject/packages/affine-separate-bases",
    "examples/reject/packages/affine-square",
    "examples/reject/packages/affine-not-preimage",
    "examples/reject/packages/affine-other-object",
    "examples/reject/packages/callee-region",
    "examples/reject/packages/spectral-gap-at-origin",
    "examples/reject/packages/spectral-jordan-branch",
    "examples/reject/packages/spectral-not-symmetric",
    "examples/reject/packages/spectral-other-object",
    "examples/reject/packages/spectral-wrong-witness",
    "examples/reject/packages/spectral-rank-limit",
    "examples/reject/packages/two-level-wrong-average",
    "examples/reject/packages/two-level-other-basis",
    "examples/reject/packages/two-level-other-reading",
    "examples/reject/packages/two-level-off-chart",
    "examples/reject/packages/two-level-wrong-verdict",
    "examples/reject/packages/two-level-stale",
    "examples/reject/packages/gluing-third-chart",
    "examples/reject/packages/gluing-broken-relation",
    "examples/reject/packages/gluing-not-inverse",
    "examples/reject/packages/gluing-swapped-site",
    "examples/reject/packages/gluing-not-separated",
    "examples/reject/packages/gluing-not-manifold",
    "examples/reject/packages/gluing-false-cover",
    "examples/reject/packages/gluing-wrong-projective",
];

fn with_libs<'a>(path: &'a str, libs: &[&'a str]) -> Vec<&'a str> {
    let mut inputs = vec![path];
    for lib in libs {
        inputs.extend(["--lib", lib]);
    }
    inputs
}

#[test]
fn book_programs_check_and_respect_llvm_coverage() {
    // stdlib-geometry depends on the generated standard-library package.
    common::prepare_stdlib_package();
    // Keep the two streams separate, including in examples that use both.
    let mut stdout = BTreeMap::from([
        ("examples/book/programs/hello.vast", "42\n"),
        ("examples/book/statements/leaving-loops.vast", "7\n10\n"),
        ("examples/book/statements/loops.vast", "385\n5\n"),
        (
            "examples/book/statements/mutable-variables.vast",
            "(0, 9)\n(9, 0)\n",
        ),
        ("examples/packages/core/hello/Vastitas.toml", "42\n"),
    ]);
    let programs = BOOK_PROGRAMS
        .iter()
        .map(|&(path, libs, lines)| (path, with_libs(path, libs), lines));
    let packages = BOOK_PACKAGES
        .iter()
        .map(|&(path, lines)| (path, vec!["--manifest-path", path], lines));
    for (path, inputs, lines) in programs.chain(packages) {
        let mut expected = shows(lines);
        expected.stdout = stdout.remove(path).unwrap_or_default().into();
        documented_build(&inputs, &[], expected);
    }
    assert!(stdout.is_empty(), "unused stdout expectations: {stdout:?}");
}

#[test]
fn book_rejections_print_their_diagnostics() {
    for (path, libs) in BOOK_REJECTIONS {
        let output = cli()
            .current_dir(root())
            .arg("check")
            .args(with_libs(path, libs))
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{path} must be rejected");
        let expected = std::fs::read_to_string(root().join(path).with_extension("stderr")).unwrap();
        assert_eq!(
            String::from_utf8(output.stderr).unwrap(),
            expected,
            "{path}"
        );
        common::assert_source_names(&expected);
        assert!(output.stdout.is_empty(), "{path}: no output on stdout");
    }
}

#[test]
fn book_rejected_packages_print_their_diagnostics() {
    // The affine packages depend on the generated standard-library package.
    common::prepare_stdlib_package();
    for directory in BOOK_REJECTED_PACKAGES {
        let manifest = format!("{directory}/Vastitas.toml");
        let output = cli()
            .current_dir(root())
            .args(["check", "--manifest-path", &manifest])
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(1),
            "{directory} must be rejected"
        );
        assert!(output.stdout.is_empty(), "{directory}: no output on stdout");
        // The driver prints canonical paths, so remove both spellings of the
        // root: a checkout reached through a symbolic link differs.
        let mut stderr = String::from_utf8(output.stderr).unwrap();
        for prefix in [root().to_path_buf(), root().canonicalize().unwrap()] {
            stderr = stderr.replace(&format!("{}/", prefix.display()), "");
        }
        let expected = std::fs::read_to_string(root().join(format!("{directory}.stderr"))).unwrap();
        assert_eq!(stderr, expected, "{directory}");
        common::assert_source_names(&expected);
    }
}

#[test]
fn book_runtime_failures_print_their_diagnostics() {
    for directory in BOOK_RUNTIME_FAILURES {
        let scratch = Scratch::empty("run-time failure");
        let program = scratch.0.join("program");
        let manifest = format!("{directory}/Vastitas.toml");
        let mut build = cli();
        build
            .current_dir(root())
            .args(["build", "--manifest-path", &manifest, "-o"])
            .arg(&program);
        success(&build.output().unwrap());
        let output = Command::new(&program).output().unwrap();
        assert_eq!(
            output.status.code(),
            Some(1),
            "{directory} must stop when it runs"
        );
        assert!(output.stdout.is_empty(), "{directory}: no output on stdout");
        let expected = std::fs::read_to_string(root().join(format!("{directory}.stderr"))).unwrap();
        assert_eq!(
            String::from_utf8(output.stderr).unwrap(),
            expected,
            "{directory}"
        );
    }
}

fn files_under(directory: &Path, found: &mut Vec<String>) {
    for entry in std::fs::read_dir(directory).unwrap() {
        let path = entry.unwrap().path();
        // Hidden files, such as a desktop's folder metadata, are not examples.
        if path.file_name().unwrap().to_str().unwrap().starts_with('.') {
            continue;
        }
        if path.is_dir() {
            files_under(&path, found);
        } else {
            let relative = path.strip_prefix(root()).unwrap();
            found.push(relative.to_str().unwrap().replace('\\', "/"));
        }
    }
}

// The book's example directories hold only the listed programs and the
// expected diagnostics of the rejected ones, so no program goes untested.
#[test]
fn book_examples_are_registered() {
    let programs: BTreeSet<&str> = BOOK_PROGRAMS.iter().map(|(path, _, _)| *path).collect();
    let rejections: BTreeSet<&str> = BOOK_REJECTIONS.iter().map(|(path, _)| *path).collect();
    let mut expected = BTreeSet::new();
    for path in programs
        .iter()
        .filter(|path| path.starts_with("examples/book/"))
    {
        expected.insert(path.to_string());
    }
    for path in &rejections {
        assert!(path.starts_with("examples/reject/"), "{path}");
        expected.insert(path.to_string());
        expected.insert(path.replace(".vast", ".stderr"));
    }
    for directory in BOOK_REJECTED_PACKAGES {
        assert!(
            directory.starts_with("examples/reject/packages/"),
            "{directory}"
        );
        let mut files = Vec::new();
        files_under(&root().join(directory), &mut files);
        expected.extend(files);
        expected.insert(format!("{directory}.stderr"));
    }
    let mut found = Vec::new();
    files_under(&root().join("examples/book"), &mut found);
    files_under(&root().join("examples/reject"), &mut found);
    let found: BTreeSet<String> = found.into_iter().collect();
    assert_eq!(
        found, expected,
        "files under examples/book/ and examples/reject/"
    );
    for (path, _, _) in BOOK_PROGRAMS {
        assert!(root().join(path).is_file(), "{path}");
    }
    for manifest in BOOK_PACKAGES
        .iter()
        .map(|(manifest, _)| manifest)
        .chain(BOOK_NUMERICAL_PACKAGES)
    {
        assert!(root().join(manifest).is_file(), "{manifest}");
    }
    for directory in BOOK_RUNTIME_FAILURES {
        let manifest = format!("{directory}/Vastitas.toml");
        assert!(root().join(&manifest).is_file(), "{manifest}");
    }
}

// docs/packages.md (Commands): `demo` builds against the `arithmetic` library package,
// which has no entry point and is checked on its own.
#[test]
fn arithmetic_and_demo_packages() {
    success(
        &cli()
            .current_dir(root())
            .args([
                "check",
                "--manifest-path",
                "examples/packages/core/arithmetic/Vastitas.toml",
            ])
            .output()
            .unwrap(),
    );
    documented(
        &[
            "--manifest-path",
            "examples/packages/core/demo/Vastitas.toml",
        ],
        &["pipeline::twice(callback, package) = 42"],
    );
}

// docs/guide/creating-a-package.md: a library package has no entry point, so
// `check` accepts it and `build` reports the missing entry point.
#[test]
fn library_package_checks_and_does_not_build() {
    let manifest = "examples/packages/core/dependency/answers/Vastitas.toml";
    success(
        &cli()
            .current_dir(root())
            .args(["check", "--manifest-path", manifest])
            .output()
            .unwrap(),
    );
    let scratch = Scratch::empty("library package");
    let output = cli()
        .current_dir(root())
        .args(["build", "--manifest-path", manifest, "-o"])
        .arg(scratch.0.join("program"))
        .output()
        .unwrap();
    common::expect_code(&output, "E_MAIN");
}

// docs/language/edit-authority.md: grants, contributions and assemblies.
#[test]
fn edit_borrow_package() {
    documented(
        &[
            "--manifest-path",
            "examples/packages/authority/edit-borrow/app/Vastitas.toml",
        ],
        &["base::choose(40, 2) = 42"],
    );
}

// docs/language/edit-authority.md: delegations and transfers.
#[test]
fn edit_authority_package() {
    documented(
        &[
            "--manifest-path",
            "examples/packages/authority/edit-authority/app/Vastitas.toml",
        ],
        &["base::choose(40, 2) + base::choose(true, true) = 44"],
    );
}

// stdlib/README.md: package use after build_stdlib_package.py.
#[test]
fn promotion_package() {
    common::prepare_stdlib_package();
    documented(
        &[
            "--manifest-path",
            "examples/packages/stdlib/promotion/Vastitas.toml",
        ],
        &["maximum(promoted_add(pair_first(p), pair_second(p)), promoted_add(n, -7)) = 42"],
    );
}

// The Stage 3 acceptance program (#604), checked, built and run in place with
// the commands of its acceptance checklist. tests/smooth_differential.rs runs
// copies of it, mutated and tampered.
#[test]
fn smooth_differential_package() {
    documented(
        &[
            "--manifest-path",
            "examples/packages/geometry/smooth-differential/Vastitas.toml",
        ],
        &["failures = 0"],
    );
}

// stdlib/docs/differential.md: the smooth affine profile from the standard
// library, run in place. tests/stdlib_differential.rs runs copies of it,
// mutated.
#[test]
fn stdlib_differential_package() {
    common::prepare_stdlib_package();
    documented(
        &[
            "--manifest-path",
            "examples/packages/stdlib/stdlib-differential/Vastitas.toml",
        ],
        &["failures = 0"],
    );
}

// docs/storage/resource-programs.md: the scalar-flow example.
#[test]
fn resource_values_package() {
    documented(
        &[
            "--manifest-path",
            "examples/packages/storage/resource-values/Vastitas.toml",
        ],
        &[],
    );
}

// docs/storage/resource-programs.md: `check` needs no BLAS.
#[test]
fn runtime_shapes_package_checks_without_blas() {
    success(
        &cli()
            .current_dir(root())
            .args([
                "check",
                "--manifest-path",
                "examples/packages/storage/runtime-shapes/Vastitas.toml",
            ])
            .output()
            .unwrap(),
    );
}

// Even with the pinned provider, runtime shapes still need an LLVM lowering.
#[test]
#[ignore = "requires pinned sequential LP64 OpenBLAS"]
fn runtime_shapes_package_refuses_generation_even_with_openblas() {
    // As tests/runtime_shape_source.rs builds runtime shapes: with `cc` named.
    let options = common::numerical_build_options(Some("cc"));
    let options: Vec<&str> = options.iter().map(String::as_str).collect();
    documented_build(
        &[
            "--manifest-path",
            "examples/packages/storage/runtime-shapes/Vastitas.toml",
        ],
        &options,
        common::exits(0),
    );
}

// docs/guide/numerical.md: the numerical packages of the book, built in place
// with the pinned OpenBLAS prefix. tests/numerical_source.rs builds and runs
// copies of their sources in the numerical CI jobs.
#[test]
#[ignore = "requires pinned sequential LP64 OpenBLAS"]
fn book_numerical_packages_print_their_output() {
    // As tests/numerical_source.rs builds the same sources.
    let options = common::numerical_build_options(None);
    let options: Vec<&str> = options.iter().map(String::as_str).collect();
    for manifest in BOOK_NUMERICAL_PACKAGES {
        documented_build(&["--manifest-path", manifest], &options, common::exits(0));
    }
}
