//! The LLVM modules and the native results of scalar-only, static and dynamic
//! resource entries.
mod common;
use common::{Lowered, Scratch, captured_wire, cli, success};
use std::path::PathBuf;

/// The reproduction of #681.
const SCALAR: &str = "resource fn main() -> Int { value { 42 } }";
/// Every scalar statement of a resource function: values, a branch on a
/// scalar slot, a literal branch and a call of a scalar resource function.
/// None is an operation on an arena. The entry returns 42.
const SCALAR_FLOW: &str = "resource fn pick(flag: Bool, base: Int) -> Int {
    let next: Int = value { base + 1 };
    value { if flag { next } else { base } }
}
resource fn main() -> Int {
    let flag: Bool = value { true };
    let base: Int = value { 40 };
    if flag {
        let unused: Int = value { base + 100 };
    } else {
    }
    if true {} else {}
    let picked: Int = call pick(flag, base) -> ();
    value { picked + 1 }
}";
/// Each value call passes the scalar bindings that its block names (#797).
const SCALAR_FLOW_CALLS: [&str; 4] = [
    "%b1v2 = call ptr @vq_f2(ptr %b1v0)",
    "%b6v2 = call ptr @vq_f0(ptr %b6v0)",
    "%b6v3 = call ptr @vq_f1(i32 %b6v1, ptr %b6v0, ptr %b6v2)",
    "%b6v4 = call ptr @vq_f3(ptr %b6v3)",
];

/// Numerical declarations without an allocation. Spaces and bases are
/// nominal metadata of the checker and lower to no instruction, so the entry
/// has the module of `SCALAR`.
const DECLARATIONS: &str = "mod profiles;
resource fn main() -> Int {
    space u = linear(profiles::RealSmooth, 2);
    space v = linear(profiles::RealSmooth, 3);
    basis bu = basis(u);
    basis bv = basis(v);
    value { 42 }
}";
const PROFILES: &str =
    include_str!("../examples/packages/numerical/numerical/src/profiles/mod.vast");

/// Operations on a statically sized allocation.
const STATIC: &str = "    allocate data: F64<RR>[1];
    borrow output = write(data, layout(0, 1, 1, 1, false));
    store(output, 0, 0, f64_bits(4631107791820423168));
    release(output);
    borrow input = read(data, layout(0, 1, 1, 1, false));
    expect(input, 0, 0, f64_bits(4631107791820423168));
    release(input);
    drop(data);
";
const STATIC_CALLS: [&str; 4] = [
    "@vq_storage_allocate(ptr %arena, i64 0, i64 0, i64 1)",
    "@vq_storage_store(ptr %arena, i64 0, i64 0, i64 1, i64 1, i64 1, i64 0, i64 0, i64 0, i64 0, \
     i64 4631107791820423168, i64 0)",
    "@vq_storage_expect(ptr %arena, i64 0, i64 0, i64 1, i64 1, i64 1, i64 0, i64 0, i64 0, i64 0, \
     i64 4631107791820423168, i64 0, ptr @vq_at2)",
    "@vq_storage_drop(ptr %arena, i64 0)",
];

/// Operations on an allocation whose extent is a scalar slot.
const SHAPED: &str = "    let n: Nat = value { 2 + 1 };
    runtime_allocate dynamic: F64<RR>[n] runtime_layout(n, 1, n, false);
    runtime_borrow target = write(dynamic);
    runtime_fill(target, f64_bits(4607182418800017408));
    runtime_release(target);
    runtime_drop(dynamic);
";

/// A branch on a scalar slot. It lowers to the markers of a branch alone.
const SCALAR_BRANCH: &str = "    let flag: Bool = value { true };
    if flag {
        let unused: Int = value { 1 };
    } else {
    }
";

fn entry(body: &str) -> String {
    format!("resource fn main() -> Int {{\n{body}    value {{ 42 }}\n}}\n")
}

fn package(source: &str) -> Scratch {
    let s = Scratch::empty("resource entry runtime");
    s.write(
        "Vastitas.toml",
        "[package]\nedition = \"2026\"\nname = \"entry\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n",
    );
    s.write("main.vast", source);
    // The module that `DECLARATIONS` declares; no other source names it.
    s.write("profiles/mod.vast", PROFILES);
    s
}

fn manifest(s: &Scratch) -> PathBuf {
    s.0.join("Vastitas.toml")
}

/// The module of the request that the frontend sends for `s`.
fn lower(s: &Scratch) -> Lowered {
    common::lowered(captured_wire(
        common::manifest_command("check", manifest(s)),
        common::CURRENT_PROTOCOL,
    ))
}

/// The calls of the program with this text in their callee, in order.
fn calls<'a>(program: &'a Lowered, callee: &str) -> Vec<&'a str> {
    let entry = program.functions().pop().unwrap();
    entry
        .lines()
        .map(str::trim_start)
        .filter(|line| line.contains(" call ") && line.contains(callee))
        .collect()
}

// The module and the runtime parts of an entry without an operation on an
// arena. The checker accepts it as before.
#[test]
fn scalar_only_entry_emits_its_value_flow_and_requires_no_storage_runtime() {
    let checked = |source: &str| {
        let s = package(source);
        success(
            &cli()
                .args(["check", "--manifest-path"])
                .arg(manifest(&s))
                .output()
                .unwrap(),
        );
        let program = lower(&s);
        for absent in ["storage", "arena", "vq_at", "%done"] {
            assert!(!program.ir.contains(absent), "{absent}: {}", program.ir);
        }
        program
    };
    // The entry is one exit status.
    let scalar = checked(SCALAR);
    assert!(scalar.runtime.is_empty(), "{:?}", scalar.runtime);
    assert_eq!(
        scalar.functions(),
        ["i32 @vq_f0() {\n; block ()\nb0:\n  %b0v0 = sub i32 42, 0 ; status 42\n  ret i32 %b0v0"]
    );
    assert_eq!(checked(DECLARATIONS).ir, scalar.ir);
    // The value calls, the two branches and the result, directly in the entry.
    let flow = checked(SCALAR_FLOW);
    assert_eq!(flow.runtime, ["exact"]);
    assert_eq!(flow.functions().len(), 5);
    assert_eq!(calls(&flow, " @vq_f"), SCALAR_FLOW_CALLS);
    let entry = flow.functions()[4];
    assert_eq!(entry.matches(" = icmp ").count(), 2, "{entry}");
    assert!(entry.ends_with("  ret ptr %b6v4"), "{entry}");
}

// An entry with an operation on an arena keeps the storage runtime. Its
// operations share one arena, which `main` creates and closes.
#[test]
fn entries_with_storage_operations_keep_their_arenas_and_the_storage_runtime() {
    let nested = format!("{STATIC}{SHAPED}");
    // The branch adds no operation on the arena.
    let branched = format!("{SCALAR_BRANCH}{SHAPED}");
    let shaped = ["exact", "storage"];
    for (body, runtime, operations) in [
        (STATIC, &["storage"][..], 4),
        (SHAPED, &shaped, 3),
        (nested.as_str(), &shaped, 7),
        (branched.as_str(), &shaped, 3),
    ] {
        let program = lower(&package(&entry(body)));
        assert_eq!(program.runtime, runtime);
        assert_eq!(calls(&program, " @vq_storage_").len(), operations);
        // A false guard on a runtime extent or on its layout calls no operation.
        assert_eq!(
            program.count("vq_storage_refuse"),
            2 * usize::from(body != STATIC)
        );
        // The arena is closed once, directly after the entry returns, so also
        // when the entry fails.
        assert_eq!(program.count("vq_storage_new"), 1);
        assert_eq!(program.count("vstorage_delete"), 1);
        let main = program.ir.split_once("\ndefine i32 @main() {\n").unwrap().1;
        let (_, run) = main.split_once("\nrun:\n").unwrap();
        assert_eq!(
            run.lines().nth(1),
            Some("  call void @vstorage_delete(ptr %arena)"),
            "{main}"
        );
    }
    let program = lower(&package(&entry(STATIC)));
    let operations = calls(&program, " @vq_storage_");
    assert_eq!(operations.len(), STATIC_CALLS.len());
    for (operation, expected) in operations.iter().zip(STATIC_CALLS) {
        assert!(operation.ends_with(expected), "{operation}");
    }
    assert_eq!(
        calls(&program, "").len(),
        STATIC_CALLS.len(),
        "{}",
        program.ir
    );
}

#[test]
fn every_resource_entry_builds_and_runs() {
    for source in [
        SCALAR,
        DECLARATIONS,
        SCALAR_FLOW,
        &entry(STATIC),
        &entry(SHAPED),
        &entry(&format!("{STATIC}{SHAPED}")),
        &entry(&format!("{SCALAR_BRANCH}{SHAPED}")),
    ] {
        assert_eq!(
            package(source).check_build_and_run("Vastitas.toml"),
            common::exits(42)
        );
    }
}
