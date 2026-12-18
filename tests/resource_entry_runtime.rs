//! Reference renderer properties and the actual LLVM support boundary for
//! scalar-only, static and dynamic resource entries.
mod common;
use common::runtime_inputs::header_imports;
use common::{Scratch, captured_wire, cli, success};
use serde_json::Value;
use std::path::PathBuf;

/// The reproduction of #681.
const SCALAR: &str = "resource fn main() -> Int { value { 42 } }";
const SCALAR_MAIN: &str = "
def main : IO UInt32 := do
  pure (UInt32.ofNat (Int.toNat (Int.emod (VastitasGenerated.f_0) 256)))
";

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
const SCALAR_FLOW_MAIN: &str = "
def main : IO UInt32 := do
  let resourceValue_0 := VastitasGenerated.f_2
  let resourceValue_1 := VastitasGenerated.f_3
  if resourceValue_0 then
    let resourceValue_2 := VastitasGenerated.f_4 resourceValue_1
    pure ()
  else
    pure ()
  if true then
    pure ()
  else
    pure ()
  let resourceValue_5 := VastitasGenerated.f_0 resourceValue_1
  let resourceValue_6 := VastitasGenerated.f_1 resourceValue_0 resourceValue_1 resourceValue_5
  pure (UInt32.ofNat (Int.toNat (Int.emod (VastitasGenerated.f_5 resourceValue_6) 256)))
";

/// Numerical declarations without an allocation. Spaces and bases are
/// nominal metadata of the checker and lower to no instruction, so the entry
/// has the generated `main` of `SCALAR`.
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
const STATIC_MAIN: &str = "
open VastitasStorageNative

def main : IO UInt32 := do
  let mut status : UInt32 := 0
  let arena ← newArena 9223372036854775807
  try
    allocate arena 0 0 1
    store arena 0 0 1 1 1 false 0 0 0 4631107791820423168 0
    expect arena 0 0 1 1 1 false 0 0 0 4631107791820423168 0
    drop arena 0
    status := (UInt32.ofNat (Int.toNat (Int.emod (VastitasGenerated.f_0) 256)))
  catch cleanupError =>
    close arena
    throw cleanupError
  close arena
  pure status
";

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

/// The kernel's answer to the request that the frontend sends for `s`.
fn emit(s: &Scratch) -> Value {
    let wire = captured_wire(
        common::manifest_command("check", manifest(s)),
        common::CURRENT_PROTOCOL,
    );
    let response = common::renderer_model(&wire);
    assert_eq!(response["ok"], true, "{response}");
    response
}

fn generated(response: &Value) -> &str {
    response["lean_source"].as_str().unwrap()
}

/// The generated text after the pure functions: the entry `main`, with the
/// `open` of the storage runtime before it when there is one.
fn generated_main(source: &str) -> &str {
    source
        .split_once("\nend VastitasGenerated\n")
        .expect("generated pure library")
        .1
}

/// The arenas that the generated program creates, in order.
fn arenas(source: &str) -> Vec<&str> {
    source
        .lines()
        .filter_map(|line| line.trim_start().strip_prefix("let "))
        .filter_map(|line| line.strip_suffix(" ← newArena 9223372036854775807"))
        .collect()
}

// The emitted source and the runtime requirement of an entry without an
// operation on an arena. The checker accepts it as before.
#[test]
fn scalar_only_entry_emits_its_value_flow_and_requires_no_storage_runtime() {
    for (source, main) in [
        (SCALAR, SCALAR_MAIN),
        (SCALAR_FLOW, SCALAR_FLOW_MAIN),
        (DECLARATIONS, SCALAR_MAIN),
    ] {
        let s = package(source);
        success(
            &cli()
                .args(["check", "--manifest-path"])
                .arg(manifest(&s))
                .output()
                .unwrap(),
        );
        let response = emit(&s);
        assert_eq!(response["storage_runtime"], false, "{response}");
        assert_eq!(response["numerical_runtime"], false, "{response}");
        let lean = generated(&response);
        assert_eq!(header_imports(lean), ["VastitasKernel.IndexedRuntime"]);
        // The value calls, the branches and the exit status of the result,
        // directly in `main`.
        assert_eq!(generated_main(lean), main, "{lean}");
        assert!(arenas(lean).is_empty(), "{lean}");
        for absent in [
            "VastitasStorageNative",
            "arena",
            "Arena",
            "cleanupError",
            "try\n",
        ] {
            assert!(!lean.contains(absent), "{absent}: {lean}");
        }
    }
}

// An entry with an operation on an arena keeps the arenas that its operations
// use and the import of the storage runtime. The source of an entry with
// static operations is the one that the kernel generated before #681, with
// the exit status of #836 in place of the printed result.
#[test]
fn entries_with_storage_operations_keep_their_arenas_and_the_storage_runtime() {
    let nested = format!("{STATIC}{SHAPED}");
    // The branch adds no operation on the static arena.
    let branched = format!("{SCALAR_BRANCH}{SHAPED}");
    for (body, expected) in [
        (STATIC, vec!["arena"]),
        (SHAPED, vec!["shapeArena"]),
        (nested.as_str(), vec!["arena", "shapeArena"]),
        (branched.as_str(), vec!["shapeArena"]),
    ] {
        let response = emit(&package(&entry(body)));
        assert_eq!(response["storage_runtime"], true, "{response}");
        assert_eq!(response["numerical_runtime"], false, "{response}");
        let lean = generated(&response);
        assert_eq!(
            header_imports(lean),
            ["VastitasStorageNative", "VastitasKernel.IndexedRuntime"]
        );
        assert!(
            generated_main(lean).starts_with("\nopen VastitasStorageNative\n\ndef main"),
            "{lean}"
        );
        assert_eq!(arenas(lean), expected, "{lean}");
        // Each arena is closed once on either path.
        for arena in expected {
            assert_eq!(lean.matches(&format!("  close {arena}\n")).count(), 2);
        }
    }
    let response = emit(&package(&entry(STATIC)));
    assert_eq!(generated_main(generated(&response)), STATIC_MAIN);
}

#[test]
fn resource_entry_llvm_coverage_is_explicit() {
    for source in [SCALAR, DECLARATIONS, &entry(STATIC)] {
        assert_eq!(
            package(source).check_build_and_run("Vastitas.toml"),
            common::exits(42)
        );
    }
    for source in [
        SCALAR_FLOW,
        &entry(SHAPED),
        &entry(&format!("{STATIC}{SHAPED}")),
        &entry(&format!("{SCALAR_BRANCH}{SHAPED}")),
    ] {
        package(source).unsupported_manifest("Vastitas.toml");
    }
}
