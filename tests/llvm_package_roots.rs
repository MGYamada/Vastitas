//! Root-authored methods retain their writing scope when the family is owned by a dependency.
mod common;

use common::{Scratch, expect_code, success};
use std::process::Output;

const MANIFEST: &str = "app/Vastitas.toml";

fn package(base: &str, contribution: &str, applied: bool) -> Scratch {
    let project = Scratch::empty("root contribution to unused dependency");
    project.write_package(
        "lib",
        &format!(
            "pub fn choose(b: Bool) -> Bool {{ {base} }}\n\
             pub grant write : choose to app {{ domain (Bool); }}"
        ),
        "",
    );
    let assembly = if applied {
        "assemble lib::choose { borrow lib::write { apply local; } }"
    } else {
        ""
    };
    project.write_package(
        "app",
        &format!(
            "contribution local : lib::choose {{\n\
               fn lib::choose(b: Bool) requires (HasEq) -> Bool {{ {contribution} }}\n\
             }}\n{assembly}\nfn main() -> Int {{ 7 }}"
        ),
        "lib={path='../lib'}",
    );
    project
}

fn preview(project: &Scratch) -> Output {
    project
        .command("check", MANIFEST)
        .args([
            "--llvm-preview",
            "--target-triple",
            "aarch64-apple-darwin",
            "--data-layout",
            "e-m:o-i64:64-n32:64-S128",
        ])
        .output()
        .unwrap()
}

#[test]
fn uncalled_root_contribution_and_its_foreign_family_sibling_are_linked() {
    let project = package("false", "b && b", true);
    success(&project.check_manifest(MANIFEST));
    let result = preview(&project);
    success(&result);
    let llvm = String::from_utf8(result.stdout).unwrap();
    assert_eq!(llvm.matches("; flow -> Bool\n").count(), 2, "{llvm}");
    assert!(llvm.contains("and i32"), "{llvm}");
    assert!(llvm.contains("or i32 0, 0"), "{llvm}");
    assert_eq!(llvm.matches("call ").count(), 1, "{llvm}");
}

#[test]
fn an_uninvoked_borrowed_integer_family_keeps_both_bodies_and_the_revision() {
    let entry = include_str!("../llvm/fixtures/uncalled-operator/main.vast");
    let project = common::example_package(
        "uncalled boxed methods",
        "examples/packages/authority/edit-borrow",
        &[("app/main.vast", entry)],
    );
    let output = preview(&project);
    success(&output);
    let llvm = String::from_utf8(output.stdout).unwrap();
    // `main` returns its status, and the five operators return integers.
    assert_eq!(llvm.matches("define internal ptr @vq_f").count(), 5);
    assert_eq!(llvm.matches("define internal i32 @vq_f").count(), 1);
    assert_eq!(llvm.matches("call ptr @vq_f").count(), 0, "{llvm}");
    assert!(llvm.contains("call ptr @vastitas_int_add_v1"), "{llvm}");

    let revision = project
        .command("check", MANIFEST)
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&revision);
    let saved = project.0.join("revision.json");
    std::fs::write(&saved, revision.stdout).unwrap();
    let replay = || {
        project
            .command("check", MANIFEST)
            .args([
                "--llvm-preview",
                "--target-triple",
                "aarch64-apple-darwin",
                "--data-layout",
                "e-m:o-i64:64-n32:64-S128",
                "--expect-function-revision",
            ])
            .arg(&saved)
            .output()
            .unwrap()
    };
    let matched = replay();
    success(&matched);
    assert_eq!(matched.stdout, llvm.as_bytes());
    let base = std::fs::read_to_string(project.0.join("lib/main.vast")).unwrap();
    project.write(
        "lib/main.vast",
        &common::checked_replace(&base, "{ 0 }", "{ 1 }"),
    );
    let stale = replay();
    expect_code(&stale, "E_FUNCTION_REVISION");
    assert!(stale.stdout.is_empty());
    let revised = preview(&project);
    success(&revised);
    assert_ne!(revised.stdout, llvm.as_bytes());
}

#[test]
fn unit_slots_in_an_uncalled_contribution_or_sibling_reach_the_preview() {
    let body = "let empty = (); let p = pair(1, 2); b";
    for (base, implementation) in [("false", body), (body, "b")] {
        let project = package(base, implementation, true);
        let output = preview(&project);
        success(&output);
        let llvm = String::from_utf8(output.stdout).unwrap();
        assert_eq!(llvm.matches("add i32 0, 0").count(), 1, "{llvm}");
        assert_eq!(
            llvm.matches("call ptr @vastitas_int_pair_v1").count(),
            1,
            "{llvm}"
        );
        assert_eq!(project.check_build_and_run(MANIFEST), common::exits(7));
    }
}

#[test]
fn a_unit_comparison_beside_a_pair_reaches_the_preview_from_either_side() {
    let body = "let empty = (); let p = pair(1, 2); b && empty == ()";
    for (base, implementation) in [("false", body), (body, "b")] {
        let project = package(base, implementation, true);
        success(&preview(&project));
        assert_eq!(project.check_build_and_run(MANIFEST), common::exits(7));
    }
}

#[test]
fn unapplied_root_contribution_is_audited_without_linking_foreign_family() {
    let project = package("false", "!b", false);
    success(&project.check_manifest(MANIFEST));
    let output = preview(&project);
    success(&output);
    assert!(
        !String::from_utf8(output.stdout)
            .unwrap()
            .contains("; flow -> Bool")
    );

    let invalid = package("false", "missing", false);
    expect_code(&preview(&invalid), "E_NAME");
}

#[test]
fn an_empty_explicit_seal_retains_the_unused_foreign_family() {
    for (body, expected) in [
        ("!b", "; flow -> Bool\n"),
        ("let p = pair(1, 2); b", "call ptr @vastitas_int_pair_v1"),
    ] {
        let project = package(body, "b && b", false);
        project.write(
            "app/main.vast",
            "assemble lib::choose {} fn main() -> Int { 7 }",
        );
        success(&project.check_manifest(MANIFEST));
        let output = preview(&project);
        success(&output);
        let llvm = String::from_utf8(output.stdout).unwrap();
        assert_eq!(llvm.matches(expected).count(), 1, "{llvm}");
    }
}

#[test]
fn explicit_seal_without_a_concrete_specialization_adds_no_function() {
    let project = Scratch::empty("seal of an unused higher-order dependency");
    project.write_package("lib", "pub fn invoke(f: Fn<Int, Int>) -> Int { f(1) }", "");
    project.write_package(
        "app",
        "assemble lib::invoke {} fn main() -> Int { 7 }",
        "lib={path='../lib'}",
    );
    success(&project.check_manifest(MANIFEST));
    let result = preview(&project);
    success(&result);
    let llvm = String::from_utf8(result.stdout).unwrap();
    assert_eq!(llvm.matches("define internal").count(), 1, "{llvm}");
    assert_eq!(project.check_build_and_run(MANIFEST), common::exits(7));
}

#[test]
fn root_borrow_and_apply_retains_a_wholly_foreign_family_and_implementation() {
    let project = Scratch::empty("explicit external package seal");
    project.write_package(
        "lib",
        "pub fn choose(b: Bool) -> Bool { false } pub grant write : choose to addon { domain (Bool); }",
        "",
    );
    project.write_package(
        "addon",
        "pub contribution other : lib::choose { fn lib::choose(b: Bool) requires (HasEq) -> Bool { b && b } }",
        "lib={path='../lib'}",
    );
    project.write_package(
        "app",
        "assemble lib::choose { borrow lib::write { apply addon::other; } } fn main() -> Int { 7 }",
        "lib={path='../lib'}\naddon={path='../addon'}",
    );
    success(&project.check_manifest(MANIFEST));
    let result = preview(&project);
    success(&result);
    let llvm = String::from_utf8(result.stdout).unwrap();
    assert_eq!(llvm.matches("; flow -> Bool\n").count(), 2, "{llvm}");
    assert!(llvm.contains("and i32"), "{llvm}");
    assert_eq!(llvm.matches("call ").count(), 1, "{llvm}");
}

#[test]
fn assembled_predicate_and_nominal_multi_axis_lookup_share_the_checked_module() {
    const SOURCE: &str = include_str!("../llvm/fixtures/StructuredLookup.vast");
    let project = Scratch::empty("assembled predicate over a finite table");
    project.write_package("app", SOURCE, "");
    let revision = project
        .command("check", MANIFEST)
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&revision);
    std::fs::write(project.0.join("checked.json"), &revision.stdout).unwrap();
    let probe_fifth_row = SOURCE
        .replace(
            "Row::hi, Column::middle, Bit::on",
            "Row::lo, Column::right, Bit::on",
        )
        .replace("() => d9", "() => d5");
    let two_joins = common::checked_replace(
        SOURCE,
        "if choose(true, hit) && !choose(true, false) { 42 } else { 7 }",
        "let pick = if hit { choose(true, false) } else { choose(false, true) };\n    if pick { 19 } else { 23 }",
    );
    for (source, expected, linked_methods) in [
        (SOURCE.to_owned(), 42, 2),
        (
            SOURCE.replace("(hi, middle, on) => d9", "(hi, middle, on) => d8"),
            7,
            2,
        ),
        (SOURCE.replace("!a || b", "!a && b"), 7, 2),
        (
            SOURCE.replace("choose(true, false)", "choose(false, true)"),
            7,
            2,
        ),
        (
            two_joins.replace("(hi, middle, on) => d9", "(hi, middle, on) => d8"),
            19,
            2,
        ),
        (two_joins, 23, 2),
        (
            probe_fifth_row.replace("(lo, right, on) => d5", "(lo, right, on) => d6"),
            7,
            2,
        ),
        (probe_fifth_row, 42, 2),
        (SOURCE.replace("apply selected;", ""), 7, 1),
    ] {
        project.write("app/main.vast", &source);
        assert_eq!(
            project.check_build_and_run(MANIFEST),
            common::exits(expected)
        );
        let pin = project
            .command("check", MANIFEST)
            .args([
                "--llvm-preview",
                "--expect-function-revision",
                "checked.json",
                "--target-triple",
                "aarch64-apple-darwin",
                "--data-layout",
                "e-m:o-i64:64-n32:64-S128",
            ])
            .output()
            .unwrap();
        if source == SOURCE {
            success(&pin);
        } else {
            expect_code(&pin, "E_FUNCTION_REVISION");
            assert!(pin.stdout.is_empty());
        }
        let result = preview(&project);
        success(&result);
        let ll = std::str::from_utf8(&result.stdout).unwrap();
        assert_eq!(ll.matches("; flow -> Bool\n").count(), linked_methods);
        // The table without an axis has one row, and its read needs no test.
        assert!(ll.contains(
            " = getelementptr i32, ptr @vq_t1, i32 0
"
        ));
        assert_eq!(ll.matches("icmp ult i32").count(), 3);
        assert_eq!(ll.matches("mul i32").count(), 2);
        if matches!(expected, 19 | 23) {
            // One join takes the predicate, the other the status.
            assert_eq!(ll.matches("; block (Bool)\n").count(), 1);
            assert_eq!(ll.matches("; block (Status)\n").count(), 1);
            assert_eq!(ll.matches(" = phi i32 ").count(), 2);
        }
        #[cfg(feature = "llvm-native")]
        {
            let result = project
                .command("build", MANIFEST)
                .args(["--llvm-preview", "-o", "result"])
                .output()
                .unwrap();
            success(&result);
            let status = std::process::Command::new(project.0.join("result"))
                .status()
                .unwrap();
            assert_eq!(status.code(), Some(expected));
        }
    }
    project.write(
        "app/main.vast",
        &SOURCE.replace(
            "Row::hi, Column::middle, Bit::on",
            "Row::hi, Bit::on, Column::middle",
        ),
    );
    expect_code(&project.check_manifest(MANIFEST), "E_TYPE");
}

#[test]
fn all_admitted_lookup_arities_reach_llvm_in_declared_axis_order() {
    use std::fmt::Write;
    let mut source = String::from("indexed finite Bit { zero; one; }\n");
    let mut observations = Vec::new();
    for arity in 0..=6 {
        let size = 1usize << arity;
        let digits = (0..size)
            .map(|i| format!("d{i};"))
            .collect::<Vec<_>>()
            .join(" ");
        writeln!(source, "indexed finite Out{arity} {{ {digits} }}").unwrap();
        let axes = vec!["Bit"; arity].join(",");
        writeln!(source, "indexed table t{arity}({axes}) -> Out{arity} {{").unwrap();
        // Reverse source row order. Each output identifies the entire tuple.
        for value in (0..size).rev() {
            let args = (0..arity)
                .rev()
                .map(|b| if (value >> b) & 1 == 1 { "one" } else { "zero" })
                .collect::<Vec<_>>();
            writeln!(source, "({}) => d{value};", args.join(",")).unwrap();
        }
        source.push_str("}\n");
        let params = (0..arity)
            .map(|i| format!("a{i}:Bit<>"))
            .collect::<Vec<_>>()
            .join(",");
        let args = (0..arity)
            .map(|i| format!("a{i}"))
            .collect::<Vec<_>>()
            .join(",");
        writeln!(
            source,
            "fn lookup{arity}({params}) -> Out{arity}<> {{ finite::lookup::<t{arity}>({args}) }}"
        )
        .unwrap();
        // Exercise zero and every individual coordinate through real nested calls.
        for value in std::iter::once(0).chain((0..arity).map(|b| 1 << b)) {
            let args = (0..arity)
                .rev()
                .map(|b| {
                    if (value >> b) & 1 == 1 {
                        "Bit::one"
                    } else {
                        "Bit::zero"
                    }
                })
                .collect::<Vec<_>>()
                .join(",");
            observations.push(format!("lookup{arity}({args}) == Out{arity}::d{value}"));
        }
    }
    writeln!(
        source,
        "fn main() -> Int {{ if {} {{ 42 }} else {{ 7 }} }}",
        observations.join(" && ")
    )
    .unwrap();
    let project = Scratch::empty("finite lookup at every supported arity");
    project.write_package("app", &source, "");
    assert_eq!(project.check_build_and_run(MANIFEST), common::exits(42));
    let result = preview(&project);
    success(&result);
    let ll = std::str::from_utf8(&result.stdout).unwrap();
    assert_eq!(ll.matches(" = private unnamed_addr constant [").count(), 7);
    let sixth_axis = |line: &&str| line.contains("_5 = icmp ult i32 ") && line.ends_with(", 2");
    assert!(ll.lines().any(|line| sixth_axis(&line)));
    #[cfg(feature = "llvm-native")]
    {
        success(
            &project
                .command("build", MANIFEST)
                .args(["--llvm-preview", "-o", "all-arities"])
                .output()
                .unwrap(),
        );
        let status = std::process::Command::new(project.0.join("all-arities"))
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(42));
    }
}
