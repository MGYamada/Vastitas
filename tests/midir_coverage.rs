//! The fixtures of the admitted rows of the MidIR coverage ledger (#750, #751).
//! `check_midir_coverage.py` checks each admitted row's opcode and lowering
//! theorem against the compiled registry; this test checks that its fixtures
//! actually lower to those opcodes. Each fixture is an LLVM preview source or
//! an accepting package of the conformance corpus. The `midir-dump` action
//! reports the registry tags of both phases of the module; together the
//! fixtures of a row must use every opcode the row names. It also reports the
//! constructor census of the checked input (`LLVM.Census`): a row admitted
//! through the storage effects must occur in the census of one of its fixtures.
//! A rejected row names programs that check, that the preview refuses, and
//! whose census, which the `census` action reports, contains it. No census
//! contains an unreachable row: neither a checked input nor a MidIR module can
//! hold one. No dump of an admitted fixture contains an excluded row or uses its
//! opcode: the public check refuses every input that would reach it.
mod common;
use common::{CURRENT_PROTOCOL, Scratch, captured_wire, kernel_with_args, manifest_command, root};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

const TRIPLE: &str = "aarch64-apple-darwin";
const LAYOUT: &str = "e-m:o-i64:64-n32:64-S128";
const STORAGE_OPCODE: &str = "midir.storage.statement.v1";

fn json(path: &str) -> Value {
    serde_json::from_str(&std::fs::read_to_string(root().join(path)).unwrap()).unwrap()
}

/// The checked request of a fixture: an LLVM preview source or a refused
/// source as the root module of a package, or a corpus package by its case
/// identity.
fn fixture_wire(fixture: &str, corpus: &BTreeMap<String, toml::Table>) -> Value {
    if let Some(name) = fixture
        .strip_prefix("llvm/fixtures/")
        .or_else(|| fixture.strip_prefix("llvm/refused/"))
    {
        let s = Scratch::empty("coverage fixture");
        let source = std::fs::read_to_string(root().join(fixture)).unwrap();
        s.write_package("app", &source, "");
        let manifest = s.0.join("app/Vastitas.toml");
        assert!(name.ends_with(".vast"), "{fixture}");
        return captured_wire(manifest_command("check", &manifest), CURRENT_PROTOCOL);
    }
    let case = corpus
        .get(fixture)
        .unwrap_or_else(|| panic!("unknown corpus case {fixture}"));
    assert_eq!(case["kind"].as_str(), Some("package"), "{fixture}");
    assert_eq!(case["expect"].as_str(), Some("accept"), "{fixture}");
    let manifest = root().join("examples").join(case["path"].as_str().unwrap());
    captured_wire(manifest_command("check", &manifest), CURRENT_PROTOCOL)
}

/// The rows of the ledger with one disposition.
fn rows<'a>(ledger: &'a Value, disposition: &'a str) -> impl Iterator<Item = &'a Value> {
    ledger["coverage"]
        .as_array()
        .unwrap()
        .iter()
        .filter(move |row| row["disposition"] == disposition)
}

/// The constructors of the unreachable rows of the ledger.
fn unreachable(ledger: &Value) -> BTreeSet<String> {
    rows(ledger, "unreachable")
        .map(|row| row["origin"].as_str().unwrap().to_owned())
        .collect()
}

/// A sorted, unique list of strings that the dump reports.
fn sorted_names(response: &Value, field: &str, fixture: &str) -> BTreeSet<String> {
    let names: Vec<String> = response["midir"][field]
        .as_array()
        .unwrap_or_else(|| panic!("{fixture}: no {field}"))
        .iter()
        .map(|name| name.as_str().unwrap().to_owned())
        .collect();
    let mut sorted = names.clone();
    sorted.sort();
    sorted.dedup();
    assert_eq!(names, sorted, "{fixture}: {field} are sorted and unique");
    names.into_iter().collect()
}

/// The registry tags that the dumped modules of a fixture use, and the
/// constructor census of its checked input.
fn fixture_dump(
    fixture: &str,
    corpus: &BTreeMap<String, toml::Table>,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let wire = fixture_wire(fixture, corpus);
    let response = kernel_with_args(&wire, &["midir-dump", TRIPLE, LAYOUT]);
    assert_eq!(response["ok"], true, "{fixture}: {response}");
    (
        sorted_names(&response, "tags", fixture),
        sorted_names(&response, "origins", fixture),
    )
}

fn fixture_tags(fixture: &str, corpus: &BTreeMap<String, toml::Table>) -> BTreeSet<String> {
    fixture_dump(fixture, corpus).0
}

#[test]
fn admitted_rows_lower_their_fixtures_to_their_registered_opcodes() {
    let ledger = json("config/midir-coverage.json");
    let registry = json("config/midir-registry.json");
    let registered: BTreeSet<&str> = registry["entries"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| entry["tag"].as_str().unwrap())
        .collect();
    let corpus: toml::Table =
        toml::from_str(&std::fs::read_to_string(root().join("examples/corpus.toml")).unwrap())
            .unwrap();
    let corpus: BTreeMap<String, toml::Table> = corpus["case"]
        .as_array()
        .unwrap()
        .iter()
        .map(|case| {
            let case = case.as_table().unwrap().clone();
            (case["id"].as_str().unwrap().to_owned(), case)
        })
        .collect();
    let admitted: Vec<&Value> = ledger["coverage"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|row| row["disposition"] == "admitted")
        .collect();
    assert!(!admitted.is_empty());
    let mut dumped: BTreeMap<String, (BTreeSet<String>, BTreeSet<String>)> = BTreeMap::new();
    for row in &admitted {
        let origin = row["origin"].as_str().unwrap();
        let fixtures = row["fixtures"].as_array().unwrap();
        assert!(!fixtures.is_empty(), "{origin}: no fixture");
        let mut used = BTreeSet::new();
        let mut census = BTreeSet::new();
        for fixture in fixtures {
            let fixture = fixture.as_str().unwrap();
            if !dumped.contains_key(fixture) {
                let (tags, origins) = fixture_dump(fixture, &corpus);
                for tag in &tags {
                    assert!(
                        registered.contains(tag.as_str()),
                        "{fixture}: unregistered tag {tag}"
                    );
                }
                dumped.insert(fixture.to_owned(), (tags, origins));
            }
            used.extend(dumped[fixture].0.iter().cloned());
            census.extend(dumped[fixture].1.iter().cloned());
        }
        if row["opcode"] == STORAGE_OPCODE {
            assert!(
                census.contains(origin),
                "{origin}: absent from the census of its fixtures"
            );
        }
        let opcodes: Vec<&str> = match &row["opcode"] {
            Value::Null => Vec::new(),
            Value::String(opcode) => vec![opcode.as_str()],
            Value::Array(opcodes) => opcodes.iter().map(|op| op.as_str().unwrap()).collect(),
            other => panic!("{origin}: opcode {other}"),
        };
        for opcode in opcodes {
            let tag = opcode.strip_prefix("midir.").unwrap();
            assert!(
                used.contains(tag),
                "{origin}: no fixture uses {tag}; fixtures use {used:?}"
            );
        }
    }
    let hidden = unreachable(&ledger);
    assert!(!hidden.is_empty());
    let excluded: BTreeSet<String> = rows(&ledger, "excluded")
        .map(|row| row["origin"].as_str().unwrap().to_owned())
        .collect();
    let excluded_tags: BTreeSet<String> = rows(&ledger, "excluded")
        .map(|row| {
            row["opcode"]
                .as_str()
                .unwrap()
                .strip_prefix("midir.")
                .unwrap()
                .to_owned()
        })
        .collect();
    assert!(!excluded.is_empty());
    for (fixture, (tags, census)) in &dumped {
        assert!(
            census.is_disjoint(&hidden),
            "{fixture}: unreachable rows in its census: {:?}",
            census.intersection(&hidden).collect::<Vec<_>>()
        );
        assert!(
            census.is_disjoint(&excluded) && tags.is_disjoint(&excluded_tags),
            "{fixture}: excluded rows in its dump: {:?}",
            census.intersection(&excluded).collect::<Vec<_>>()
        );
    }
}

const REFUSAL_TEST: &str =
    "tests/midir_coverage.rs::rejected_rows_occur_in_programs_the_preview_refuses";

/// Each rejected row cites this test and names programs that check and that the
/// LLVM preview refuses with `E_UNSUPPORTED`; the constructor census of one of
/// them contains the row's constructor.
#[test]
fn rejected_rows_occur_in_programs_the_preview_refuses() {
    let ledger = json("config/midir-coverage.json");
    let corpus: toml::Table =
        toml::from_str(&std::fs::read_to_string(root().join("examples/corpus.toml")).unwrap())
            .unwrap();
    let corpus: BTreeMap<String, toml::Table> = corpus["case"]
        .as_array()
        .unwrap()
        .iter()
        .map(|case| {
            let case = case.as_table().unwrap().clone();
            (case["id"].as_str().unwrap().to_owned(), case)
        })
        .collect();
    let mut refused: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut rejected = 0;
    for row in ledger["coverage"].as_array().unwrap() {
        if row["disposition"] != "rejected" {
            continue;
        }
        rejected += 1;
        let origin = row["origin"].as_str().unwrap();
        assert!(
            row["evidence"]
                .as_array()
                .unwrap()
                .iter()
                .any(|test| test == REFUSAL_TEST),
            "{origin}: cites no census of a refused program"
        );
        let fixtures = row["fixtures"].as_array().unwrap();
        assert!(!fixtures.is_empty(), "{origin}: names no refused program");
        let mut census = BTreeSet::new();
        for fixture in fixtures {
            let fixture = fixture.as_str().unwrap();
            if !refused.contains_key(fixture) {
                let wire = fixture_wire(fixture, &corpus);
                let dump = kernel_with_args(&wire, &["midir-dump", TRIPLE, LAYOUT]);
                assert_eq!(dump["ok"], false, "{fixture}: the preview accepts it");
                assert_eq!(
                    dump["diagnostics"][0]["code"], "E_UNSUPPORTED",
                    "{fixture}: {dump}"
                );
                let response = kernel_with_args(&wire, &["census"]);
                assert_eq!(response["ok"], true, "{fixture}: {response}");
                let origins = response["census"]["origins"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|name| name.as_str().unwrap().to_owned())
                    .collect();
                refused.insert(fixture.to_owned(), origins);
            }
            census.extend(refused[fixture].iter().cloned());
        }
        let hidden = unreachable(&ledger);
        assert!(
            census.is_disjoint(&hidden),
            "{origin}: unreachable rows in a census: {:?}",
            census.intersection(&hidden).collect::<Vec<_>>()
        );
        assert!(
            census.contains(origin),
            "{origin}: absent from the census of its refused programs"
        );
    }
    assert!(rejected > 0);
}

/// The census of a checked input whatever the preview decides: it is the
/// census that `midir-dump` reports for an accepted storage program, without
/// the native instructions and MidIR operations that only acceptance creates.
#[test]
fn the_checked_census_needs_no_preview_acceptance() {
    let corpus: toml::Table =
        toml::from_str(&std::fs::read_to_string(root().join("examples/corpus.toml")).unwrap())
            .unwrap();
    let corpus: BTreeMap<String, toml::Table> = corpus["case"]
        .as_array()
        .unwrap()
        .iter()
        .map(|case| {
            let case = case.as_table().unwrap().clone();
            (case["id"].as_str().unwrap().to_owned(), case)
        })
        .collect();
    let wire = fixture_wire("package.storage.payloads", &corpus);
    let checked: BTreeSet<String> = kernel_with_args(&wire, &["census"])["census"]["origins"]
        .as_array()
        .unwrap()
        .iter()
        .map(|name| name.as_str().unwrap().to_owned())
        .collect();
    let (_, dumped) = fixture_dump("package.storage.payloads", &corpus);
    assert!(
        checked.is_subset(&dumped),
        "{:?}",
        checked.difference(&dumped)
    );
    assert!(checked.contains("VastitasKernel.Storage.Action.fill"));
    assert!(!checked.contains("VastitasKernel.Storage.Native.Instruction.fill"));
    assert!(dumped.contains("VastitasKernel.Storage.Native.Instruction.fill"));
    // A runtime plan checks, the preview refuses it, and the census reports
    // the runtime actions and the shapes that the checker derived for them.
    let wire = fixture_wire("llvm/refused/RuntimeMove.vast", &corpus);
    let dump = kernel_with_args(&wire, &["midir-dump", TRIPLE, LAYOUT]);
    assert_eq!(dump["diagnostics"][0]["code"], "E_UNSUPPORTED", "{dump}");
    let runtime = kernel_with_args(&wire, &["census"]);
    for name in [
        "VastitasKernel.ResourceSource.RuntimeAction.move",
        "VastitasKernel.Storage.Shapes.Action.move",
        "VastitasKernel.Storage.Shapes.Extent.literal",
    ] {
        assert!(
            runtime["census"]["origins"]
                .as_array()
                .unwrap()
                .iter()
                .any(|origin| origin == name),
            "{name}: {runtime}"
        );
    }
    // An input that does not check has no census.
    let mut broken = wire.clone();
    broken["version"] = Value::from(9);
    let refused = kernel_with_args(&broken, &["census"]);
    assert_eq!(refused["ok"], false, "{refused}");
    assert_eq!(refused["diagnostics"][0]["code"], "E_PROTOCOL");
}

#[test]
fn the_dump_reports_the_tags_of_both_phases() {
    let corpus = BTreeMap::new();
    // Both phases of a Nat library keep the same arithmetic tags. A finite
    // lookup reports the nominal form of the optimization phase and the
    // ordinal form of the execution phase.
    let tags = fixture_tags("llvm/fixtures/NaturalArithmetic.vast", &corpus);
    assert_eq!(
        tags,
        ["control.ret.v1", "nat_add.v1", "nat_div.v1", "nat_mul.v1"]
            .map(str::to_owned)
            .into()
    );
    let lookup = fixture_tags("llvm/fixtures/StructuredLookup.vast", &corpus);
    for tag in [
        "finite.tag.v1",
        "finite.ordinal.v1",
        "finite.lookup.tag.v1",
        "finite.lookup.ordinal.v1",
    ] {
        assert!(lookup.contains(tag), "{tag}: {lookup:?}");
    }
}

#[test]
fn the_census_reports_the_constructors_of_the_checked_input() {
    let corpus: toml::Table =
        toml::from_str(&std::fs::read_to_string(root().join("examples/corpus.toml")).unwrap())
            .unwrap();
    let corpus: BTreeMap<String, toml::Table> = corpus["case"]
        .as_array()
        .unwrap()
        .iter()
        .map(|case| {
            let case = case.as_table().unwrap().clone();
            (case["id"].as_str().unwrap().to_owned(), case)
        })
        .collect();
    // A storage program reports its source actions, the checked actions and
    // statements of its entry and its value flow; a numerical one also its
    // coverage origins, which have no derived `Repr`.
    let (tags, payloads) = fixture_dump("package.storage.payloads", &corpus);
    assert!(tags.contains("storage.statement.v1"), "{tags:?}");
    for name in [
        "VastitasKernel.ResourceSource.Action.fill",
        "VastitasKernel.ResourceSource.Statement.action",
        "VastitasKernel.Storage.Action.fill",
        "VastitasKernel.Storage.Statement.action",
        "VastitasKernel.Storage.ValueFlow.Statement.value",
    ] {
        assert!(payloads.contains(name), "{name}: {payloads:?}");
    }
    assert!(!payloads.contains("VastitasKernel.Storage.Action.gemm"));
    let (_, numerical) = fixture_dump("package.numerical.numerical", &corpus);
    for name in [
        "VastitasKernel.Storage.Action.gemm",
        "VastitasKernel.Storage.NumericalCoverage.Origin.product",
    ] {
        assert!(numerical.contains(name), "{name}: {numerical:?}");
    }
    // The receipts contribute the plain data beside their proofs: the steps
    // of a contraction tree, named by hand, and the families of coverage
    // origins; a diagonal pairing contributes the statements it replays.
    let (_, tree) = fixture_dump("package.tensor.contraction-tree", &corpus);
    for name in [
        "VastitasKernel.Storage.TensorTree.StepOperation.contraction",
        "VastitasKernel.Storage.TensorTree.Producer.join",
        "VastitasKernel.Storage.NumericalCoverage.Family.tree",
    ] {
        assert!(tree.contains(name), "{name}: {tree:?}");
    }
    let (_, pairing) = fixture_dump("llvm/fixtures/DiagonalPairing.vast", &corpus);
    assert!(pairing.contains("VastitasKernel.Storage.Action.diagonalScale"));
    assert!(!pairing.contains("VastitasKernel.Storage.Native.Instruction.diagonalScale"));
    // Text of the input is data: a comment that names a constructor reaches
    // the checked source only inside a string literal, which the census
    // skips. A request names no package directory (#1046).
    let s = Scratch::empty("coverage census");
    let directory = "VastitasKernel.Storage.Action.gemm";
    let example = root().join("examples/packages/storage/payloads");
    s.write(
        "payloads/Vastitas.toml",
        &std::fs::read_to_string(example.join("Vastitas.toml")).unwrap(),
    );
    s.write(
        "payloads/main.vast",
        &format!(
            "// {directory}\n{}",
            std::fs::read_to_string(example.join("main.vast")).unwrap()
        ),
    );
    let wire = captured_wire(
        manifest_command("check", s.0.join("payloads/Vastitas.toml")),
        CURRENT_PROTOCOL,
    );
    assert!(wire.to_string().contains(directory));
    let response = kernel_with_args(&wire, &["midir-dump", TRIPLE, LAYOUT]);
    assert_eq!(response["ok"], true, "{response}");
    let named = sorted_names(&response, "origins", directory);
    assert!(named.contains("VastitasKernel.Storage.Action.fill"));
    assert!(!named.contains(directory), "{named:?}");
    // A pure program reports only the constructors of its source.
    let (_, pure) = fixture_dump("llvm/fixtures/NaturalArithmetic.vast", &corpus);
    assert!(pure.iter().all(|name| name.starts_with("VastitasKernel.")));
    assert!(
        !pure
            .iter()
            .any(|name| name.starts_with("VastitasKernel.Storage."))
    );
}
