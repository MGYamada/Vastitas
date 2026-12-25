"""Validate the committed v0.1.0 performance records (#753).

A record is accepted only when it was timed, not smoked, on a declared CI host
with the pinned LLVM and Clang, its workload sources still match the tree, and
every ratio, interval and verdict recomputes from its raw pairs under the
current budget table. `results/HOST/WORKLOAD.json` holds the records.
"""
import json
from pathlib import Path
import re
import tomllib

import harness
import verdict

RESULTS = harness.HERE / "results"
INDEX = harness.ROOT / "docs/release/v0.1.0.toml"
KEYS = {"schema", "release", "workload", "rows", "smoke", "route", "host", "threads", "target", "clang",
        "c_flags", "system_sdk", "hash_algorithm", "sources", "tools", "artifacts", "phases", "counters", "samples"}
JUDGED = ("median_ratio", "interval", "c_median_seconds", "c_median_pass_seconds", "budget", "verdict")
EDITION_KEYS = {"schema", "release", "workload", "rows", "smoke", "route", "host", "target", "hash_algorithm",
                "sources", "tools", "sealed", "rounds", "samples"}


class RecordError(ValueError):
    """A performance record is not admissible evidence."""


def require(condition, message):
    if not condition:
        raise RecordError(message)


def natural(value):
    return type(value) is int and value >= 0


def workload_sources(load):
    if isinstance(load, harness.Edition):
        return [load.fixture]
    if isinstance(load, harness.Program):
        return list(load.generator.SOURCES)
    return [load.fixture, load.corpus, load.probe, load.control, *([load.runtime] if load.runtime else [])]


def measured(load, source):
    """The file that a record timed under the path `source`. The records hold the
    modules of release 0.1.0. The corpus follows the compiler of this tree."""
    if source == getattr(load, "corpus", None):
        return "experiments/compiler_validation/performance/results/modules/" + Path(source).name
    return source


def phase_names(load):
    if isinstance(load, harness.Program):
        names = {"check", "check_and_emission", "llvm_object", "execute_llvm", "execute_plain_c"}
        for count in load.calls:
            names |= {f"build_llvm_{count}", f"build_plain_c_{count}"}
        if load.allocation:
            names.add("compile_allocation_counter")
        return names
    names = {"check", "check_and_emission", "llvm_object", "compile_probe", "compile_plain_c"}
    if load.runtime:
        names.add("compile_runtime")
    for arm in harness.ARMS:
        names |= {"link_" + arm, "verify_" + arm, "execute_" + arm}
    return names


def validate(record, budgets, root=harness.ROOT):
    """Check one record and return its verdicts in sample order."""
    require(isinstance(record, dict), "the record is not an object")
    if record.get("workload") in harness.EDITIONS:
        return validate_edition(record, budgets, root)
    program = harness.PROGRAMS.get(record.get("workload"))
    require(set(record) == (KEYS | {"runs"} if program else KEYS), "the record has unexpected fields")
    require(record["schema"] == harness.SCHEMA and record["release"] == "0.1.0", "unsupported record")
    require(record["smoke"] is False, "a smoke record is not timing evidence")
    load = program or harness.WORKLOADS.get(record["workload"])
    require(load is not None and record["rows"] == list(load.rows), "unknown workload or rows")
    host = record["host"]
    require(isinstance(host, dict) and host.get("key") in budgets["hosts"], "the record comes from an undeclared host")
    require({"linux": "Linux", "macos": "Darwin"}[host["key"].split("-")[0]] == host.get("system"),
            "the host key differs from the reported system")
    require(isinstance(host.get("cpu"), str) and host["cpu"].strip(), "the record must report the CPU")
    require(record["threads"] == 1, "both arms run on one thread")
    version = harness.LLVM_VERSION
    require(record["target"].get("llvm") == version and f"clang version {version} " in record["clang"] + " ",
            "both arms need the pinned LLVM and Clang")
    for source in workload_sources(load):
        require(record["sources"].get(source) == harness.digest(root / measured(load, source)),
                f"{source} changed after the record was taken")
    phases = record["phases"]
    require(set(phases) == phase_names(load), "the record lacks a phase or has an extra one")
    for name, phase in phases.items():
        require(phase.get("exit_code") == 0 and phase.get("wall_seconds", 0) > 0
                and natural(phase.get("max_child_rss_bytes")), f"phase {name} did not succeed")
    counters = record["counters"]
    require(counters.get("result_counter") == load.counter and isinstance(counters.get("runtime_call_sites"), dict),
            "the record lacks its counters")
    require(counters.get("peak_rss_bytes") == {arm: phases["execute_" + arm]["max_child_rss_bytes"]
                                               for arm in harness.ARMS}, "the peak resident bytes differ")
    if program:
        generator = program.generator
        expected_counters = {"runtime_call_sites", "result_counter", "peak_rss_bytes", "storage"}
        require(set(counters) == expected_counters | ({"allocation"} if program.allocation else set()),
                "the record lacks the allocation counts of a resources program, or has others")
        require(counters.get("storage") == generator.declared(program.kind, program.dims),
                "the declared storage effects differ")
        sites = counters.get("runtime_call_sites")
        require(isinstance(sites, dict) and all(
            sites.get(name, 0) == count
            for name, count in generator.call_sites(program.kind, program.dims, program.calls[-1]).items()),
            "the checked module makes other storage calls")
        verdicts = validate_program(record, program, budgets)
        if program.allocation:
            verdicts.append(allocation_verdict(counters["allocation"], program, counters["storage"]))
        return verdicts
    expected = [(inputs, passes, scope) for inputs, passes in load.sizes for scope in harness.SCOPES]
    samples = record["samples"]
    require([(s.get("inputs"), s.get("passes"), s.get("scope")) for s in samples] == expected,
            "the record lacks a size or scope")
    verdicts = []
    for s in samples:
        require(s["calls"] == s["inputs"] * s["passes"] and natural(s["counter"]), "inconsistent call count")
        rows = s["raw_pairs"]
        require(isinstance(rows, list) and len(rows) == harness.PAIRS, "the sample lacks pairs")
        for index, row in enumerate(rows, 1):
            order = list(harness.ARMS) if index % 2 else list(reversed(harness.ARMS))
            require(row.get("order") == order, "the arms do not alternate")
            require(set(row["elapsed_ns"]) == set(harness.ARMS)
                    and all(type(t) is int and t > 0 for t in row["elapsed_ns"].values()), "invalid elapsed time")
        judged = verdict.bulk_verdict([(r["elapsed_ns"]["llvm"] / 1e9, r["elapsed_ns"]["plain_c"] / 1e9)
                                       for r in rows], budgets, s["passes"])
        require(set(s) == {"scope", "inputs", "passes", "calls", "counter", "raw_pairs", *JUDGED}
                and all(s[key] == judged[key] for key in JUDGED), "a judged value does not recompute")
        verdicts.append(s["verdict"])
    return verdicts


def validate_program(record, load, budgets):
    """Both samples of a program record must follow from its alternating runs."""
    runs = record["runs"]
    require(isinstance(runs, list) and len(runs) == harness.PAIRS, "the record lacks runs")
    for index, run in enumerate(runs, 1):
        require(run.get("order") == harness.program_order(index, load.calls), "the runs do not alternate")
        elapsed = run.get("elapsed_ns")
        require(isinstance(elapsed, dict) and set(elapsed) == set(harness.ARMS)
                and all(set(times) == {str(c) for c in load.calls}
                        and all(type(t) is int and t > 0 for t in times.values()) for times in elapsed.values()),
                "invalid run time")
    try:
        expected = harness.program_samples(runs, load, budgets)
    except ValueError as error:
        raise RecordError(str(error)) from error
    require(record["samples"] == json.loads(json.dumps(expected)), "a sample does not follow from the runs")
    return [s["verdict"] for s in record["samples"]]


def committed(results=RESULTS):
    """Load every committed record, keyed by (host, workload)."""
    records = {}
    for path in sorted(Path(results).glob("*/*.json")):
        record = json.loads(path.read_text())
        require(path.parent.name == record["host"]["key"] and path.stem == record["workload"],
                f"{path} is filed under another host or workload")
        records[(path.parent.name, path.stem)] = record
    return records


def row_verdicts(records, budgets, root=harness.ROOT):
    """Every workload contributing to a row must be present on every host."""
    hosts = {}
    for (host, name), record in records.items():
        judged = validate(record, budgets, root)
        require((host, name) == (record["host"]["key"], record["workload"]),
                "the record key differs from its host or workload")
        for row in record["rows"]:
            hosts.setdefault(row, {}).setdefault(host, []).extend(judged)
    # Derive coverage from the harness even if a workload disappeared everywhere.
    missing = set()
    for name, load in (harness.WORKLOADS | harness.PROGRAMS | harness.EDITIONS).items():
        if any((host, name) not in records for host in budgets["hosts"]):
            missing.update(load.rows)
    return {row: "unmeasured" if row in missing else verdict.row_verdict(by_host, budgets)
            for row, by_host in sorted(hosts.items())}


def release_cells(index, verdicts):
    """The problems of the release index's performance cells against the row verdicts.

    Every claimed row needs all its workloads on each declared host. A cell is
    complete only when its row passes; any other claimed cell names the issue
    that owns its gap."""
    problems = []
    for row in index["row"]:
        name, cell = row["id"], row["dimension"]["performance"]
        judged = verdicts.get(name, "unmeasured")
        if cell["state"] == "not-claimed":
            if name in verdicts:
                problems.append(f"{name}: a measured row is not claimed")
        elif judged == "unmeasured":
            problems.append(f"{name}: no committed record on every declared host")
        elif cell["state"] == "complete":
            if judged != "pass":
                problems.append(f"{name}: complete while the row is {judged}")
        elif not re.search(r"/issues/[0-9]+", cell["note"]):
            problems.append(f"{name}: the {judged} row names no issue for its gap")
    return problems


def release_index(path=INDEX):
    return tomllib.loads(Path(path).read_text())


def allocation_verdict(counted, load, declared):
    """Pass when neither arm's allocations, peak or retained bytes depend on the number of calls
    and the LLVM program retains no more bytes at exit than the C program.

    A count that misses the declared storage allocations is no evidence at all."""
    require(isinstance(counted, dict) and set(counted) == {"method", "arms"} and isinstance(counted["method"], str),
            "the allocation counts lack their method")
    arms = counted["arms"]
    calls = {str(count) for count in load.calls}
    require(isinstance(arms, dict) and set(arms) == set(harness.ARMS)
            and all(isinstance(arms[arm], dict) and set(arms[arm]) == calls for arm in harness.ARMS),
            "the allocation counts lack an arm or a number of calls")
    for arm in harness.ARMS:
        for report in arms[arm].values():
            require(isinstance(report, dict) and set(report) == set(harness.ALLOCATION_FIELDS)
                    and all(natural(report[field]) for field in harness.ALLOCATION_FIELDS),
                    "an allocation report is malformed")
            require(report["frees"] <= report["allocations"]
                    and report["retained_bytes"] <= report["peak_live_bytes"] <= report["allocated_bytes"],
                    "an allocation report is inconsistent")
            require(report["peak_live_bytes"] >= declared["allocated_bytes"],
                    f"the {arm} count misses the declared storage allocations")
    low, high = (str(count) for count in load.calls)
    stable = all(arms[arm][high] == arms[arm][low] for arm in harness.ARMS)
    retained = arms["llvm"][high]["retained_bytes"] <= arms["plain_c"][high]["retained_bytes"]
    return "pass" if stable and retained else "fail"


def validate_host(record, budgets):
    host = record["host"]
    require(isinstance(host, dict) and host.get("key") in budgets["hosts"], "the record comes from an undeclared host")
    require({"linux": "Linux", "macos": "Darwin"}[host["key"].split("-")[0]] == host.get("system"),
            "the host key differs from the reported system")
    require(isinstance(host.get("cpu"), str) and host["cpu"].strip(), "the record must report the CPU")


def validate_edition(record, budgets, root):
    """The three absolute verdicts of an edition record, recomputed from its rounds."""
    load = harness.EDITIONS[record["workload"]]
    require(set(record) == EDITION_KEYS, "the record has unexpected fields")
    require(record["schema"] == harness.SCHEMA and record["release"] == "0.1.0", "unsupported record")
    require(record["smoke"] is False, "a smoke record is not timing evidence")
    require(record["rows"] == list(load.rows), "unknown workload or rows")
    validate_host(record, budgets)
    require(record["target"].get("llvm") == harness.LLVM_VERSION, "the record needs the pinned LLVM target")
    for source in workload_sources(load):
        require(record["sources"].get(source) == harness.digest(root / source),
                f"{source} changed after the record was taken")
    sealed = record["sealed"]
    require(isinstance(sealed, dict) and set(sealed) == set(harness.SEALED)
            and sealed["integer_result"] == load.result, "the record lacks the certificate both modes sealed")
    rounds = record["rounds"]
    require(isinstance(rounds, list) and len(rounds) == load.rounds, "the record lacks a round")
    for index, entry in enumerate(rounds):
        require(isinstance(entry, dict) and set(entry) == {"order", "phases"}
                and entry["order"] == harness.edition_order(index), "the rounds do not alternate")
        phases = entry["phases"]
        require(isinstance(phases, dict) and set(phases) == set(verdict.PHASES), "a round lacks a phase")
        for name, phase in phases.items():
            wall = phase.get("wall_seconds")
            require(phase.get("exit_code") == 0 and isinstance(wall, (int, float)) and wall > 0
                    and natural(phase.get("max_child_rss_bytes")), f"phase {name} did not succeed")
            if name in harness.VERIFIERS:
                workers = phase.get("workers")
                require(isinstance(workers, list) and workers and all(
                    isinstance(w, dict) and isinstance(w.get("phase"), str)
                    and isinstance(w.get("wall_seconds"), (int, float)) and 0 <= w["wall_seconds"]
                    for w in workers), f"phase {name} lacks its Lean workers")
                # The workers run one after another inside the command.
                require(sum(w["wall_seconds"] for w in workers) <= wall, f"the workers of {name} outlast it")
            else:
                require("workers" not in phase, "checking starts no proof worker")
    try:
        expected = harness.edition_samples(rounds, budgets)
    except verdict.BudgetError as error:
        raise RecordError(str(error)) from error
    require(record["samples"] == json.loads(json.dumps(expected)), "a sample does not follow from the rounds")
    return [record["samples"][phase]["verdict"] for phase in verdict.PHASES]
