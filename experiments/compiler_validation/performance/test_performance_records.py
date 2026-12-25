import copy
import json
import re
import struct
import tempfile
import unittest
from pathlib import Path

import harness
import records
import storage_gemm
import storage_reuse
import storage_tree
import verdict


def synthetic(workload, host="linux-x86_64", ratio=1.0, c_ns=2_000_000):
    """A timed record whose raw pairs follow `ratio`, judged by the current rule."""
    load = harness.WORKLOADS[workload]
    budgets = verdict.load()
    phases = {name: {"wall_seconds": 0.5, "user_seconds": 0.4, "system_seconds": 0.1, "max_child_rss_bytes": 4096,
                     "rss_scope": "maximum child-process high-water mark, not simultaneous tree RSS", "exit_code": 0}
              for name in records.phase_names(load)}
    samples = []
    for inputs, passes in load.sizes:
        for scope in harness.SCOPES:
            rows = []
            for index in range(1, harness.PAIRS + 1):
                order = list(harness.ARMS) if index % 2 else list(reversed(harness.ARMS))
                # One pass takes time in proportion to its inputs.
                c = max(1, c_ns * inputs // max(load.sizes)[0]) * passes + 1000 * (index % 5)
                rows.append({"order": order, "elapsed_ns": {"llvm": round(c * ratio) + 500 * (index % 3), "plain_c": c}})
            judged = verdict.bulk_verdict([(r["elapsed_ns"]["llvm"] / 1e9, r["elapsed_ns"]["plain_c"] / 1e9)
                                           for r in rows], budgets, passes)
            samples.append({"scope": scope, "inputs": inputs, "passes": passes, "calls": inputs * passes,
                            "counter": 7, "raw_pairs": rows, **judged})
    record = {
        "schema": harness.SCHEMA, "release": "0.1.0", "workload": workload, "rows": list(load.rows), "smoke": False,
        "route": "check --llvm-proof-input, then the libLLVM object generation of build --llvm-preview",
        "host": {"key": host, "system": "Linux" if host.startswith("linux") else "Darwin", "release": "1",
                 "machine": host.split("-", 1)[1], "cpu": "Example CPU"},
        "threads": 1, "target": {"llvm": harness.LLVM_VERSION}, "clang": f"clang version {harness.LLVM_VERSION} (x)",
        "c_flags": [], "system_sdk": None, "hash_algorithm": "sha256",
        "sources": {s: harness.digest(harness.ROOT / records.measured(load, s)) for s in records.workload_sources(load)},
        "tools": {}, "artifacts": {}, "phases": phases,
        "counters": {"runtime_call_sites": {}, "result_counter": load.counter,
                     "peak_rss_bytes": {arm: 4096 for arm in harness.ARMS}, "storage": "none"},
        "samples": samples,
    }
    return json.loads(json.dumps(record))


def synthetic_program(workload, host="linux-x86_64", ratio=1.0, call_ns=4_000_000, start_ns=2_000_000):
    """A timed program record whose runs follow `ratio`, judged by the current rule."""
    load = harness.PROGRAMS[workload]
    record = synthetic("boxed-arithmetic", host)
    phases = {name: dict(record["phases"]["check"]) for name in records.phase_names(load)}
    runs = []
    for index in range(1, harness.PAIRS + 1):
        noise = 1000 * (index % 7)
        elapsed = {arm: {str(c): start_ns + noise + round(c * call_ns * (ratio if arm == "llvm" else 1.0))
                         for c in load.calls} for arm in harness.ARMS}
        runs.append({"order": harness.program_order(index, load.calls), "elapsed_ns": elapsed})
    record.update(workload=workload, rows=list(load.rows), phases=phases, runs=runs,
                  sources={s: harness.digest(harness.ROOT / s) for s in records.workload_sources(load)},
                  samples=harness.program_samples(runs, load, verdict.load()))
    sites = {name: count for name, count in load.generator.call_sites(load.kind, load.dims, load.calls[-1]).items()
             if count}
    declared = load.generator.declared(load.kind, load.dims)
    record["counters"] = {"runtime_call_sites": {**sites, "vq_storage_new": 1}, "result_counter": load.counter,
                          "peak_rss_bytes": {arm: 4096 for arm in harness.ARMS}, "storage": declared}
    if load.allocation:
        # The LLVM program also allocates its arena and buffer table; the C library retains the same bytes.
        reports = {"llvm": dict(allocations=60, frees=19, allocated_bytes=declared["allocated_bytes"] + 23_368,
                                peak_live_bytes=declared["allocated_bytes"] + 22_344, retained_bytes=5696),
                   "plain_c": dict(allocations=58, frees=17, allocated_bytes=declared["allocated_bytes"] + 23_080,
                                   peak_live_bytes=declared["allocated_bytes"] + 22_056, retained_bytes=5696)}
        record["counters"]["allocation"] = {
            "method": "synthetic", "arms": {arm: {str(c): dict(reports[arm]) for c in load.calls}
                                            for arm in harness.ARMS}}
    return json.loads(json.dumps(record))


def synthetic_edition(workload="edition-boxed-program", host="linux-x86_64", seconds=60.0):
    """A timed edition record whose proof modes take about `seconds`, judged by the current rule."""
    load = harness.EDITIONS[workload]
    usage = {"user_seconds": 0.4, "system_seconds": 0.1, "max_child_rss_bytes": 4096,
             "rss_scope": "maximum child-process high-water mark, not simultaneous tree RSS", "exit_code": 0}
    rounds = []
    for index in range(load.rounds):
        phases = {"check": {"wall_seconds": 0.5 + 0.01 * index, **usage}}
        for mode in harness.VERIFIERS:
            wall = seconds + 0.3 * (index % 3)
            workers = [{"phase": name, "wall_seconds": wall / 4, "user_seconds": 1.0, "system_seconds": 0.1,
                        "peak_rss_bytes": 4096} for name in ("capture", "proof", mode)]
            phases[mode] = {"wall_seconds": wall, **usage, "workers": workers}
        rounds.append({"order": harness.edition_order(index), "phases": phases})
    sealed = {key: "x" for key in harness.SEALED}
    sealed["integer_result"] = load.result
    record = {
        "schema": harness.SCHEMA, "release": "0.1.0", "workload": workload, "rows": list(load.rows), "smoke": False,
        "route": "public check and both modes",
        "host": {"key": host, "system": "Linux" if host.startswith("linux") else "Darwin", "release": "1",
                 "machine": host.split("-", 1)[1], "cpu": "Example CPU"},
        "target": {"llvm": harness.LLVM_VERSION}, "hash_algorithm": "sha256",
        "sources": {s: harness.digest(harness.ROOT / s) for s in records.workload_sources(load)},
        "tools": {}, "sealed": sealed, "rounds": rounds,
        "samples": harness.edition_samples(rounds, verdict.load()),
    }
    return json.loads(json.dumps(record))


class RecordTests(unittest.TestCase):
    def setUp(self):
        self.budgets = verdict.load()

    def test_a_timed_record_recomputes_from_its_raw_pairs(self):
        for workload, load in harness.WORKLOADS.items():
            judged = records.validate(synthetic(workload), self.budgets)
            # The bulk sizes pass and the repeated short passes are recorded tiny calls.
            self.assertEqual(judged, ["recorded", "recorded", "pass", "pass"], workload)

    def test_tampered_smoke_and_stale_records_are_rejected(self):
        changes = [
            lambda r: r.update(smoke=True),
            lambda r: r.update(clang="clang version 23.1.7"),
            lambda r: r["target"].update(llvm="23.1.7"),
            lambda r: r["host"].update(key="windows-x86_64"),
            lambda r: r["host"].update(system="Darwin"),
            lambda r: r["host"].update(cpu=""),
            lambda r: r.update(threads=4),
            lambda r: r["samples"][2].update(median_ratio=0.9),
            lambda r: r["samples"][2].update(verdict="pass" if r["samples"][2]["verdict"] != "pass" else "fail"),
            lambda r: r["samples"][3]["interval"].__setitem__(1, 1.0),
            lambda r: r["samples"][2]["raw_pairs"][0].update(order=list(reversed(r["samples"][2]["raw_pairs"][0]["order"]))),
            lambda r: r["samples"][2]["raw_pairs"].pop(),
            lambda r: r["samples"][2]["raw_pairs"][4]["elapsed_ns"].update(llvm=0),
            lambda r: r["samples"].pop(),
            lambda r: r["samples"].reverse(),
            lambda r: r["samples"][0].update(calls=1),
            lambda r: r["phases"].pop("llvm_object"),
            lambda r: r["phases"]["link_llvm"].update(exit_code=1),
            lambda r: r["counters"]["peak_rss_bytes"].update(llvm=1),
            lambda r: r["sources"].update({harness.WORKLOADS[r["workload"]].fixture: "0" * 64}),
            lambda r: r.update(rows=["tensor"]),
            lambda r: r.update(extra=1),
        ]
        for change in changes:
            record = synthetic("boxed-arithmetic")
            change(record)
            with self.subTest(change=change), self.assertRaises(records.RecordError):
                records.validate(record, self.budgets)

    def test_a_slow_record_fails_and_a_row_needs_both_hosts(self):
        slow = synthetic("s3-composition", ratio=1.5)
        self.assertEqual(records.validate(slow, self.budgets)[2:], ["fail", "fail"])
        with tempfile.TemporaryDirectory() as directory:
            for host in ("linux-x86_64", "macos-arm64"):
                for workload in harness.WORKLOADS:
                    path = Path(directory) / host / f"{workload}.json"
                    path.parent.mkdir(exist_ok=True)
                    path.write_text(json.dumps(synthetic(workload, host)))
            loaded = records.committed(directory)
            self.assertEqual(records.row_verdicts(loaded, self.budgets),
                             {"category": "pass", "functions": "pass", "scalar-indexed": "pass"})
            one_host = {key: value for key, value in loaded.items() if key[0] == "linux-x86_64"}
            self.assertEqual(set(records.row_verdicts(one_host, self.budgets).values()), {"unmeasured"})
            misfiled = Path(directory) / "macos-arm64" / "s3-composition.json"
            misfiled.write_text(json.dumps(synthetic("s3-composition", "linux-x86_64")))
            with self.assertRaises(records.RecordError):
                records.committed(directory)

    def test_a_program_record_follows_from_its_alternating_runs(self):
        for workload, load in harness.PROGRAMS.items():
            # A resources program adds the verdict of its allocation counts.
            expected = ["pass"] * (3 if load.allocation else 2)
            self.assertEqual(records.validate(synthetic_program(workload), self.budgets), expected, workload)
        slow = synthetic_program("gemm-f64-cc", ratio=1.4)
        # The reuse scope removes the common start-up time, so it shows the slowdown in full.
        self.assertEqual([s["scope"] for s in slow["samples"]], ["process", "reuse"])
        self.assertEqual(records.validate(slow, self.budgets), ["fail", "fail"])
        self.assertAlmostEqual(slow["samples"][1]["median_ratio"], 1.4, places=6)
        changes = [
            lambda r: r["runs"].pop(),
            lambda r: r["runs"][0].update(order=list(reversed(r["runs"][0]["order"]))),
            lambda r: r["runs"][3]["elapsed_ns"]["llvm"].update({"9": 1}),
            lambda r: r["runs"][3]["elapsed_ns"]["plain_c"].pop("1"),
            lambda r: r["samples"][1]["raw_pairs"][0]["elapsed_ns"].update(llvm=1),
            lambda r: r["samples"][1].update(verdict="fail"),
            lambda r: r["samples"].pop(),
            lambda r: r.pop("runs"),
            lambda r: r["counters"]["storage"].update(copied_bytes=1),
            lambda r: r["counters"]["runtime_call_sites"].update(vq_storage_copy=1),
            lambda r: r["counters"]["runtime_call_sites"].update(vq_storage_gemm=8),
            lambda r: r["phases"].pop("build_llvm_9"),
            lambda r: r["sources"].update({"experiments/compiler_validation/performance/StorageGemm.c": "0" * 64}),
        ]
        for change in changes:
            record = synthetic_program("gemm-f32-rr")
            change(record)
            with self.subTest(change=change), self.assertRaises(records.RecordError):
                records.validate(record, self.budgets)

    def test_a_more_calls_run_that_is_not_slower_leaves_the_reuse_scope_inconclusive(self):
        record = synthetic_program("reuse-f64-cc", "macos-arm64")
        load = harness.PROGRAMS["reuse-f64-cc"]
        low, high = (str(c) for c in load.calls)
        # In one pair, noise makes the C run with more calls faster than the one with fewer calls.
        elapsed = record["runs"][4]["elapsed_ns"]["plain_c"]
        elapsed[high] = elapsed[low] - 1000
        record["samples"] = json.loads(json.dumps(harness.program_samples(record["runs"], load, self.budgets)))
        process, reuse = record["samples"]
        self.assertEqual(process["verdict"], "pass")
        self.assertEqual((reuse["verdict"], reuse["median_ratio"], reuse["interval"]), ("inconclusive", None, None))
        self.assertEqual(records.validate(record, self.budgets), ["pass", "inconclusive", "pass"])
        # A record cannot claim a ratio that its runs do not resolve.
        record["samples"][1].update(median_ratio=1.0, interval=[0.99, 1.01], verdict="pass")
        with self.assertRaises(records.RecordError):
            records.validate(record, self.budgets)

    def test_allocation_that_depends_on_calls_fails_and_a_partial_count_is_rejected(self):
        def counts(record, arm, calls):
            return record["counters"]["allocation"]["arms"][arm][calls]

        failing = [
            # One allocation per call that is freed again: the peak stays, the count grows.
            lambda r: counts(r, "llvm", "9").update(allocations=68, frees=27),
            # A peak that grows with the number of calls.
            lambda r: counts(r, "llvm", "9").update(peak_live_bytes=counts(r, "llvm", "9")["peak_live_bytes"] + 64),
            # Bytes still live at exit that the C program frees.
            lambda r: [counts(r, "llvm", c).update(retained_bytes=5760) for c in ("1", "9")],
            # The comparator must reuse its buffers too.
            lambda r: counts(r, "plain_c", "9").update(allocations=66, frees=25),
        ]
        for change in failing:
            record = synthetic_program("reuse-f64-rr")
            change(record)
            with self.subTest(change=change):
                self.assertEqual(records.validate(record, self.budgets), ["pass", "pass", "fail"])
        rejected = [
            lambda r: r["counters"].pop("allocation"),
            lambda r: r["counters"]["allocation"]["arms"]["llvm"].pop("1"),
            lambda r: counts(r, "plain_c", "1").pop("frees"),
            lambda r: counts(r, "llvm", "1").update(allocations=-1),
            lambda r: counts(r, "llvm", "1").update(frees=61),
            # A count below the declared allocations did not observe the storage runtime.
            lambda r: [counts(r, "llvm", c).update(peak_live_bytes=4096, retained_bytes=0) for c in ("1", "9")],
            lambda r: r["phases"].pop("compile_allocation_counter"),
        ]
        for change in rejected:
            record = synthetic_program("reuse-f64-cc")
            change(record)
            with self.subTest(change=change), self.assertRaises(records.RecordError):
                records.validate(record, self.budgets)
        # A program outside the resources row carries no allocation counts.
        gemm = synthetic_program("gemm-f64-rr")
        gemm["counters"]["allocation"] = synthetic_program("reuse-f64-rr")["counters"]["allocation"]
        with self.assertRaises(records.RecordError):
            records.validate(gemm, self.budgets)

    def test_an_edition_record_judges_each_phase_against_its_absolute_budget(self):
        self.assertEqual(records.validate(synthetic_edition(), self.budgets), ["pass", "pass", "pass"])
        # A median above the 120-second worker limit fails; one near it stays inconclusive.
        self.assertEqual(records.validate(synthetic_edition(seconds=130.0), self.budgets), ["pass", "fail", "fail"])
        self.assertEqual(records.validate(synthetic_edition(seconds=119.8), self.budgets),
                         ["pass", "inconclusive", "inconclusive"])
        with tempfile.TemporaryDirectory() as directory:
            for host in self.budgets["hosts"]:
                path = Path(directory) / host / "edition-boxed-program.json"
                path.parent.mkdir()
                path.write_text(json.dumps(synthetic_edition(host=host)))
            loaded = records.committed(directory)
            self.assertEqual(records.row_verdicts(loaded, self.budgets), {"edition-verification": "pass"})
            one_host = {key: value for key, value in loaded.items() if key[0] == "macos-arm64"}
            self.assertEqual(records.row_verdicts(one_host, self.budgets), {"edition-verification": "unmeasured"})

    def test_tampered_and_partial_edition_records_are_rejected(self):
        def swap(r):
            r["rounds"][1]["order"] = r["rounds"][0]["order"]

        changes = [
            lambda r: r.update(smoke=True),
            lambda r: r.update(rows=["functions"]),
            lambda r: r["host"].update(key="windows-x86_64"),
            lambda r: r["sealed"].update(integer_result="84"),
            lambda r: r["sealed"].pop("certificate"),
            lambda r: r["sources"].update({"llvm/fixtures/BoxedProgram.vast": "0" * 64}),
            swap,
            lambda r: r["rounds"].pop(),
            lambda r: r["rounds"][2]["phases"].pop("official"),
            lambda r: r["rounds"][0]["phases"]["fast"].update(exit_code=1),
            lambda r: r["rounds"][0]["phases"]["fast"].pop("workers"),
            lambda r: r["rounds"][0]["phases"]["check"].update(workers=[]),
            # The Lean workers run in sequence inside the command and cannot outlast it.
            lambda r: r["rounds"][3]["phases"]["official"].update(wall_seconds=1.0),
            lambda r: r["samples"]["official"].update(verdict="pass", median_seconds=1.0),
            lambda r: r["rounds"][4]["phases"]["fast"].update(wall_seconds=200.0),
            lambda r: r.update(extra=1),
        ]
        for index, change in enumerate(changes):
            record = synthetic_edition()
            change(record)
            with self.subTest(index=index), self.assertRaises(records.RecordError):
                records.validate(record, self.budgets)

    def test_every_committed_record_is_admissible(self):
        committed = records.committed()
        for (host, workload), record in committed.items():
            with self.subTest(host=host, workload=workload):
                records.validate(copy.deepcopy(record), self.budgets)
        workloads = set(harness.WORKLOADS) | set(harness.PROGRAMS) | set(harness.EDITIONS)
        self.assertEqual(set(committed), {(host, w) for host in self.budgets["hosts"] for w in workloads})


def performance_cell(index, name):
    return next(row for row in index["row"] if row["id"] == name)["dimension"]["performance"]


class ReleaseIndexTests(unittest.TestCase):
    """The release index completes a performance cell only from the committed records."""

    def setUp(self):
        self.verdicts = records.row_verdicts(records.committed(), verdict.load())
        self.index = records.release_index()

    def test_every_claimed_row_is_measured_and_only_passing_rows_are_complete(self):
        claimed = {row["id"] for row in self.index["row"]
                   if row["dimension"]["performance"]["state"] != "not-claimed"}
        self.assertEqual(set(self.verdicts), claimed)
        self.assertEqual(records.release_cells(self.index, self.verdicts), [])

    def test_gemm_records_cannot_replace_missing_contraction_trees(self):
        data = records.committed()
        budgets = verdict.load()
        for missing in [{("macos-arm64", "tree-f64-rr")},
                        {key for key in data if key[1].startswith("tree-")}]:
            with self.subTest(missing=missing):
                partial = {key: value for key, value in data.items() if key not in missing}
                judged = records.row_verdicts(partial, budgets)
                self.assertEqual(judged["tensor"], "unmeasured")
                self.assertEqual(judged["numerical"], "pass")
                self.assertEqual(records.release_cells(self.index, judged),
                                 ["tensor: no committed record on every declared host"])

    def test_a_row_that_does_not_pass_on_both_hosts_leaves_its_cell_open(self):
        index = copy.deepcopy(self.index)
        performance_cell(index, "category")["state"] = "complete"
        self.assertEqual(records.release_cells(index, {**self.verdicts, "category": "pass"}), [])
        for judged in ("inconclusive", "fail"):
            with self.subTest(judged=judged):
                self.assertEqual(records.release_cells(index, {**self.verdicts, "category": judged}),
                                 [f"category: complete while the row is {judged}"])
        # A row timed on one host only, or not at all, is unmeasured whatever its state.
        one_host = {**self.verdicts, "category": "unmeasured"}
        missing = {name: v for name, v in self.verdicts.items() if name != "category"}
        for verdicts in (one_host, missing):
            self.assertEqual(records.release_cells(index, verdicts),
                             ["category: no committed record on every declared host"])
        # An open cell names the issue that owns its gap.
        performance_cell(index, "category").update(state="partial", note="Timed on both hosts.")
        self.assertEqual(records.release_cells(index, {**self.verdicts, "category": "inconclusive"}),
                         ["category: the inconclusive row names no issue for its gap"])
        performance_cell(index, "category")["note"] += " [#1](https://github.com/MGYamada/Vastitas/issues/1)"
        self.assertEqual(records.release_cells(index, {**self.verdicts, "category": "inconclusive"}), [])
        # A measured row cannot be excluded from the release.
        performance_cell(index, "category")["state"] = "not-claimed"
        self.assertEqual(records.release_cells(index, self.verdicts), ["category: a measured row is not claimed"])


class HarnessTests(unittest.TestCase):
    def test_workloads_cover_their_rows_with_a_bulk_size(self):
        rows = {row for load in [*harness.WORKLOADS.values(), *harness.PROGRAMS.values()] for row in load.rows}
        self.assertEqual(rows, {"functions", "scalar-indexed", "category", "numerical", "tensor", "resources"})
        for name, shape in harness.SHAPES.items():
            kinds = {load.kind for load in harness.PROGRAMS.values() if load.shape == name}
            self.assertEqual(kinds, set(shape.generator.KINDS), name)
        for load in harness.PROGRAMS.values():
            if load.blas:
                # One pass of the smallest program, one real F32 GEMM call, needs about
                # 0.25 Gflop: several milliseconds on one core, so no pass is a tiny call.
                self.assertGreaterEqual(load.work(), 125_000_000)
            else:
                # One reuse call copies at least 96 MiB: over a millisecond even at 64 GiB/s,
                # so no pass is a tiny call.
                self.assertGreaterEqual(load.generator.declared(load.kind, load.dims)["copied_bytes_per_call"],
                                        96 << 20)
            self.assertEqual(load.allocation, "resources" in load.rows)
            self.assertLess(load.calls[0], load.calls[1])
        self.assertGreaterEqual(harness.PAIRS, verdict.load()["minimum_pairs"])
        for load in harness.WORKLOADS.values():
            self.assertTrue(any(passes == 1 for _, passes in load.sizes))
            for source in records.workload_sources(load):
                self.assertTrue((harness.ROOT / source).is_file(), source)

    def test_editions_alternate_three_phases_over_enough_rounds(self):
        budgets = verdict.load()
        self.assertEqual({row for load in harness.EDITIONS.values() for row in load.rows}, {"edition-verification"})
        self.assertEqual(budgets["row"]["edition-verification"]["budget"], "absolute")
        for load in harness.EDITIONS.values():
            # The absolute verdict needs at least five times of each phase.
            self.assertGreaterEqual(load.rounds, 5)
            self.assertTrue((harness.ROOT / load.fixture).is_file())
        self.assertEqual([harness.edition_order(i) for i in range(2)],
                         [["check", "fast", "official"], ["official", "fast", "check"]])
        self.assertEqual(set(harness.VERIFIERS), set(verdict.PHASES) - {"check"})
        self.assertFalse(set(harness.EDITIONS) & (set(harness.WORKLOADS) | set(harness.PROGRAMS)))

    def test_runtime_call_sites_count_calls_inside_definitions(self):
        module = ("target datalayout = \"x\"\ntarget triple = \"y\"\ndeclare ptr @a(ptr)\n"
                  "define ptr @f(ptr %0) {\n  %2 = call ptr @a(ptr %0)\n  call void @b(ptr %2)\n"
                  "  %3 = tail call ptr @a(ptr %2)\n  ret ptr %3\n}\n")
        self.assertEqual(harness.runtime_call_sites(module), {"a": 2, "b": 1})
        self.assertEqual(harness.module_body(module), module.split("\n", 2)[2])
        with self.assertRaises(ValueError):
            harness.module_body("define void @f() {\n}\n")


class StorageGemmTests(unittest.TestCase):
    def test_the_corner_is_the_exact_product_in_every_representation(self):
        dims = m, n, k = 5, 4, 7
        for kind in storage_gemm.KINDS:
            fills, patches = storage_gemm.values(kind, m, n, k)

            def cell(name, r, c):
                return {(i, j): v for i, j, v in patches[name]}.get((r, c), fills[name])
            for calls in (1, 3):
                expected = [0.0, 0.0]
                for _ in range(calls):
                    for l in range(k):
                        x, y = cell("a", 0, l), cell("b", l, 0)
                        expected[0] += x[0] * y[0] - x[1] * y[1]
                        expected[1] += x[0] * y[1] + x[1] * y[0]
                self.assertEqual(storage_gemm.corner(kind, dims, calls), tuple(expected), kind)
                # Dyadic values keep every sum exact, even in single precision.
                for value in expected:
                    self.assertEqual(value, float(struct.unpack("f", struct.pack("f", value))[0]))

    def test_both_arms_share_the_values_and_declared_effects(self):
        kind, dims = "F32<CC>", (6, 5, 4)
        source = storage_gemm.source(kind, dims, 3)
        header = storage_gemm.c_header(kind, dims, 3)
        self.assertEqual(source.count("gemm(left, right, destination, accumulate, NativeFast"), 3)
        self.assertIn("allocate a: F32<CC>[24];", source)
        corner = storage_gemm.corner(kind, dims, 3)
        self.assertIn(f"expect(loan_c, 0, 0, complex32({corner[0]!r}, {corner[1]!r}));", source)
        self.assertIn("#define CASE_CALLS 3", header)
        self.assertIn("typedef float scalar_t;", header)
        self.assertIn(f"expected[2] = {{{corner[0].hex()}, {corner[1].hex()}}}", header)
        self.assertEqual(storage_gemm.declared(kind, dims)["allocated_bytes"], 8 * (6 * 4 + 4 * 5 + 6 * 5))


class StorageTreeTests(unittest.TestCase):
    def test_every_tree_runs_whole_on_the_same_buffers(self):
        dims = (2, 3, 4, 5, 6)
        for kind in storage_tree.KINDS:
            source = storage_tree.source(kind, dims, 3)
            self.assertEqual(source.count("contract_tree("), 3)
            self.assertEqual(source.count("allocate "), 6)
            self.assertEqual(source.count("expect(checked,"), 3)
            # Each tree declares its own names; no declaration repeats.
            declared = re.findall(r"\b(?:borrow|tensor|occurrence|edge|join) (\w+) =", source)
            self.assertEqual(len(declared), len(set(declared)))
            header = storage_tree.c_header(kind, dims, 3)
            self.assertIn("#define CASE_CALLS 3", header)
            self.assertIn(f"static const unsigned scalar = {storage_tree.KINDS[kind]};", header)
            # The same anchors as the contraction-tree experiment, for any number of trees.
            single = storage_tree.cases.source(storage_tree.case(kind, dims))
            self.assertEqual(re.findall(r"expect\(checked.*", source), re.findall(r"expect\(checked.*", single))

    def test_the_declared_effects_count_both_packs(self):
        i, k, j, a, b = dims = (2, 3, 4, 5, 6)
        effects = storage_tree.declared("F64<CC>", dims)
        self.assertEqual(effects["packed_bytes_per_call"], 16 * (i * k * j + i * j * a))
        self.assertEqual(storage_tree.multiply_adds(dims), i * j * k * a + i * a * j * b)
        self.assertEqual(storage_tree.call_sites("F64<RR>", dims, 4)["vq_storage_gemm"], 8)


class StorageReuseTests(unittest.TestCase):
    def test_every_call_copies_through_the_same_loans_without_allocating(self):
        dims = rows, columns = (6, 5)
        for kind, (width, words) in storage_reuse.KINDS.items():
            source = storage_reuse.source(kind, dims, 4)
            main = source[source.index("resource fn main"):]
            self.assertEqual(main.count("call stage(input, work, output) -> ();"), 4)
            # Allocation, the owners' borrows and the drops happen once, outside the calls.
            self.assertEqual(source.count("allocate "), 3)
            self.assertEqual(source.count("drop("), 3)
            stage = source[:source.index("resource fn main")]
            self.assertNotIn("allocate", stage)
            self.assertNotIn("borrow", stage)
            self.assertEqual(stage.count("copy("), 2)
            self.assertEqual(storage_reuse.call_sites(kind, dims, 4)["vq_storage_copy"], 8)
            # Every view lies inside its allocation, and the padded views have a nonzero offset.
            for name, (offset, leading, capacity) in storage_reuse.layouts(kind, dims).items():
                self.assertGreaterEqual(leading, rows)
                self.assertEqual(capacity, offset + leading * columns, name)
                self.assertIn(f"allocate {name}: {kind}[{capacity}];", source)
            header = storage_reuse.c_header(kind, dims, 4)
            self.assertIn(f"typedef struct {{ double part[{words}]; }} cell_t;", header)
            self.assertIn("#define CASE_CALLS 4", header)
            effects = storage_reuse.declared(kind, dims)
            self.assertEqual(effects["copied_bytes_per_call"], 2 * width * rows * columns)
            self.assertEqual(effects["allocated_bytes"],
                             width * sum(c for _, _, c in storage_reuse.layouts(kind, dims).values()))

    def test_the_checked_cells_are_the_patches_and_one_constant_cell(self):
        dims = rows, columns = (6, 5)
        for kind in storage_reuse.KINDS:
            fill, patches, sentinel, checked = storage_reuse.values(kind, dims)
            self.assertEqual(checked[:len(patches)], patches)
            constant = checked[-1]
            self.assertNotIn(constant[:2], [(r, c) for r, c, _ in patches])
            self.assertEqual(constant[2], fill)
            # A copy that missed the scratch would leave its sentinel, which no checked value equals.
            self.assertNotIn(sentinel, [v for _, _, v in checked])
            source = storage_reuse.source(kind, dims, 2)
            for r, c, v in checked:
                self.assertIn(f"expect(checked, {r}, {c}, {storage_reuse.literal(kind, v)});", source)


if __name__ == "__main__":
    unittest.main()
