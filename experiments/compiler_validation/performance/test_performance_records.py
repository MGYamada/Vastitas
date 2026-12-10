import copy
import json
import tempfile
import unittest
from pathlib import Path

import harness
import records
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
        "sources": {s: harness.digest(harness.ROOT / s) for s in records.workload_sources(load)},
        "tools": {}, "artifacts": {}, "phases": phases,
        "counters": {"runtime_call_sites": {}, "result_counter": load.counter,
                     "peak_rss_bytes": {arm: 4096 for arm in harness.ARMS}, "storage": "none"},
        "samples": samples,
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

    def test_every_committed_record_is_admissible(self):
        committed = records.committed()
        for (host, workload), record in committed.items():
            with self.subTest(host=host, workload=workload):
                records.validate(copy.deepcopy(record), self.budgets)
        # A timed workload is retained from every declared host, never from one alone.
        workloads = {workload for _, workload in committed}
        self.assertEqual(set(committed), {(host, w) for host in self.budgets["hosts"] for w in workloads})


class HarnessTests(unittest.TestCase):
    def test_workloads_cover_their_rows_with_a_bulk_size(self):
        rows = {row for load in harness.WORKLOADS.values() for row in load.rows}
        self.assertEqual(rows, {"functions", "scalar-indexed", "category"})
        self.assertGreaterEqual(harness.PAIRS, verdict.load()["minimum_pairs"])
        for load in harness.WORKLOADS.values():
            self.assertTrue(any(passes == 1 for _, passes in load.sizes))
            for source in records.workload_sources(load):
                self.assertTrue((harness.ROOT / source).is_file(), source)

    def test_runtime_call_sites_count_calls_inside_definitions(self):
        module = ("target datalayout = \"x\"\ntarget triple = \"y\"\ndeclare ptr @a(ptr)\n"
                  "define ptr @f(ptr %0) {\n  %2 = call ptr @a(ptr %0)\n  call void @b(ptr %2)\n"
                  "  %3 = tail call ptr @a(ptr %2)\n  ret ptr %3\n}\n")
        self.assertEqual(harness.runtime_call_sites(module), {"a": 2, "b": 1})
        self.assertEqual(harness.module_body(module), module.split("\n", 2)[2])
        with self.assertRaises(ValueError):
            harness.module_body("define void @f() {\n}\n")


if __name__ == "__main__":
    unittest.main()
