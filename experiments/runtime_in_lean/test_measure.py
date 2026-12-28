"""The committed records of the runtime experiment and the statements that README.md derives from them."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import unittest

import checked
import measure
import verdict

RECORDS = [Path(__file__).resolve().parent / "results" / f"{host}.json" for host in verdict.HOSTS]
# The original comparison predates the single, counterbalanced call site.
# Its records are historical. Do not attribute those samples to today's driver.
V015_SOURCES = {
    "Direct.lean": "327fcf074fb627a12dcd2f1c090a82283e0574166ba748dcea8bc8f77df82e00",
    "arms.h": "50741a79c3372b8738e108e270d89a7fc300e20845f49ec0f2b52ad8cdd8cc7f",
    "driver.c": "9cd247ea101b9842595a98ffb3338cdd1ae7848c6d6a994a412ee750ebc95185",
    "measure.py": "6a68a6ad77172a68eba458012bb69dc8db79d6f6233d1824fa5ed033e84e196b",
}
STORAGE_HEADER = "d251d912170970322ee6068d408e48c0e15f57607699cb8f60ec7337101ae944"
MODULE = """
define i32 @probe(i64 noundef %0) {
  call void @llvm.lifetime.start.p0(ptr %1)
  %2 = tail call ptr @lean_alloc(i64 8)
  tail call void @cblas_dgemm(i32 1)
}

define void @other() {
  call void @unrelated()
}
"""


class InspectionTests(unittest.TestCase):
    def test_calls_are_those_of_the_named_function(self):
        self.assertEqual(measure.calls(MODULE, "probe"), ["cblas_dgemm", "lean_alloc"])
        self.assertEqual(measure.calls(MODULE, "other"), ["unrelated"])
        with self.assertRaisesRegex(ValueError, "missing function"):
            measure.calls(MODULE, "absent")

    def test_the_order_of_a_release_and_the_call_decides(self):
        source = "LEAN_EXPORT lean_object* ordinary_unsafe_product(lean_object* a){\n%s}\n"
        early, late = "lean_dec_ref(a);\nx = cblas_dgemm(1);\n", "x = cblas_dgemm(1);\nlean_dec_ref(a);\n"
        self.assertTrue(measure.releases_before_call(source % early))
        self.assertFalse(measure.releases_before_call(source % late))

    def test_one_indirect_addition_call_on_both_hosts(self):
        for instruction in ("blr x22", "callq *%r14"):
            code = "_add_many:\n\t" + instruction + "\n\t.cfi_endproc\n"
            self.assertEqual(measure.addition_loop(code), instruction)
            with self.assertRaisesRegex(ValueError, "one indirect"):
                measure.addition_loop(code.replace(instruction, "callq direct_nat_add"))
            with self.assertRaisesRegex(ValueError, "one indirect"):
                measure.addition_loop(code.replace(instruction, instruction + "\n\t" + instruction))

    def test_addition_samples_balance_positions_and_predecessors(self):
        arms = ["c", "direct", "ordinary", "control"]

        def pairs(offsets):
            forward = [[arms[(i + offset) % 4] for offset in offsets] for i in range(4)]
            return [order for f in forward for order in (f, f[::-1])]

        orders = pairs([0, 1, 3, 2])
        row = {"orders": orders, "calls": 8192, "n": 1024,
               "nanoseconds": [dict.fromkeys(arms, 1)] * measure.ROUNDS}
        measure.check_addition_orders(row)
        with self.assertRaisesRegex(ValueError, "predecessors"):
            measure.check_addition_orders(row | {"orders": pairs([0, 1, 2, 3])})
        for change in ({"orders": []}, {"orders": orders[::2] + orders[1::2]}, {"orders": orders[:2] * 4},
                       {"calls": 1024}, {"nanoseconds": row["nanoseconds"][:-1]},
                       {"nanoseconds": [dict.fromkeys(arms[:-1], 1)] * measure.ROUNDS}):
            with self.assertRaises(ValueError):
                measure.check_addition_orders(row | change)

    def test_small_addition_requires_both_intervals(self):
        def judge(c, d):
            return tuple(measure.addition_verdict({"control": {"interval": c}, "direct": {"interval": d}}).values())
        self.assertEqual(judge((.99, 1.01), (1., 1.10)), (True, True))
        self.assertEqual(judge((1.01, 1.02), (.98, 1.11)), (False, False))


class GeneratedRuntimeTests(unittest.TestCase):
    def test_all_representations_and_paired_samples_are_required(self):
        rows = [json.dumps({"case": case, "scalar": tag, "n": n, "calls": 1,
                            "nanoseconds": [{"c": 1, "runtime": 2}]})
                for case, tag, n in sorted(checked.cases())]
        lines = [str(2**100), str(2**100), *rows]
        self.assertEqual(len(checked.check_rows(lines, smoke=True)), 91)
        self.assertEqual(checked.cases() - checked.cases_1208(),
                         {(name, scalar, n) for scalar in range(4) for name, n in
                          [("cell-load", 8), ("cell-store", 8), ("cell-fill", 8), ("cell-fill", 128)]})
        legacy = [line for line in lines if '"cell-' not in line]
        for changed in (legacy, lines[:-1], lines + [rows[0]], [str(2**100), "0", *rows],
                        [*lines[:-1], rows[-1].replace('"runtime"', '"other"')]):
            with self.assertRaises(ValueError):
                checked.check_rows(changed, smoke=True)
        with self.assertRaisesRegex(ValueError, "incomplete runtime pairs"):
            checked.check_rows(lines, smoke=False)


class QualificationTests(unittest.TestCase):
    def test_original_control_missed_one_on_macos(self):
        initial = json.loads((measure.HERE / "results/checked/initial.json").read_text())
        self.assertEqual(set(initial["hosts"]), set(verdict.HOSTS))
        for host, data in initial["hosts"].items():
            row = data["row"]
            self.assertEqual(row["case"], "nat-add-small")
            self.assertEqual(len(row["nanoseconds"]), measure.ROUNDS)
            self.assertEqual(row["summary"], measure.summarize(row, verdict.load()))
            self.assertEqual(row["acceptance"], measure.addition_verdict(row["summary"]))
            self.assertEqual(row["acceptance"]["control_includes_one"], host == "linux-x86_64")

    def test_archived_timing_pairs_and_tables(self):
        """Recompute all intervals, including both C slots, from the CI outputs."""
        readme = (measure.HERE / "README.md").read_text()
        base = measure.HERE / "results" / "checked"
        original, columns = readme.split("## Short transfers and complex columns")
        first = self.check_run(base, original)
        second = self.check_run(base / "columns", columns)
        self.assertEqual(first["runtime.json"], second["runtime.json"])
        for name, digest in first["checked-runtime.json"].items():
            if not name.startswith("cli/Runtime/") or name.endswith("/Exact.lean"):
                self.assertEqual(digest, second["checked-runtime.json"][name], name)

    def check_run(self, directory, readme):
        budgets = verdict.load()
        labels = {"linux-x86_64": "Linux x86-64", "macos-arm64": "macOS arm64"}
        sources = {}
        runs = set()
        for host in verdict.HOSTS:
            label = labels[host]
            path = directory / f"{host}.json"
            record = json.loads(path.read_text())
            runs.add((record["run"], record["revision"]))
            self.assertIn(f"/actions/runs/{record['run']}", readme)
            self.assertIn(f"/commit/{record['revision']}", readme)
            experiment, generated = record["experiment"], record["generated"]
            self.assertEqual(experiment["host"]["key"], host)
            self.assertEqual(generated["host"], host)
            self.assertEqual((experiment["schema"], generated["schema"]), (2, 1))
            self.assertEqual(generated["pipeline"], "default<O2>")
            self.assertEqual(generated["target"]["llvm"], measure.LLVM_VERSION)
            for name in ("llvm_sha256", "object_sha256", "primitive_archive_sha256"):
                self.assertRegex(generated[name], "^[0-9a-f]{64}$")
            for name, result in (("runtime.json", experiment), ("checked-runtime.json", generated)):
                # Reconstruct the exact JSON file written by the timing program.
                data = (json.dumps(result, indent=1, sort_keys=True) + "\n").encode()
                self.assertEqual(hashlib.sha256(data).hexdigest(), record["sha256"][name])
                self.assertFalse(result["smoke"])
                self.assertIn(f"clang version {measure.LLVM_VERSION} ", result["clang"] + " ")
                self.assertEqual(sources.setdefault(name, result["sources"]), result["sources"])
                for row in result["times"]:
                    self.assertEqual(len(row["nanoseconds"]), measure.ROUNDS)
                    self.assertEqual(row["summary"], measure.summarize(row, budgets), (host, row["case"]))

            additions = {r["case"]: r for r in experiment["times"] if r["case"].startswith("nat-add-")}
            self.assertEqual(set(additions), {"nat-add-separate", "nat-add-small", "nat-add-large"})
            small = additions["nat-add-small"]
            self.assertEqual(small["acceptance"], measure.addition_verdict(small["summary"]))
            self.assertTrue(all(small["acceptance"].values()))
            for case, row in additions.items():
                measure.check_addition_orders(row)
                summary = row["summary"]
                cells = [label, f"`{case}`", f"{summary['c']['nanoseconds']:.2f}"]
                for arm in ("control", "direct", "ordinary"):
                    lo, hi = summary[arm]["interval"]
                    cells.append(f"{summary[arm]['median_ratio']:.3f} [{lo:.3f}, {hi:.3f}]")
                self.assertIn("| " + " | ".join(cells) + " |", readme)

            cases = {(r["case"], r["scalar"], r["n"]) for r in generated["times"]}
            self.assertEqual(cases, checked.cases_1208())
            self.assertEqual(len(generated["times"]), len(cases))
            counts = Counter(r["summary"]["runtime"]["judgement"] for r in generated["times"])
            numbers = [str(counts[key]) for key in ("pass", "inconclusive", "fail")]
            self.assertIn("| " + " | ".join([label, *numbers]) + " |", readme)
        self.assertEqual(len(runs), 1)
        return sources


class RecordTests(unittest.TestCase):
    def setUp(self):
        self.records = [json.loads(path.read_text()) for path in RECORDS]

    def test_each_summary_follows_from_its_samples(self):
        budgets = verdict.load()
        for path, record in zip(RECORDS, self.records):
            self.assertEqual((record["schema"], record["smoke"], record["host"]["key"]), (1, False, path.stem))
            self.assertIn(f"clang version {measure.LLVM_VERSION} ", record["clang"] + " ")
            measured = {name: measure.HERE / name for name in measure.SOURCES}
            measured |= {name: measure.ROOT / name for name in measure.RUNTIME}
            self.assertEqual(record["sources"], {name: measure.digest(file) for name, file in measured.items()}
                             | V015_SOURCES)
            # The records name the C files only. This is the header that they included at the measured commit.
            self.assertEqual(measure.digest(measure.ROOT / "lean-kernel/native/storage.h"), STORAGE_HEADER)
            for row in record["times"]:
                self.assertEqual(len(row["nanoseconds"]), measure.ROUNDS)
                self.assertEqual(row["summary"], measure.summarize(row, budgets), row["case"])

    def test_the_readme_shows_the_records(self):
        self.assertIn(measure.table(self.records) + "\n", (measure.HERE / "README.md").read_text())

    def test_the_events_and_accesses_are_those_that_the_readme_states(self):
        for record in self.records:
            self.assertTrue(record["unsafe_product_releases_before_call"])
            self.assertEqual(record["ordinary_calls"]["ordinary_view"], [])
            accesses = record["direct_accesses"]
            self.assertEqual({name for name, value in accesses.items() if value["calls"]},
                             {"direct_multiply", "direct_nat_add"})
            for event in record["events"]:
                case, n, arm = event["case"], event["n"], event["arm"]
                with self.subTest(host=record["host"]["key"], case=case, n=n, arm=arm, shared=event["shared"]):
                    # A region moves only when its caller holds a second reference.
                    self.assertEqual(event["moved"], event["shared"])
                    writes = n * n if arm == "ordinary" and case.startswith(("copy", "product")) else 0
                    self.assertEqual(event["checks"], writes)
                    self.assertEqual(event["copies"], int(event["shared"] and arm == "ordinary"))
                    self.assertEqual(event["allocations"], int(case == "product"))


if __name__ == "__main__":
    unittest.main()
