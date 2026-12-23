"""The committed records of the runtime experiment and the statements that README.md derives from them."""
import json
from pathlib import Path
import unittest

import measure
import verdict

RECORDS = [Path(__file__).resolve().parent / "results" / f"{host}.json" for host in verdict.HOSTS]
STORAGE_HEADER = "454b91e919f3134fb7788486dde284b74533208741b1e6f43e10927b291520f6"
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
            self.assertEqual(record["sources"], {name: measure.digest(path) for name, path in measured.items()})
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
