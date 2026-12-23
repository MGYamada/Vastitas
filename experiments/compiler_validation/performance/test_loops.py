"""The loop timing program: its expected results, its judgement and its committed records (#411)."""
import json
import re
import unittest

import harness
import loops
import verdict

RECORDS = harness.HERE / "loop-results"


class LoopTests(unittest.TestCase):
    def test_expected_results_follow_from_plain_definitions(self):
        self.assertEqual(loops.sum_of_squares(4), 1 + 4 + 9 + 16)
        self.assertEqual([loops.primes_below(n) for n in (2, 3, 30)], [0, 1, 10])
        # The columns (1, 0), (33, 0) and (1, 0) after 0, 24 and 48 steps.
        self.assertEqual([loops.orbit(n) for n in (0, 24, 48)], [64, 33 * 64, 64])

    def test_the_c_program_has_one_exact_and_one_machine_version_of_each_loop(self):
        source = (harness.ROOT / loops.CONTROLS).read_text()
        self.assertEqual([int(case) for case in re.findall(r"^#(?:el)?if CASE == (\d) ", source, re.M)],
                         [load.case for load in loops.LOOPS.values()])
        self.assertEqual(len(re.findall(r"^static (?:integer|int64_t) run\(void\)", source, re.M)), 2 * len(loops.LOOPS))
        # A 64-bit machine integer holds each result, so the reference program is right for this size.
        for load in loops.LOOPS.values():
            self.assertLess(load.expected(load.n), 2 ** 63)

    def test_the_budget_judges_the_equivalent_program_only(self):
        rows = [{"vastitas": 30_000_000 + i, "exact_c": 10_000_000, "machine_c": 2_000_000} for i in range(12)]
        judged = loops.judge(rows, verdict.load())
        self.assertEqual(judged["verdict"], "fail")
        self.assertAlmostEqual(judged["median_ratio"], 3, places=3)
        self.assertAlmostEqual(judged["reference"]["median_ratio"], 15, places=3)
        self.assertNotIn("verdict", judged["reference"])

    def test_every_committed_record_follows_from_its_times(self):
        budgets = verdict.load()
        for path in sorted(RECORDS.glob("*.json")):
            record = json.loads(path.read_text())
            self.assertEqual((record["schema"], record["issue"], record["smoke"]), (1, 411, False))
            self.assertEqual(record["host"]["key"], path.stem)
            self.assertIn(path.stem, budgets["hosts"])
            self.assertIn(f"clang version {harness.LLVM_VERSION} ", record["clang"] + " ")
            self.assertEqual(record["sources"], {source: harness.digest(harness.ROOT / source) for source in loops.SOURCES})
            self.assertEqual(set(record["loops"]), set(loops.LOOPS))
            for name, loop in record["loops"].items():
                load = loops.LOOPS[name]
                self.assertEqual((loop["iterations"], loop["expected"]), (load.n, str(load.expected(load.n))))
                self.assertEqual(len(loop["elapsed_ns"]), harness.PAIRS)
                self.assertEqual(loop["judged"], loops.judge(loop["elapsed_ns"], budgets))


if __name__ == "__main__":
    unittest.main()
