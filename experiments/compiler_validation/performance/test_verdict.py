import copy
import unittest

import verdict


def pairs(ratio, c_seconds=0.002, count=12, spread=0.0):
    """Alternating pairs whose LLVM/C ratios spread evenly around `ratio`."""
    step = 2 * spread / (count - 1) if count > 1 else 0
    return [(c_seconds * (ratio - spread + i * step), c_seconds) for i in range(count)]


class BudgetTableTests(unittest.TestCase):
    def setUp(self):
        self.budgets = verdict.load()

    def test_the_declared_table_follows_the_decisions(self):
        self.assertEqual(self.budgets["hosts"], ["linux-x86_64", "macos-arm64"])
        self.assertEqual(self.budgets["bulk"], {"ratio": 1.10, "minimum_pass_seconds": 0.001})
        self.assertEqual(self.budgets["tiny"], {"accepted": False, "issue": 875})
        self.assertEqual(tuple(self.budgets["row"]), verdict.ROWS)
        self.assertEqual(self.budgets["row"]["edition-verification"],
                         {"budget": "absolute", "seconds": {"check": 120, "fast": 120, "official": 120}})

    def test_a_widened_missing_or_reordered_budget_is_rejected(self):
        changes = [
            lambda b: b["bulk"].update(ratio=1.25),
            lambda b: b["bulk"].update(minimum_pass_seconds=0.0001),
            lambda b: b["tiny"].update(accepted=True),
            lambda b: b.update(interval=0.9),
            lambda b: b.update(minimum_pairs=4),
            lambda b: b.update(hosts=["linux-x86_64", "linux-x86_64"]),
            lambda b: b.update(hosts=["linux-x86_64"]),
            lambda b: b.update(hosts=["macos-arm64", "linux-x86_64"]),
            lambda b: b.update(hosts=["linux-x86_64", "macos-arm64", "windows-x86_64"]),
            lambda b: b["row"].pop("resources"),
            lambda b: b.update(row=dict(reversed(list(b["row"].items())))),
            lambda b: b["row"].update({"tensor": {"budget": "absolute", "seconds": {"check": 1, "fast": 1, "official": 1}}}),
            lambda b: b["row"]["edition-verification"]["seconds"].update(official=0),
            lambda b: b["row"]["edition-verification"]["seconds"].update(official=240),
            lambda b: b["row"]["edition-verification"]["seconds"].update(check=120.5),
            lambda b: b["row"].update({"edition-verification": {"budget": "bulk"}}),
            lambda b: b.update(extra=1),
        ]
        for change in changes:
            changed = copy.deepcopy(self.budgets)
            change(changed)
            with self.subTest(change=change), self.assertRaises(verdict.BudgetError):
                verdict.validate(changed)


class VerdictTests(unittest.TestCase):
    def setUp(self):
        self.budgets = verdict.load()

    def test_a_bulk_interval_below_the_budget_passes_and_above_it_fails(self):
        self.assertEqual(verdict.bulk_verdict(pairs(1.00, spread=0.02), self.budgets)["verdict"], "pass")
        self.assertEqual(verdict.bulk_verdict(pairs(1.10), self.budgets)["verdict"], "pass")
        self.assertEqual(verdict.bulk_verdict(pairs(1.30, spread=0.05), self.budgets)["verdict"], "fail")

    def test_an_interval_that_crosses_the_budget_is_inconclusive(self):
        result = verdict.bulk_verdict(pairs(1.10, spread=0.08), self.budgets)
        self.assertLess(result["interval"][0], 1.10)
        self.assertGreater(result["interval"][1], 1.10)
        self.assertEqual(result["verdict"], "inconclusive")
        # A median under the budget does not pass while the interval crosses it.
        self.assertEqual(verdict.bulk_verdict(pairs(1.07, spread=0.08), self.budgets)["verdict"], "inconclusive")

    def test_tiny_calls_are_recorded_and_never_accepted(self):
        result = verdict.bulk_verdict(pairs(1.00, c_seconds=0.0005), self.budgets)
        self.assertEqual(result["verdict"], "recorded")
        self.assertEqual(verdict.bulk_verdict(pairs(3.00, c_seconds=0.0005), self.budgets)["verdict"], "recorded")
        # Repeating a short pass for timer resolution does not make it a bulk workload.
        batched = verdict.bulk_verdict(pairs(1.00, c_seconds=0.5), self.budgets, passes=4096)
        self.assertEqual(batched["c_median_pass_seconds"], 0.5 / 4096)
        self.assertEqual(batched["verdict"], "recorded")
        self.assertEqual(verdict.bulk_verdict(pairs(1.00, c_seconds=0.004), self.budgets, passes=2)["verdict"], "pass")
        for bad in [0, 1.5, True]:
            with self.subTest(passes=bad), self.assertRaises(verdict.BudgetError):
                verdict.bulk_verdict(pairs(1.00), self.budgets, passes=bad)

    def test_the_interval_is_seeded_and_uses_the_central_95_percent(self):
        values = [1.0 + i / 100 for i in range(12)]
        first = verdict.median_interval(values, self.budgets)
        self.assertEqual(first, verdict.median_interval(values, self.budgets))
        self.assertLessEqual(first[1][0], first[0])
        self.assertLessEqual(first[0], first[1][1])

    def test_bulk_samples_need_enough_positive_pairs(self):
        for bad in [pairs(1.0, count=11), [(0.002, 0.0)] * 12, [(0.002,)] * 12, "pairs", [(True, 0.002)] * 12]:
            with self.subTest(bad=bad), self.assertRaises(verdict.BudgetError):
                verdict.bulk_verdict(bad, self.budgets)

    def test_a_table_without_both_hosts_cannot_pass_a_row(self):
        narrowed = copy.deepcopy(self.budgets)
        narrowed["hosts"] = ["linux-x86_64"]
        with self.assertRaises(verdict.BudgetError):
            verdict.validate(narrowed)
        self.assertEqual(verdict.row_verdict({"linux-x86_64": ["pass"]}, self.budgets), "unmeasured")

    def test_a_widened_absolute_budget_cannot_pass_a_slow_replay(self):
        widened = copy.deepcopy(self.budgets)
        widened["row"]["edition-verification"]["seconds"]["official"] = 240
        with self.assertRaises(verdict.BudgetError):
            verdict.validate(widened)
        slow = {"check": [2.0] * 5, "fast": [2.0] * 5, "official": [150.0] * 5}
        self.assertEqual(verdict.absolute_verdict(slow, self.budgets)["official"]["verdict"], "fail")

    def test_absolute_phases_are_judged_against_their_seconds(self):
        result = verdict.absolute_verdict(
            {"check": [2.0] * 5, "fast": [118, 119, 121, 122, 120], "official": [150.0] * 5}, self.budgets)
        self.assertEqual({phase: r["verdict"] for phase, r in result.items()},
                         {"check": "pass", "fast": "inconclusive", "official": "fail"})
        for bad in [{"check": [1.0] * 5, "fast": [1.0] * 5}, {"check": [1.0] * 4, "fast": [1.0] * 5, "official": [1.0] * 5},
                    {"official": [1.0] * 5, "fast": [1.0] * 5, "check": [1.0] * 5}]:
            with self.subTest(bad=bad), self.assertRaises(verdict.BudgetError):
                verdict.absolute_verdict(bad, self.budgets)

    def test_a_row_passes_only_when_every_host_passes(self):
        both = {"linux-x86_64": ["pass"], "macos-arm64": ["pass", "recorded"]}
        self.assertEqual(verdict.row_verdict(both, self.budgets), "pass")
        self.assertEqual(verdict.row_verdict({**both, "macos-arm64": ["inconclusive"]}, self.budgets), "inconclusive")
        self.assertEqual(verdict.row_verdict({**both, "linux-x86_64": ["pass", "fail"]}, self.budgets), "fail")
        # A missing host, or a host with only recorded tiny calls, leaves the row unmeasured.
        self.assertEqual(verdict.row_verdict({"linux-x86_64": ["pass"]}, self.budgets), "unmeasured")
        self.assertEqual(verdict.row_verdict({**both, "macos-arm64": ["recorded"]}, self.budgets), "unmeasured")
        for bad in [{"windows": ["pass"]}, {"linux-x86_64": ["fast"]}, {"linux-x86_64": "pass"}]:
            with self.subTest(bad=bad), self.assertRaises(verdict.BudgetError):
                verdict.row_verdict(bad, self.budgets)


if __name__ == "__main__":
    unittest.main()
