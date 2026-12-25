"""The loop timing program: its expected results, its judgement and its committed records (#411)."""
import json
from pathlib import Path
import re
import shutil
import tempfile
import unittest

import harness
import loops
import verdict

RECORDS = harness.HERE / "loop-results"
HOSTS = dict(zip(verdict.HOSTS, ("Linux x86-64", "macOS arm64"), strict=True))


def table(records):
    """The median ratios to the exact program with their intervals, as the README shows them."""
    def cell(loop):
        low, high = loop["judged"]["interval"]
        return f"{loop['judged']['median_ratio']:.2f} [{low:.2f}, {high:.2f}]"

    return "\n".join([f"| Loop | {' | '.join(HOSTS.values())} |", "| --- | --- | --- |"] + [
        f"| `{name}` | {' | '.join(cell(records[host]['loops'][name]) for host in HOSTS)} |" for name in loops.LOOPS])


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

    @unittest.skipUnless(shutil.which("cc") and shutil.which("true"), "needs a C compiler")
    def test_the_peak_memory_is_that_of_the_program(self):
        # The memory of this process would show in a child that Python forks on Linux (#1210).
        ballast = bytearray(b"x") * (64 << 20)
        with tempfile.TemporaryDirectory() as directory:
            launcher = harness.peak_launcher("cc", [], Path(directory))
            peak = harness.peak_bytes(launcher, [shutil.which("true")])
            self.assertTrue(0 < peak < 16 << 20, peak)
            with self.assertRaisesRegex(ValueError, "exit 1"):
                harness.peak_bytes(launcher, [shutil.which("false")])
        self.assertEqual(len(ballast), 64 << 20)

    def test_every_committed_record_follows_from_its_times(self):
        budgets = verdict.load()
        sources = {source: harness.digest(harness.ROOT / source) for source in loops.SOURCES}
        # The runner that took the records expected another name of the module kind.
        sources[loops.SOURCES[0]] = "3736790ff3652477eef926a073274815367d745035ebe7d155d511a3bbb31eec"
        self.assertEqual({path.stem for path in RECORDS.iterdir()}, set(HOSTS))
        for path in sorted(RECORDS.glob("*.json")):
            record = json.loads(path.read_text())
            self.assertEqual((record["schema"], record["issue"], record["smoke"]), (1, 411, False))
            self.assertEqual(record["host"]["key"], path.stem)
            self.assertIn(f"clang version {harness.LLVM_VERSION} ", record["clang"] + " ")
            self.assertEqual(record["sources"], sources)
            self.assertEqual(set(record["loops"]), set(loops.LOOPS))
            for name, loop in record["loops"].items():
                load = loops.LOOPS[name]
                self.assertEqual((loop["iterations"], loop["expected"]), (load.n, str(load.expected(load.n))))
                self.assertEqual(len(loop["elapsed_ns"]), harness.PAIRS)
                self.assertEqual(loop["judged"], loops.judge(loop["elapsed_ns"], budgets))

    def test_the_readme_shows_the_records(self):
        records = {host: json.loads((RECORDS / f"{host}.json").read_text()) for host in HOSTS}
        self.assertIn(f"\n\n{table(records)}\n\n", (harness.HERE / "README.md").read_text())


if __name__ == "__main__":
    unittest.main()
