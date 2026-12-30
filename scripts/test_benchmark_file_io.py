"""Resource checks for the file transfer comparison."""
from pathlib import Path
import tempfile
import unittest

from benchmark_file_io import check_footprint, memcheck_report, seed, summarize, timed_program


REPORT = """==1== FILE DESCRIPTORS: 9 open (3 std) at exit.
==1== LEAK SUMMARY:
==1==    definitely lost: 0 bytes in 0 blocks
==1==    indirectly lost: 0 bytes in 0 blocks
==1==      possibly lost: 304 bytes in 1 blocks
==1==    still reachable: 17,504 bytes in 20 blocks
==1== ERROR SUMMARY: 0 errors from 0 contexts (suppressed: 0 from 0)
"""


class FileMeasurementTests(unittest.TestCase):
    def test_markers_select_calls_and_skip_declarations(self):
        for mode, start, stop in (("copy", "copy", "flush"), ("whole", "fs_read", "fs_write")):
            def call(name):
                return f"  %x = call ptr @vastitas_io_file_{name}_v1()"
            declaration = f"declare ptr @vastitas_io_file_{start}_v1()"
            body = "\n".join([declaration, call(start), "other", call(stop), "ret"])
            marked = timed_program(body, mode).splitlines()
            self.assertEqual(marked[:7], [declaration, "  call void @measure_begin()", call(start),
                                          "other", call(stop), "  call void @measure_end()", "ret"])
            for bad in (declaration, body + "\n" + call(start), body.replace(call(stop), "")):
                with self.assertRaises(RuntimeError):
                    timed_program(bad, mode)

    def test_ratios_use_the_matching_round_and_preserve_unmeasurable_samples(self):
        def compare(a, b):
            return summarize(dict(vast=dict(samples_ms=a), c=dict(samples_ms=b)))
        a, b = [2, 10, 30] * 8, [1, 10, 15] * 8
        row = compare(a, b)
        self.assertEqual(row["ratio"], 1)
        self.assertEqual(row["paired"]["median_ratio"], 2)
        self.assertEqual(row["median_delta_ms"], 1)
        self.assertEqual(row["paired"], compare(a, b)["paired"])
        self.assertEqual(compare([6] * 12, [4] * 12)["paired"]["interval"], [1.5, 1.5])
        self.assertIsNone(compare([1], [2])["paired"])
        self.assertIsNone(compare(a, [0] * len(a))["ratio"])
        self.assertIsNone(compare(a, [0] + b[1:])["paired"])
        with self.assertRaises(ValueError):
            compare(a[:-1], b)

    def test_unreported_or_failed_checks_are_not_success(self):
        for bad in (REPORT.split("ERROR SUMMARY")[0], REPORT.split("LEAK SUMMARY")[1],
                    REPORT.replace("0 errors", "1 errors"),
                    REPORT.replace("definitely lost: 0", "definitely lost: 1"),
                    REPORT.replace("indirectly lost: 0", "indirectly lost: 88")):
            with self.subTest(report=bad), self.assertRaises(RuntimeError):
                memcheck_report(bad)

    def test_idle_runtime_cannot_mask_an_extra_handle_or_possible_leak(self):
        idle = memcheck_report(REPORT)
        self.assertEqual(idle["still_reachable_bytes"], 17504)
        check_footprint("copy", idle, idle)
        for key in ("open_fds", "possibly_lost_bytes"):
            with self.subTest(key=key), self.assertRaises(RuntimeError):
                check_footprint("copy", {**idle, key: idle[key] + 1}, idle)

    def test_repeatable_inputs_distinguish_consecutive_blocks(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            seed(work, 131073)
            data = (work / "input").read_bytes()
            self.assertEqual(len(data), 131073)
            self.assertNotEqual(data[:65536], data[65536:131072])
            seed(work, len(data))
            self.assertEqual((work / "input").read_bytes(), data)
            seed(work, 0)
            self.assertEqual((work / "input").stat().st_size, 0)
