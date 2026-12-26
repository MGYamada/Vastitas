"""Verify the retained static LLVM and runtime ABI measurements on Linux and macOS."""
import json
import statistics
import unittest

import run


class QualificationRecords(unittest.TestCase):
    def test_s3_lookup_measurement_matches_the_public_module_and_raw_pairs(self):
        folder = run.HERE / "results/macos-arm64"
        array = folder / "s3-array.ll"
        for report, module in [(folder / "s3-lookup-timing.json", folder / "s3-switch.ll"),
                               (folder / "s3-array-timing.json", array),
                               (folder / "s3-codegen-timing.json", array)]:
            with self.subTest(report=report.name):
                self.check_s3_measurement(report, module)
        before = json.loads((folder / "s3-array-timing.json").read_bytes())
        after = json.loads((folder / "s3-codegen-timing.json").read_bytes())
        for name in ("checked.ll", "caller.o", "plain_c.o", "Vastitas.toml"):
            self.assertEqual(before["artifacts"][name], after["artifacts"][name], name)
        self.assertNotEqual(before["artifacts"]["llvm.o"], after["artifacts"]["llvm.o"])

    def check_s3_measurement(self, path, module):
        record = json.loads(path.read_bytes())
        self.assertEqual(record["checked_abi_pairs"], 81)
        self.assertEqual(record["target"]["llvm"], run.LLVM_VERSION)
        self.assertEqual(record["artifacts"]["checked.ll"], run.digest(module))
        self.assertEqual(record["sources"]["llvm/fixtures/S3Composition.vast"],
                         run.digest(run.ROOT / "llvm/fixtures/S3Composition.vast"))
        for name in ("S3Lookup.c", "S3LookupProbe.c", "measure.py"):
            relative = (run.HERE / name).relative_to(run.ROOT)
            self.assertEqual(record["sources"][str(relative)], run.digest(run.ROOT / relative))
        runner = "experiments/compiler_validation/llvm/measure_s3.py"
        # The runners that took the reports. Their modules named the function vq_lookup2.
        if path.name == "s3-codegen-timing.json":
            self.assertEqual(record["llvm_codegen"], "LLVMCodeGenLevelDefault")
            self.assertEqual(record["target"]["codegen"], record["llvm_codegen"])
            self.assertEqual(record["sources"][runner],
                             "af1e7e30cd29d162932ad4ad8d1e0d000d7f12383406b6272437bb30fb16f1bf")
            # The adapter in Rust, which the one in Lean replaced after this report.
            self.assertEqual({name: value for name, value in record["sources"].items() if name.endswith(".rs")}, {
                "src/driver/llvm_backend.rs": "ea83f7a8807eab7a5c10077edb5738d3501b14219b76a491a9ef5ec4927db739",
                "experiments/compiler_validation/llvm/src/main.rs":
                    "6819bbfebadb033da24e6d7a69f603a52cb99411c8d95e8de1c7229dc28b95e8"})
        else:
            # The two earlier reports used the level-None runner from b38eb313.
            self.assertEqual(record["llvm_codegen"], "none, generic CPU, PIC, no passes")
            self.assertEqual(record["sources"][runner], "0586499e8e6478779555abd9737d210129060cff5ce4bd14d0bd3fb1914ab9cd")
        checksums = {64: 9109504, 8192: 10577920, 4194304: 10473962}
        self.assertCountEqual([(row["pairs"], row["scope"]) for row in record["samples"]],
                              [(size, scope) for size in checksums for scope in ("prepared", "full")])
        for row in record["samples"]:
            self.assertEqual(row["pairs"] * row["passes"], row["calls"])
            self.assertEqual(row["calls"], 1 << 22)
            self.assertEqual(row["checksum"], checksums[row["pairs"]])
            self.assertEqual(len(row["raw_pairs"]), 12)
            ratios = []
            for i, pair in enumerate(row["raw_pairs"]):
                self.assertEqual(pair["order"], ["plain_c", "llvm"] if i % 2 else ["llvm", "plain_c"])
                times = pair["elapsed_ns"]
                self.assertGreater(min(times.values()), 0)
                ratios.append(times["llvm"] / times["plain_c"])
            self.assertEqual(row["paired_median_ratio"], statistics.median(ratios))

    def test_static_abi_records_bind_both_hosts_to_the_complete_fixture(self):
        template = (run.HERE / "program.ll.in").read_text()
        for directory, system, arch, triple_prefix in [
            ("macos-arm64", "Darwin", "arm64", "arm64-apple-darwin"),
            ("linux-x86_64", "Linux", "x86_64", "x86_64-unknown-linux-"),
        ]:
            with self.subTest(host=directory):
                path = run.HERE / "results" / directory
                report = json.loads((path / "qualification.json").read_bytes())
                self.assertEqual((report["host"]["system"], report["host"]["machine"]), (system, arch))
                self.assertEqual((report["status"], report["llvm_link_mode"]), ("passed", "static"))
                self.assertEqual((report["llvm"]["version"], report["llvm_sys"]), (run.LLVM_VERSION, "231.0.1"))
                self.assertEqual((report["lean"]["version"], report["lean"]["commit"]),
                                 (run.LEAN_VERSION, run.LEAN_COMMIT))
                self.assertEqual(report["openblas"]["version"], run.BLAS_VERSION)
                config = report["openblas"]["runtime_configuration"].split()
                self.assertIn("SINGLE_THREADED", config)
                self.assertNotIn("USE64BITINT", config)
                required = {"big_nat_square", "indexed_runtime", "sgemm", "dgemm", "cgemm", "zgemm"}
                self.assertLessEqual(required, set(report["checks"]))
                triple, layout = report["target"]["triple"], report["target"]["data_layout"]
                self.assertTrue(triple.startswith(triple_prefix), triple)
                module = path / "program.ll"
                self.assertEqual(module.read_bytes(), run.generated_ir(template, triple, layout))
                self.assertEqual((module.stat().st_size, run.digest(module)),
                                 (report["llvm"]["input_bytes"], report["llvm"]["input_sha256"]))
                for phase in ("backend_build", "llvm_object", "link", "execute"):
                    measured = report["phases"][phase]
                    self.assertEqual(measured["exit_code"], 0)
                    self.assertGreater(measured["max_child_rss_bytes"], 0)
                    self.assertGreater(measured["wall_seconds"], 0)
                for phase in ("reject_changed_bytes", "reject_parser", "reject_layout"):
                    self.assertNotEqual(report["phases"][phase]["exit_code"], 0)
                self.assertGreater(report["build_tree_bytes"], 0)
                self.assertGreater(report["backend_binary_bytes"], 0)
                self.assertGreater(report["artifacts"]["program"]["bytes"], 0)
                comparison = report["emitter_comparison"]
                self.assertEqual(comparison["sha256"],
                                 "635bb0e78a3703614b9f175b13f2a8e2adaa890fe7ed144bc33e6e67fab99414")
                self.assertTrue(comparison["fixtures"]["FamilyComparison"]["reference_results_checked"])
