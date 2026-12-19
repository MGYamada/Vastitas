"""Structural and fail-closed execution tests for examples/corpus.toml."""

from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

import capture_emit
import check_conformance_corpus as corpus


class ConformanceCorpusTests(unittest.TestCase):
    def fixture(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        repo = Path(temporary.name)
        examples = repo / "examples"
        (examples / "book" / "values").mkdir(parents=True)
        (examples / "book" / "values" / "one.vast").write_text("fn main() -> Int { 1 }\n")
        (examples / "corpus.toml").write_text(
            'schema_version = 1\n[[case]]\nid = "book.values.one"\n'
            'kind = "source"\npath = "book/values/one.vast"\nexpect = "accept"\n'
        )
        return examples, repo

    def test_all_tracked_examples_have_one_manifest_entry(self):
        cases = corpus.load_cases()
        self.assertTrue(any(c["kind"] == "source" and c["expect"] == "accept" for c in cases))
        self.assertTrue(any(c["kind"] == "package" and c["expect"] == "reject" for c in cases))
        self.assertTrue(any(c["expect"] == "dependency" for c in cases))
        self.assertEqual(len({c["id"] for c in cases}), len(cases))

    def test_flat_examples_always_compare_both_output_streams(self):
        for case in corpus.load_cases():
            if case["kind"] == "source" and case["expect"] == "accept":
                with self.subTest(case=case["id"]):
                    self.assertIn("stdout", case)
                    self.assertIn("stderr", case)

    def test_unindexed_source_is_not_silently_ignored(self):
        examples, root = self.fixture()
        corpus.load_cases(examples, root)
        (examples / "book" / "values" / "orphan.vast").write_text("fn main() -> Int { 2 }\n")
        with self.assertRaisesRegex(ValueError, "unregistered Vastitas source"):
            corpus.load_cases(examples, root)

    def test_duplicate_ids_and_escaping_paths_fail_closed(self):
        examples, root = self.fixture()
        manifest = examples / "corpus.toml"
        original = manifest.read_text()
        manifest.write_text(original + "[[case]]" + original.split("[[case]]", 1)[1])
        with self.assertRaisesRegex(ValueError, "duplicate case id"):
            corpus.load_cases(examples, root)
        manifest.write_text(original.replace('book/values/one.vast', '../README.md'))
        with self.assertRaisesRegex(ValueError, "escaping path"):
            corpus.load_cases(examples, root)

    def test_rejections_check_both_exit_status_and_diagnostic(self):
        case = {"id": "reject.names.missing", "path": "reject/names/missing.vast",
                "kind": "source", "expect": "reject", "diagnostic": "E_NAME"}
        with mock.patch.object(corpus.subprocess, "run") as run:
            run.return_value = subprocess.CompletedProcess([], 1, b"", b"E_NAME: unknown name")
            corpus.execute(case, Path("/fake/compiler"))
            run.return_value = subprocess.CompletedProcess([], 0, b"", b"E_NAME: unknown name")
            with self.assertRaisesRegex(ValueError, "expected rejection"):
                corpus.execute(case, Path("/fake/compiler"))
            run.return_value = subprocess.CompletedProcess([], 1, b"", b"E_TYPE: mismatch")
            with self.assertRaisesRegex(ValueError, "expected rejection"):
                corpus.execute(case, Path("/fake/compiler"))
            run.return_value = subprocess.CompletedProcess(
                [], 1, b"", b"E_TYPE: wrong type\nnote: E_NAME: this is not the first error"
            )
            with self.assertRaisesRegex(ValueError, "expected rejection"):
                corpus.execute(case, Path("/fake/compiler"))

    def test_deferred_cases_retain_an_exact_executable_result(self):
        examples, root = self.fixture()
        path = examples / "corpus.toml"
        original = path.read_text() + 'build_diagnostic = "E_UNSUPPORTED"\n'
        fields = ['exit_code = 42\n', 'stdout = ""\n', 'stderr = ""\n']
        for field in fields:
            path.write_text(original + "".join(fields).replace(field, ""))
            with self.assertRaisesRegex(ValueError, "deferred LLVM witness"):
                corpus.load_cases(examples, root)
        for bad in ("-1", "256", "true"):
            path.write_text(original + "".join(fields).replace("42", bad))
            with self.assertRaisesRegex(ValueError, "invalid native exit"):
                corpus.load_cases(examples, root)
        path.write_text(original + "".join(fields))
        case, = corpus.load_cases(examples, root)
        del case["build_diagnostic"]
        ok = subprocess.CompletedProcess([], 0, b"", b"")
        with mock.patch.object(corpus.subprocess, "run") as run:
            run.side_effect = [ok, ok, subprocess.CompletedProcess([], 42, b"", b"")]
            corpus.execute(case, Path("/fake/compiler"))
            run.side_effect = [ok, ok, ok]
            with self.assertRaisesRegex(ValueError, "expected exit 42"):
                corpus.execute(case, Path("/fake/compiler"))

    def test_deferred_witness_requires_acceptance_then_exact_llvm_refusal(self):
        case = {"id": "book.values.one", "path": "book/values/one.vast", "kind": "source",
                "expect": "accept", "exit_code": 0, "stdout": "", "stderr": "one = 1\n",
                "build_diagnostic": "E_UNSUPPORTED"}
        ok = subprocess.CompletedProcess([], 0, b"", b"")
        refused = subprocess.CompletedProcess([], 1, b"", b"E_UNSUPPORTED: unavailable\n")
        wrong = subprocess.CompletedProcess([], 1, b"", b"E_BUILD: failed\n")
        with mock.patch.object(corpus.subprocess, "run") as run:
            run.side_effect = [ok, refused]
            corpus.execute(case, Path("/fake/compiler"))
            for results in ([ok, ok], [ok, wrong], [refused]):
                run.side_effect = results
                with self.assertRaises(ValueError):
                    corpus.execute(case, Path("/fake/compiler"))

    def test_native_witness_checks_both_output_streams(self):
        case = {"id": "book.values.one", "path": "book/values/one.vast", "kind": "source",
                "expect": "accept", "stdout": "", "stderr": "one = 1\n"}
        ok = subprocess.CompletedProcess([], 0, b"", b"")
        with mock.patch.object(corpus.subprocess, "run") as run:
            run.side_effect = [ok, ok, subprocess.CompletedProcess([], 0, b"", b"one = 1\n")]
            corpus.execute(case, Path("/fake/compiler"))
            run.side_effect = [ok, ok, subprocess.CompletedProcess([], 0, b"one = 1\n", b"")]
            with self.assertRaisesRegex(ValueError, "expected exit 0 and output"):
                corpus.execute(case, Path("/fake/compiler"))

    def test_rejects_a_dependency_manifest_link_outside_the_repository(self):
        examples, root = self.fixture()
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        external = Path(temporary.name) / "Vastitas.toml"
        external.write_text('[package]\nname = "base"\nroot = "main.vast"\n')
        (root / "base").mkdir()
        (root / "base/Vastitas.toml").symlink_to(external)
        app = examples / "packages" / "core" / "app"
        app.mkdir(parents=True)
        (app / "Vastitas.toml").write_text(
            '[package]\nname = "app"\nroot = "main.vast"\n'
            '[dependencies]\nbase = { path = "../../../../base" }\n'
        )
        with (examples / "corpus.toml").open("a") as index:
            index.write('\n[[case]]\nid = "package.core.app"\nkind = "package"\n'
                        'path = "packages/core/app/Vastitas.toml"\nexpect = "accept"\n')
        with self.assertRaisesRegex(ValueError, "broken path dependency base"):
            corpus.load_cases(examples, root)

    def test_dependency_fixtures_must_be_in_a_checked_package_closure(self):
        examples, root = self.fixture()
        app = examples / "packages" / "core" / "app"
        base = examples / "packages" / "core" / "base"
        app.mkdir(parents=True)
        base.mkdir(parents=True)
        for package in (app, base):
            (package / "main.vast").write_text("fn main() -> Int { 1 }\n")
        (base / "Vastitas.toml").write_text('[package]\nname = "base"\nroot = "main.vast"\n')
        (app / "Vastitas.toml").write_text(
            '[package]\nname = "app"\nroot = "main.vast"\n'
            '[dependencies]\nbase = { path = "../base" }\n'
        )
        index = examples / "corpus.toml"
        original = index.read_text()
        index.write_text(original +
            '[[case]]\nid = "package.core.app"\nkind = "package"\n'
            'path = "packages/core/app/Vastitas.toml"\nexpect = "accept"\n' +
            '[[case]]\nid = "package.core.base"\nkind = "package"\n'
            'path = "packages/core/base/Vastitas.toml"\nexpect = "dependency"\n'
            'covered_by = "package.core.app"\n')
        self.assertEqual(len(corpus.load_cases(examples, root)), 3)
        (app / "Vastitas.toml").write_text('[package]\nname = "app"\nroot = "main.vast"\n')
        with self.assertRaisesRegex(ValueError, "not in .* dependency closure"):
            corpus.load_cases(examples, root)
        (app / "Vastitas.toml").write_text(
            '[package]\nname = "app"\nroot = "main.vast"\n'
            '[dependencies]\nbase = { path = "../base" }\n'
        )
        index.write_text(index.read_text().replace(
            'covered_by = "package.core.app"', 'covered_by = "book.values.one"'))
        with self.assertRaisesRegex(ValueError, "covered_by must name an accepted package"):
            corpus.load_cases(examples, root)

    def test_dependency_filter_runs_its_covering_package(self):
        app = {"id": "package.core.app", "kind": "package", "expect": "accept"}
        base = {"id": "package.core.base", "kind": "package", "expect": "dependency",
                "covered_by": app["id"]}
        with tempfile.TemporaryDirectory() as temporary:
            cli = Path(temporary) / "vastitas"
            cli.touch()
            with mock.patch.object(corpus, "load_cases", return_value=[base, app]), \
                 mock.patch.object(corpus, "execute") as execute, \
                 mock.patch("sys.argv", ["check_conformance_corpus.py", "--run",
                                         "--case", "package.core.base", "--cli", str(cli)]):
                self.assertEqual(corpus.main(), 0)
                execute.assert_called_once_with(app, cli.resolve())

    def test_emit_capture_covers_the_same_accepted_cases(self):
        expected = {tuple(corpus.arguments(case)) for case in corpus.load_cases()}
        captures = capture_emit.corpus()
        actual = {tuple(arguments) for _, arguments, _ in captures
                  if any(arg.startswith("examples/") for arg in arguments)}
        self.assertEqual(actual, expected)
        self.assertEqual(len({name for name, _, _ in captures}), len(captures))



if __name__ == "__main__":
    unittest.main()
