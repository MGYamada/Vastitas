"""Test extraction and the public build contract without interpreting Markdown as shell."""

from pathlib import Path
import subprocess
import unittest
from unittest.mock import Mock, patch

import check_book_builds as book
import check_conformance_corpus as corpus


class BookBuilds(unittest.TestCase):
    def test_each_documented_llvm_refusal_has_a_reference_result(self):
        deferred = {tuple(corpus.arguments(case)) for case in corpus.load_cases()
                    if "build_diagnostic" in case}
        for page in [book.ROOT / "README.md", *sorted((book.ROOT / "docs").rglob("*.md"))]:
            for args, _, expected in book.examples(page):
                if expected is None:
                    self.assertIn(tuple(args), deferred, page)

    def test_refusal_cannot_overwrite_a_previous_program(self):
        def invoke(args):
            if args[1] == "check":
                return subprocess.CompletedProcess([], 0, b"", b"")
            args[-1].write_bytes(b"replacement")
            return subprocess.CompletedProcess([], 1, b"", b"E_UNSUPPORTED: unavailable\n")

        with patch.object(book, "invoke", side_effect=invoke), self.assertRaisesRegex(
                ValueError, "expected E_UNSUPPORTED"):
            book.verify(Path("cli"), [], None, None)

    def test_continuation_and_transcript(self):
        page = Mock()
        page.read_text.return_value = (
            "```sh\ntarget/lake/release/vastitas build examples/main.vast \\\n"
            "  --lib stdlib/a.vast -o target/test\n./target/test\necho $?\n```\n"
            "\n```text\nbuilt target/test\nx = 43\n23\n```\n"
        )
        self.assertEqual(list(book.examples(page)), [
            (["examples/main.vast", "--lib", "stdlib/a.vast"], False, (23, [], ["x = 43"]))
        ])

    def test_version_is_required_at_the_refusal(self):
        refusal = f"In v{book.VERSION}, `build` reports `E_UNSUPPORTED`."
        self.assertIsNone(book.expectation("", "target/a", refusal))
        for wrong in (book.VERSION + "0", "0.0.0"):
            with self.assertRaisesRegex(ValueError, "versioned refusal"):
                book.expectation("", "target/a", refusal.replace(book.VERSION, wrong) + f" See v{book.VERSION}.")

    def test_current_pages_state_no_stale_result(self):
        states = book.corpus_states()
        pages = list(book.current_pages())
        self.assertGreater(len(pages), 40)
        for name, source in pages:
            self.assertEqual(book.stale_prose(source, states), [], name)

    def test_exit_status_of_a_refused_example_is_stale(self):
        states = {"packages/storage/app": True, "book/hello.vast": False}
        text = "# A\n\nRun `examples/packages/storage/app/src/main.vast`.\n\nIt prints a line and exits\nwith status 0.\n"
        [(line, reason)] = book.stale_prose(text, states)
        self.assertEqual(line, 5)
        self.assertIn("packages/storage/app", reason)
        # The nearest example decides, and an unknown path names none.
        built = text.replace("It prints", "See `examples/book/hello.vast`. It prints")
        self.assertEqual(book.stale_prose(built, states), [])
        unknown = text.replace("It prints", "See `examples/book/absent.vast`. It prints")
        self.assertEqual(len(book.stale_prose(unknown, states)), 1)
        # A section about another release describes that release.
        self.assertEqual(book.stale_prose(text.replace("Run", "In v0.0.1, run"), states), [])
        self.assertEqual(len(book.stale_prose("In v0.0.1.\n\n" + text, states)), 1)

    def test_coverage_statements_name_the_current_release(self):
        for text in ("This example lies outside\nLLVM coverage in v0.0.1.",
                     "In v0.0.1, `build` reports `E_UNSUPPORTED`.",
                     f"In v{book.VERSION}0, LLVM cannot build it."):
            self.assertEqual(len(book.stale_prose("Text.\n\n" + text, {})), 1, text)
            self.assertEqual(book.stale_prose("Text.\n\n" + text, {})[0][0], 3 + text[:text.find("0.0.1")].count("\n"))
        for text in (f"This example lies outside LLVM coverage in v{book.VERSION}.",
                     "From **v0.0.1**, builds of those examples report `E_UNSUPPORTED`.",
                     "Since v0.0.1, LLVM cannot build it.",
                     "The v0.0.1 archive needs macOS 26.\n\nLLVM cannot build it.",
                     "| v0.0.1 | an archive |\n| b | `E_UNSUPPORTED` |",
                     "OpenBLAS 0.3.34 links the examples that LLVM cannot fold."):
            self.assertEqual(book.stale_prose(text, {}), [], text)

    def test_mixed_streams_are_checked_separately(self):
        expected = book.expectation("./target/a", "target/a",
                                    "It writes `x = 42` to standard error and `42` to standard output. "
                                    "It exits with status 0.")
        self.assertEqual(expected, (0, ["42"], ["x = 42"]))
        ok = subprocess.CompletedProcess([], 0, b"", b"")
        run = subprocess.CompletedProcess([], 0, b"42\n", b"x = 42\n")
        with patch.object(book, "invoke", side_effect=[ok, ok, run]):
            book.verify(Path("cli"), [], None, expected)
        run.stdout, run.stderr = run.stderr, run.stdout
        with patch.object(book, "invoke", side_effect=[ok, ok, run]), self.assertRaisesRegex(
                ValueError, "expected exit"):
            book.verify(Path("cli"), [], None, expected)

    def test_unknown_output_and_unchecked_commands_fail(self):
        with self.assertRaisesRegex(ValueError, "documented output"):
            book.expectation("./target/a", "target/a", "It works.")
        with self.assertRaisesRegex(ValueError, "without an invocation"):
            book.expectation("./target/a", "target/a", f"In v{book.VERSION}, `build` reports `E_UNSUPPORTED`.")
        for bad in ("../main.vast", "examples/main.vast --native-cc rogue", "examples/main.vast ; ls"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                book.inputs(book.COMMAND + bad + " -o target/a")

    def test_refusal_must_be_the_first_code(self):
        ok = subprocess.CompletedProcess([], 0, b"", b"")
        refusal = subprocess.CompletedProcess([], 1, b"", b"E_LIMIT: expected E_UNSUPPORTED\n")
        with patch.object(book, "invoke", side_effect=[ok, refusal]), self.assertRaisesRegex(
                ValueError, "expected E_UNSUPPORTED"):
            book.verify(Path("cli"), [], None, None)

    def test_actual_status_label_and_stream_are_checked(self):
        ok = subprocess.CompletedProcess([], 0, b"", b"")
        for status, out, err in ((1, b"", b"x = 42\n"), (0, b"", b"y = 42\n"), (0, b"x = 42\n", b"")):
            actual = subprocess.CompletedProcess([], status, out, err)
            with patch.object(book, "invoke", side_effect=[ok, ok, actual]), self.assertRaisesRegex(
                    ValueError, "expected exit"):
                book.verify(Path("cli"), [], None, (0, [], ["x = 42"]))
