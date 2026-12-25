"""Test extraction and the public build contract without interpreting Markdown as shell."""

from pathlib import Path
import subprocess
import unittest
from unittest.mock import Mock, patch

import check_book_builds as book


class BookBuilds(unittest.TestCase):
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

    def test_current_pages_state_no_stale_result(self):
        pages = list(book.current_pages())
        self.assertGreater(len(pages), 40)
        for name, source in pages:
            self.assertEqual(book.stale_prose(source), [], name)

    def test_coverage_statements_name_the_current_release(self):
        for text in ("This example lies outside\nLLVM coverage in v0.0.1.",
                     "In v0.0.1, `build` reports `E_UNSUPPORTED`.",
                     f"In v{book.VERSION}0, LLVM cannot build it."):
            self.assertEqual(len(book.stale_prose("Text.\n\n" + text)), 1, text)
            self.assertEqual(book.stale_prose("Text.\n\n" + text)[0][0], 3 + text[:text.find("0.0.1")].count("\n"))
        for text in (f"This example lies outside LLVM coverage in v{book.VERSION}.",
                     "From **v0.0.1**, builds of those examples report `E_UNSUPPORTED`.",
                     "Since v0.0.1, LLVM cannot build it.",
                     "The v0.0.1 archive needs macOS 26.\n\nLLVM cannot build it.",
                     "| v0.0.1 | an archive |\n| b | `E_UNSUPPORTED` |",
                     "OpenBLAS 0.3.34 links the examples that LLVM cannot fold."):
            self.assertEqual(book.stale_prose(text), [], text)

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
        with self.assertRaisesRegex(ValueError, "must succeed"):
            book.expectation("", "target/a", f"In v{book.VERSION}, `build` reports `E_UNSUPPORTED`.")
        for bad in ("../main.vast", "examples/main.vast --native-cc rogue", "examples/main.vast ; ls"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                book.inputs(book.COMMAND + bad + " -o target/a")

    def test_a_refused_build_fails(self):
        ok = subprocess.CompletedProcess([], 0, b"", b"")
        refusal = subprocess.CompletedProcess([], 1, b"", b"E_UNSUPPORTED: unavailable\n")
        with patch.object(book, "invoke", side_effect=[ok, refusal]), self.assertRaisesRegex(
                ValueError, "unexpected build result"):
            book.verify(Path("cli"), [], None, (0, [], []))

    def test_actual_status_label_and_stream_are_checked(self):
        ok = subprocess.CompletedProcess([], 0, b"", b"")
        for status, out, err in ((1, b"", b"x = 42\n"), (0, b"", b"y = 42\n"), (0, b"x = 42\n", b"")):
            actual = subprocess.CompletedProcess([], status, out, err)
            with patch.object(book, "invoke", side_effect=[ok, ok, actual]), self.assertRaisesRegex(
                    ValueError, "expected exit"):
                book.verify(Path("cli"), [], None, (0, [], ["x = 42"]))
