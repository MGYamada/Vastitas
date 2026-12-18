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
            (["examples/main.vast", "--lib", "stdlib/a.vast"], False, (23, ["x = 43"]))
        ])

    def test_unknown_output_and_unchecked_commands_fail(self):
        with self.assertRaisesRegex(ValueError, "documented output"):
            book.expectation("./target/a", "target/a", "It works.")
        with self.assertRaisesRegex(ValueError, "without an invocation"):
            book.expectation("./target/a", "target/a", "In v0.1.1, `build` reports `E_UNSUPPORTED`.")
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
                book.verify(Path("cli"), [], None, (0, ["x = 42"]))
