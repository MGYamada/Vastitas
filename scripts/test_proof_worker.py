"""The local proof budget must work across processes, including parent exit."""
import errno
import fcntl
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from proof_worker import ADVICE, lock_directory, proof_slot, run_proof_worker


class ProofWorkerTests(unittest.TestCase):
    def test_child_holds_slot_until_exit(self):
        # A different temporary directory keeps this test separate from live proofs.
        with tempfile.TemporaryDirectory() as directory, patch("proof_worker.lock_directory", return_value=Path(directory)):
            path = Path(directory) / "proof-slot.lock"
            with proof_slot() as slot:
                child = subprocess.Popen([sys.executable, "-c", "import sys; sys.stdin.buffer.read(1)"],
                                         pass_fds=(slot,), stdin=subprocess.PIPE)
            try:
                with path.open("rb") as observer:
                    with self.assertRaises(BlockingIOError):
                        fcntl.flock(observer, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    child.communicate(b"x", timeout=5)
                    self.assertEqual(child.returncode, 0)
                    fcntl.flock(observer, fcntl.LOCK_EX | fcntl.LOCK_NB)
            finally:
                if child.poll() is None:
                    child.kill()
                    child.communicate()

    def test_unsafe_lock_file_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory, patch("proof_worker.lock_directory", return_value=Path(directory)):
            path = Path(directory) / "proof-slot.lock"
            file = Path(directory) / "unrelated"
            file.write_text("keep")
            path.symlink_to(file)
            with self.assertRaises(OSError), proof_slot():
                self.fail("unexpected lock")
            self.assertEqual(file.read_text(), "keep")

    def test_private_directory_is_independent_of_environment(self):
        with tempfile.TemporaryDirectory() as home, patch("proof_worker.pwd.getpwuid") as lookup:
            lookup.return_value.pw_dir = home
            private = Path(home) / ".vastitas"
            with patch.dict(os.environ, HOME="/other", TMPDIR="/other"), proof_slot() as fd:
                self.assertEqual(lock_directory(), private)
                self.assertEqual(private.stat().st_mode & 0o777, 0o700)
                self.assertTrue(os.path.samefile(fd, private / "proof-slot.lock"))
            private.chmod(0o750)
            with self.assertRaisesRegex(OSError, "invalid compiler-proof worker directory"), proof_slot():
                self.fail("shared directory")
            private.rename(Path(home) / "other")
            private.symlink_to("other")
            with self.assertRaises(OSError), proof_slot():
                self.fail("redirected directory")

    def test_unwritable_home_names_the_lock_and_starts_no_worker(self):
        # A read-only home gives EROFS. A home without write permission takes the same path.
        if os.getuid() == 0:
            self.skipTest("root ignores directory permissions")
        with tempfile.TemporaryDirectory() as home, patch("proof_worker.pwd.getpwuid") as lookup:
            lookup.return_value.pw_dir = home
            marker = Path(home) / "started"
            Path(home).chmod(0o500)
            try:
                with patch.dict(os.environ, HOME="/other", TMPDIR="/other"), self.assertRaises(OSError) as caught:
                    run_proof_worker(["/usr/bin/touch", str(marker)], check=True)
            finally:
                Path(home).chmod(0o700)
            self.assertEqual(caught.exception.errno, errno.EACCES)
            message = str(caught.exception)
            self.assertIn(f"{home}/.vastitas/proof-slot.lock: Permission denied", message)
            self.assertIn("HOME and TMPDIR do not move it", message)
            self.assertFalse(marker.exists())

    def test_a_user_without_an_account_entry_starts_no_worker(self):
        with patch("proof_worker.pwd.getpwuid", side_effect=KeyError("uid not found")), \
                patch("proof_worker.subprocess.run") as run, self.assertRaises(OSError) as caught:
            run_proof_worker(["/usr/bin/true"], check=True)
        run.assert_not_called()
        message = str(caught.exception)
        self.assertIn(f"user ID {os.getuid()} has no account entry; {ADVICE}", message)
        self.assertNotIn("No such file", message)

    def test_both_callers_give_the_same_advice(self):
        source = (Path(__file__).resolve().parents[1] / "cli/Files.lean").read_text(encoding="utf-8")
        advice = source.partition("def slotAdvice := ")[2].partition("\n\n")[0]
        self.assertEqual("".join(re.findall(r'"([^"]*)"', advice)), ADVICE)


if __name__ == "__main__":
    unittest.main()
