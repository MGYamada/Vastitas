"""The local proof budget must work across processes, including parent exit."""
import fcntl
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from proof_worker import lock_directory, proof_slot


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


if __name__ == "__main__":
    unittest.main()
