"""Exercise the public emission and the proof of the bytes in a full checkout."""
import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import unittest

CLI = Path("target/lake/release/vastitas-check")
STEP = Path("examples/vdts/step.vdts").read_text()
TARGET = ["--target-triple", "aarch64-apple-darwin", "--data-layout", "e-m:o-i64:64-n32:64-S128"]


class Library(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / "step.vdts"

    def compile(self, source, *options, error=None):
        self.path.write_text(source)
        p = run([CLI, "vdts", "compile", self.path, *TARGET, *options],
                capture_output=True, timeout=60)
        if error:
            self.assertNotEqual(p.returncode, 0)
            self.assertIn(error, p.stderr.decode())
            self.assertEqual(p.stdout, b"")
        else:
            self.assertEqual(p.returncode, 0, p.stderr.decode())
            self.assertIn(b"VDTS accepted (Core and modeled LLVM IR", p.stderr)
        return p.stdout

    def test_erasure(self):
        plain = self.path.with_name("vdts.vast")
        plain.write_text("fn step(x: Int) -> Int { x + 1 }")
        p = run([CLI, "check", plain, "--llvm-preview", *TARGET], capture_output=True, timeout=40)
        self.assertEqual(p.returncode, 0, p.stderr.decode())
        self.assertIn(b"define", p.stdout)
        self.assertEqual(self.compile(STEP), p.stdout)
        self.assertEqual(self.compile(STEP.replace("x < 10", "x < 9")), p.stdout)

    def test_no_output_on_failure(self):
        self.compile(STEP.replace("x < 10", "x < 11"), error="E_UNPROVED")
        self.compile(STEP.replace("+ 1", "+ 2"), "--emit-proof", error="E_UNPROVED")

    def test_changed_bytes(self):
        proof = self.compile(STEP, "--emit-proof").decode()
        self.assertIn("theorem llvmCertified", proof)
        marker = 'def ir : String := "'
        changed = proof.replace(marker, marker + ";changed", 1)
        self.assertNotEqual(proof, changed)
        env = dict(os.environ, LEAN_PATH="lean/.lake/build/lib/lean:lean-kernel/.lake/build/lib/lean")
        p = run(["lean", "--stdin"], input=changed, env=env, text=True, capture_output=True, timeout=60)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("VDTS library or bytes differ", p.stdout)


if __name__ == "__main__":
    unittest.main()
