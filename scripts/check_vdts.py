"""Native CLI proof and rejection tests. Run from the checkout root."""
import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import unittest

CLI = Path("target/lake/release/vastitas-check")
STEP = Path("examples/vdts/step.vdts").read_text()


class VDTS(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / "input.vdts"
        self.proof = Path(folder.name) / "Proof.lean"

    def invoke(self, source, replay=False, error=None):
        self.path.write_text(source)
        args = ["replay", self.path, self.proof] if replay else ["prove", self.path]
        p = run([CLI, "vdts", *args], capture_output=True, text=True, timeout=40)
        if error:
            self.assertNotEqual(p.returncode, 0, p.stderr)
            self.assertNotIn("VDTS accepted", p.stderr)
            self.assertIn(error, p.stderr)
            self.assertEqual(p.stdout, "")
        else:
            self.assertEqual(p.returncode, 0, p.stderr)
            self.assertIn("VDTS accepted", p.stderr)
        return p

    def unproved(self, source):
        p = self.invoke(source, error="E_UNPROVED")
        self.assertIn("grind", p.stderr)

    def test_subtype_and_replay(self):
        proof = self.invoke(STEP).stdout
        self.assertIn("by grind", proof)
        self.assertIn("{r : Int // Post x r}", proof)
        self.assertIn("eval m 3 env f.body", proof)
        self.proof.write_text(proof)
        self.invoke(STEP, replay=True)
        self.invoke(STEP.replace("+ 1", "+ 2"), replay=True, error="E_REPLAY")
        self.proof.write_text(proof + '\n#eval IO.println "injected"\n')
        self.invoke(STEP, replay=True, error="E_REPLAY")

    def test_core_mismatch(self):
        # Keep the theorem for +1. Change only the closed request to +2.
        proof = self.invoke(STEP).stdout
        start, request = proof.split("Lean.Json.parse ", 1)
        request = request.replace("x + 1", "x + 2").replace(
            r'\"value\":\"1\"', r'\"value\":\"2\"')
        p = run(["lean", "--stdin"], input=start + "Lean.Json.parse " + request,
                env=dict(os.environ, LEAN_PATH="lean-kernel/.lake/build/lib/lean"),
                text=True, capture_output=True, timeout=40)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("unsupported checked body", p.stdout)

    def test_unbounded_int(self):
        self.invoke("fn big(y: Int) -> Int ensures { result > y } "
                    "{ y + 18446744073709551616 } by grind")

    def test_broken_body(self):
        self.unproved(STEP.replace("+ 1", "+ 2"))

    def test_removed_assumption(self):
        self.unproved(STEP.replace("requires { 0 <= x && x < 10 }", ""))

    def test_stronger_post(self):
        self.unproved(STEP.replace("result <= 10", "result < 10"))

    def test_subtraction(self):
        self.invoke(STEP.replace("x < result", "result < x").replace("+ 1", "- 1"))

    def test_forbidden(self):
        for tactic in ["sorry", "admit", "grind axiom bad : False",
                       'grind\n#eval IO.println "injected"', "exact bad", ""]:
            with self.subTest(tactic=tactic):
                self.invoke(STEP.replace("grind", tactic), error="E_")

    def test_no_proof(self):
        self.invoke(STEP.replace("by grind", ""), error="E_PARSE")

    def test_requires_braces(self):
        self.invoke(STEP.replace("{ 0 <= x && x < 10 }", "true"), error="E_PARSE")

    def test_ensures_braces(self):
        self.invoke(STEP.replace("{ x < result && result <= 10 }", "true"), error="E_PARSE")

    def test_result_scope(self):
        self.invoke(STEP.replace("0 <= x", "0 <= result"), error="E_NAME")

    def test_type_error(self):
        self.invoke(STEP.replace("0 <= x", "true <= x"), error="E_TYPE")

    def test_unsupported(self):
        self.invoke(STEP.replace("x + 1", "x * 1"), error="E_UNSUPPORTED")


if __name__ == "__main__":
    unittest.main()
