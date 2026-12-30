"""Native CLI proof and rejection tests. Run from the checkout root."""
import os
import re
from pathlib import Path
from subprocess import PIPE, run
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

    def invoke(self, source, replay=False, error=None, env=None):
        self.path.write_text(source)
        args = ["replay", self.path, self.proof] if replay else ["prove", self.path]
        p = run([CLI, "vdts", *args], env=env, capture_output=True, text=True, timeout=40)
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
        self.assertIn("(h : Pre x) : Post x (underlying x)", proof)
        self.assertIn("grind [underlying]", proof)
        self.assertIn("{r : Int // Post x r}", proof)
        self.assertIn("eval b.receipt.checked.pureProgram.executable.core.module 3 env b.fn.body", proof)
        self.proof.write_text(proof)
        self.invoke(STEP, replay=True)
        self.invoke(STEP.replace("+ 1", "+ 2"), replay=True, error="E_REPLAY")
        self.proof.write_text(proof + '\n#eval IO.println "injected"\n')
        self.invoke(STEP, replay=True, error="E_REPLAY")

    def test_broken_output_does_not_report_acceptance(self):
        self.path.write_text(STEP)
        reader, writer = os.pipe()
        os.close(reader)
        with os.fdopen(writer, "wb") as output:
            p = run([CLI, "vdts", "prove", self.path], stdout=output, stderr=PIPE,
                    text=True, timeout=40)
        self.assertEqual(p.returncode, 1, p.stderr)
        self.assertTrue(p.stderr.startswith("E_OUTPUT:"), p.stderr)
        self.assertNotIn("VDTS accepted", p.stderr)

    def test_core_mismatch(self):
        proof = self.invoke(STEP).stdout
        prefix = "def request : String := "
        start, tail = proof.split(prefix, 1)
        request, rest = tail.split("\n", 1)
        for changed, reason in [
            (request.replace("x + 1", "x + 2").replace(
                r'\"value\":\"1\"', r'\"value\":\"2\"'), "unsupported checked body"),
            (request.replace("step", "next"), "unexpected checked declaration"),
        ]:
            with self.subTest(reason=reason):
                self.assertNotEqual(changed, request)
                p = run(["lean", "--stdin"], input=start + prefix + changed + "\n" + rest,
                        env=dict(os.environ, LEAN_PATH="lean-kernel/.lake/build/lib/lean"),
                        text=True, capture_output=True, timeout=40)
                self.assertNotEqual(p.returncode, 0)
                self.assertIn(reason, p.stdout)

    def test_caller(self):
        work = self.path.parent
        (work / "Step.lean").write_text(self.invoke(STEP).stdout)
        (work / "Use.lean").write_text(Path("examples/vdts/Use.lean").read_text())
        (work / "lean-toolchain").write_text(Path("lean-toolchain").read_text())
        root = Path("lean-kernel/.lake/build/lib/lean").resolve()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [root, work])))
        for args in [["-o", "Step.olean", "Step.lean"], ["Use.lean"]]:
            p = run(["lean", "-DwarningAsError=true", *args], cwd=work, env=env,
                    text=True, capture_output=True, timeout=40)
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        p = run(["lean", "--stdin"], cwd=work, env=env, text=True, capture_output=True,
                input="import Step\nexample : VDTS.Pre 10 := by unfold VDTS.Pre; decide\n",
                timeout=40)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("decide", p.stdout)

    def test_macro_words_are_ordinary_parameter_names(self):
        for name in ["match", "macro", "stringify", "fs"]:
            with self.subTest(name=name):
                proof = self.invoke(re.sub(r"\bx\b", name, STEP)).stdout
                self.assertIn("(h : Pre x) : Post x (underlying x)", proof)

    def test_macro_programs_are_not_contracts(self):
        for source, error in [
            ("macro_rules! one { () => { 1 } }\n" + STEP, "E_PARSE"),
            ("use monad::io::println;\n" + STEP, "E_PARSE"),
            (STEP.replace("x + 1", "x + one!()"), "E_NAME"),
        ]:
            with self.subTest(source=source):
                self.assertNotEqual(source, STEP)
                self.invoke(source, error=error)

    def test_wrong_kernel_build(self):
        kernel = self.path.parent / "kernel"
        kernel.write_text("#!/bin/sh\ncat >/dev/null\n"
                          "echo '{\"version\":10,\"ok\":true,\"kernel\":"
                          "{\"lean\":\"4.35.0\",\"sources\":\"different\"}}'\n")
        kernel.chmod(0o700)
        self.invoke(STEP, error="incompatible kernel", env=dict(os.environ, VASTITAS_KERNEL=str(kernel)))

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
