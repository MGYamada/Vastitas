"""Run after lake build vastitas-check cli.Tests, from the repository root."""
from pathlib import Path
import subprocess
import tempfile
import unittest


CLI = Path("target/lake/release/vastitas-check")
EXAMPLES = Path("examples/contracts")
WEAK = EXAMPLES / "weak.spec"
STRONG = EXAMPLES / "strong.spec"


class Contracts(unittest.TestCase):
    def spec(self, post="sorted(result)", pre="true", name="sort", arg="xs"):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        path = Path(folder.name) / "test.spec"
        path.write_text(f"fn {name}({arg}: List<Int>) -> List<Int> "
                        f"requires {{ {pre} }} ensures {{ {post} }};")
        return path

    def cli(self, *args, expect, error=False):
        p = subprocess.run([CLI, "contract", *args], capture_output=True,
                           text=True, timeout=10)
        self.assertEqual(p.returncode, int(error), p.stderr or p.stdout)
        self.assertIn(expect, p.stderr if error else p.stdout)
        if error:
            self.assertEqual(p.stdout, "")

    def test_check(self):
        self.cli("check", STRONG, expect="well-typed")

    def test_strong(self):
        self.cli("compare", STRONG, WEAK, expect="proved (conjunction)")

    def test_empty_output(self):
        self.cli("compare", WEAK, STRONG,
                 expect="counterexample (ensures): input=[0] result=[]")

    def test_more_restrictive(self):
        self.cli("compare", self.spec(pre="nonempty(xs)"), WEAK,
                 expect="counterexample (requires): input=[]")

    def test_less_restrictive(self):
        self.cli("compare", WEAK, self.spec(pre="nonempty(xs)"), expect="proved")

    def test_renamed(self):
        self.cli("compare", STRONG, self.spec("permutation(a, result)", arg="a"),
                 expect="proved")

    def test_unknown(self):
        self.cli("compare", STRONG, self.spec("sameLength(xs, result)"),
                 expect="unknown")

    def test_disjunction(self):
        self.cli("compare", WEAK, self.spec("sorted(result) || nonempty(xs)"),
                 expect="unknown")

    def test_invalid_operand(self):
        self.cli("check", self.spec("sorted(true)"), expect="E_TYPE", error=True)

    def test_invalid_pre(self):
        self.cli("check", self.spec(pre="xs"), expect="E_TYPE", error=True)

    def test_invalid_post(self):
        self.cli("compare", STRONG, self.spec("result"), expect="E_TYPE", error=True)

    def test_result_in_pre(self):
        self.cli("check", self.spec(pre="sorted(result)"), expect="E_NAME", error=True)

    def test_shadowing(self):
        self.cli("check", self.spec(arg="result"), expect="E_NAME", error=True)

    def test_other_operation(self):
        self.cli("compare", WEAK, self.spec(name="reverse"), expect="E_TYPE", error=True)

    def test_unsupported(self):
        self.cli("compare", STRONG, self.spec("magic(result)"),
                 expect="E_UNSUPPORTED", error=True)

    def test_extra_declaration(self):
        p = self.spec()
        p.write_text(p.read_text() * 2)
        self.cli("check", p, expect="E_PARSE", error=True)

    def test_limit(self):
        p = self.spec()
        p.write_text(p.read_text().ljust(4096))
        self.cli("check", p, expect="well-typed")
        p.write_text(p.read_text() + " ")
        self.cli("check", p, expect="E_LIMIT", error=True)

    def test_default_pre(self):
        p = self.spec()
        p.write_text(p.read_text().replace("requires { true } ", ""))
        self.cli("compare", WEAK, p, expect="proved")

    def test_bare_requires(self):
        p = self.spec()
        p.write_text(p.read_text().replace("{ true }", "true"))
        self.cli("check", p, expect="E_PARSE", error=True)

    def test_bare_ensures(self):
        p = self.spec()
        p.write_text(p.read_text().replace("{ sorted(result) }", "sorted(result)"))
        self.cli("check", p, expect="E_PARSE", error=True)

    def test_missing_brace(self):
        p = self.spec()
        p.write_text(p.read_text().replace("};", ";"))
        self.cli("check", p, expect="E_PARSE", error=True)

    def test_no_body(self):
        p = self.spec()
        p.write_text(p.read_text().replace(";", " { xs }"))
        self.cli("check", p, expect="E_PARSE", error=True)

    def test_bad_type(self):
        p = self.spec()
        p.write_text(p.read_text().replace("List<Int>", "List<Bool>"))
        self.cli("check", p, expect="E_TYPE", error=True)


if __name__ == "__main__":
    unittest.main()
