"""Byte-preservation, generated-output lifecycle and entrypoint regressions."""
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path

import build_stdlib_package as generator


class PackageGenerationTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        (self.root / "scripts").mkdir()
        self.script = self.root / "scripts/build_stdlib_package.py"
        shutil.copyfile(Path(generator.__file__), self.script)
        self.sources = self.root / "stdlib/src/arithmetic"
        self.sources.mkdir(parents=True)
        self.utf8 = self.root / "stdlib/src/utf8/mod.vast"
        for module in generator.MODULES:
            source = self.root / "stdlib/src" / module / "mod.vast"
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(f"// {module}\n".encode())
        self.utf8.write_bytes(b"// pure scalar predicates\n")
        for name in ("int", "nat", "generic"):
            (self.sources / f"{name}.vast").write_bytes(b"// empty fixture\n")
        self.destination = self.root / "stdlib/target/package"

    def run_generator(self, *args, success=True):
        result = subprocess.run(
            [sys.executable, str(self.script), *args], capture_output=True
        )
        self.assertEqual(result.returncode == 0, success, result.stderr.decode())
        return result

    def test_preserves_all_non_lf_comment_separators_and_final_bytes(self):
        for separator in ("\r", "\v", "\f", "\x1c", "\x1d", "\x1e", "\x85", "\u2028", "\u2029"):
            for ending in ("", "\n", "\r\n"):
                with self.subTest(separator=repr(separator), ending=repr(ending)):
                    source = (
                        "fn f() -> Int {\r\n"
                        f"    5 // ignored{separator} + 100\n"
                        f"}}{ending}"
                    ).encode()
                    (self.sources / "int.vast").write_bytes(source)
                    self.run_generator()
                    actual = (self.destination / "arithmetic/integers.vast").read_bytes()
                    self.assertEqual(actual, generator.HEADER + b"pub " + source)
                    self.run_generator("--check")

    def test_check_detects_missing_changed_and_extra_files_without_writing(self):
        self.run_generator("--check", success=False)
        self.run_generator()
        original = {p: (p.read_bytes(), p.stat().st_mtime_ns) for p in self.destination.rglob("*.vast")}
        self.run_generator()
        self.run_generator("--check")
        self.assertEqual(original, {p: (p.read_bytes(), p.stat().st_mtime_ns) for p in original})
        changed = self.destination / "lib.vast"
        changed.write_bytes(b"// modified\r\n")
        self.run_generator("--check", success=False)
        self.assertEqual(changed.read_bytes(), b"// modified\r\n")
        self.run_generator()
        extra = self.destination / "arithmetic/obsolete.vast"
        extra.write_bytes(b"fn stale() -> Int { 0 }")
        keep = self.destination / "notes.txt"
        keep.write_bytes(b"keep")
        self.run_generator("--check", success=False)
        self.assertTrue(extra.exists())
        self.run_generator()
        self.assertFalse(extra.exists())
        self.assertEqual(keep.read_bytes(), b"keep")
        self.run_generator("--check")

    def test_entrypoint_reexports_each_library_package_of_the_manifest(self):
        self.run_generator()
        self.assertEqual((self.destination / "utf8/mod.vast").read_bytes(), self.utf8.read_bytes())
        lib = (self.destination / "lib.vast").read_bytes()
        self.assertEqual(
            lib,
            generator.HEADER
            + b"pub mod arithmetic;\npub mod utf8;\npub mod path;\npub mod ffi;\npub mod os;\n"
            + b"pub use geometry_library as geometry;\n"
            + b"pub use differential_library as differential;\n"
            + b"pub use linalg_library as linalg;\n"
            + b"pub use category_library as category;\n"
            + b"pub use algebra_library as algebra;\n",
        )
        # The tracked manifest declares exactly the re-exported packages.
        stdlib = generator.ROOT / "stdlib"
        manifest = tomllib.loads((stdlib / "Vastitas.toml").read_text())
        self.assertEqual(
            manifest["dependencies"],
            {alias: {"path": f"src/{name}"} for alias, name in generator.LIBRARIES},
        )
        for name in ("algebra", "category"):
            library = tomllib.loads((stdlib / f"src/{name}/Vastitas.toml").read_text())
            self.assertEqual(library.get("dependencies", {}), {}, name)
        # Differential and linalg depend on geometry, which imports algebra.
        geometry = tomllib.loads((stdlib / "src/geometry/Vastitas.toml").read_text())
        self.assertEqual(geometry["dependencies"], {"algebra": {"path": "../algebra"}})
        for name in ("differential", "linalg"):
            library = tomllib.loads((stdlib / f"src/{name}/Vastitas.toml").read_text())
            self.assertEqual(library["dependencies"], {"geometry": {"path": "../geometry"}}, name)

    def test_optional_kleisli_package_uses_the_existing_category(self):
        package = tomllib.loads((generator.ROOT / "monad/Vastitas.toml").read_text())
        self.assertEqual(package["dependencies"], {"category": {"path": "../stdlib/src/category"}})


if __name__ == "__main__":
    unittest.main()
