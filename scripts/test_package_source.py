"""A source distribution admits only project inputs, even if Git lists metadata."""
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import package_source


class SourceDistributionTests(unittest.TestCase):
    def test_source_files_and_exclusions(self):
        kept = package_source.REQUIRED | {"src/driver.rs", "tests/examples.rs",
                 "examples/hello/main.vast", "stdlib/src/lib.vast", "nature/lib.vast",
                 "monad/Vastitas.toml", "monad/src/kleisli/mod.vast"}
        dropped = {".env", "src/.env", "src/.env.local", "src/driver/.env.example",
                   "tests/.DS_Store", "examples/hello/.env", "lean-kernel/.DS_Store",
                   "lean-kernel/.lake/build/Check.olean", "stdlib/target/package/lib.vast",
                   "scripts/__pycache__/tool.pyc", "monad/src/kleisli/.DS_Store", "unrelated.txt"}
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            for name in kept | dropped:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text('[package]\nversion = "1.2.3"\n' if name == "Cargo.toml" else "")
            listing = "\0".join(sorted(kept | dropped)).encode()
            with patch("package_source.subprocess.check_output", return_value=listing):
                package_source.package(root, root / "source.tar.gz")
            with tarfile.open(root / "source.tar.gz") as archive:
                self.assertEqual(set(archive.getnames()), {f"vastitas-1.2.3/{name}" for name in kept})
                self.assertTrue(all(not item.uname and not item.gname for item in archive))

    def test_compressed_bytes_do_not_depend_on_the_clock_or_destination(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            for name in package_source.REQUIRED:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text('[package]\nversion = "1.2.3"\n' if name == "Cargo.toml" else "")
            first, second = root / "one.tar.gz", root / "two.tar.gz"
            with patch("package_source.subprocess.check_output", return_value=b""):
                for stamp, path in ((1_000_000, first), (2_000_000, second)):
                    with patch("time.time", return_value=stamp):
                        package_source.package(root, path)
            self.assertEqual(first.read_bytes(), second.read_bytes())
            header = first.read_bytes()[:10]
            self.assertFalse(header[3] & 8, "FNAME must be absent")
            self.assertEqual(int.from_bytes(header[4:8], "little"), 0)

    def test_a_missing_imported_module_is_rejected(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            for name in package_source.REQUIRED:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text('[package]\nversion = "1.2.3"\n' if name == "Cargo.toml" else "")
            (root / "cli/Frontend.lean").write_text("import Std.Data.HashMap.Basic\nimport cli.Frontend.Packages\n")
            module = root / "cli/Frontend/Packages.lean"
            module.write_text("import cli.Frontend.Toml\n")
            for listing, name in ((b"cli/Frontend/Packages.lean\0", "Toml"), (b"", "Packages")):
                with patch("package_source.subprocess.check_output", return_value=listing):
                    with self.assertRaisesRegex(ValueError, f"missing source inputs: .*cli/Frontend/{name}.lean"):
                        package_source.package(root, root / "unused.tar.gz")

    def test_incomplete_checkout_is_rejected(self):
        with tempfile.TemporaryDirectory() as temp, patch(
                "package_source.subprocess.check_output", return_value=b"Cargo.toml\0"):
            with self.assertRaisesRegex(ValueError, "missing source inputs"):
                package_source.package(Path(temp), Path(temp) / "unused.tar.gz")
