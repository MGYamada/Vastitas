"""A source distribution admits only project inputs, even if Git lists metadata."""
import re
import tarfile
import tempfile
import tomllib
import unittest
from pathlib import Path
from unittest.mock import patch

import package_source


LAKEFILE = 'package vastitas where\n  version := v!"1.2.3"\n'


class SourceDistributionTests(unittest.TestCase):
    def test_source_files_and_exclusions(self):
        kept = package_source.REQUIRED | {"cli/Json.lean", "tests/examples.lean",
                 "cli/Runtime.lean", "cli/Runtime/Header.lean", "cli/Runtime/Memory.lean",
                 "examples/hello/main.vast", "stdlib/src/lib.vast", "nature/lib.vast",
                 "monad/Vastitas.toml", "monad/src/kleisli/mod.vast"}
        dropped = {".env", "cli/.env", "cli/.env.local", "cli/Build/.env.example",
                   "tests/.DS_Store", "examples/hello/.env", "lean-kernel/.DS_Store",
                   "lean-kernel/.lake/build/Check.olean", "lean/VastitasOracle/Capture.lean",
                   "stdlib/target/package/lib.vast",
                   "lean-kernel/native/storage.c", "lean-kernel/native/diagonal.c",
                   "lean-kernel/native/diagonal_kernels.inc", "llvm/runtime/storage.c",
                   "llvm/runtime/exact.c", "llvm/runtime/extent.c", "llvm/runtime/output.c",
                   "llvm/runtime/primitive.c", "llvm/runtime/storage_abi.h", "llvm/runtime/streams.h",
                   "scripts/__pycache__/tool.pyc", "monad/src/kleisli/.DS_Store", "unrelated.txt"}
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            for name in kept | dropped:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(LAKEFILE if name == "lakefile.lean" else "")
            listing = "\0".join(sorted(kept | dropped)).encode()
            with patch("package_source.subprocess.check_output", return_value=listing):
                package_source.package(root, root / "source.tar.gz")
            with tarfile.open(root / "source.tar.gz") as archive:
                self.assertEqual(set(archive.getnames()), {f"vastitas-1.2.3/{name}" for name in kept | {package_source.ORACLE_DIGEST}})
                self.assertTrue(all(not item.uname and not item.gname for item in archive))

    def test_compressed_bytes_do_not_depend_on_the_clock_or_destination(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            for name in {*package_source.REQUIRED, "lean/VastitasOracle/Capture.lean"}:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(LAKEFILE if name == "lakefile.lean" else "")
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
                path.write_text(LAKEFILE if name == "lakefile.lean" else "")
            (root / "cli/Frontend.lean").write_text("import Std.Data.HashMap.Basic\nimport cli.Frontend.Packages\n")
            module = root / "cli/Frontend/Packages.lean"
            module.write_text("import cli.Frontend.Toml\n")
            for listing, name in ((b"cli/Frontend/Packages.lean\0", "Toml"), (b"", "Packages")):
                with patch("package_source.subprocess.check_output", return_value=listing):
                    with self.assertRaisesRegex(ValueError, f"missing source inputs: .*cli/Frontend/{name}.lean"):
                        package_source.package(root, root / "unused.tar.gz")

    def test_the_archive_names_the_oracle_of_its_sources(self):
        # `tests/verification.lean` expects the same digest of the same files.
        sources = {"lean-kernel/VastitasKernel/A/B.lean": "é", "lean-kernel/VastitasKernel/A.lean": "",
                   "lean/VastitasOracle/Capture.lean": "x\n", "lean-kernel/compiler-limits.json": "{}"}
        ignored = {"lean-kernel/VastitasKernel/A.txt", "lean-kernel/Main.lean", "lean/VastitasOracle.lean"}
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            for name, text in [*sources.items(), *((name, "ignored") for name in ignored)]:
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text(text, encoding="utf-8")
            self.assertEqual(package_source.oracle_digest(root), "59d080b8edc00678")

    def test_every_list_of_the_oracle_sources_is_the_same(self):
        def quoted(path, start, end):
            text = (package_source.ROOT / path).read_text(encoding="utf-8")
            return re.findall(r'"([^"]*)"', re.search(f"{start}(.*?){end}", text, re.DOTALL)[1])

        directories, files = package_source.ORACLE_DIRECTORIES, package_source.ORACLE_FILES
        compiler, oracle = "cli/Identity.lean", "lean/VastitasOracle/SourceIdentity.lean"
        for name, value in (("Directories", directories), ("Files", files)):
            self.assertEqual(quoted(compiler, rf"def oracle{name} := \[", "]"), [*value])
            self.assertEqual(quoted(oracle, rf"def {name.lower()} : List String := \[", "]"), [*value])

        # Lake elaborates `Capture` again when a digested byte changes. It takes a
        # module from the last library that has it.
        package = tomllib.loads((package_source.ROOT / "lean/lakefile.toml").read_text(encoding="utf-8"))
        self.assertEqual([library["name"] for library in package["lean_lib"]], ["VastitasOracle", "VastitasCapture"])
        capture = package["lean_lib"][-1]
        self.assertEqual(capture["roots"], ["VastitasOracle.Capture"])
        inputs = [*package["input_dir"], *package["input_file"]]
        self.assertEqual(sorted(capture["needs"]), sorted(item["name"] for item in inputs))
        self.assertTrue(all(item["text"] is False for item in inputs))
        self.assertTrue(all(item["filter"] == {"extension": ["lean"]} for item in package["input_dir"]))
        tracked = {(package_source.ROOT / "lean" / item["path"]).resolve() for item in inputs}
        self.assertEqual(tracked, {package_source.ROOT / name for name in (*directories, *files)})

    def test_the_version_comes_from_the_lakefile(self):
        self.assertRegex(package_source.package_version(package_source.ROOT), r"\A\d+\.\d+\.\d+\Z")
        with tempfile.TemporaryDirectory() as temp:
            lake = Path(temp) / "lakefile.lean"
            lake.write_text(LAKEFILE)
            self.assertEqual(package_source.package_version(Path(temp)), "1.2.3")
            for text in ("", '-- version := v!"1.2.3"\n', LAKEFILE + LAKEFILE):
                lake.write_text(text)
                with self.assertRaisesRegex(ValueError, "expected one version"):
                    package_source.package_version(Path(temp))

    def test_incomplete_checkout_is_rejected(self):
        with tempfile.TemporaryDirectory() as temp, patch(
                "package_source.subprocess.check_output", return_value=b"lakefile.lean\0"):
            with self.assertRaisesRegex(ValueError, "missing source inputs"):
                package_source.package(Path(temp), Path(temp) / "unused.tar.gz")
