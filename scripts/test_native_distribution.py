"""The extracted native provider must match the files qualified for distribution."""
import hashlib
import json
from pathlib import Path
import tempfile
import tomllib
import unittest
from unittest.mock import patch

import build_stdlib_package
from check_native_distribution import check_baseline, split_receipt, verify_openblas_inputs
from check_llvm_host import check_spawn_imports
from package_native import copy_libraries


class BundledLibrariesTests(unittest.TestCase):
    def test_every_bundled_manifest_has_its_root_module(self):
        # Without the generated root of vastitas_std, `check` of a package that
        # depends on the bundled stdlib fails with E_INPUT (#1159).
        with tempfile.TemporaryDirectory() as directory:
            data = Path(directory)
            copy_libraries(data)
            for folder in ("native", "numerical"):
                inputs = data / "lean-kernel" / folder
                self.assertFalse(any(p.suffix in {".c", ".inc"} for p in inputs.iterdir()))
            for name in ("native/runtime_abi.h", "numerical/gemm.h", "numerical/LICENSE.OpenBLAS"):
                self.assertTrue((data / "lean-kernel" / name).is_file())
            names = set()
            for manifest in data.rglob("Vastitas.toml"):
                package = tomllib.loads(manifest.read_text(encoding="utf-8"))
                names.add(package["package"]["name"])
                with self.subTest(manifest=manifest.relative_to(data).as_posix()):
                    self.assertTrue((manifest.parent / package["package"]["root"]).is_file())
                    for dependency in package.get("dependencies", {}).values():
                        self.assertTrue((manifest.parent / dependency["path"] / "Vastitas.toml").is_file())
            self.assertIn("vastitas_std", names)
            self.assertIn("vastitas_monad", names)
            for nested in ["monad/src/io/mod.vast", "monad/src/error/mod.vast", "monad/src/fs/mod.vast",
                           "stdlib/target/package/utf8/mod.vast", "stdlib/target/package/path/mod.vast",
                           "stdlib/target/package/ffi/mod.vast", "stdlib/target/package/os/unix/ffi/mod.vast"]:
                self.assertTrue((data / nested).is_file(), nested)
            for name, contents in build_stdlib_package.package_sources().items():
                self.assertEqual((data / "stdlib/target/package" / name).read_bytes(), contents)


class DistributionInputsTests(unittest.TestCase):
    def test_frontend_must_import_the_compatible_spawn_action(self):
        old = " (undefined) external _posix_spawn_file_actions_addchdir_np (from libSystem)"
        recent = old.replace("_np", "")
        check_spawn_imports("    minos 11.0", old)
        check_spawn_imports("    minos 26.0", recent)
        for imports in ("", recent, old + "\n" + recent):
            with self.assertRaisesRegex(ValueError, "incompatible spawn"):
                check_spawn_imports("    minos 11.0", imports)
        with self.assertRaisesRegex(ValueError, "deployment target"):
            check_spawn_imports("    sdk 26.0", old)

    def test_qualification_requires_the_selected_linux_baseline(self):
        with (patch("platform.system", return_value="Linux"),
              patch("platform.machine", return_value="x86_64"),
              patch("platform.freedesktop_os_release", return_value={"ID": "ubuntu", "VERSION_ID": "24.04"}),
              patch("os.confstr", return_value="glibc 2.39") as libc):
            check_baseline()
            libc.return_value = "glibc 2.41"
            with self.assertRaisesRegex(ValueError, "baseline"):
                check_baseline()

    def test_a_receipt_precedes_the_last_line_of_a_build(self):
        self.assertEqual(split_receipt('{\n  "mode": "fast"\n}\nbuilt fast\n'), {"mode": "fast"})
        for text in ('{}\n', '{}{}\nbuilt fast\n', "built fast\n", ""):
            with self.subTest(text=text), self.assertRaises(ValueError):
                split_receipt(text)

    def test_extracted_headers_and_archive_match_the_recorded_bytes(self):
        with tempfile.TemporaryDirectory() as directory:
            data = Path(directory)
            files = ("include/cblas.h", "include/openblas_config.h", "lib/libopenblas.a")
            pins = {}
            for name in files:
                path = data / "openblas" / name
                path.parent.mkdir(exist_ok=True, parents=True)
                path.write_bytes(name.encode())
                pins[name] = hashlib.sha256(name.encode()).hexdigest()
            record = data / "components.json"
            record.write_text(json.dumps({"openblas_inputs_sha256": pins}))
            verify_openblas_inputs(data)
            for name in files:
                with self.subTest(name=name):
                    path = data / "openblas" / name
                    path.write_bytes(b"changed")
                    with self.assertRaisesRegex(ValueError, "component checksum mismatch"):
                        verify_openblas_inputs(data)
                    path.write_bytes(name.encode())
            pins.pop("lib/libopenblas.a")
            record.write_text(json.dumps({"openblas_inputs_sha256": pins}))
            with self.assertRaisesRegex(ValueError, "incomplete OpenBLAS component identities"):
                verify_openblas_inputs(data)
