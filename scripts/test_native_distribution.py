"""The extracted native provider must match the files qualified for distribution."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from check_native_distribution import check_baseline, verify_openblas_inputs
from check_llvm_host import check_spawn_imports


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
