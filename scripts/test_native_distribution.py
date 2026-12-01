"""The extracted native provider must match the files qualified for distribution."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from check_native_distribution import verify_openblas_inputs


class DistributionInputsTests(unittest.TestCase):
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
