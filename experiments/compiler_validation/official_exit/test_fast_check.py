"""Resource and identity regressions for the structured export name index, the
admitted export forms and the Fast coverage ledger."""
import json
from pathlib import Path
import tempfile
import tracemalloc
import unittest

import fast_check as fast


class ExportImage(unittest.TestCase):
    """An export image of the pinned standard closure and extra records."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.image = Path(self.temp.name) / "closure.ndjson"
        self.standard = fast.STANDARD.read_bytes()
        rows = [json.loads(record) for record in self.standard.splitlines()]
        self.records = len(rows)
        self.next_name = 1 + sum("in" in row for row in rows)
        self.next_level = 1 + sum("il" in row for row in rows)
        self.next_expr = sum("ie" in row for row in rows)

    def write(self, records):
        self.write_lines(json.dumps(record).encode() + b"\n" for record in records)

    def write_lines(self, lines):
        with self.image.open("wb") as out:
            out.write(self.standard)
            for line in lines:
                out.write(line)

    def inspect(self, pending=None):
        return fast.inspect_closure(self.image, "Classical.choice", pending, expected_kind="axiom")


class ExportNameTests(ExportImage):
    def test_deep_names_fit_fixed_heap(self):
        for depth in (256, 2048, 8192):
            with self.subTest(depth=depth):
                self.write({"in": self.next_name + i, "str": {
                    "pre": self.next_name + i - 1 if i else 0, "str": "part"}}
                           for i in range(depth))
                tracemalloc.start()
                try:
                    report = self.inspect()
                    peak = tracemalloc.get_traced_memory()[1]
                finally:
                    tracemalloc.stop()
                self.assertEqual(report["standard_axioms"], sorted(fast.AXIOMS))
                self.assertLess(peak, 16 * 1024**2)

    def test_unresolved_numeric_and_string_components_stay_distinct(self):
        start = self.next_name
        self.write([
            {"in": start, "str": {"pre": 0, "str": "part.with.dot"}},
            {"in": start + 1, "num": {"pre": start, "i": 7}},
            {"in": start + 2, "str": {"pre": start, "str": "7"}},
            {"ie": self.next_expr, "const": {"name": start + 1, "us": []}},
            {"ie": self.next_expr + 1, "const": {"name": start + 2, "us": []}},
        ])
        pending = []
        self.inspect(pending)
        self.assertEqual(pending, [("part.with.dot", 7), ("part.with.dot", "7")])
        self.assertEqual([fast.mutual_root(parts) for parts in pending],
                         ["«part.with.dot».7", "«part.with.dot».«7»"])
        with self.assertRaisesRegex(ValueError, "missing 2 transitive declarations"):
            self.inspect()

    def test_one_dotted_name_cannot_redeclare_a_standard_axiom(self):
        self.write([
            {"in": self.next_name, "str": {"pre": 0, "str": "Classical.choice"}},
            {"axiom": {"name": self.next_name, "levelParams": [], "type": 0, "isUnsafe": False}},
        ])
        with self.assertRaisesRegex(ValueError, "nonstandard or ambiguously named axiom"):
            self.inspect()


class ExportFormTests(ExportImage):
    """The audit admits exactly the export forms of the Fast coverage ledger,
    and rejects unsupported, truncated, ambiguous and unbound exports and
    unused disallowed axioms before nanoda runs."""

    def test_the_ledger_names_the_admitted_forms(self):
        ledger, _ = fast.coverage()
        self.assertEqual(ledger["export_forms"], fast.EXPORT_FORMS)
        samples = {
            "names": lambda form: {"in": self.next_name, form: {"pre": 0, "str" if form == "str" else "i":
                                                                 "part" if form == "str" else 3}},
            "levels": lambda form: {"il": self.next_level, form: 0},
            "expressions": lambda form: {"ie": self.next_expr, form: 0},
            "declarations": lambda form: {form: {}},
        }
        unsupported = {"names": "invalid name record", "levels": "unsupported universe {}",
                       "expressions": "unsupported expression {}", "declarations": "unsupported declaration {}"}
        for group, forms in fast.EXPORT_FORMS.items():
            for form in forms:
                with self.subTest(group=group, form=form):
                    self.write([samples[group](form)])
                    try:
                        self.inspect([])
                    except ValueError as error:
                        self.assertNotEqual(str(error), unsupported[group].format(form))

    def test_unsupported_forms_are_rejected(self):
        for record, reason in (
            ({"in": self.next_name, "id": {"pre": 0, "id": 1}}, "invalid name record"),
            ({"il": self.next_level, "zero": 0}, "unsupported universe zero"),
            ({"ie": self.next_expr, "mdata": {"expr": 0, "data": []}}, "unsupported expression mdata"),
            ({"ie": self.next_expr, "lit": {"natVal": "1"}}, "unsupported expression lit"),
            ({"future": True}, "unsupported declaration future"),
        ):
            with self.subTest(record=record):
                self.write([record])
                with self.assertRaisesRegex(ValueError, reason):
                    self.inspect([])

    def test_truncated_and_ambiguous_records_are_rejected(self):
        bvar = json.dumps({"ie": self.next_expr, "bvar": 0}).encode()
        self.write_lines([bvar])
        with self.assertRaisesRegex(ValueError, "unterminated record"):
            self.inspect([])
        self.write_lines([b'{"ie": %d, "bvar": 0, "bvar": 1}\n' % self.next_expr])
        with self.assertRaisesRegex(ValueError, "duplicate JSON field"):
            self.inspect([])
        self.write_lines([b'{"ie": %d, "bvar": 0, "sort": 0}\n' % self.next_expr])
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            self.inspect([])

    def test_a_standard_axiom_with_another_statement_is_rejected(self):
        # propext keeps its printed name but states the proposition of
        # another expression record; the pinned standard closure differs.
        rows = self.standard.splitlines(keepends=True)
        first = next(i for i, row in enumerate(rows) if b'"axiom"' in row)
        record = json.loads(rows[first])
        record["axiom"]["type"] -= 1
        rows[first] = json.dumps(record, separators=(",", ":")).encode() + b"\n"
        self.image.write_bytes(b"".join(rows))
        with self.assertRaisesRegex(ValueError, "standard axiom closure mismatch"):
            self.inspect([])

    def test_an_unused_disallowed_axiom_is_rejected(self):
        self.write([
            {"in": self.next_name, "str": {"pre": 0, "str": "Unapproved"}},
            {"axiom": {"name": self.next_name, "levelParams": [], "type": 0, "isUnsafe": False}},
        ])
        with self.assertRaisesRegex(ValueError, "nonstandard or ambiguously named axiom"):
            self.inspect()

    def test_a_declaration_after_the_authority_must_be_the_bound_proof(self):
        self.write([
            {"in": self.next_name, "str": {"pre": 0, "str": "Other"}},
            {"def": {"name": self.next_name, "levelParams": [], "type": 0, "value": 0,
                     "hints": "opaque", "safety": "safe", "all": [self.next_name]}},
        ])
        with self.assertRaisesRegex(ValueError, "unexpected declaration or proof subject after authority"):
            fast.inspect_closure(self.image, "VastitasProof.checked", [],
                                 proof_suffix=(self.records, ("VastitasProof", "checked")))


class CoverageTests(unittest.TestCase):
    """The versioned Fast coverage ledger names the pinned checker and policy,
    the admitted export forms and every certified publication kind; a stale,
    ambiguous or unsupported ledger fails closed."""

    KINDS = {
        "boxed-exact-program": "BoxedCertificate", "boxed-control-flow": "FlowCertificate",
        "finite-program": "FiniteCertificate", "storage-program": "StorageCertificate",
        "storage-gemm-program": "StorageCertificate", "entry-status": "EntryCertificate",
        "assembled-bool": "DispatchCertificate", "boxed-exact-library": "LibraryCertificate",
        "unary-lookup": "LookupCertificate", "binary-lookup": "BinaryCertificate",
        "static-call": "ForwardCertificate",
    }

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.text = fast.COVERAGE.read_text()

    def test_the_shipped_ledger_names_every_certified_publication(self):
        ledger, digest = fast.coverage()
        self.assertEqual(ledger["version"], fast.COVERAGE_VERSION)
        self.assertEqual(len(digest), 64)
        self.assertEqual(ledger["publications"],
                         {kind: f"VastitasOracle.{name}" for kind, name in self.KINDS.items()})
        root = fast.HERE.parents[2]
        for name in set(self.KINDS.values()):
            self.assertTrue((root / f"lean/VastitasOracle/{name}.lean").is_file(), name)

    def test_stale_ambiguous_and_unsupported_ledgers_fail_closed(self):
        path = Path(self.temp.name) / "fast-coverage.json"
        for old, new, reason in (
            ('"version": 1', '"version": 2', "not version 1"),
            ('"version": 1', '"version": true', "not version 1"),
            ("eb6cafb7", "eb6cafb8", "another Lean or nanoda"),
            ("nanoda_bin 0.4.19", "nanoda_bin 0.4.20", "another Lean or nanoda"),
            ('"policy_sha256": "f', '"policy_sha256": "0', "is stale"),
            ('"standard_axioms_sha256": "3', '"standard_axioms_sha256": "0', "is stale"),
            ('"strVal"', '"strVal",\n      "mdata"', "other export forms"),
            ('"quot",\n', "", "other export forms"),
            ('"VastitasOracle.BoxedCertificate"', '"VastitasProof.Boxed"', "invalid publication"),
            ('"ledger": "vastitas-fast-coverage",', '"ledger": "vastitas-fast-coverage",\n  "cache": true,',
             "other fields"),
            ('"version": 1,', '"version": 1,\n  "version": 1,', "duplicate JSON field"),
        ):
            with self.subTest(old=old, new=new):
                self.assertIn(old, self.text)
                path.write_text(self.text.replace(old, new, 1))
                with self.assertRaisesRegex(ValueError, reason):
                    fast.coverage(path)
        path.write_text(self.text[:len(self.text) // 2])
        with self.assertRaises(ValueError):
            fast.coverage(path)


if __name__ == "__main__":
    unittest.main()
