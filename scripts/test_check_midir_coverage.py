"""Constructor additions/removals/signature changes must invalidate #750 coverage; schema 3 dispositions."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import check_midir_coverage as guard

CORE = """\
import Init
namespace Example
inductive Ty where
  | nat | bool
  deriving Repr
structure Payload where
  value : Nat
  revision : Nat := 1
inductive Term where
  | literal (value : Nat)
  | call (arguments : List Term)
      (result : Ty)
  deriving Repr
end Example
"""
MANIFEST = """\
toolchain_libraries = ["Init", "Std", "Lean", "Lake"]

[[package]]
id = "KERNEL"
name = "kernel runtime"
directory = ""
files = ["lakefile.toml"]
forbidden = ["lakefile.lean"]
modules = ["Kernel.First", "Kernel.Second"]

[[package]]
id = "OPTIONAL"
name = "optional runtime"
directory = "optional"
files = ["runtime.c"]
forbidden = ["lakefile.toml"]
modules = ["Optional"]
"""


class ScannerTests(unittest.TestCase):
    def scan(self, source=CORE):
        return guard.scan_declarations(source, "Core.lean")

    def test_grouped_multiline_constructors_and_record_defaults(self):
        schema = self.scan()
        self.assertEqual([item["id"] for item in schema],
                         ["Example.Ty", "Example.Payload", "Example.Term"])
        self.assertEqual(len(schema[0]["constructors"]), 2)
        self.assertEqual(schema[1]["fields"], "value : Nat revision : Nat : = 1")
        self.assertEqual(schema[2]["constructors"][1]["signature"],
                         "call ( arguments : List Term ) ( result : Ty )")

    def test_comments_do_not_manufacture_constructors_or_declarations(self):
        source = CORE.replace("  | nat", "  /- nested /- | falseCtor -/ comment -/\n  | nat")
        source += '\n-- inductive Bogus where | notReal\n'
        self.assertEqual(self.scan(source), self.scan())

    def test_string_literals_cannot_manufacture_declarations(self):
        source = CORE + '\ndef ignored := "\ninductive Fake where\n  | fake\n"\n'
        self.assertEqual(self.scan(source), self.scan())

    def test_interpolated_nested_string_cannot_manufacture_declarations(self):
        source = CORE + '\ndef ignored := s!"{if true then "\ninductive Fake where\n | no\n" else ""}"\n'
        self.assertEqual(self.scan(source), self.scan())

    def test_literal_whitespace_is_not_normalized(self):
        self.assertNotEqual(guard.normalize('field : String := "a b"'),
                            guard.normalize('field : String := "a  b"'))
        self.assertNotEqual(guard.normalize('field : String := "a\nb"'),
                            guard.normalize('field : String := "a b"'))

    def test_namespace_and_mutual_inductives(self):
        source = """namespace Outer
namespace Inner
mutual
  inductive A where
    | mk (next : B)
  inductive B where
    | mk (next : A)
end
end Inner
end Outer
"""
        self.assertEqual([item["id"] for item in self.scan(source)], ["Outer.Inner.A", "Outer.Inner.B"])

    def test_private_record_and_sum_preserve_visibility_and_payload(self):
        source = "private structure Cursor where\n  index : Nat\nprivate inductive Kind where\n  | emit\n"
        cursor, kind = self.scan(source)
        self.assertEqual((cursor["header"], cursor["fields"]), ("private structure Cursor", "index : Nat"))
        self.assertEqual(kind["header"], "private inductive Kind")
        self.assertEqual([c["id"] for c in kind["constructors"]], ["Kind.emit"])

    def test_unsupported_syntax_and_incomplete_sources_fail_closed(self):
        cases = ["inductive A | mk", "unsafe inductive A where\n  | mk\n",
                 "inductive A where\n  | mk (value : Nat\n",
                 "inductive A where\n  | mk | mk\n", "/- unclosed",
                 "namespace A\ninductive B where\n  | mk\n",
                 "namespace A\nend B\n", "end A\n",
                 "inductive A where\n  | a\n| b\n", "@[special] inductive A where\n  | mk\n",
                 "  inductive A where\n    | mk\n"]
        for source in cases:
            with self.subTest(source=source), self.assertRaises(guard.CoverageError):
                self.scan(source)


class CoverageTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.write("lean-kernel/Core.lean", CORE)
        self.write("config/midir-runtime.toml", MANIFEST)
        self.write("lean-kernel/lakefile.toml", 'name = "runtime"\n')
        self.write("lean-kernel/Kernel/First.lean", "import Kernel.Shared\nimport Init\n")
        self.write("lean-kernel/Kernel/Second.lean", "import Kernel.First\n")
        self.write("lean-kernel/Kernel/Shared.lean", "import Std\n")
        self.write("lean-kernel/optional/Optional.lean", "import Kernel.Shared\n")
        self.write("lean-kernel/optional/runtime.c", "void runtime(void) {}\n")
        self.patcher = patch.object(guard, "SOURCES", ("lean-kernel/Core.lean",))
        self.patcher.start()
        self.addCleanup(self.patcher.stop)
        self.ledger = guard.pending_ledger(self.root, "a" * 40)

    def write(self, path, value):
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(value)

    def check(self, ledger=None, complete=False):
        return guard.validate(self.ledger if ledger is None else ledger,
                              guard.inventory(self.root), complete)

    def test_current_snapshot_is_covered_but_not_admitted(self):
        self.assertEqual(self.check(), {"pending": 4, "admitted": 0, "registry": 0, "carried": 0,
                                        "held": 0, "unreachable": 0, "erased": 0, "excluded": 0})
        with self.assertRaisesRegex(guard.CoverageError, "not release acceptance"):
            self.check(complete=True)

    def test_add_remove_change_constructor_and_payload_all_fail(self):
        changes = [CORE.replace("| nat | bool", "| nat | bool | unit"),
                   CORE.replace("| nat | bool", "| nat"),
                   CORE.replace("(value : Nat)", "(value : Int)"),
                   CORE.replace("value : Nat\n", "value : Int\n"),
                   CORE.replace("revision : Nat := 1", "revision : Nat := 2"),
                   CORE.replace("namespace Example", "namespace Other").replace("end Example", "end Other"),
                   CORE.replace("inductive Ty where", "inductive Ty (n : Nat) where"),
                   CORE.replace("end Example", "inductive New where\n  | mk\nend Example")]
        for changed in changes:
            with self.subTest(source=changed):
                self.write("lean-kernel/Core.lean", changed)
                with self.assertRaisesRegex(guard.CoverageError, "source schema drift"):
                    self.check()

    def test_runtime_manifest_follows_all_roots_and_transitive_cross_package_imports(self):
        runtime = self.ledger["schema"]["runtime"]
        self.assertEqual([item["module"] for item in runtime["modules"]],
                         ["Kernel.First", "Kernel.Second", "Kernel.Shared", "Optional"])
        self.assertEqual(runtime["packages"][0]["modules"], ["Kernel.First", "Kernel.Second"])

    def test_driver_runtime_uses_its_declared_source_base(self):
        package = ('\n[[package]]\nid = "GENERATOR"\nname = "runtime generator"\n'
                   'base = "repository"\ndirectory = ""\nforbidden = []\n'
                   'modules = ["cli.Runtime"]\nfiles = ["llvm/abi.h"]\n')
        self.write("config/midir-runtime.toml", MANIFEST + package)
        self.write("cli/Runtime.lean", "import cli.Types\n")
        self.write("cli/Types.lean", "import Std\n")
        self.write("llvm/abi.h", "void f(void);\n")
        ledger = guard.pending_ledger(self.root, "a" * 40)
        runtime = ledger["schema"]["runtime"]
        self.assertIn("cli.Types", [item["module"] for item in runtime["modules"]])
        self.assertIn("llvm/abi.h", [item["source"] for item in runtime["files"]])
        self.write("cli/Types.lean", "import Std\ndef field := 8\n")
        with self.assertRaisesRegex(guard.CoverageError, "source schema drift"):
            self.check(ledger)
        self.write("config/midir-runtime.toml", MANIFEST + package.replace("repository", "other"))
        with self.assertRaisesRegex(guard.CoverageError, "unknown runtime source base"):
            self.check(ledger)

    def test_package_of_native_files_alone_is_covered_and_an_empty_one_fails(self):
        package = '\n[[package]]\nid = "C"\nname = "C runtime"\ndirectory = "optional"\nforbidden = []\nmodules = []\n'
        native = MANIFEST.replace('files = ["runtime.c"]', "files = []") + package + 'files = ["runtime.c"]\n'
        self.write("config/midir-runtime.toml", native)
        self.check(guard.pending_ledger(self.root, "a" * 40))
        self.write("config/midir-runtime.toml", MANIFEST + package + "files = []\n")
        with self.assertRaisesRegex(guard.CoverageError, "empty runtime package"):
            self.check()

    def test_new_runtime_root_and_import_change_fail(self):
        self.write("lean-kernel/Kernel/New.lean", "import Init\n")
        self.write("config/midir-runtime.toml", MANIFEST.replace('"Kernel.Second"', '"Kernel.Second", "Kernel.New"'))
        with self.assertRaisesRegex(guard.CoverageError, "source schema drift"):
            self.check()
        self.write("config/midir-runtime.toml", MANIFEST)
        self.write("lean-kernel/Kernel/First.lean", "import Kernel.New\nimport Init\n")
        with self.assertRaisesRegex(guard.CoverageError, "source schema drift"):
            self.check()

    def test_runtime_implementation_and_native_file_change_fail(self):
        for path, changed in [("lean-kernel/Kernel/Shared.lean", "import Std\ndef changed := 1\n"),
                              ("lean-kernel/optional/runtime.c", "void runtime(void) { abort(); }\n")]:
            with self.subTest(path=path):
                self.write(path, changed)
                with self.assertRaisesRegex(guard.CoverageError, "source schema drift"):
                    self.check()

    def test_manifest_bytes_require_review_even_with_same_roots(self):
        self.write("config/midir-runtime.toml", MANIFEST + "\n# reviewed inventory changed\n")
        with self.assertRaisesRegex(guard.CoverageError, "source schema drift"):
            self.check()

    def test_unregistered_import_and_missing_module_fail(self):
        for module, error in [("Foreign.Runtime", "unregistered external"), ("Kernel.Missing", "missing runtime module")]:
            self.write("lean-kernel/Kernel/Shared.lean", f"import {module}\n")
            with self.subTest(module=module), self.assertRaisesRegex(guard.CoverageError, error):
                self.check()

    def test_forbidden_or_missing_runtime_inputs_fail(self):
        self.write("lean-kernel/lakefile.lean", "import Lake\n")
        with self.assertRaisesRegex(guard.CoverageError, "forbidden runtime file"):
            self.check()
        (self.root / "lean-kernel/lakefile.lean").unlink()
        (self.root / "lean-kernel/optional/runtime.c").unlink()
        with self.assertRaisesRegex(guard.CoverageError, "missing runtime input"):
            self.check()

    def test_constructor_coverage_has_no_missing_unknown_or_duplicate_rows(self):
        changes = [lambda rows: rows.pop(), lambda rows: rows.append(copy.deepcopy(rows[0])),
                   lambda rows: rows[0].update(origin="Example.Ty.unknown")]
        for change in changes:
            ledger = copy.deepcopy(self.ledger)
            change(ledger["coverage"])
            with self.subTest(change=change), self.assertRaises(guard.CoverageError):
                self.check(ledger)

    def test_local_mappings_require_the_compiled_origin_and_opcode(self):
        ledger = copy.deepcopy(self.ledger)
        row = ledger["coverage"][0]
        row.update(disposition="admitted", opcode="midir.unit.const.v1", evidence=[guard.LITERAL_THEOREM],
                   fixtures=["llvm/fixtures/StaticSelection.vast"])
        self.assertEqual(self.check(ledger)["admitted"], 1)
        compiled = {"origin": row["origin"], "opcode": "unit.const.v1", "theorem": guard.LITERAL_THEOREM}
        guard.check_lowerings(ledger, [compiled])
        for forged in [[], [compiled, compiled], [{**compiled, "opcode": "bool.const.v1"}],
                       [{**compiled, "origin": "Example.Term.other"}], [{**compiled, "theorem": guard.FINITE_TAG_THEOREM}]]:
            with self.subTest(forged=forged), self.assertRaises(guard.CoverageError):
                guard.check_lowerings(ledger, forged)
        for fields in [{"evidence": []}, {"fixtures": []}, {"carrier": "Example.Ty.nat"}]:
            with self.subTest(fields=fields), self.assertRaises(guard.CoverageError):
                self.check({**ledger, "coverage": [{**row, **fields}, *ledger["coverage"][1:]]})

    def test_storage_constructors_take_the_compiled_storage_path(self):
        ledger = copy.deepcopy(self.ledger)
        row = ledger["coverage"][0]
        row.update(disposition="admitted", opcode=guard.STORAGE_OPCODE, evidence=[guard.STORAGE_THEOREM],
                   fixtures=["package.demo"])
        self.assertEqual(self.check(ledger)["admitted"], 1)
        self.assertEqual(row["origin"], "Example.Term.call")
        storage = {"declarations": ["Example.Term"], "constructors": [], "opcode": "storage.statement.v1",
                   "theorem": guard.STORAGE_THEOREM}
        shaped = {"declarations": ["Example.Ty"], "constructors": [], "opcode": "storage.shaped.v1",
                  "theorem": guard.SHAPED_THEOREM}
        guard.check_lowerings(ledger, [], [storage, shaped])
        # Only a constructor of a compiled storage declaration takes the storage
        # path, with its compiled opcode and theorem; a constructor's own
        # compiled row takes precedence.
        compiled = {"origin": row["origin"], "opcode": "unit.const.v1", "theorem": guard.LITERAL_THEOREM}
        for rows, path in [([], None), ([], [{**storage, "declarations": ["Example.Ty"]}]),
                           ([], [{**storage, "theorem": guard.LITERAL_THEOREM}]),
                           ([], [{**storage, "opcode": "storage.gemm.v1"}]), ([compiled], [storage]),
                           # A path that names the constructor takes precedence over the path of its declaration.
                           ([], [storage, {**shaped, "constructors": [row["origin"]]}])]:
            with self.subTest(path=path, rows=rows), self.assertRaisesRegex(guard.CoverageError, "compiled lowering differs"):
                guard.check_lowerings(ledger, rows, path)
        for invalid in [[], storage, [{**storage, "extra": 1}], [{**storage, "declarations": "Example.Term"}],
                        [{**storage, "opcode": "*"}], [storage, {**shaped, "declarations": ["Example.Term"]}],
                        [{**storage, "constructors": [row["origin"]]}, {**shaped, "constructors": [row["origin"]]}]]:
            with self.subTest(invalid=invalid), self.assertRaisesRegex(guard.CoverageError, "invalid compiled storage path"):
                guard.check_lowerings(ledger, [], invalid)
        for fields in [{"evidence": [guard.LITERAL_THEOREM]}, {"evidence": []},
                       {"evidence": [guard.STORAGE_THEOREM, guard.LITERAL_THEOREM]}]:
            with self.subTest(fields=fields), self.assertRaisesRegex(guard.CoverageError, "theorem of its storage path"):
                self.check({**ledger, "coverage": [{**row, **fields}, *ledger["coverage"][1:]]})
        # A constructor of storage with run-time extents has its own opcode and theorem.
        row.update(opcode=guard.SHAPED_OPCODE, evidence=[guard.SHAPED_THEOREM])
        guard.check_lowerings(ledger, [], [storage, {**shaped, "constructors": [row["origin"]]}])
        with self.assertRaisesRegex(guard.CoverageError, "compiled lowering differs"):
            guard.check_lowerings(ledger, [], [storage, shaped])
        row.update(evidence=[guard.STORAGE_THEOREM])
        with self.assertRaisesRegex(guard.CoverageError, "theorem of its storage path"):
            self.check(ledger)

    def test_no_json_only_admission_or_wildcard_opcode(self):
        for fields in [{"disposition": "admitted"}, {"disposition": "admitted", "fixtures": ["package.demo"]},
                       {"disposition": "unknown"}, {"disposition": "lowered"},
                       {"opcode": "midir.*"}, {"owner": ""}, {"reason": ""},
                       {"evidence": ["unchecked.lean"]}, {"fixtures": ["llvm/fixtures/StaticSelection.vast"]},
                       {"disposition": "registry", "opcode": None, "evidence": ["VastitasOracle.MidIR.anything"]},
                       {"disposition": "carried", "opcode": None, "carrier": "Example.Ty.bool"}]:
            ledger = copy.deepcopy(self.ledger)
            ledger["coverage"][0].update(fields)
            with self.subTest(fields=fields), self.assertRaises(guard.CoverageError):
                self.check(ledger)

    def test_a_checked_constructor_has_no_refusal(self):
        # The ledger has no disposition for a constructor that checks and that the
        # lowering refuses, so a constructor without a lowering stays pending.
        self.assertNotIn("rejected", guard.DISPOSITIONS)
        ledger = copy.deepcopy(self.ledger)
        ledger["coverage"][0].update(disposition="rejected", opcode=None, evidence=[],
                                     fixtures=["llvm/fixtures/Refused.vast"])
        with self.assertRaisesRegex(guard.CoverageError, "unknown disposition"):
            self.check(ledger)

    def test_an_admitted_fixture_exists(self):
        ledger = copy.deepcopy(self.ledger)
        row = ledger["coverage"][0]
        row.update(disposition="admitted", opcode=guard.STORAGE_OPCODE, evidence=[guard.STORAGE_THEOREM])
        self.write("examples/corpus.toml", '[[case]]\nid = "package.demo"\nkind = "package"\nexpect = "accept"\n'
                                           '[[case]]\nid = "package.refused"\nkind = "package"\nexpect = "reject"\n')
        self.write("llvm/fixtures/Known.vast", "fn main() -> Int { 0 }\n")
        for fixture in ["package.demo", "llvm/fixtures/Known.vast"]:
            row["fixtures"] = [fixture]
            guard.validate_references(ledger, self.root)
        for fixture in ["package.refused", "package.unknown", "llvm/fixtures/Missing.vast", "llvm/refused/Known.vast"]:
            row["fixtures"] = [fixture]
            with self.subTest(fixture=fixture), self.assertRaisesRegex(guard.CoverageError, "unknown fixture"):
                guard.validate_references(ledger, self.root)

    def test_held_and_unreachable_rows_follow_the_compiled_closures(self):
        ledger = copy.deepcopy(self.ledger)
        rows = {row["origin"]: row for row in ledger["coverage"]}
        held = dict(disposition="held", opcode=None, carrier="VastitasKernel.MidIR.Module.env",
                    evidence=["VastitasOracle.MidIRHeld.environment_held"])
        for origin in ["Example.Ty.nat", "Example.Ty.bool"]:
            rows[origin].update(held)
        for origin in ["Example.Term.literal", "Example.Term.call"]:
            rows[origin].update(disposition="unreachable", opcode=None, evidence=[])
        counts = self.check(ledger)
        self.assertEqual((counts["held"], counts["unreachable"], counts["pending"]), (2, 2, 0))
        with self.assertRaisesRegex(guard.CoverageError, "not release acceptance"):
            self.check(ledger, complete=True)
        # The row schema: a holder and its one theorem; nothing for an unreachable row.
        for origin, fields, message in [
                ("Example.Ty.nat", {"evidence": []}, "holder"),
                ("Example.Ty.nat", {"carrier": None}, "holder"),
                ("Example.Ty.nat", {"fixtures": ["package.demo"]}, "holder"),
                ("Example.Ty.nat", {"opcode": "midir.unit.const.v1"}, "holder"),
                ("Example.Term.call", {"evidence": [guard.LITERAL_THEOREM]}, "unreachable"),
                ("Example.Term.call", {"carrier": "Example.Ty.nat"}, "unreachable")]:
            changed = copy.deepcopy(ledger)
            next(r for r in changed["coverage"] if r["origin"] == origin).update(fields)
            with self.subTest(origin=origin, fields=fields), self.assertRaisesRegex(guard.CoverageError, message):
                self.check(changed)
        holders = [{"holder": "VastitasKernel.MidIR.Module.env", "type": "Example.Env",
                    "theorem": "VastitasOracle.MidIRHeld.environment_held", "declarations": ["Example.Ty"]}]
        reachable = {"roots": guard.REACHABILITY_ROOTS, "lowering": guard.LOWERING_NAMESPACES,
                     "observations": guard.LOWERING_OBSERVATIONS, "declarations": ["Example.Ty", "Example.Payload"],
                     "midir": ["Example.Ty"], "read": ["Example.Ty"]}
        guard.check_held(ledger, holders, reachable)
        # The closures decide: a held declaration outside its holder, a holder
        # with another theorem, an unreachable declaration inside the closure,
        # other roots and a holder outside the reachable closure all fail.
        cases = [([{**holders[0], "declarations": []}], reachable, "no compiled holder"),
                 ([{**holders[0], "theorem": guard.LITERAL_THEOREM}], reachable, "no compiled holder"),
                 ([{**holders[0], "holder": "VastitasKernel.MidIR.Ty.indexed"}], reachable, "no compiled holder"),
                 (holders, {**reachable, "declarations": ["Example.Ty", "Example.Term"]}, "can hold"),
                 (holders, {**reachable, "roots": guard.REACHABILITY_ROOTS[:1]}, "reachability"),
                 (holders, {**reachable, "midir": []}, "leaves the MidIR closure"),
                 (holders, {**reachable, "read": ["Example.Term"]}, "lie in the reachable closure"),
                 (holders, {**reachable, "lowering": guard.LOWERING_NAMESPACES[:2]}, "reachability"),
                 (holders, {**reachable, "observations": []}, "reachability"),
                 (holders + holders, reachable, "invalid compiled holder")]
        for changed_holders, changed_reachable, message in cases:
            with self.subTest(message=message), self.assertRaisesRegex(guard.CoverageError, message):
                guard.check_held(ledger, changed_holders, changed_reachable)

    def test_excluded_rows_keep_their_compiled_lowering_and_cite_the_exclusion(self):
        ledger = json.loads((guard.ROOT / guard.LEDGER).read_text())
        scale = next(r for r in ledger["coverage"] if r["disposition"] == "excluded")
        compiled = {"origin": scale["origin"], "opcode": scale["opcode"].removeprefix("midir."),
                    "theorem": scale["evidence"][0]}
        exclusion = {"origin": scale["origin"], "theorem": scale["evidence"][-1]}
        guard.check_lowerings({"coverage": [scale]}, [compiled])
        guard.check_excluded({"coverage": [scale]}, [exclusion])
        # The row keeps the compiled opcode and operand theorem, names no
        # fixture or carrier, and ends with the theorem that excludes it.
        for fields in [{"evidence": scale["evidence"][:1]}, {"evidence": scale["evidence"][::-1]},
                       {"fixtures": ["llvm/fixtures/DiagonalPairing.vast"]}, {"carrier": "Example.Ty.nat"},
                       {"opcode": "midir.storage.diagonal_pair.v1"}, {"opcode": None}]:
            with self.subTest(fields=fields), self.assertRaises(guard.CoverageError):
                guard.validate({**ledger, "coverage": [{**r, **fields} if r is scale else r
                                                       for r in ledger["coverage"]]}, ledger["schema"])
        # The compiled exclusions must name exactly the excluded rows.
        for exclusions, message in [([], "differ from the compiled exclusions"),
                                    ([{**exclusion, "theorem": scale["evidence"][0]}], "differ from the compiled"),
                                    ([exclusion, exclusion], "duplicate compiled exclusion"),
                                    ([{"origin": scale["origin"]}], "invalid compiled exclusions")]:
            with self.subTest(exclusions=exclusions), self.assertRaisesRegex(guard.CoverageError, message):
                guard.check_excluded({"coverage": [scale]}, exclusions)
        with self.assertRaisesRegex(guard.CoverageError, "differ from the compiled exclusions"):
            guard.check_excluded({"coverage": [{**scale, "disposition": "admitted"}]}, [exclusion])
        # An exclusion without a compiled lowering is not one.
        with self.assertRaisesRegex(guard.CoverageError, "compiled lowering differs"):
            guard.check_lowerings({"coverage": [scale]}, [])

    def test_erased_rows_are_checked_data_that_the_lowering_never_names(self):
        ledger = copy.deepcopy(self.ledger)
        for row in ledger["coverage"]:
            row.update(disposition="erased", opcode=None, evidence=[])
        self.assertEqual(self.check(ledger)["erased"], 4)
        with self.assertRaisesRegex(guard.CoverageError, "not release acceptance"):
            self.check(ledger, complete=True)
        for fields in [{"evidence": [guard.LITERAL_THEOREM]}, {"carrier": "Example.Ty.nat"},
                       {"fixtures": ["package.demo"]}, {"opcode": "midir.unit.const.v1"}]:
            changed = copy.deepcopy(ledger)
            changed["coverage"][0].update(fields)
            with self.subTest(fields=fields), self.assertRaisesRegex(guard.CoverageError, "erased row"):
                self.check(changed)
        reachable = {"roots": guard.REACHABILITY_ROOTS, "lowering": guard.LOWERING_NAMESPACES,
                     "observations": guard.LOWERING_OBSERVATIONS, "declarations": ["Example.Ty", "Example.Term"],
                     "midir": [], "read": []}
        guard.check_held(ledger, [], reachable)
        # The checked input must hold it, MidIR must not, and no lowering
        # definition may name it.
        for changed, message in [({"declarations": ["Example.Ty"]}, "not checked data outside MidIR"),
                                 ({"midir": ["Example.Term"]}, "not checked data outside MidIR"),
                                 ({"read": ["Example.Term"]}, "the lowering reads")]:
            with self.subTest(changed=changed), self.assertRaisesRegex(guard.CoverageError, message):
                guard.check_held(ledger, [], {**reachable, **changed})

    def test_carried_rows_end_in_a_final_carrier_whose_payload_holds_them(self):
        ledger = copy.deepcopy(self.ledger)
        rows = {row["origin"]: row for row in ledger["coverage"]}
        call, nat, boolean = rows["Example.Term.call"], rows["Example.Ty.nat"], rows["Example.Ty.bool"]
        call.update(disposition="admitted", opcode="midir.unit.const.v1", evidence=[guard.LITERAL_THEOREM],
                    fixtures=["package.demo"])
        for row in (nat, boolean):
            row.update(disposition="carried", opcode=None, carrier="Example.Term.call",
                       evidence=["VastitasOracle.Example.call_result_carried"], reason="The result type of a call.")
        self.assertEqual(self.check(ledger)["carried"], 2)
        for carrier, error in [("Example.Term.literal", "does not carry"), ("Example.Ty.bool", "does not carry"),
                               ("Example.Ty.nat", "cycle"), ("Example.Term.missing", "cycle")]:
            changed = copy.deepcopy(ledger)
            next(r for r in changed["coverage"] if r["origin"] == "Example.Ty.nat")["carrier"] = carrier
            with self.subTest(carrier=carrier), self.assertRaisesRegex(guard.CoverageError, error):
                self.check(changed)
        for evidence in [[], ["unchecked.lean"], ["tests/call.lean::carries"],
                         ["VastitasOracle.Example.a", "VastitasOracle.Example.b"]]:
            changed = copy.deepcopy(ledger)
            next(r for r in changed["coverage"] if r["origin"] == "Example.Ty.nat")["evidence"] = evidence
            with self.subTest(evidence=evidence), self.assertRaisesRegex(guard.CoverageError, "the theorem"):
                self.check(changed)
        # A recursive payload recurses into its own declaration and covers none
        # of the other constructors of that declaration.
        changed = copy.deepcopy(ledger)
        next(r for r in changed["coverage"] if r["origin"] == "Example.Term.literal").update(
            disposition="carried", opcode=None, carrier="Example.Term.call",
            evidence=["VastitasOracle.Example.call_result_carried"])
        with self.assertRaisesRegex(guard.CoverageError, "recursive payload"):
            self.check(changed)
        changed = copy.deepcopy(ledger)
        next(r for r in changed["coverage"] if r["origin"] == "Example.Term.call").update(
            disposition="pending", opcode="midir.Example.Term.call", evidence=[], fixtures=[])
        with self.assertRaisesRegex(guard.CoverageError, "ends in a pending row"):
            self.check(changed)
        self.write("examples/corpus.toml", '[[case]]\nid = "package.demo"\nkind = "package"\n'
                   'path = "packages/demo/Vastitas.toml"\nexpect = "accept"\n')
        guard.validate_references(ledger, self.root)
        for fixture in ["package.other", "llvm/fixtures/Missing.vast", "examples/demo.vast"]:
            call["fixtures"] = [fixture]
            with self.subTest(fixture=fixture), self.assertRaisesRegex(guard.CoverageError, "unknown fixture"):
                guard.validate_references(ledger, self.root)

    def test_carried_rows_equal_the_compiled_carriers(self):
        ledger = copy.deepcopy(self.ledger)
        rows = {row["origin"]: row for row in ledger["coverage"]}
        rows["Example.Term.call"].update(disposition="admitted", opcode="midir.unit.const.v1",
                                         evidence=[guard.LITERAL_THEOREM], fixtures=["package.demo"])
        theorem = "VastitasOracle.Example.call_result_carried"
        compiled = [{"origin": origin, "carrier": "Example.Term.call", "theorem": theorem}
                    for origin in ("Example.Ty.nat", "Example.Ty.bool")]
        rows["Example.Ty.nat"].update(disposition="carried", opcode=None, carrier="Example.Term.call",
                                      evidence=[theorem])
        self.check(ledger)
        # A compiled carrier that the ledger does not use yet stays pending.
        guard.check_carriers(ledger, compiled)
        for forged in [compiled[1:], [{**compiled[0], "theorem": theorem + "_other"}, compiled[1]],
                       [{**compiled[0], "carrier": "Example.Term.literal"}, compiled[1]],
                       [compiled[0], {**compiled[1], "origin": "Example.Term.call"}]]:
            with self.subTest(forged=forged), self.assertRaisesRegex(guard.CoverageError, "compiled carrier differs"):
                guard.check_carriers(ledger, forged)
        for invalid in [[{**compiled[0], "extra": 1}], [compiled[0], compiled[0]], [{**compiled[0], "theorem": None}]]:
            with self.subTest(invalid=invalid), self.assertRaisesRegex(guard.CoverageError, "invalid compiled carried row"):
                guard.check_carriers(ledger, invalid)

    def test_snapshot_commit_is_provenance_not_a_substitute_for_schema_digest(self):
        ledger = copy.deepcopy(self.ledger)
        ledger["snapshot"]["base_commit"] = "b" * 40
        self.assertEqual(self.check(ledger)["pending"], 4)
        ledger["snapshot"]["schema_sha256"] = "a" * 64
        with self.assertRaisesRegex(guard.CoverageError, "digest mismatch"):
            self.check(ledger)

    def test_recomputed_digest_does_not_hide_stale_source(self):
        ledger = copy.deepcopy(self.ledger)
        ledger["schema"]["declarations"][0]["fields"] += " fake : Nat"
        ledger["snapshot"]["schema_sha256"] = guard.digest(ledger["schema"])
        with self.assertRaisesRegex(guard.CoverageError, "source schema drift"):
            self.check(ledger)


class ManifestTests(unittest.TestCase):
    def test_manifest_comments_are_ignored_but_strings_are_not_commands(self):
        manifest = MANIFEST + '\n# [[package]]\n# id = "FAKE"\n'
        self.assertEqual(guard.parse_runtime_manifest(manifest), guard.parse_runtime_manifest(MANIFEST))
        with self.assertRaises(guard.CoverageError):
            guard.parse_runtime_manifest(manifest + 'extra = "[[package]]"')

    def test_nonliteral_partial_duplicate_or_unsafe_paths_fail_closed(self):
        for changed in [MANIFEST.replace('["Optional"]', 'module_roots()'),
                        MANIFEST.replace('name = "optional runtime"', ''),
                        MANIFEST.replace('id = "OPTIONAL"', 'id = "KERNEL"'),
                        MANIFEST.replace('name = "optional runtime"', 'name = "one"\nname = "two"'),
                        MANIFEST.replace('["Optional"]', '["Optional", "Optional"]')]:
            with self.subTest(manifest=changed), self.assertRaises(guard.CoverageError):
                guard.parse_runtime_manifest(changed)
        for path in ["/private/source", "../escape", "native/../escape", "native\\escape"]:
            with self.subTest(path=path), self.assertRaises(guard.CoverageError):
                guard.relative_path(path)

    def test_duplicate_json_keys_fail(self):
        with self.assertRaisesRegex(guard.CoverageError, "duplicate JSON key"):
            json.loads('{"schema_version": 1, "schema_version": 2}', object_pairs_hook=guard.unique_json)


class RepositoryTests(unittest.TestCase):
    def test_repository_ledger_matches_all_current_origins(self):
        ledger = json.loads((guard.ROOT / guard.LEDGER).read_text())
        actual = guard.inventory(guard.ROOT)
        counts = guard.validate(ledger, actual, require_complete=True)
        self.assertEqual(counts["pending"], 0)
        self.assertGreaterEqual(counts["admitted"], 40)
        self.assertGreaterEqual(counts["held"] + counts["unreachable"], 180)
        # Every MidIR constructor is closed by the registry or carried by a registered one.
        self.assertTrue(all(row["disposition"] in {"registry", "carried"} for row in ledger["coverage"]
                            if row["origin"].startswith("VastitasKernel.MidIR.")))
        identifiers = {item["id"] for item in actual["declarations"]}
        self.assertTrue({"VastitasKernel.Indexed.Declaration", "VastitasKernel.Indexed.Core.Term", "VastitasKernel.Indexed.Core.PureType",
                         "VastitasKernel.Indexed.Core.DataType", "VastitasKernel.Indexed.FiniteLookup",
                         "VastitasKernel.Indexed.FiniteLookup.Plan", "VastitasKernel.Indexed.FiniteLookup.Layout",
                         "VastitasKernel.Indexed.FiniteSort",
                         "VastitasKernel.MidIR.CallTarget", "VastitasKernel.MidIR.Opcode",
                         "VastitasKernel.ResourceSource.RealizationSite",
                         "VastitasKernel.Storage.Realization.Descriptor", "VastitasKernel.Storage.Realization.Plan",
                         "VastitasKernel.Storage.Functions.RealizationRunReceipt",
                         "VastitasKernel.Storage.Action",
                         "VastitasKernel.Storage.Native.Instruction", "VastitasKernel.Storage.Shapes.Extent",
                         "VastitasKernel.Storage.Shapes.Action", "VastitasKernel.Storage.Shapes.Event",
                         "VastitasKernel.Storage.Shapes.Numerical.Operation"} <= identifiers)
        origins = {entry["origin"] for entry in ledger["coverage"]}
        self.assertTrue({"VastitasKernel.MidIR.Opcode.call", "VastitasKernel.ResourceSource.Statement.realization",
                         "VastitasKernel.Storage.Realization.Operation.run",
                         "VastitasKernel.Storage.NumericalCoverage.Family.realizationRun"} <= origins)
        runtime = {item["module"] for item in actual["runtime"]["modules"]}
        self.assertTrue({"VastitasKernel.SpectralRuntime", "VastitasKernel.FrameRuntime"} <= runtime)

    def test_carriers_resolve_payload_names_in_their_own_namespace(self):
        ledger = json.loads((guard.ROOT / guard.LEDGER).read_text())
        carried = [row for row in ledger["coverage"] if row["disposition"] == "carried"]
        self.assertEqual(len(carried), 77)
        self.assertEqual({r["origin"].split(".")[-1] for r in carried
                          if r["carrier"] == "VastitasKernel.UnaryOp.scalar"},
                         {"abs", "component", "floor", "ofInt"})
        # The four steps on an option are constructors of `UnaryOp` that a unary term carries.
        self.assertEqual({r["origin"].split(".")[-1] for r in carried
                          if r["origin"].startswith("VastitasKernel.UnaryOp.")
                          and r["carrier"] == "VastitasKernel.Indexed.Core.Term.unary"}
                         & {"absent", "present", "isPresent", "payload"},
                         {"absent", "present", "isPresent", "payload"})
        # A unary term carries the vector without an item and the length; the
        # type of a vector carries the type of its items.
        by_origin = {r["origin"]: r["carrier"] for r in carried}
        self.assertEqual({by_origin[f"VastitasKernel.UnaryOp.{name}"] for name in ("emptyVec", "length")},
                         {"VastitasKernel.Indexed.Core.Term.unary"})
        self.assertEqual(by_origin["VastitasKernel.VecElem.int"], "VastitasKernel.Indexed.Core.PureType.vec")
        # A unary term carries the literal of an integer of a fixed width and
        # its conversion; the type carries its kind.
        self.assertEqual({by_origin[f"VastitasKernel.UnaryOp.{name}"] for name in ("literal", "widen")},
                         {"VastitasKernel.Indexed.Core.Term.unary"})
        self.assertEqual({by_origin[f"VastitasKernel.FixedInt.{kind}"] for kind in ("i64", "i32", "u8", "usize", "u64")},
                         {"VastitasKernel.Indexed.Core.PureType.fixed"})
        self.assertEqual(by_origin["VastitasKernel.Indexed.Core.PureType.fixed"],
                         "VastitasKernel.Indexed.Core.DataType.pure")
        # A unary term carries the two steps of an error type of one number;
        # the type carries its kind.
        self.assertEqual({by_origin[f"VastitasKernel.UnaryOp.{name}"] for name in ("encode", "decode")},
                         {"VastitasKernel.Indexed.Core.Term.unary"})
        self.assertEqual({by_origin[f"VastitasKernel.ErrorCode.{kind}"] for kind in ("errorKind", "utf8Error")},
                         {"VastitasKernel.Indexed.Core.PureType.code"})
        self.assertEqual(by_origin["VastitasKernel.Indexed.Core.PureType.code"],
                         "VastitasKernel.Indexed.Core.DataType.pure")
        guard.validate(ledger, ledger["schema"])
        # `Term` in the payload of an indexed Core constructor is the indexed
        # Core term, not the Stage-0 `VastitasKernel.Term` of the same name.
        for origin, carrier in [("VastitasKernel.Term.binary", "VastitasKernel.Indexed.Core.Term.scope"),
                                ("VastitasKernel.Ty.nat", "VastitasKernel.MidIR.Opcode.compare"),
                                ("VastitasKernel.MidIR.Ty.nat", "VastitasKernel.Indexed.Core.Term.ascribe")]:
            rows = [{**row, "disposition": "carried", "opcode": None, "carrier": carrier,
                     "evidence": ["VastitasOracle.MidIRRegistry.pure_type_carried"]}
                    if row["origin"] == origin else row for row in ledger["coverage"]]
            with self.subTest(origin=origin), self.assertRaisesRegex(guard.CoverageError, "does not carry"):
                guard.validate({**ledger, "coverage": rows}, ledger["schema"])
        declared = {decl["id"] for decl in ledger["schema"]["declarations"]}
        self.assertEqual(guard.payload_types("compare { p } ( kind : Comparison ) ( type : Ty ) : Opcode p",
                                             "VastitasKernel.MidIR.Opcode", declared),
                         {"VastitasKernel.MidIR.Comparison", "VastitasKernel.MidIR.Ty", "VastitasKernel.MidIR.Opcode"})

    def test_carried_rows_need_a_compiled_carrier_and_no_recursive_payload(self):
        ledger = json.loads((guard.ROOT / guard.LEDGER).read_text())
        compiled = [{"origin": row["origin"], "carrier": row["carrier"], "theorem": row["evidence"][0]}
                    for row in ledger["coverage"] if row["disposition"] == "carried"]
        guard.check_carriers(ledger, compiled)

        def carry(origin, carrier):
            return {**ledger, "coverage": [
                {**row, "disposition": "carried", "opcode": None, "carrier": carrier, "fixtures": [],
                 "evidence": ["VastitasOracle.MidIRRegistry.pure_type_carried"]}
                if row["origin"] == origin else row for row in ledger["coverage"]]}
        # The scope lowering only recurses into its body; it covers no other term.
        with self.assertRaisesRegex(guard.CoverageError, "recursive payload"):
            guard.validate(carry("VastitasKernel.Indexed.Core.Term.pack", "VastitasKernel.Indexed.Core.Term.scope"),
                           ledger["schema"])
        # The ascription payload holds every data type. The compiled row of an
        # object type cites the theorem of its own lowering and not this one.
        forged = carry("VastitasKernel.Indexed.Core.DataType.object", "VastitasKernel.Indexed.Core.Term.ascribe")
        guard.validate(forged, forged["schema"])
        with self.assertRaisesRegex(guard.CoverageError, "compiled carrier differs"):
            guard.check_carriers(forged, compiled)

    def test_structural_rows_require_the_matching_proof_and_no_instruction(self):
        ledger = json.loads((guard.ROOT / guard.LEDGER).read_text())
        selected = [r for r in ledger["coverage"] if r["disposition"] == "admitted" and r["opcode"] is None]
        self.assertEqual({r["origin"] for r in selected}, set(guard.STRUCTURAL_THEOREMS))
        compiled = [{"origin": r["origin"], "opcode": None, "theorem": r["evidence"][0]} for r in selected]
        guard.check_lowerings({"coverage": selected}, compiled)
        first, second = selected[:2]
        for fields in [{"opcode": "midir.unit.const.v1"}, {"evidence": second["evidence"]}]:
            with self.subTest(fields=fields), self.assertRaisesRegex(guard.CoverageError, "structural lowering"):
                guard.validate({**ledger, "coverage": [{**r, **fields} if r is first else r
                                                       for r in ledger["coverage"]]}, ledger["schema"])
        for rows in [compiled[1:], [{**compiled[0], "opcode": "unit.const.v1"}, *compiled[1:]],
                     [{**compiled[0], "theorem": second["evidence"][0]}, *compiled[1:]]]:
            with self.subTest(rows=rows), self.assertRaisesRegex(guard.CoverageError, "compiled lowering differs"):
                guard.check_lowerings({"coverage": selected}, rows)

    def test_storage_symbols_require_their_own_operand_theorems(self):
        ledger = json.loads((guard.ROOT / guard.LEDGER).read_text())
        native = [r for r in ledger["coverage"] if r["disposition"] == "admitted"
                  and r["origin"].startswith("VastitasKernel.Storage.Native.Instruction.")]
        storage = [r for r in native if r["opcode"] != guard.STORAGE_OPCODE]
        # The branch markers emit no call: they take the storage path of the census.
        markers = sorted(r["origin"].rsplit(".", 1)[1] for r in native if r["opcode"] == guard.STORAGE_OPCODE)
        self.assertEqual(markers, ["branch", "finish", "otherwise", "skip"])
        # No public program emits a lone diagonal scale: its compiled mapping is excluded.
        self.assertEqual(len(storage), 12)
        exchange = next(r for r in storage if r["origin"].endswith("Native.Instruction.exchange"))
        self.assertEqual((exchange["opcode"], exchange["evidence"][0]),
                         ("midir.storage.exchange.v1", "VastitasOracle.ResourceProgram.exchange_operands"))
        scale = next(r for r in ledger["coverage"] if r["origin"].endswith("Native.Instruction.diagonalScale"))
        self.assertEqual((scale["disposition"], scale["evidence"][-1]),
                         ("excluded", "VastitasOracle.MidIRHeld.standalone_scale_excluded"))
        for entry in storage:
            symbol = entry["opcode"].removeprefix("midir.")
            proof = entry["evidence"][0]
            row = {"origin": entry["origin"], "opcode": symbol, "theorem": proof}
            local = {"coverage": [entry]}
            guard.check_lowerings(local, [row])
            other = next(r for r in storage if r != entry)
            for forged in [dict(row, opcode=other["opcode"].removeprefix("midir.")),
                           dict(row, theorem=other["evidence"][0])]:
                with self.subTest(origin=row["origin"]), self.assertRaises(guard.CoverageError):
                    guard.check_lowerings(local, [forged])

    def test_static_call_mapping_requires_the_exact_constructor_opcode_and_theorem(self):
        ledger = json.loads((guard.ROOT / guard.LEDGER).read_text())
        call = next(r for r in ledger["coverage"] if r["origin"] == guard.STATIC_CALL_ORIGIN)
        self.assertEqual(call["disposition"], "admitted")
        for changed in [{"opcode": "midir.int.const.v1"}, {"evidence": [guard.LITERAL_THEOREM]}]:
            rows = [{**r, **changed} if r is call else r for r in ledger["coverage"]]
            with self.subTest(changed=changed), self.assertRaisesRegex(guard.CoverageError, "static call"):
                guard.validate({**ledger, "coverage": rows}, ledger["schema"])
        fake = {**call, "origin": "VastitasKernel.Term.call", "opcode": call["opcode"][0]}
        rows = [fake if r["origin"] == fake["origin"] else r for r in ledger["coverage"]]
        with self.assertRaisesRegex(guard.CoverageError, "missing checked local lowering"):
            guard.validate({**ledger, "coverage": rows}, ledger["schema"])

    def test_primitive_mapping_requires_the_exact_constructor_opcode_and_theorem(self):
        ledger = json.loads((guard.ROOT / guard.LEDGER).read_text())
        call = next(r for r in ledger["coverage"] if r["origin"] == guard.PRIMITIVE_ORIGIN)
        self.assertEqual(call["disposition"], "admitted")
        for changed in [{"opcode": "midir.static_call.v1"}, {"evidence": [guard.STATIC_CALL_THEOREM]}]:
            rows = [{**r, **changed} if r is call else r for r in ledger["coverage"]]
            with self.subTest(changed=changed), self.assertRaisesRegex(guard.CoverageError, "indexed primitive"):
                guard.validate({**ledger, "coverage": rows}, ledger["schema"])
        # The proof covers a call. It admits no package constructor.
        rows = [{**call, "origin": r["origin"]} if r["origin"].endswith("Core.Term.pack") else r
                for r in ledger["coverage"]]
        with self.assertRaisesRegex(guard.CoverageError, "package construction"):
            guard.validate({**ledger, "coverage": rows}, ledger["schema"])

    def test_conversion_rejects_an_integer_negation_or_a_static_call_proof(self):
        ledger = json.loads((guard.ROOT / guard.LEDGER).read_text())
        entry = next(row for row in ledger["coverage"] if row["origin"] == guard.CONVERSION_ORIGIN)
        self.assertEqual(entry["disposition"], "admitted")
        for change in [{"opcode": "midir.int_neg.v1"}, {"evidence": [guard.STATIC_CALL_THEOREM]}]:
            rows = [{**row, **change} if row is entry else row for row in ledger["coverage"]]
            with self.subTest(change=change), self.assertRaisesRegex(guard.CoverageError, "Nat-to-Int conversion"):
                guard.validate({**ledger, "coverage": rows}, ledger["schema"])

    def test_complete_cli_rejects_a_pending_row(self):
        ledger = json.loads((guard.ROOT / guard.LEDGER).read_text())
        self.assertFalse([row["origin"] for row in ledger["coverage"] if row["disposition"] == "pending"])
        row = next(r for r in ledger["coverage"] if r["disposition"] == "excluded")
        row.update(disposition="pending", evidence=[])
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "ledger.json"
            path.write_text(json.dumps(ledger))
            run = subprocess.run([sys.executable, str(guard.ROOT / "scripts/check_midir_coverage.py"),
                                  "--require-complete", "--ledger", str(path)],
                                 text=True, capture_output=True, check=False)
        self.assertEqual(run.returncode, 1)
        self.assertIn("not release acceptance", run.stderr)

    def test_binary_operators_reject_another_operators_valid_mapping(self):
        ledger = json.loads((guard.ROOT / guard.LEDGER).read_text())
        operators = {row["origin"].rsplit(".", 1)[-1]: row for row in ledger["coverage"]
                     if row["origin"].startswith("VastitasKernel.BinaryOp.")}
        self.assertEqual(set(operators), set(guard.BINARY_OPERATOR_OPCODES))
        for op, wrong in [("add", "sub"), ("lt", "le"), ("eq", "ne"), ("div", "mul"), ("and", "or")]:
            row = operators[op]
            self.assertEqual(row["disposition"], "admitted")
            tags = operators[wrong]["opcode"]
            compiled = {"origin": row["origin"], "theorem": row["evidence"][0],
                        "opcode": ([tag.removeprefix("midir.") for tag in tags] if isinstance(tags, list)
                                   else tags.removeprefix("midir."))}
            with self.subTest(op=op, substituted=wrong), self.assertRaises(guard.CoverageError):
                guard.check_lowerings({"coverage": [row]}, [compiled])

    def test_opcode_alternatives_cover_binary_unary_and_pair_operations(self):
        ledger = json.loads((guard.ROOT / guard.LEDGER).read_text())
        for form in ["binary", "unary", "pair", "project"]:
            entry = next(r for r in ledger["coverage"] if r["origin"] == "VastitasKernel.Indexed.Core.Term." + form)
            opcodes = [op.removeprefix("midir.") for op in entry["opcode"]]
            compiled = {"origin": entry["origin"], "opcode": opcodes, "theorem": entry["evidence"][0]}
            guard.check_lowerings({"coverage": [entry]}, [compiled])
            for bad in [opcodes[0], opcodes[:-1], opcodes[::-1], opcodes + [opcodes[0]], [None, 1]]:
                with self.subTest(form=form, bad=bad), self.assertRaises(guard.CoverageError):
                    guard.check_lowerings({"coverage": [entry]}, [dict(compiled, opcode=bad)])
            entry["opcode"].reverse()
            with self.assertRaisesRegex(guard.CoverageError, "unknown opcode alternatives"):
                guard.validate(ledger, ledger["schema"])
            entry["opcode"].reverse()


class RegistryTests(unittest.TestCase):
    """The closed registry of #751: one versioned entry per construct, with checked evidence."""

    def setUp(self):
        self.registry = json.loads((guard.ROOT / guard.REGISTRY).read_text())
        self.ledger = json.loads((guard.ROOT / guard.LEDGER).read_text())

    def check(self, registry=None, ledger=None):
        return guard.validate_registry(registry or self.registry, ledger or self.ledger)

    def entry(self, registry, tag):
        return next(e for e in registry["entries"] if e["tag"] == tag)

    def test_repository_registry_covers_every_construct_and_ledger_opcode(self):
        self.assertEqual(self.check(), 128)
        tags = {e["tag"] for e in self.registry["entries"]}
        options = {"option_none.v1", "option_some.v1", "option_is_some.v1", "option_get.v1"}
        results = {f"result_{step}.v1" for step in ("ok", "err", "is_ok", "get_ok", "get_err")}
        self.assertEqual({e["tag"] for e in self.registry["entries"] if e["signature"] == {"rule": "payload"}},
                         options | results)
        self.assertTrue({"nat_add.v1", "int_nat_div.v1", "exact.ge.v1", "finite.tag.v1", "finite.ordinal.v1",
                         "storage.statement.v1", "storage.shaped.v1", "indexed.primitive.v1", "reverse.pullback.v1",
                         "control.invoke.v1", "storage.gemm.v1", "nominal.tree.v1", "f64_add.v1",
                         "f32_div.v1", "storage.transfer.v1", "storage.exchange.v1"} <= tags)
        for width in (32, 64):
            self.assertTrue({f"f{width}_{op}.v1" for op in
                             ("of_int", "floor_int", "abs", "complex", "real_part", "imag_part")} <= tags)
        self.assertEqual(len(self.registry["runtime_symbols"]), 73)
        # A string literal, the two numbers and the test of an offset are entries. The two
        # comparisons of strings have the entries of the comparisons and runtime functions of their own.
        self.assertTrue({"text.const.v1", "text_bytes.v1", "text_scalars.v1", "text_boundary.v1"} <= tags)
        self.assertTrue({f"vastitas_text{name}_v1" for name in ("", "_bytes", "_scalars", "_boundary", "_eq", "_ne")}
                        <= set(self.registry["runtime_symbols"]))
        self.assertEqual(guard.BINARY_OPERATOR_OPCODES["boundary"], "midir.text_boundary.v1")
        self.assertTrue({f"fault_{step}.v1" for step in guard.FAULT_STEPS} <= tags)
        self.assertEqual(len(guard.FAULT_STEPS), 14)
        self.assertTrue({f"vastitas_fault_{step}_v1" for step in guard.FAULT_STEPS}
                        <= set(self.registry["runtime_symbols"]))
        self.assertTrue({f"vastitas_result_{step}_v1" for step in ("ok", "err", "is_ok", "get_ok", "get_err")}
                        <= set(self.registry["runtime_symbols"]))
        self.assertTrue({f"vastitas_option_{step}_v1" for step in ("none", "some", "is_some", "get")}
                        <= set(self.registry["runtime_symbols"]))
        self.assertTrue({f"vastitas_vec_{step}_v1" for step in ("new", "push", "len", "get")}
                        <= set(self.registry["runtime_symbols"]))
        self.assertEqual(len(self.registry["storage_symbols"]), 13)
        self.assertIn("vq_storage_exchange", self.registry["storage_symbols"])

    def test_storage_rows_need_the_registered_storage_correspondence(self):
        admitted = [row for row in self.ledger["coverage"] if row["opcode"] == guard.STORAGE_OPCODE]
        self.assertGreaterEqual(len(admitted), 168)
        shaped = [row for row in self.ledger["coverage"] if row["opcode"] == guard.SHAPED_OPCODE]
        self.assertGreaterEqual(len(shaped), 52)
        for rows, theorem in [(admitted, guard.STORAGE_THEOREM), (shaped, guard.SHAPED_THEOREM)]:
            self.assertTrue(all(row["disposition"] == "admitted" and row["evidence"] == [theorem] for row in rows))
        for tag, theorem in [("storage.statement.v1", guard.STORAGE_THEOREM), ("storage.shaped.v1", guard.SHAPED_THEOREM)]:
            registry = copy.deepcopy(self.registry)
            self.entry(registry, tag)["evidence"].remove(theorem)
            with self.subTest(tag=tag), self.assertRaisesRegex(guard.CoverageError, "does not list the theorem"):
                self.check(registry)

    def test_unversioned_duplicate_or_unknown_vocabulary_fails(self):
        mutations = [
            ("tag", "nat_add"), ("tag", "int_add.v1"), ("tag", "Nat_add.v1"), ("family", "arithmetic"),
            ("effect", "io"), ("phases", []), ("phases", ["execution", "optimization"]), ("phases", ["fast"]),
            ("signature", {"rule": "fixed"}), ("signature", {"rule": "anything"}),
            ("lowering", {"rule": "same", "target": "nat_add.v1"}), ("evidence", []),
            ("evidence", ["sorry"]), ("evidence", ["VastitasOracle.MidIR.a", "VastitasOracle.MidIR.a"]),
        ]
        for field, value in mutations:
            registry = copy.deepcopy(self.registry)
            self.entry(registry, "nat_add.v1")[field] = value
            with self.subTest(field=field, value=value), self.assertRaises(guard.CoverageError):
                self.check(registry)
        registry = copy.deepcopy(self.registry)
        self.entry(registry, "nat_add.v1").pop("evidence")
        with self.assertRaisesRegex(guard.CoverageError, "incomplete"):
            self.check(registry)
        for key, value in [("scope", "admitted opcodes"), ("schema_version", 1),
                           ("closure", [{"declaration": "VastitasKernel.Storage.Action", "theorem": "VastitasOracle.MidIR.a"}]),
                           ("closure", self.registry["closure"] + self.registry["closure"][:1])]:
            with self.subTest(key=key), self.assertRaises(guard.CoverageError):
                self.check({**self.registry, key: value})

    def test_phases_follow_the_lowering(self):
        cases = [
            ("finite.tag.v1", "lowering", {"rule": "resolve", "target": "nat_add.v1"}),
            ("finite.tag.v1", "lowering", {"rule": "resolve", "target": "finite.lookup.tag.v1"}),
            ("finite.tag.v1", "phases", ["optimization", "execution"]),
            ("storage.statement.v1", "phases", ["optimization", "execution"]),
            ("storage.shaped.v1", "phases", ["optimization", "execution"]),
            ("control.invoke.v1", "phases", ["optimization", "execution"]),
            ("nat_add.v1", "phases", ["execution"]),
        ]
        for tag, field, value in cases:
            registry = copy.deepcopy(self.registry)
            self.entry(registry, tag)[field] = value
            with self.subTest(tag=tag, field=field), self.assertRaises(guard.CoverageError):
                self.check(registry)

    def test_every_lowered_ledger_opcode_is_registered(self):
        for origin, opcode in [("VastitasKernel.Storage.Native.Instruction.allocate", "midir.storage.allocate"),
                               ("VastitasKernel.Indexed.Core.Term.natToInt", "midir.nat_to_int.v2")]:
            ledger = copy.deepcopy(self.ledger)
            next(r for r in ledger["coverage"] if r["origin"] == origin)["opcode"] = opcode
            with self.subTest(origin=origin), self.assertRaisesRegex(guard.CoverageError, "not registered"):
                self.check(ledger=ledger)
        registry = copy.deepcopy(self.registry)
        registry["entries"] = [e for e in registry["entries"] if e["tag"] != "int_neg.v1"]
        with self.assertRaisesRegex(guard.CoverageError, "not registered"):
            self.check(registry)
        # A registry row cites the closure theorem of its own declaration.
        ledger = copy.deepcopy(self.ledger)
        row = next(r for r in ledger["coverage"] if r["origin"] == "VastitasKernel.MidIR.Opcode.unit")
        self.assertEqual(row["disposition"], "registry")
        row["evidence"] = ["VastitasKernel.MidIR.Registry.callee_registered"]
        with self.assertRaisesRegex(guard.CoverageError, "closure theorem"):
            self.check(ledger=ledger)

    def test_runtime_symbols_must_be_declared_by_the_generated_runtime(self):
        for field, extra in [("runtime_symbols", "vastitas_nat_pow_v1"), ("storage_symbols", "vq_storage_free"),
                             ("runtime_symbols", "vq_storage_copy"), ("storage_symbols", "vastitas_int_add_v1")]:
            registry = copy.deepcopy(self.registry)
            registry[field].append(extra)
            with self.subTest(field=field), self.assertRaisesRegex(guard.CoverageError, "does not define"):
                self.check(registry)
            registry[field] = registry[field][:-1] + [registry[field][0]]
            with self.subTest(field=field, duplicate=True), self.assertRaises(guard.CoverageError):
                self.check(registry)

    def test_compiled_registry_must_equal_the_reviewed_copy(self):
        report = {"lowerings": [], "carried": [], "held": [], "excluded": [], "reachable": {}, "storage": [],
                  "registry": copy.deepcopy(self.registry["entries"]),
                  "closure": copy.deepcopy(self.registry["closure"]),
                  "runtime_symbols": list(self.registry["runtime_symbols"]),
                  "storage_symbols": list(self.registry["storage_symbols"])}
        guard.check_registry(self.registry, report)
        changes = [
            lambda r: r["registry"].pop(),
            lambda r: r["registry"].reverse(),
            lambda r: r["registry"][0]["evidence"].append("VastitasOracle.MidIR.extra"),
            lambda r: r["registry"][5].update(family="numerical"),
            lambda r: r["runtime_symbols"].pop(),
            lambda r: r["storage_symbols"].reverse(),
            lambda r: r.pop("lowerings"),
            lambda r: r["closure"].pop(),
            lambda r: r["closure"][0].update(theorem="VastitasKernel.MidIR.Registry.meaning_registered"),
        ]
        for index, change in enumerate(changes):
            forged = copy.deepcopy(report)
            change(forged)
            with self.subTest(change=index), self.assertRaises(guard.CoverageError):
                guard.check_registry(self.registry, forged)


if __name__ == "__main__":
    unittest.main()
