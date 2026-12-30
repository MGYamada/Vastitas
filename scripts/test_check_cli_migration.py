"""Release identity and narrow CLI compatibility exceptions."""

import unittest

import check_cli_migration as migration


class MigrationTests(unittest.TestCase):
    def test_help_changes_apply_only_to_the_migration_pair(self):
        help_line = b"Build the backend first: lake -d lean-kernel build vastitas-kernel"
        text = b"vastitas 0.1.0\n" + help_line
        self.assertEqual(migration.normalize(text, "0.1.0", "0.1.1"),
                         b"vastitas 0.1.1\nBuild from source: lake build")
        self.assertEqual(migration.normalize(text, "0.1.0", "0.1.2"),
                         b"vastitas 0.1.2\nBuild from source: lake build")
        self.assertEqual(migration.normalize(text, "0.1.0", "0.1.3"),
                         b"vastitas 0.1.3\nBuild from source: lake build")
        self.assertEqual(migration.normalize(text, "0.1.0", "0.1.4"),
                         b"vastitas 0.1.4\nBuild from source: lake build")
        self.assertEqual(migration.normalize(text, "0.1.0", "0.1.5"),
                         b"vastitas 0.1.5\nBuild from source: lake build")
        self.assertEqual(migration.normalize(text, "0.1.0", "0.1.6"),
                         b"vastitas 0.1.6\nBuild from source: lake build")
        self.assertEqual(migration.normalize(text, "0.1.0", "0.1.7"),
                         b"vastitas 0.1.7\nBuild from source: lake build")
        self.assertEqual(migration.normalize(text, "0.1.0", "0.1.8"),
                         b"vastitas 0.1.8\nBuild from source: lake build")
        self.assertEqual(migration.normalize(text, "0.1.0", "0.1.9"), b"vastitas 0.1.9\n" + help_line)
        diagnostic = b"path: vastitas 0.1.0\nvastitas 0.1.0 (wire protocol 9)\n"
        self.assertEqual(migration.normalize(diagnostic, "0.1.0", "0.1.1"), diagnostic)

    def test_synopsis_change_preserves_the_diagnostic_and_requires_both_exact_versions(self):
        diagnostic = b"E_USAGE: invalid command\n"
        before = diagnostic + b"vastitas 0.1.0" + migration.SYNOPSIS_0_1_0
        after = diagnostic + b"vastitas 0.1.1" + migration.SYNOPSIS_0_1_1
        usage = (migration.ROOT / "cli/Main.lean").read_bytes()
        self.assertIn(migration.SYNOPSIS_0_1_7, usage)
        self.assertIn(migration.DEPENDENCY_HELP, usage)
        self.assertEqual(migration.normalize(migration.MANIFEST_HELP, "0.1.0", "0.1.7"),
                         migration.DEPENDENCY_HELP)
        self.assertEqual(migration.normalize(migration.MANIFEST_HELP, "0.1.0", "0.1.6"),
                         migration.MANIFEST_HELP)
        self.assertIn(migration.NATIVE_HELP + migration.PREVIEW_HELP, usage)
        self.assertNotEqual(migration.SYNOPSIS_0_1_5, migration.SYNOPSIS_0_1_1)
        self.assertEqual(migration.normalize(before, "0.1.0", "0.1.1"), after)
        changed = before.replace(b"--lib", b"--different", 1)
        self.assertEqual(migration.normalize(changed, "0.1.0", "0.1.1"),
                         changed.replace(b"0.1.0", b"0.1.1"))
        self.assertEqual(migration.normalize(before, "0.1.0", "0.1.2"),
                         after.replace(b"vastitas 0.1.1", b"vastitas 0.1.2"))
        self.assertEqual(migration.normalize(before, "0.1.0", "0.1.3"),
                         after.replace(b"vastitas 0.1.1", b"vastitas 0.1.3"))
        self.assertEqual(migration.normalize(before, "0.1.0", "0.1.4"),
                         after.replace(b"vastitas 0.1.1", b"vastitas 0.1.4"))
        self.assertEqual(migration.normalize(before, "0.1.0", "0.1.5"),
                         diagnostic + b"vastitas 0.1.5" + migration.SYNOPSIS_0_1_5)
        self.assertEqual(migration.normalize(before, "0.1.0", "0.1.6"),
                         diagnostic + b"vastitas 0.1.6" + migration.SYNOPSIS_0_1_5)
        self.assertEqual(migration.normalize(before, "0.1.0", "0.1.7"),
                         diagnostic + b"vastitas 0.1.7" + migration.SYNOPSIS_0_1_7)
        self.assertEqual(migration.normalize(before, "0.1.0", "0.1.8"),
                         diagnostic + b"vastitas 0.1.8" + migration.SYNOPSIS_0_1_7)
        for version in ("0.1.5", "0.1.6", "0.1.7", "0.1.8"):
            self.assertEqual(migration.normalize(migration.PREVIEW_HELP, "0.1.0", version),
                             migration.NATIVE_HELP + migration.PREVIEW_HELP)
        self.assertEqual(migration.normalize(migration.PREVIEW_HELP, "0.1.0", "0.1.4"),
                         migration.PREVIEW_HELP)
        self.assertTrue(migration.normalize(before, "0.1.0", "0.1.9").endswith(migration.SYNOPSIS_0_1_0))
        self.assertTrue(migration.normalize(before, "0.1.1", "0.1.2").endswith(migration.SYNOPSIS_0_1_0))
        other = b"path: vastitas 0.1.1" + migration.SYNOPSIS_0_1_0
        self.assertEqual(migration.normalize(other, "0.1.0", "0.1.1"), other)

    def test_same_version_from_another_commit_is_insufficient(self):
        with self.assertRaisesRegex(ValueError, "release commit"):
            migration.compare(None, None, "0" * 40, "1" * 40)

    def test_workflow_checks_the_published_tag_before_building_it(self):
        workflow = (migration.ROOT / ".github/workflows/ci.yml").read_text()
        checkout = workflow.index(f"ref: refs/tags/v{migration.PREVIOUS_VERSION}\n")
        fetched = workflow.index("baseline=$(git -C previous rev-parse HEAD)", checkout)
        verify = workflow.index('test "$baseline" = "$(python3 scripts/check_cli_migration.py --baseline)"', fetched)
        build = workflow.index("(cd previous && lake", checkout)
        self.assertLess(verify, build)
