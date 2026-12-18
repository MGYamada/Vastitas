"""Version agreement, release identity and narrow CLI compatibility exceptions."""

from pathlib import Path
import tempfile
import unittest

import check_cli_migration as migration


class MigrationTests(unittest.TestCase):
    def test_checkout_versions_agree(self):
        migration.current_version(migration.ROOT)

    def test_new_versions_come_from_cargo_and_must_match_lake(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Cargo.toml").write_text('[package]\nversion = "1.2.3"\n')
            lake = root / "lakefile.lean"
            lake.write_text('package vastitas where\n  version := v!"1.2.3"\n')
            self.assertEqual(migration.current_version(root), "1.2.3")
            for stale in ('  version := v!"1.2.4"\n', '', '-- version := v!"1.2.3"\n'):
                lake.write_text(stale)
                with self.assertRaisesRegex(ValueError, "disagree"):
                    migration.current_version(root)

    def test_help_changes_apply_only_to_the_migration_pair(self):
        help_line = b"Build the backend first: lake -d lean-kernel build vastitas-kernel"
        text = b"vastitas 0.1.0\n" + help_line
        self.assertEqual(migration.normalize(text, "0.1.0", "0.1.1"),
                         b"vastitas 0.1.1\nBuild from source: lake build")
        self.assertEqual(migration.normalize(text, "0.1.0", "0.1.2"), b"vastitas 0.1.2\n" + help_line)
        diagnostic = b"path: vastitas 0.1.0\nvastitas 0.1.0 (wire protocol 9)\n"
        self.assertEqual(migration.normalize(diagnostic, "0.1.0", "0.1.1"), diagnostic)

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
