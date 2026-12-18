"""Semantic mutations of the compact LLVM record. Never execute archived code."""
import json
import os
from pathlib import Path
import unittest

from verify import backend, check_llvm_builds


@unittest.skipUnless(os.environ.get('VASTITAS_LLVM_WORKSPACE_RECORD'), 'LLVM observation not supplied')
class WorkspaceReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.reader = backend.Reader(Path(os.environ['VASTITAS_LLVM_WORKSPACE_RECORD']))
        cls.record = cls.reader.json('record.json')
        cls.raw = cls.reader.read('commands.json')
        cls.cases = [case['case'] for case in cls.reader.json('cases.json')]

    def check(self, commands):
        self.assertEqual(self.record['schema'], 5)
        check_llvm_builds(self.reader, self.record, commands, self.cases,
                          'packing' in self.record, self.record['wire_epoch'])

    def test_complete_build(self):
        self.check(json.loads(self.raw))

    def test_substituted_wire_action_or_backend(self):
        for phase, mutation, error in (
                ('independent_lean_check', lambda c: c.update(stdin={}), 'actual kernel input'),
                ('independent_llvm_build', lambda c: c['command'].__setitem__(1, 'emit'), 'independent LLVM'),
                ('generated_native_compile', lambda c: c.update(command=['cc']), 'paired source link'),
                ('canonical_execution_validation', lambda c: c.update(stdout='unexpected'), 'unexpected result')):
            commands = json.loads(self.raw)
            mutation(next(c for c in commands if c['phase'] == phase))
            with self.subTest(phase=phase), self.assertRaisesRegex(ValueError, error):
                self.check(commands)

    def test_missing_or_duplicate_llvm_derivation(self):
        commands = json.loads(self.raw)
        replay = next(c for c in commands if c['phase'] == 'independent_llvm_build')
        with self.assertRaisesRegex(ValueError, 'duplicate LLVM'):
            self.check(commands + [replay])
        commands.remove(replay)
        with self.assertRaisesRegex(ValueError, 'missing LLVM'):
            self.check(commands)
