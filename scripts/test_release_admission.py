"""Release reporting must not promote planned or unrelated evidence."""
import copy
import json
from pathlib import Path
import tempfile
import tomllib
from types import SimpleNamespace
import unittest

import check_release_admission as admission

LEDGER = (admission.ROOT / admission.COVERAGE_LEDGER).read_text()


def link(owner):
    return f'Deferred under [#{owner}](https://github.com/MGYamada/Vastitas/issues/{owner}).'


def ledger_with(publications):
    ledger = json.loads(LEDGER)
    ledger['publications'] = publications
    return json.dumps(ledger, indent=2)


class AdmissionTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        (self.root / 'docs/language').mkdir(parents=True)
        (self.root / 'docs/language/types.md').write_text('# Types\n\n## Public type names\n')
        self.claims = {}
        self.data = dict(schema=1, release='0.1.0', wire=10, baseline='a' * 40, deferral=dict(admission.DEFERRAL),
            issue=[dict(number=n, title='Work', state='open', depends=[], remaining='Evidence pending.')
                   for n in sorted(admission.ISSUES)], row=[])
        for name in admission.ROWS:
            cells = {}
            for dimension in admission.DIMENSIONS:
                excluded = (name == 'type-names') != (dimension == 'vocabulary')
                required = list(admission.obligations(name, dimension))
                self.claims.update({ref: (None, None, SimpleNamespace(status='planned', issue=None)) for ref in required})
                cells[dimension] = dict(state='not-claimed' if excluded else 'planned', claims=required,
                                        note='Evidence pending.', document='')
            self.data['row'].append(dict(id=name, title='Required feature',
                issues=sorted(admission.ISSUES), requirement='Full finite profile.', dimension=cells))

    def write_ledger(self, text=None):
        ledger = self.root / admission.COVERAGE_LEDGER
        ledger.parent.mkdir(parents=True, exist_ok=True)
        ledger.write_text(LEDGER if text is None else text)

    def errors(self, data=None, claims=None):
        errors = []
        admission.validate(self.data if data is None else data,
                           self.claims if claims is None else {**self.claims, **claims}, self.root, errors)
        return errors

    def test_valid_plan_remains_incomplete(self):
        self.assertEqual(self.errors(), [])
        report = admission.rollup(self.data)
        self.assertFalse(report['complete'])
        self.assertIn('functions.llvm', report['missing'])
        self.assertIn('issue:417', report['missing'])
        self.assertNotIn('type-names.native', report['missing'])

    def test_no_missing_duplicate_or_unknown_gate(self):
        for key in ('issue', 'row'):
            for kind in ('missing', 'duplicate', 'extra'):
                data = copy.deepcopy(self.data)
                if kind == 'missing':
                    data[key].pop()
                elif kind == 'duplicate':
                    data[key][-1] = copy.deepcopy(data[key][0])
                else:
                    data[key].append({'unknown': True})
                with self.subTest(key=key, kind=kind):
                    self.assertTrue(self.errors(data))

    def test_cannot_omit_required_layer_or_exclude_native(self):
        cell = self.data['row'][0]['dimension']
        cell.pop('llvm')
        self.assertTrue(self.errors())
        cell['llvm'] = dict(state='not-claimed', claims=[], note='Skip.', document='')
        self.assertTrue(any('cannot be excluded' in e for e in self.errors()))

    def test_planned_claim_and_test_do_not_prove_official_soundness(self):
        cell = self.data['row'][0]['dimension']['official']
        cell.update(state='complete')
        proved = {ref: (None, None, SimpleNamespace(status='proved-oracle')) for ref in cell['claims']}
        for ref in cell['claims']:
            for status in ('planned', 'tested', 'assumed', 'not-claimed', 'proved-bridge'):
                claims = {**proved, ref: (None, None, SimpleNamespace(status=status))}
                with self.subTest(ref=ref, status=status):
                    self.assertTrue(self.errors(claims=claims))
        self.assertEqual(self.errors(claims=proved), [])
        self.assertFalse(admission.rollup(self.data)['complete'])

    def test_refinement_obligations_require_their_proofs_at_every_layer(self):
        proofs = {
            'compiler-ir.storage@static-effects', 'compiler-ir.storage@gemm-abi', 'compiler-ir.storage@diagonal-abi',
            'compiler-ir.storage@physical-opcodes', 'compiler-ir.storage@erased-unit',
            'compiler-ir.coverage@conversion-lowering', 'compiler-ir.coverage@pair-lowering',
            'compiler-ir.coverage@unary-lowering', 'compiler-ir.coverage@branch-lowering',
            'compiler-ir.coverage@binary-lowering', 'compiler-ir.edition@indexed-value-source',
            'compiler-ir.check-build@executable-readback',
        }
        for row in self.data['row']:
            for dimension, cell in row['dimension'].items():
                for ref in proofs.intersection(cell['claims']):
                    with self.subTest(row=row['id'], dimension=dimension, claim=ref):
                        cell['state'] = 'complete'
                        claims = {r: (None, None, SimpleNamespace(status=admission.required_status(dimension, r)))
                                  for r in cell['claims']}
                        self.assertEqual(self.errors(claims=claims), [])
                        claims[ref][2].status = 'tested'
                        self.assertTrue(any(ref in e for e in self.errors(claims=claims)))
                        cell['state'] = 'partial'

    def test_complete_native_needs_tested_evidence_and_known_refs(self):
        cell = self.data['row'][0]['dimension']['native']
        cell.update(state='complete')
        ref = cell['claims'][0]
        self.assertTrue(self.errors())
        claims = {ref: (None, None, SimpleNamespace(status='planned'))}
        self.assertTrue(self.errors(claims=claims))
        claims[ref][2].status = 'tested'
        self.assertEqual(self.errors(claims=claims), [])

    def test_complete_fast_needs_a_ledger_that_covers_the_row(self):
        names = [row['id'] for row in self.data['row']]
        row = self.data['row'][names.index('edition-verification')]
        cell = row['dimension']['fast']
        cell.update(state='complete')
        claims = {ref: (None, None, SimpleNamespace(status='tested')) for ref in cell['claims']}
        self.assertTrue(any('Fast coverage ledger' in e for e in self.errors(claims=claims)))
        every = dict(admission.PREVIEW_CERTIFICATES)
        policy = json.loads(LEDGER)['policy_sha256']
        for label, text, accepted in (
            ('shipped', LEDGER, True),
            ('version 2', LEDGER.replace('"version": 1', '"version": 2', 1), False),
            ('duplicate', LEDGER.replace('"version": 1,', '"version": 1,\n  "version": 1,', 1), False),
            ('stale policy', LEDGER.replace(policy, '0' * 64, 1), False),
            ('null certificates', ledger_with(dict.fromkeys(every)), False),
            ('missing kind', ledger_with({k: v for k, v in every.items() if k != 'library'}), False),
            ('another certificate', ledger_with({**every, 'library': 'VastitasOracle.StageValidation'}),
             False),
        ):
            with self.subTest(label=label):
                self.write_ledger(text)
                errors = self.errors(claims=claims)
                self.assertEqual(errors == [], accepted, errors)
        self.write_ledger(ledger_with({'program': 'VastitasOracle.FlowCertificate'}))
        resources = self.data['row'][names.index('resources')]['dimension']['fast']
        cell.update(state='partial')
        resources.update(state='complete')
        claims = {ref: (None, None, SimpleNamespace(status='tested')) for ref in resources['claims']}
        self.assertEqual(self.errors(claims=claims), [])

    def test_every_row_names_its_fast_kinds(self):
        self.assertEqual(set(admission.ROW_KINDS), set(admission.ROWS))
        self.assertEqual(set(admission.ROW_KINDS['edition-verification']), set(admission.PREVIEW_KINDS))
        self.assertIn('program', admission.ROW_KINDS['scalar-indexed'])
        for name, kinds in admission.ROW_KINDS.items():
            self.assertLessEqual(set(kinds), set(admission.PREVIEW_KINDS), name)
            self.assertEqual(bool(kinds), name != 'type-names', name)
        self.assertEqual(json.loads(LEDGER)['publications'], admission.PREVIEW_CERTIFICATES)

    def test_complete_parent_cannot_hide_open_dependency_or_cycle(self):
        a, b = self.data['issue'][:2]
        a.update(state='complete', depends=[b['number']])
        self.assertTrue(any('prerequisite' in e for e in self.errors()))
        a['state'] = 'open'
        b['depends'] = [a['number']]
        self.assertTrue(any('cyclic' in e for e in self.errors()))

    def test_naming_contract_cannot_claim_a_native_implementation(self):
        cells = self.data['row'][-1]['dimension']
        cells['vocabulary'].update(state='complete', document=admission.NAMING_DOCUMENT)
        self.assertEqual(self.errors(), [])
        cells['native']['state'] = 'partial'
        self.assertTrue(any('no executable claim' in e for e in self.errors()))

    def test_vocabulary_document_cannot_escape_repository_or_be_missing(self):
        cell = self.data['row'][-1]['dimension']['vocabulary']
        cell['state'] = 'complete'
        for path in ('/tmp/outside.md#names', '../types.md#names', 'docs/missing.md#names', 'docs/types.md'):
            cell['document'] = path
            with self.subTest(path=path):
                self.assertTrue(self.errors())

    def test_unrelated_test_and_oracle_claim_cannot_complete_release(self):
        claims = {'unrelated@test': (None, None, SimpleNamespace(status='tested')),
                  'unrelated@proof': (None, None, SimpleNamespace(status='proved-oracle'))}
        for issue in self.data['issue']:
            issue['state'] = 'complete'
        for row in self.data['row']:
            for dimension, cell in row['dimension'].items():
                if cell['state'] == 'not-claimed':
                    continue
                cell['state'] = 'complete'
                if dimension == 'vocabulary':
                    cell['document'] = admission.NAMING_DOCUMENT
                else:
                    cell['claims'] = ['unrelated@proof' if dimension == 'official' else 'unrelated@test']
        errors = self.errors(claims=claims)
        self.assertTrue(any('missing mandatory' in error for error in errors))
        self.assertTrue(any('unrelated evidence' in error for error in errors))

    def test_complete_requires_all_reviewed_obligations_and_issues(self):
        for issue in self.data['issue']:
            issue['state'] = 'complete'
        for row in self.data['row']:
            for dimension, cell in row['dimension'].items():
                if cell['state'] == 'not-claimed':
                    continue
                cell['state'] = 'complete'
                if dimension == 'vocabulary':
                    cell['document'] = admission.NAMING_DOCUMENT
                for ref in cell['claims']:
                    self.claims[ref][2].status = admission.required_status(dimension, ref)
        self.assertTrue(any('Fast coverage ledger' in e for e in self.errors()))
        self.write_ledger()
        self.assertEqual(self.errors(), [])
        self.assertTrue(admission.rollup(self.data)['complete'])

    def test_required_claim_cannot_be_removed_or_replaced_during_partial_progress(self):
        cell = self.data['row'][-2]['dimension']['source']
        cell['state'] = 'partial'
        cell['claims'] = ['compiler-ir.edition@manifest']
        self.assertTrue(any('missing mandatory' in error for error in self.errors()))

    def test_numerical_native_requires_scalar_execution_alongside_matrix_tests(self):
        row = next(row for row in self.data['row'] if row['id'] == 'numerical')
        native = row['dimension']['native']
        ref = 'compiler-ir.native-fast@scalar-run'
        native['claims'].remove(ref)
        self.assertTrue(any('missing mandatory' in error and ref in error for error in self.errors()))

    def test_source_replays_require_oracle_proofs_in_complete_core_rows(self):
        for name, obligations in (
            ('functions', ('compiler-ir.families@singleton-source', 'compiler-ir.edition@namespace-source')),
            ('edition-verification', ('compiler-ir.edition@finite-declaration-source', 'compiler-ir.edition@resource-cell-source',
                                      'compiler-ir.families@singleton-source', 'compiler-ir.edition@namespace-source')),
        ):
            cell = next(row for row in self.data['row'] if row['id'] == name)['dimension']['core']
            cell['state'] = 'complete'
            for ref in cell['claims']:
                self.claims[ref][2].status = admission.required_status('core', ref)
            for ref in obligations:
                with self.subTest(row=name, claim=ref):
                    self.assertIn(ref, cell['claims'])
                    self.claims[ref][2].status = 'tested'
                    self.assertTrue(any(ref in error and 'proved-oracle' in error for error in self.errors()))
                    self.claims[ref][2].status = 'proved-oracle'
            self.assertEqual(self.errors(), [])

    def test_every_required_claim_must_have_the_required_status(self):
        cell = self.data['row'][-2]['dimension']['source']
        cell['state'] = 'complete'
        for ref in admission.obligations('edition-verification', 'source'):
            self.assertTrue(any('every mandatory obligation' in error for error in self.errors()))
            self.claims[ref][2].status = 'tested'
        self.assertEqual(self.errors(), [])

    def test_additional_same_property_evidence_can_explain_partial_progress(self):
        cell = self.data['row'][0]['dimension']['llvm']
        cell.update(state='partial', claims=cell['claims'] + ['compiler-ir.llvm-bytes@parser-test'])
        extra = {'compiler-ir.llvm-bytes@parser-test': (None, None, SimpleNamespace(status='tested'))}
        self.assertEqual(self.errors(claims=extra), [])
        cell['state'] = 'complete'
        self.assertTrue(self.errors(claims=extra))
        for ref in admission.obligations('functions', 'llvm'):
            self.claims[ref][2].status = 'proved-oracle'
        self.assertEqual(self.errors(claims=extra), [])

    def test_byte_replays_cannot_discharge_byte_correspondence(self):
        cell = self.data['row'][1]['dimension']['llvm']
        cell['state'] = 'complete'
        theorem = 'compiler-ir.llvm-bytes@bytes'
        regression = 'compiler-ir.llvm-bytes@switch-regression'
        for ref in admission.obligations('category', 'llvm'):
            self.claims[ref][2].status = admission.required_status('llvm', ref)
        for unproved in ('tested', 'assumed', 'proved-bridge', 'planned'):
            self.claims[theorem][2].status = unproved
            self.assertTrue(self.errors(), unproved)
        self.claims[theorem][2].status = 'proved-oracle'
        self.assertEqual(self.errors(), [])
        self.claims[regression][2].status = 'proved-oracle'
        self.assertTrue(self.errors())

    def test_tensor_meaning_needs_the_bridge_proof(self):
        cell = next(row for row in self.data['row'] if row['id'] == 'tensor')['dimension']['core']
        cell['state'] = 'complete'
        for ref in admission.obligations('tensor', 'core'):
            self.claims[ref][2].status = admission.required_status('core', ref)
        self.assertEqual(self.errors(), [])
        for meaning in ('compiler-ir.tensor@semantics', 'compiler-ir.tensor@affine-scheme'):
            for weaker in ('tested', 'proved-oracle', 'assumed', 'planned'):
                self.claims[meaning][2].status = weaker
                self.assertTrue(any(meaning in e and 'proved-bridge' in e for e in self.errors()), weaker)
            self.claims[meaning][2].status = 'proved-bridge'

    def test_names_cannot_be_completed_by_an_arbitrary_document(self):
        (self.root / 'docs/other.md').write_text('# Public type names\n')
        self.data['row'][-1]['dimension']['vocabulary'].update(
            state='complete', document='docs/other.md#public-type-names')
        self.assertTrue(any('reviewed normative document' in error for error in self.errors()))

    def test_current_ledger_keeps_every_reviewed_requirement(self):
        data = tomllib.loads((admission.ROOT / admission.SOURCE).read_text())
        for row in data['row']:
            for dimension, cell in row['dimension'].items():
                self.assertEqual(set(admission.obligations(row['id'], dimension)), set(cell['claims']))

    def defer_cell(self, owner):
        cell = self.data['row'][0]['dimension']['source']
        cell.update(state='deferred', note=link(owner))
        for ref in cell['claims']:
            self.claims[ref][2].issue = owner
        return cell

    def test_deferred_cell_must_link_a_deferred_issue(self):
        issue = self.data['issue'][0]
        cell = self.defer_cell(issue['number'])
        self.assertTrue(any('link a deferred issue' in e for e in self.errors()))
        issue['state'] = 'deferred'
        self.assertEqual(self.errors(), [])
        cell['note'] = f'Deferred under #{issue["number"]}.'
        self.assertTrue(any('link a deferred issue' in e for e in self.errors()))

    def test_deferral_cannot_hide_an_obligation_of_an_open_issue(self):
        first, second = self.data['issue'][:2]
        first['state'] = 'deferred'
        cell = self.defer_cell(first['number'])
        self.claims[cell['claims'][0]][2].issue = second['number']
        self.assertTrue(any('which is not deferred' in e for e in self.errors()))
        second['state'] = 'deferred'
        self.assertTrue(any(f'must link #{second["number"]}' in e for e in self.errors()))
        cell['note'] += ' ' + link(second['number'])
        self.assertEqual(self.errors(), [])

    def test_deferral_cannot_hide_an_unowned_or_outside_obligation(self):
        self.data['issue'][0]['state'] = 'deferred'
        cell = self.defer_cell(self.data['issue'][0]['number'])
        self.assertEqual(self.errors(), [])
        # An obligation without an owner, or owned by an issue outside this
        # index, is not traced to the deferral.
        for owner, message in ((None, 'names no owning issue'), (264, 'which is not deferred')):
            self.claims[cell['claims'][0]][2].issue = owner
            with self.subTest(owner=owner):
                self.assertTrue(any(message in e for e in self.errors()))
        # A met obligation needs no owner.
        self.claims[cell['claims'][0]][2].status = admission.required_status('source', cell['claims'][0])
        self.assertEqual(self.errors(), [])

    def test_deferral_keeps_every_mandatory_obligation(self):
        self.data['issue'][0]['state'] = 'deferred'
        cell = self.defer_cell(self.data['issue'][0]['number'])
        cell['claims'] = cell['claims'][1:]
        self.assertTrue(any('missing mandatory' in e for e in self.errors()))

    def test_deferral_cannot_remove_a_naming_exclusion_or_an_executable_layer(self):
        self.data['issue'][0]['state'] = 'deferred'
        link = self.defer_cell(self.data['issue'][0]['number'])['note']
        self.data['row'][-1]['dimension']['native'].update(state='deferred', note=link)
        self.assertTrue(any('no executable claim' in e for e in self.errors()))

    def test_complete_issue_cannot_depend_on_a_deferred_issue(self):
        a, b = self.data['issue'][:2]
        a.update(state='complete', depends=[b['number']])
        b['state'] = 'deferred'
        self.assertTrue(any('is not complete' in e for e in self.errors()))

    def test_deferral_must_name_the_next_release_and_tracker(self):
        for deferral in (None, {}, dict(release='0.1.0', tracker=1095), dict(release='0.2.0', tracker=1),
                         dict(release='0.2.0', tracker=1095, extra=True), 'later'):
            data = copy.deepcopy(self.data)
            if deferral is None:
                data.pop('deferral')
            else:
                data['deferral'] = deferral
            with self.subTest(deferral=deferral):
                self.assertTrue(self.errors(data))

    def test_only_explicit_deferrals_pass_the_release_gate(self):
        for issue in self.data['issue']:
            issue['state'] = 'deferred'
        owner = self.data['issue'][0]['number']
        note = link(owner)
        for _, _, claim in self.claims.values():
            claim.issue = owner
        for row in self.data['row']:
            for cell in row['dimension'].values():
                if cell['state'] == 'planned':
                    cell.update(state='deferred', note=note)
        self.assertEqual(self.errors(), [])
        report = admission.rollup(self.data)
        self.assertTrue(report['complete'])
        self.assertEqual(report['missing'], [])
        self.assertIn('issue:417', report['deferred']['entries'])
        self.assertIn('functions.llvm', report['deferred']['entries'])
        self.assertEqual(report['deferred']['release'], '0.2.0')
        self.data['row'][0]['dimension']['llvm']['state'] = 'partial'
        self.assertEqual(admission.rollup(self.data)['missing'], ['functions.llvm'])

    def test_wrong_epoch_and_boolean_schema_are_rejected(self):
        for field, value in (('wire', 9), ('wire', 11), ('schema', True), ('baseline', 'short')):
            data = copy.deepcopy(self.data)
            data[field] = value
            with self.subTest(field=field):
                self.assertTrue(self.errors(data))


if __name__ == '__main__':
    unittest.main()
