"""Rejection tests for evidence/entry boundaries; no Lean execution or proof claim."""

import copy
from contextlib import contextmanager
from hashlib import sha256
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

CONTROL = Path(__file__).resolve().parents[1]
REPO = CONTROL.parents[1]
sys.path.insert(0, str(CONTROL))
import evidence as ev
import provider as pv


class OriginalEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bridge, cls.previous, cls.auth, cls.runner, cls.native = ev.load_controls(REPO)

    def test_actual_retained_original_replay_and_mismatches(self):
        result = ev.validate_carried_evidence(REPO, self.auth)
        self.assertFalse(result['originalZipBytesRedownloaded'])
        self.assertEqual(len(result['membersSha256']), 14)

    def test_exact_entry_source_transformations(self):
        ev.verify_entry_sources(REPO)
        self.assertEqual(ev.digest(REPO / 'verification/axiom-main-native/DedekindZetaZeroFree/Main.lean'), ev.MAIN_SOURCE_SHA256)

    def test_replay_cannot_be_relabelled_as_interface(self):
        result = ev.read(CONTROL / 'carried/replay/result.json')
        result['exactInterfaceCheckedByThisJob'] = True
        with self.assertRaises(ValueError):
            ev.validate_replay_result(result, 'KERNEL_REPLAY ' + ev.CANDIDATE + '\n', self.auth)

    def test_replay_candidate_substitution(self):
        result = ev.read(CONTROL / 'carried/replay/result.json')
        result['candidateSha256'] = '0' * 64
        with self.assertRaises(ValueError):
            ev.validate_replay_result(result, 'KERNEL_REPLAY ' + ev.CANDIDATE + '\n', self.auth)

    def test_replay_duplicate_marker_rejected(self):
        result = ev.read(CONTROL / 'carried/replay/result.json')
        with self.assertRaises(ValueError):
            ev.validate_replay_result(result, ('KERNEL_REPLAY ' + ev.CANDIDATE + '\n') * 2, self.auth)

    def test_old_mismatch_cannot_be_relabelled_match(self):
        result = ev.read(CONTROL / 'carried/interface/result.json')
        result['targets']['main']['comparison']['kernelExactComparison'] = ev.EXACT_MATCH
        with self.assertRaises(ValueError):
            ev.validate_mismatch_result(result, self.auth)

    def test_both_original_roots_required(self):
        result = ev.read(CONTROL / 'carried/interface/result.json')
        del result['targets']['main']
        with self.assertRaises(ValueError):
            ev.validate_mismatch_result(result, self.auth)

    def test_old_failure_cannot_issue_provider(self):
        result = ev.read(CONTROL / 'carried/interface/result.json')
        result['providerIssued'] = True
        with self.assertRaises(ValueError):
            ev.validate_mismatch_result(result, self.auth)

    def test_comparison_error_is_not_mismatch(self):
        result = ev.read(CONTROL / 'carried/interface/result.json')
        result['targets']['quantitative']['execution']['timedOut'] = True
        with self.assertRaises(ValueError):
            ev.validate_mismatch_result(result, self.auth)

    def test_exact_statement_weakening_rejected(self):
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder)
            import shutil
            shutil.copytree(CONTROL / 'entries', target / 'entries')
            source = target / 'entries' / Path(*ev.QUANTITATIVE.split('.')).with_suffix('.lean')
            source.write_text(source.read_text().replace('31 / 32', '1 / 2'))
            with patch.object(ev, 'HERE', target), self.assertRaises(ValueError):
                ev.verify_entry_sources(REPO)


class ArtifactBoundary(unittest.TestCase):
    def setUp(self):
        self.spec = ev.ARTIFACTS['bridge']
        s = self.spec
        self.artifact = {'id': s['id'], 'name': s['name'], 'size_in_bytes': s['bytes'],
                         'expired': False, 'digest': 'sha256:' + s['sha256'],
                         'workflow_run': {'id': s['run'], 'head_sha': s['commit'], 'head_branch': ev.BRANCH,
                                          'repository_id': ev.REPOSITORY_ID, 'head_repository_id': ev.REPOSITORY_ID}}
        self.run = {'id': s['run'], 'run_attempt': 1, 'head_sha': s['commit'], 'head_branch': ev.BRANCH,
                    'path': s['workflow'], 'event': 'push', 'status': 'completed', 'conclusion': s['runConclusion'],
                    'repository': {'id': ev.REPOSITORY_ID}, 'head_repository': {'id': ev.REPOSITORY_ID}}
        self.job = {'id': s['job'], 'run_id': s['run'], 'status': 'completed', 'conclusion': s['jobConclusion']}

    def check(self):
        ev.check_artifact_metadata(self.spec, self.artifact, self.run, self.job)

    def test_exact_recorded_provenance(self):
        self.check()

    def test_fork_origin_rejected(self):
        self.artifact['workflow_run']['head_repository_id'] = 7
        with self.assertRaises(ValueError): self.check()

    def test_different_source_commit_rejected(self):
        self.run['head_sha'] = '0' * 40
        with self.assertRaises(ValueError): self.check()

    def test_wrong_job_rejected(self):
        self.job['id'] += 1
        with self.assertRaises(ValueError): self.check()

    def test_failed_adapter_rejected(self):
        self.job['conclusion'] = 'failure'
        with self.assertRaises(ValueError): self.check()

    def test_expired_artifact_rejected(self):
        self.artifact['expired'] = True
        with self.assertRaises(ValueError): self.check()


class ProviderBoundary(unittest.TestCase):
    def setUp(self):
        # Small self-contained strings exercise hash/structure gates. They are
        # not Lean terms and are never used as real execution/proof evidence.
        self.type_expr = 'fixture-original-type'
        self.native_expr = 'fixture-native-statement'
        self.proofs = {key: 'fixture-' + key for key in ev.ROOT_PROOFS}
        self.report = {'schema': 'axiom-compatible-provider-audit-v1', 'auditCompleted': True,
                       'providerIssued': False, 'privateImportsRequested': True, 'allFiveFamilyPathsChecked': True,
                       'originalNativeDefinitionalComparisonsRepeated': False, 'families': list(ev.FAMILIES),
                       'targets': [x[0] for x in pv.TARGETS], 'expectedStatementName': ev.STATEMENT,
                       'importedModuleCount': 5}
        self.roots = {'originalMainName': ev.ARCHIVED['main'], 'originalQuantitativeName': ev.ARCHIVED['quantitative'],
                      'expectedStatementName': ev.STATEMENT, 'originalNativeDefinitionalComparisonsRepeated': False,
                      'originalMainTypeExpr': self.type_expr, 'originalQuantitativeTypeExpr': self.type_expr,
                      'expectedExpandedExpr': self.native_expr, **self.proofs}
        self.theorems = [{'name': name, 'owner': module, 'requiredDirectDependency': dependency,
                          'proofConstants': [dependency], 'exactNativeComparison': dict(ev.EXACT_MATCH),
                          'axioms': sorted(ev.STANDARD), 'typeExpr': 'fixture-target-type',
                          'proofExpr': 'fixture-' + name} for name, module, dependency in pv.TARGETS]
        self.imports = [{'module': name, 'olean': '/' + name + '.olean'} for name in ev.FAMILIES]
        self.bridge = [dict(r, nativeWrapper=True) for r in self.theorems[2:]]

    def check(self):
        with patch.object(ev, 'ROOT_TYPE_SHA256', ev.string_hash(self.type_expr)), \
             patch.object(ev, 'NATIVE_TYPE_SHA256', ev.string_hash(self.native_expr)), \
             patch.object(ev, 'ROOT_PROOFS', {k: ev.string_hash(v) for k, v in self.proofs.items()}):
            pv.validate_provider_audit(self.report, self.theorems, self.roots, self.imports, self.bridge)

    def test_complete_fixture(self): self.check()

    def test_missing_main_wrapper_rejected(self):
        del self.theorems[2]
        with self.assertRaises(ValueError): self.check()

    def test_entry_module_shadow_rejected(self):
        self.theorems[0]['owner'] = ev.CANDIDATE
        with self.assertRaises(ValueError): self.check()

    def test_entry_mismatch_rejected(self):
        self.theorems[0]['exactNativeComparison'] = dict(ev.EXACT_MISMATCH)
        with self.assertRaises(ValueError): self.check()

    def test_entry_extra_axiom_rejected(self):
        self.theorems[0]['axioms'].append('sorryAx')
        with self.assertRaises(ValueError): self.check()

    def test_lost_original_main_dependency_rejected(self):
        self.theorems[2]['proofConstants'] = [ev.ARCHIVED['quantitative']]
        with self.assertRaises(ValueError): self.check()

    def test_wrapper_proof_substitution_rejected(self):
        self.theorems[2]['proofExpr'] += '-changed'
        with self.assertRaises(ValueError): self.check()

    def test_original_proof_substitution_rejected(self):
        self.roots['originalQuantitativeProofExpr'] = 'changed'
        with self.assertRaises(ValueError): self.check()

    def test_old_comparisons_not_rerun(self):
        self.report['originalNativeDefinitionalComparisonsRepeated'] = True
        with self.assertRaises(ValueError): self.check()

    def test_missing_import_family_rejected(self):
        self.imports.pop()
        self.report['importedModuleCount'] = 4
        with self.assertRaises(ValueError): self.check()

    def test_duplicate_import_rejected(self):
        self.imports.append(self.imports[0])
        self.report['importedModuleCount'] = 6
        with self.assertRaises(ValueError): self.check()


class ObjectBoundary(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        for module in ev.FAMILIES:
            path = (self.root / Path(*module.split('.'))).with_suffix('.olean')
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text('fixture-object-' + module)

    def tearDown(self): self.temporary.cleanup()

    def test_five_families_and_sidecars_inventoried(self):
        part = self.root / (ev.CANDIDATE + '.olean.private')
        part.write_text('fixture-private-sidecar')
        manifest = ev.family_manifest(self.root)
        self.assertEqual(set(manifest), set(ev.FAMILIES))
        self.assertIn(part.name, manifest[ev.CANDIDATE])

    def test_missing_candidate_rejected(self):
        (self.root / (ev.CANDIDATE + '.olean')).unlink()
        with self.assertRaises(ValueError): ev.family_manifest(self.root)

    def test_unexplained_object_rejected(self):
        (self.root / 'Unexplained.olean').write_text('fixture')
        with self.assertRaises(ValueError): ev.family_manifest(self.root)

    def test_unexpected_sidecar_rejected(self):
        (self.root / (ev.CANDIDATE + '.olean.extra')).write_text('fixture')
        with self.assertRaises(ValueError): ev.family_manifest(self.root)

    def test_dependency_cache_metadata_is_recorded_separately(self):
        for suffix in ('.hash', '.private', '.private.hash', '.server', '.server.hash'):
            (self.root / (ev.CANDIDATE + '.olean' + suffix)).write_text('fixture-' + suffix)
        inventory = ev.dependency_object_family(self.root, ev.CANDIDATE)
        self.assertEqual(len(inventory['objectsSha256']), 3)
        self.assertEqual(len(inventory['cacheMetadataSha256']), 3)

    def test_cache_metadata_still_rejected_in_provider_family(self):
        (self.root / (ev.CANDIDATE + '.olean.hash')).write_text('fixture-cache-hash')
        with self.assertRaises(ValueError): ev.family_manifest(self.root)

    def test_unknown_dependency_metadata_rejected(self):
        (self.root / (ev.CANDIDATE + '.olean.hash.extra')).write_text('fixture-cache-hash')
        with self.assertRaises(ValueError): ev.dependency_object_family(self.root, ev.CANDIDATE)

    def test_symlinked_object_rejected(self):
        part = self.root / (ev.CANDIDATE + '.olean')
        part.unlink()
        part.symlink_to(self.root / (ev.CHALLENGE + '.olean'))
        with self.assertRaises(ValueError): ev.family_manifest(self.root)

    def test_duplicate_json_rejected(self):
        with self.assertRaises(ValueError):
            json.loads('{"accepted":false,"accepted":true}', object_pairs_hook=ev.unique_object)


if __name__ == '__main__':
    unittest.main()
