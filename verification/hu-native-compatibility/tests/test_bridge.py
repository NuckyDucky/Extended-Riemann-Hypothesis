import copy
import importlib.util
import json
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('hu_bridge', HERE / 'bridge.py')
bridge = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bridge)


def preflight():
    inputs = {'accepted': False, 'providerIssued': False,
        'archivedName': bridge.IFF_ARCHIVED, 'nativeName': bridge.IFF_NATIVE,
        'archivedTypeExpr': 'synthetic forall hypotheses, archived lhs iff shared rhs',
        'nativeTypeExpr': 'synthetic forall hypotheses, native lhs iff shared rhs',
        'archivedLevelParameters': ['u'], 'nativeLevelParameters': ['v'],
        'extraction': 'all original forall domains and binder order retained; final Iff RHS only'}
    rhs = dict(inputs, archivedRhsPropExpr='synthetic forall hypotheses, shared rhs',
               nativeRhsPropExpr='synthetic forall hypotheses, shared rhs',
               universeAlignment='positional native level parameters')
    result = {'accepted': False, 'providerIssued': False, 'bothClosedPropsKernelChecked': True,
              'newCompatibilityProofChecked': False, 'exactLevelParameterScopesKernelChecked': True,
              'ephemeralDefinitionsExported': False, 'comparison': dict(bridge.EXACT_MATCH)}
    return inputs, rhs, result


def audit():
    report = {'accepted': False, 'providerIssued': False, 'compatibilityAuditCompleted': True,
        'independentReplayPerformed': False, 'originalProviderGatesRun': False,
        'originalCandidateUnchanged': True, 'adapterModule': bridge.MODULE,
        'expectedStatementName': 'HeckeSevenEighths.heckeL_zeroFreeStatement', 'targets': bridge.TARGETS}
    theorems = []
    for name in bridge.TARGETS:
        wrapper = name in bridge.ORIGINALS
        constants = [bridge.ORIGINALS[name]] if wrapper else []
        if name == bridge.TARGETS[0]: constants.extend([bridge.IFF_ARCHIVED, bridge.IFF_NATIVE])
        theorems.append({'name': name, 'owner': bridge.MODULE, 'standardAxiomsOnly': True,
            'axioms': sorted(bridge.STANDARD) if wrapper else [], 'typeExpr': 'synthetic type',
            'proofExpr': 'synthetic proof', 'proofConstants': constants, 'nativeWrapper': wrapper,
            'exactNativeComparison': dict(bridge.EXACT_MATCH) if wrapper else None})
    return report, theorems


class Preflight(unittest.TestCase):
    def test_complete_actual_rhs_gate(self):
        bridge.validate_preflight(*preflight())

    def test_mismatch_is_not_permission_to_compile(self):
        i, r, x = preflight(); x['comparison'] = {'status': 'mismatch', 'comparisonCompleted': True, 'matches': False}
        with self.assertRaises(ValueError): bridge.validate_preflight(i, r, x)

    def test_kernel_error_is_not_completed_match(self):
        i, r, x = preflight(); x['comparison'] = {'status': 'kernel-comparison-error', 'comparisonCompleted': False, 'matches': None, 'error': 'synthetic'}
        with self.assertRaises(ValueError): bridge.validate_preflight(i, r, x)

    def test_closed_prop_checks_required(self):
        i, r, x = preflight(); x['bothClosedPropsKernelChecked'] = False
        with self.assertRaises(ValueError): bridge.validate_preflight(i, r, x)

    def test_declared_level_scope_required(self):
        i, r, x = preflight(); x['exactLevelParameterScopesKernelChecked'] = False
        with self.assertRaises(ValueError): bridge.validate_preflight(i, r, x)

    def test_original_hypothesis_input_cannot_change(self):
        i, r, x = preflight(); r['archivedTypeExpr'] = 'synthetic missing hypothesis'
        with self.assertRaises(ValueError): bridge.validate_preflight(i, r, x)

    def test_iff_name_and_universe_arity_fixed(self):
        for mutate in ('name', 'arity'):
            i, r, x = preflight()
            if mutate == 'name': i['archivedName'] = 'WrongIff'
            else: i['archivedLevelParameters'].append('extra')
            with self.subTest(mutate=mutate), self.assertRaises(ValueError): bridge.validate_preflight(i, r, x)

    def test_preflight_is_not_the_new_proof(self):
        i, r, x = preflight(); x['newCompatibilityProofChecked'] = True
        with self.assertRaises(ValueError): bridge.validate_preflight(i, r, x)


class ExactWrapper(unittest.TestCase):
    def test_five_exact_targets(self):
        bridge.validate_audit(*audit())

    def test_native_target_cannot_be_replaced(self):
        r, t = audit(); r['expectedStatementName'] = 'WeakerStatement'
        with self.assertRaises(ValueError): bridge.validate_audit(r, t)

    def test_source_proof_cannot_be_dropped(self):
        r, t = audit(); t[-1]['proofConstants'] = []
        with self.assertRaises(ValueError): bridge.validate_audit(r, t)

    def test_both_real_iff_theorems_required(self):
        r, t = audit(); t[0]['proofConstants'] = [bridge.IFF_NATIVE]
        with self.assertRaises(ValueError): bridge.validate_audit(r, t)

    def test_extra_axiom_and_native_mismatch_rejected(self):
        for failure in ('axiom', 'mismatch'):
            r, t = audit()
            if failure == 'axiom': t[-1]['axioms'].append('sorryAx')
            else: t[-1]['exactNativeComparison'] = {'status': 'mismatch', 'comparisonCompleted': True, 'matches': False}
            with self.subTest(failure=failure), self.assertRaises(ValueError): bridge.validate_audit(r, t)

    def test_provider_claim_rejected(self):
        r, t = audit(); r['providerIssued'] = True
        with self.assertRaises(ValueError): bridge.validate_audit(r, t)


class Replay(unittest.TestCase):
    def test_exact_module_fresh_replay(self):
        bridge.validate_replay({'exitCode': 0, 'timedOut': False}, 'KERNEL_REPLAY ' + bridge.MODULE + '\n')

    def test_compile_success_is_not_replay(self):
        with self.assertRaises(ValueError): bridge.validate_replay({'exitCode': 0, 'timedOut': False}, '')

    def test_timeout_wrong_module_or_duplicate_marker_rejected(self):
        marker = 'KERNEL_REPLAY ' + bridge.MODULE + '\n'
        for execution, log in [({'exitCode': 0, 'timedOut': True}, marker),
                               ({'exitCode': 0, 'timedOut': False}, 'KERNEL_REPLAY HuTransportedCandidate\n'),
                               ({'exitCode': 0, 'timedOut': False}, marker * 2)]:
            with self.subTest(log=log), self.assertRaises(ValueError): bridge.validate_replay(execution, log)

    def test_duplicate_receipt_keys_rejected(self):
        with self.assertRaises(ValueError): json.loads('{"providerIssued":false,"providerIssued":true}', object_pairs_hook=bridge.unique_object)


if __name__ == '__main__':
    unittest.main()
