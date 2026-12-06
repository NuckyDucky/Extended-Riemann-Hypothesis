"""Regressions for the observed module/non-module import failure; no Lean execution."""

from contextlib import contextmanager
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch


CONTROL = Path(__file__).resolve().parents[1]
REPO = CONTROL.parents[1]
sys.path.insert(0, str(CONTROL))
import evidence as ev


def entry_path(module):
    return Path(*module.split('.')).with_suffix('.lean')


class LegacyEntrySources(unittest.TestCase):
    def original(self, quantitative):
        module = ev.QUANTITATIVE if quantitative else ev.MAIN
        return (REPO / 'verification/axiom-main-native' / entry_path(module)).read_text(
            encoding='utf-8')

    @contextmanager
    def copied_entries(self):
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder)
            shutil.copytree(CONTROL / 'entries', target / 'entries')
            with patch.object(ev, 'HERE', target):
                yield target / 'entries'

    def test_ordinary_imports_preserve_complete_theorem_bodies(self):
        headers = {
            False: 'import ' + ev.QUANTITATIVE + '\n\n',
            True: 'import AxiomDedekindStableChallenge\n'
                  'import AxiomDifferentiabilityCompatibility\n\n',
        }
        for quantitative in (False, True):
            with self.subTest(quantitative=quantitative):
                original = self.original(quantitative)
                body = original.split('@[expose] public section\n\n', 1)[1]
                if quantitative:
                    body = body.replace(ev.ARCHIVED['quantitative'] + ' K',
                                        ev.ADAPTER + '.nativeQuantitative K')
                self.assertEqual(
                    ev.expected_legacy_entry(original, quantitative=quantitative),
                    headers[quantitative] + body)

    def test_actual_adapted_entries_match_protected_sources(self):
        ev.verify_entry_sources(REPO)
        for quantitative, module in ((False, ev.MAIN), (True, ev.QUANTITATIVE)):
            with self.subTest(module=module):
                actual = (CONTROL / 'entries' / entry_path(module)).read_text(encoding='utf-8')
                self.assertEqual(actual, ev.expected_legacy_entry(
                    self.original(quantitative), quantitative=quantitative))

    def test_original_header_anchors_cannot_be_missing_or_duplicated(self):
        for quantitative in (False, True):
            original = self.original(quantitative)
            section = '@[expose] public section\n\n'
            cases = {
                'missing_module': original.removeprefix('module\n\n'),
                'duplicate_module': 'module\n\n' + original,
                'missing_public_import': original.replace('public import ', 'import ', 1),
                'duplicate_public_import': original.replace(
                    'public import ', 'public import UnexpectedHeader\npublic import ', 1),
                'missing_section': original.replace(section, '', 1),
                'duplicate_section': original.replace(section, section + section, 1),
            }
            for label, changed in cases.items():
                with self.subTest(quantitative=quantitative, mutation=label):
                    with self.assertRaises(ValueError):
                        ev.expected_legacy_entry(changed, quantitative=quantitative)

    def test_quantitative_transport_anchors_are_exact(self):
        original = self.original(True)
        old_import = 'import AxiomDedekindTransportedProof'
        old_proof = ev.ARCHIVED['quantitative'] + ' K'
        for anchor in (old_import, old_proof):
            self.assertEqual(original.count(anchor), 1)
            for replacement in ('UnexpectedAnchor', anchor + '\n' + anchor):
                with self.subTest(anchor=anchor, duplicated=replacement != 'UnexpectedAnchor'):
                    with self.assertRaises(ValueError):
                        ev.expected_legacy_entry(
                            original.replace(anchor, replacement, 1), quantitative=True)

    def test_reintroducing_module_mode_is_rejected_for_either_entry(self):
        for module in (ev.QUANTITATIVE, ev.MAIN):
            with self.subTest(module=module), self.copied_entries() as entries:
                source = entries / entry_path(module)
                source.write_text('module\n\n' + source.read_text(encoding='utf-8'),
                                  encoding='utf-8')
                with self.assertRaises(ValueError):
                    ev.verify_entry_sources(REPO)

    def test_main_theorem_and_proof_changes_are_rejected(self):
        changes = (
            ('31 / 32', '1 / 2'),
            ('exact ' + ev.INNER + ' K', 'exact ' + ev.ADAPTER + '.nativeMain K'),
        )
        for old, new in changes:
            with self.subTest(anchor=old), self.copied_entries() as entries:
                source = entries / entry_path(ev.MAIN)
                contents = source.read_text(encoding='utf-8')
                self.assertEqual(contents.count(old), 1)
                source.write_text(contents.replace(old, new, 1), encoding='utf-8')
                with self.assertRaises(ValueError):
                    ev.verify_entry_sources(REPO)


if __name__ == '__main__':
    unittest.main()
