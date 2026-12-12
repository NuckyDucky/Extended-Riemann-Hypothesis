"""Scope and acceptance guards for the exact existing-source continuation."""

from pathlib import Path
import json
import re
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest

CONTROL = Path(__file__).resolve().parents[1]
REPO = CONTROL.parents[1]
sys.path.insert(0, str(CONTROL))
import resume


class ExactExistingScope(unittest.TestCase):
    def setUp(self):
        names = [*resume.ROOTS, *(f"Module{i}" for i in range(943))]
        self.plan = dict.fromkeys(names)

    def test_original_attempt_is_preserved(self):
        self.assertEqual(resume.digest(REPO / resume.ATTEMPT_PATH), resume.ATTEMPT_SHA256)

    def test_fewer_than_all_original_dependencies_is_rejected(self):
        self.plan.pop('Module0')
        with self.assertRaises(ValueError):
            resume.validate_plan(self.plan)

    def test_expanded_source_scope_rejected(self):
        self.plan["UnrequestedModule"] = None
        with self.assertRaises(ValueError):
            resume.validate_plan(self.plan)

    def test_old_checkpoint_input_option_is_rejected(self):
        process = subprocess.run([sys.executable, str(CONTROL / 'resume.py'),
                                  '--changes', str(REPO), '--helpers', str(REPO),
                                  '--checkpoint', '/old/compiled/checkpoint.zip'],
                                 capture_output=True, text=True)
        self.assertEqual(process.returncode, 2)
        self.assertIn('unrecognized arguments: --checkpoint', process.stderr)

    def test_substituted_source_plan_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'changed.lean'
            source.write_text('theorem changed : True := trivial\n')
            with self.assertRaisesRegex(ValueError, 'authenticated original'):
                resume.verify_plan_sources({'GaussianPrimeOnlyWindow': {'source': source}})

    def test_config_change_rejected_before_runtime(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'lean-toolchain').write_text('leanprover/lean4:v4.36.0\n')
            with self.assertRaisesRegex(ValueError, 'configuration changed'):
                resume.verify_configuration(root)

    def test_original_target_source_edit_rejected_before_helpers(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / resume.ATTEMPT_PATH
            source.parent.mkdir(parents=True)
            shutil.copyfile(REPO / resume.ATTEMPT_PATH, source)
            source.write_text(source.read_text().replace('first\n  | exact?', 'first\n  | sorry\n  | exact?'))
            with self.assertRaisesRegex(ValueError, 'one-file attempt changed'):
                resume.verify_sources(root, root)


class FullSourceAcceptance(unittest.TestCase):
    def setUp(self):
        self.serial = SimpleNamespace(
            REPORT=re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"),
            ALLOWED_AXIOMS={"propext", "Classical.choice", "Quot.sound"},
        )
        self.lines = [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                      for name in resume.TARGETS]

    def test_all_exact_targets_required(self):
        reports = resume.checked_axiom_reports("\n".join(self.lines), self.serial)
        self.assertEqual(set(reports), set(resume.TARGETS))
        with self.assertRaises(ValueError):
            resume.checked_axiom_reports("\n".join(self.lines[:-1]), self.serial)

    def test_sorry_or_additional_axiom_rejected(self):
        self.lines[-1] = self.lines[-1].replace("Quot.sound]", "Quot.sound, sorryAx]")
        with self.assertRaises(ValueError):
            resume.checked_axiom_reports("\n".join(self.lines), self.serial)

    def test_duplicate_report_rejected(self):
        with self.assertRaises(ValueError):
            resume.checked_axiom_reports("\n".join(self.lines + self.lines[:1]), self.serial)

    def test_multiline_axiom_reports_preserve_missing_and_additional_axiom_checks(self):
        text = '\n'.join(self.lines).replace('[propext, Classical.choice, Quot.sound]',
                                            '[propext,\n Classical.choice,\n Quot.sound]')
        self.assertEqual(len(resume.checked_axiom_reports(text, self.serial)), 10)
        with self.assertRaisesRegex(ValueError, 'additional axiom'):
            resume.checked_axiom_reports(text.replace('Quot.sound]', 'Quot.sound, sorryAx]', 1), self.serial)


class InterruptedBuildRetention(unittest.TestCase):
    def test_completed_fresh_dependencies_retained_without_failed_target(self):
        def save(path, value):
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(json.dumps(value))

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            evidence = root / 'evidence'
            evidence.mkdir()
            save(evidence / 'manifest.json', {'status': 'incomplete'})
            save(evidence / 'build-records.json', {
                'CompletedNew': {'compiledInCurrentRun': True,
                                 'objects': {'CompletedNew.olean': 'checked-digest'}},
                'OneSidedFieldClosure': {'objects': {'OneSidedFieldClosure.olean': 'failed-target'}},
            })
            packed = []
            checkpoint = SimpleNamespace(
                unique_object=dict,
                pack=lambda metadata, objects, destination: packed.append((metadata, objects, destination)),
            )
            args = SimpleNamespace(evidence=evidence, objects=root / 'objects', new_checkpoint=root / 'checkpoint')
            resume.retain_completed(args, checkpoint, SimpleNamespace(save=save))
            self.assertEqual(len(packed), 1)
            metadata = packed[0][0]
            self.assertEqual(set(json.loads((metadata / 'build-records.json').read_text())), {'CompletedNew'})
            context = json.loads((metadata / 'manifest.json').read_text())
            self.assertFalse(context['acceptedTheoremClaim'])
            self.assertEqual(context['status'], 'incomplete')
            self.assertTrue(context['freshSourceValidationRequiresFullNewRun'])

    def test_restored_project_record_cannot_be_retained_as_fresh(self):
        with tempfile.TemporaryDirectory() as directory:
            evidence = Path(directory)
            (evidence / 'manifest.json').write_text('{}')
            (evidence / 'build-records.json').write_text(json.dumps({
                'OldObject': {'compiledInCurrentRun': False, 'restoreVerified': True},
            }))
            with self.assertRaisesRegex(ValueError, 'restored project objects'):
                resume.retain_completed(SimpleNamespace(evidence=evidence),
                                        SimpleNamespace(unique_object=dict), None)

    def test_no_records_is_a_safe_retention_noop(self):
        with tempfile.TemporaryDirectory() as directory:
            args = SimpleNamespace(evidence=Path(directory))
            self.assertIsNone(resume.retain_completed(args, None, None))


if __name__ == '__main__':
    unittest.main()
