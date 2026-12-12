import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


INTEGRATION = Path(__file__).resolve().parents[1]
REPOSITORY = INTEGRATION.parents[1]
EVIDENCE = INTEGRATION / "evidence" / "gaussian-value-gcd-20261210"
JOINT = "GaussianValueGcdDescent"


def sha256(data):
    return hashlib.sha256(data).hexdigest()


class GaussianValueGcdCheckpoint(unittest.TestCase):
    def test_native_joint_source_and_transcripts(self):
        receipt = json.loads((EVIDENCE / "native-receipt.json").read_bytes())
        joint = receipt["modules"][JOINT]
        source = INTEGRATION / "local" / "gaussian-value-gcd" / (JOINT + ".lean")
        self.assertEqual(sha256(source.read_bytes()), joint["source_sha256"])
        self.assertEqual(joint["axiom_reports"], len(joint["declarations"]))
        for kind in ("build", "axioms", "replay"):
            with self.subTest(kind=kind):
                log = EVIDENCE / f"{JOINT}.{kind}.log"
                self.assertEqual(sha256(log.read_bytes()), joint["logs"][kind])
        self.assertEqual((EVIDENCE / f"{JOINT}.replay.log").read_text().strip(), f"KERNEL_REPLAY {JOINT}")
        self.assertEqual((EVIDENCE / f"{JOINT}.axioms.log").read_text().strip(),
                         f"AXIOM_ALLOWLIST_PASS {joint['axiom_reports']}")

    def test_finite_quotient_indices_and_tower_lattices(self):
        source = EVIDENCE / "check_quotient_lattice.py"
        expected = EVIDENCE / "quotient-lattice-cases.json"
        receipt = json.loads((EVIDENCE / "native-receipt.json").read_bytes())
        for path in (source, expected):
            self.assertEqual(sha256(path.read_bytes()), receipt["additional_files"][path.name])
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / source.name
            shutil.copyfile(source, script)
            subprocess.run([sys.executable, str(script)], check=True, capture_output=True)
            self.assertEqual((Path(tmp) / expected.name).read_bytes(), expected.read_bytes())

    def test_hosted_and_native_arithmetic_sources_agree(self):
        hosted = json.loads((EVIDENCE / "hosted-receipt.json").read_bytes())
        native = json.loads((EVIDENCE / "native-receipt.json").read_bytes())
        self.assertEqual(hosted["commit"], native["arithmetic_commit"])
        self.assertEqual(hosted["conclusion"], "success")
        self.assertEqual(hosted["windows_joint"]["source_sha256"], native["modules"][JOINT]["source_sha256"])
        for name in ("GaussianRelativeCutoffCells", "GaussianNormWitnessCells", "GaussianDyadicArea"):
            with self.subTest(module=name):
                job = hosted["checked"][name]
                self.assertEqual(job["conclusion"], "success")
                self.assertEqual(job["kernel_replay"], name)
                self.assertEqual(job["target_axiom_reports"], native["modules"][name]["axiom_reports"])
                self.assertEqual(job["source_sha256"], native["modules"][name]["source_sha256"])
                source = subprocess.check_output(
                    ["git", "show", f"{hosted['commit']}:verification/erh-backward/{name}.lean"], cwd=REPOSITORY)
                self.assertEqual(sha256(source), job["source_sha256"])
