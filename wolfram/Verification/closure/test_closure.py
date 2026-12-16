"""Negative controls for the portable audit and staging helpers."""
import argparse
import copy
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit
import replay
import stage


class Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = audit.audit()
        cls.r = audit.read(audit.HERE / "result.json")

    def test_reject_bad_receipts(self):
        for key, bad in dict(target="checkpointDemo", holes=1, IndependentTypeTheoryVerified=False,
                             RootTheoremPresent=False, status="WORKER_EXIT_1", usedCachedPrefix=True,
                             restoredBatches=1, checkedLabel=False, orderKey="", archiveMatch=False,
                             recursorsAfterRelease=0, releasedBeforeBatch=32, programHash="",
                             negativeControl="PASS", axioms=audit.AXIOMS + ["sorryAx"]).items():
            with self.subTest(key=key), self.assertRaises(ValueError):
                audit.validate(dict(self.r, **{key: bad}), self.m)

    def test_gap(self):
        changed = copy.deepcopy(self.r)
        changed["batches"][24]["done"] -= 1
        with self.assertRaises(ValueError):
            audit.validate(changed, self.m)

    def test_demo_is_not_full_proof(self):
        with self.assertRaises(ValueError):
            audit.validate(audit.read(audit.HERE / "addition-control.json"), self.m)

    def test_stage(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            a, b, project = p / "a", p / "b", p / "project"
            for root in (a, b):
                root.mkdir()
                (root / "FiniteGridERH.olean").write_bytes(b"fixture")
            (b / "Unknown.txt").write_text("ignored")
            (a / "Test.olean.private").write_bytes(b"fixture2")
            lib = stage.stage([a, b], project)
            self.assertEqual(stage.fingerprint(stage.modules([lib])),
                             stage.fingerprint(stage.modules([a])))
            with self.assertRaises(FileExistsError):
                stage.stage([a], project)
            (b / "FiniteGridERH.olean").write_bytes(b"changed")
            with self.assertRaises(ValueError):
                stage.stage([a, b], p / "new")

    def test_dll_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            lib = Path(tmp)
            (lib / "TypeTheoryKernel-Wolfram-15.0.0.json").write_text(
                '{"SystemID":"Windows-x86-64","WolframVersion":"15.0.0",'
                '"Library":"TypeTheoryKernel-Wolfram-15.0.dll","Hash":"wrong"}')
            args = argparse.Namespace(library=lib, project=None, mode="demo", rebuilt=True)
            with self.assertRaisesRegex(ValueError, "checker manifest"):
                replay.inputs(args, self.m)


if __name__ == "__main__":
    unittest.main()
