"""Source-only Axiom provenance controls; no Lean execution or receipt issuance."""
from __future__ import annotations

import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest

SOURCE = Path(__file__).resolve().parents[1] / "source_closure_probe.py"
spec = importlib.util.spec_from_file_location("dottie_source_probe", SOURCE)
probe = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = probe
spec.loader.exec_module(probe)


class SourceClosureControls(unittest.TestCase):
    def test_module_public_imports_are_not_skipped(self):
        with tempfile.TemporaryDirectory() as td:
            src = Path(td) / "A.lean"
            src.write_text(
                "module\npublic import DedekindZetaZeroFree.LFunctions.Hecke.ExteriorIdealEulerProducts\n"
                "private import Mathlib.Algebra.Group.Defs\n"
                "import RayHeckeStripCounts -- local import\n", encoding="utf-8")
            self.assertEqual(probe.imports(src), [
                "DedekindZetaZeroFree.LFunctions.Hecke.ExteriorIdealEulerProducts",
                "Mathlib.Algebra.Group.Defs",
                "RayHeckeStripCounts"
            ])

    def test_lean_source_git_blob_hash_is_distinct_from_sha256(self):
        with tempfile.TemporaryDirectory() as td:
            source = Path(td) / "source.lean"
            payload = b"module\npublic import Mathlib\n"
            source.write_bytes(payload)
            record = probe.fingerprint(source)
            self.assertEqual(record["sha256"], hashlib.sha256(payload).hexdigest())
            self.assertEqual(record["bytes"], len(payload))
            self.assertEqual(record["gitBlob"], hashlib.sha1(
                ("blob " + str(len(payload))).encode() + b"\0" + payload).hexdigest())
            self.assertNotEqual(record["sha256"], record["gitBlob"])

    def test_scoped_source_changes_are_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            original, changes = root / "original", root / "changes"
            original.mkdir()
            (original / "lakefile.toml").write_text(
                '[[lean_lib]]\nname = "Dottie"\nsrcDir = "validation"\n'
                'roots = ["DedekindDiscriminant23SevenEighths"]\n', encoding="utf-8")
            scope = changes / "verification/dottie-certificate-reinforcement/scoped-count31"
            scope.mkdir(parents=True)
            source = scope / "DedekindDiscriminant23SevenEighths.lean"
            source.write_text("import DedekindSevenEighthsCoverage\n",encoding="utf-8")
            provenance = {
                "schema_version": 1,
                "source_ref": probe.SOURCE_COMMIT,
                "files": [{"module": "DedekindDiscriminant23SevenEighths",
                           "scoped_path": str(source.relative_to(changes)),
                           "scoped_sha256": "0" * 64}],
            }
            (scope / "provenance.json").write_text(json.dumps(provenance))
            with self.assertRaisesRegex(ValueError, "Scoped finite-count source changed"):
                probe.source_registry(original, changes)

    def test_release_and_rc3_mathlib_are_explicitly_different(self):
        self.assertNotEqual(probe.STABLE_LEAN, probe.AXIOM_LEAN)
        self.assertNotEqual(probe.STABLE_MATHLIB, probe.AXIOM_MATHLIB)
        self.assertEqual(probe.AXIOM_COMMIT,
                         "09afbb4ce6570c1615d58509dc197fc9f0956b7d")


if __name__ == "__main__":
    unittest.main()
