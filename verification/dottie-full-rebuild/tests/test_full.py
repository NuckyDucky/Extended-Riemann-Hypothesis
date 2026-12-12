"""Fresh source/provider/scope rejection fixtures; these execute no Lean."""
from copy import deepcopy
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import tempfile
import unittest


HERE = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("dottie_full_tested", HERE / "run_full.py")
full = importlib.util.module_from_spec(spec)
spec.loader.exec_module(full)


def receipt():
    return {"schema": "erh-dottie-full-rebuild-v1", "accepted": True,
            "completedStages": list(full.STAGES), "stageReceiptSha256": {name: "a" * 64 for name in full.STAGES},
            "previousCompiledProjectObjectsUsed": False, "dependencyCacheUsed": False,
            "sourceStatementsAndProofsPreserved": True, "originalAuditMethodsUnchanged": True,
            "huFamilies": list(full.HU_FAMILIES), "axiomFamilies": list(full.AXIOM_FAMILIES),
            "finiteBridgeTargetCount": 10, "height31BridgeTargetCount": 3,
            "sourceCommit": full.SOURCE_COMMIT, "upstreamCommit": full.UPSTREAM_COMMIT,
            "axioms": {"FieldTarget.example": ["propext", "Classical.choice", "Quot.sound"]}}


class FreshScope(unittest.TestCase):
    def test_original_stages_and_both_bridge_stages_required(self):
        full.validate_final(receipt())
        for stage in full.STAGES:
            record = receipt()
            record["completedStages"].remove(stage)
            with self.subTest(stage=stage), self.assertRaises(ValueError):
                full.validate_final(record)

    def test_no_conditional_bridge_substitution_for_complete_claim(self):
        record = receipt()
        record["completedStages"] = ["Common", "FiniteHeightBridge"]
        record["stageReceiptSha256"] = {name: "b" * 64 for name in record["completedStages"]}
        with self.assertRaises(ValueError):
            full.validate_final(record)
        for key in ("finiteBridgeTargetCount", "height31BridgeTargetCount"):
            record = receipt()
            record[key] -= 1
            with self.subTest(key=key), self.assertRaises(ValueError):
                full.validate_final(record)

    def test_old_objects_cache_or_changed_proofs_are_rejected(self):
        for key in ("previousCompiledProjectObjectsUsed", "dependencyCacheUsed", "sourceStatementsAndProofsPreserved", "originalAuditMethodsUnchanged"):
            record = receipt()
            record[key] = not record[key]
            with self.subTest(key=key), self.assertRaises(ValueError):
                full.validate_final(record)

    def test_fake_or_duplicate_provider_family_rejected(self):
        for changed in ([*full.HU_FAMILIES, "HuTransportedProof"], list(full.HU_FAMILIES[:-1]),
                        [*full.HU_FAMILIES, full.HU_FAMILIES[0]]):
            record = receipt()
            record["huFamilies"] = changed
            with self.assertRaises(ValueError):
                full.validate_final(record)

    def test_extra_axiom_or_unaccepted_run_rejected(self):
        record = receipt()
        record["axioms"]["FieldTarget.example"].append("sorryAx")
        with self.assertRaises(ValueError):
            full.validate_final(record)
        record = receipt()
        record["accepted"] = False
        with self.assertRaises(ValueError):
            full.validate_final(record)


class OriginalSource(unittest.TestCase):
    def test_nested_comments_strings_and_import_all(self):
        source = '''/- import Fake.One /- import Fake.Two -/ -/
module
public import all Mathlib.Analysis.Complex.CauchyIntegral -- ordinary header
private meta import Original.Owner Other.Owner
def s := "import Fake.Three"
/-
import Fake.Four
-/
'''
        self.assertEqual(full.imports_text(source), ["Mathlib.Analysis.Complex.CauchyIntegral", "Original.Owner", "Other.Owner"])

    def test_unclosed_comment_rejected(self):
        with self.assertRaises(ValueError):
            full.imports_text("/- import Hidden")

    def test_exact_original_import_only_port_preserves_all_proof_bytes(self):
        original = (HERE / "tests/fixtures/HolomorphicFactors.lean").read_bytes()
        fixed = full.read(HERE / "source-pins.json")
        ported, proof = full.import_only_port(original, fixed)
        insertion = proof["insertedBytes"].encode()
        offset = proof["insertedAtByte"]
        self.assertEqual(ported[:offset] + ported[offset + len(insertion):], original)
        self.assertEqual(full.imports_text(ported.decode()), ["DedekindZetaZeroFree.Main", full.CONTINUATION])
        self.assertFalse(proof["proofAndStatementBytesChanged"])

    def test_changed_original_statement_or_proof_is_rejected(self):
        original = (HERE / "tests/fixtures/HolomorphicFactors.lean").read_bytes()
        fixed = full.read(HERE / "source-pins.json")
        for changed in (original.replace(b"31 / 32", b"7 / 8"), original.replace(b"have heq", b"have changed")):
            with self.assertRaises(ValueError):
                full.import_only_port(changed, fixed)

    def test_protected_audit_methods_are_exactly_inherited(self):
        default = HERE.parents[1] / "verification/dottie-certificate-reinforcement/run_audit.py"
        path = Path(os.environ.get("DOTTIE_BASE_DRIVER", str(default)))
        self.assertTrue(path.is_file(), "Supply DOTTIE_BASE_DRIVER when testing outside the assembled repository.")
        fixed = full.read(HERE / "source-pins.json")
        self.assertEqual(full.digest(path), fixed["baseDriverSha256"])
        original = full.load("dottie_original_tested", path)
        adapted = full.create_audit_class(original)
        for name in ("compile", "stage", "type_audit", "replay", "accept_stage"):
            self.assertIs(getattr(adapted, name), getattr(original.Audit, name))
        specifications = full.stage_specifications(original)
        self.assertEqual(tuple(specifications), full.STAGES)
        self.assertEqual(specifications["FiniteClass"][1], original.FINITE_CLASS_TARGETS)
        self.assertEqual(specifications["Height31"][1], original.HEIGHT31_TARGETS)


class FreshObjects(unittest.TestCase):
    def fixture(self, directory):
        families = {}
        for module in full.HU_FAMILIES:
            families[module] = {}
            for suffix in (".olean", ".olean.private", ".olean.server"):
                name = module + suffix
                path = directory / name
                path.write_bytes(("fresh " + name).encode())
                families[module][name] = full.digest(path)
        return families

    def test_four_actual_families_and_all_sidecars_staged(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            source, destination = root / "source", root / "destination"
            source.mkdir(); destination.mkdir()
            families, records = self.fixture(source), {}
            full.stage_provider_objects(source, destination, families, records, "fresh", "a" * 64)
            self.assertEqual(set(records), set(full.HU_FAMILIES))
            self.assertEqual(len(full.inventory_objects(destination, records)), 12)

    def test_changed_or_missing_sidecar_is_rejected(self):
        for mutation in ("changed", "missing"):
            with self.subTest(mutation=mutation), tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary)
                source, destination = root / "source", root / "destination"
                source.mkdir(); destination.mkdir()
                families = self.fixture(source)
                path = source / (full.HU_FAMILIES[0] + ".olean.private")
                if mutation == "changed":
                    path.write_bytes(b"different")
                else:
                    path.unlink()
                with self.assertRaises(ValueError):
                    full.stage_provider_objects(source, destination, families, {}, "fresh", "a" * 64)
                self.assertEqual(list(destination.iterdir()), [])

    def test_collision_is_rejected_before_any_staging(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            source, destination = root / "source", root / "destination"
            source.mkdir(); destination.mkdir()
            families = self.fixture(source)
            target = destination / (full.HU_FAMILIES[-1] + ".olean")
            target.write_bytes(b"earlier output")
            with self.assertRaises(ValueError):
                full.stage_provider_objects(source, destination, families, {}, "fresh", "a" * 64)
            self.assertEqual(list(destination.iterdir()), [target])
            self.assertEqual(target.read_bytes(), b"earlier output")

    def test_fake_owner_and_symlink_root_are_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            source, destination = root / "source", root / "destination"
            source.mkdir(); destination.mkdir()
            families = self.fixture(source)
            (source / "HuTransportedProof.olean").write_bytes(b"fake alias")
            with self.assertRaises(ValueError):
                full.stage_provider_objects(source, destination, families, {}, "fresh", "a" * 64)
            linked = root / "linked"
            linked.symlink_to(source, target_is_directory=True)
            with self.assertRaises(ValueError):
                full.checked_object_family(linked, full.HU_FAMILIES[0])


if __name__ == "__main__":
    unittest.main()
