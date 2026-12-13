"""Fast rejection tests for the pinned AxiomMath transitive source boundary."""
from pathlib import Path
import sys
import tempfile
import unittest

HELPERS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HELPERS))
import axiom_import_inventory as audit


def prepare(tmp):
    root = Path(tmp)
    original, changes, axiom = (root / p for p in ("original", "changes", "axiom"))
    for p in (original, changes, axiom):
        p.mkdir()
    (original / "lakefile.toml").write_text(
        '[[lean_lib]]\nname = "Synthetic"\nroots = []\n', encoding="utf-8")
    scope = changes / "verification/dottie-certificate-reinforcement/scoped-count31"
    scope.mkdir(parents=True)
    (scope / "provenance.json").write_text(
        '{"schema_version":1,"source_ref":"' + audit.legacy.SOURCE_COMMIT +
        '","files":[]}', encoding="utf-8")
    return original, changes, axiom


def source(root, path, content):
    result = root / path
    result.parent.mkdir(parents=True, exist_ok=True)
    result.write_text(content, encoding="utf-8")
    return result


class ExactSourceSelection(unittest.TestCase):
    def test_original_vendor_beats_upstream_for_compatible_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            original, changes, axiom = prepare(tmp)
            name = "DedekindZetaZeroFree.Example"
            relative = "DedekindZetaZeroFree/Example.lean"
            original_file = source(original / "vendor/dedekind-zeta-zero-free",
                                   relative, "import Mathlib\n")
            source(axiom, relative, "import Mathlib.Data.Nat.Basic\n")
            path, kind = audit.owner(name, original, changes, axiom, {})
            self.assertEqual(path, original_file)
            self.assertEqual(kind, "original-erh-vendored-axiom-port")

    def test_declared_class_field_sibling_libraries_have_exact_owners(self):
        with tempfile.TemporaryDirectory() as tmp:
            original, changes, axiom = prepare(tmp)
            for library in sorted(audit.CLASS_FIELD_LIBRARIES):
                name = library + ".Example"
                relative = library + "/Example.lean"
                upstream = source(axiom / "vendor/class-field-theory/Lean4", relative, "import Mathlib\n")
                self.assertEqual(audit.owner(name, original, changes, axiom, {}),
                                 (upstream, "axiom-vendor-source-needs-version-review"))
                retained = source(original / "vendor/class-field-theory/Lean4", relative, "import Mathlib\n")
                self.assertEqual(audit.owner(name, original, changes, axiom, {}),
                                 (retained, "original-erh-vendored-class-field-source"))
            self.assertEqual(audit.owner("ValuedFieldTheory.Absent", original, changes, axiom, {}),
                             (None, "missing-class-field-source"))
            self.assertEqual(audit.owner("Unregistered.Example", original, changes, axiom, {}),
                             (None, "missing-or-unsupported-source"))

    def test_tau_ceti_source_is_separate_and_never_accepted(self):
        with tempfile.TemporaryDirectory() as tmp:
            original, changes, axiom = prepare(tmp)
            tau = Path(tmp) / "tauceti"
            source(tau, "TauCeti/Example.lean", "import Mathlib\n")
            name = "TauCeti.Example"
            self.assertEqual(audit.owner(name, original, changes, axiom, {}),
                             (None, "missing-tauceti-source"))
            report = audit.resolve_graph(original, changes, axiom, roots=(name,), tauceti=tau)
            self.assertEqual(report["sourceRecords"][name]["root"], "pinned-TauCeti")
            self.assertEqual(report["modulesRequiringReleasePort"], [name])
            self.assertFalse(report["accepted"])
            self.assertFalse(report["sourceCompatibleWithRelease"])

    def test_unported_ancestor_and_original_vendor_are_distinguished(self):
        with tempfile.TemporaryDirectory() as tmp:
            original, changes, axiom = prepare(tmp)
            source(axiom, "DedekindZetaZeroFree/Alpha.lean",
                   "module\npublic import DedekindZetaZeroFree.Beta\n")
            source(original / "vendor/dedekind-zeta-zero-free",
                   "DedekindZetaZeroFree/Beta.lean", "import Mathlib\n")
            report = audit.resolve_graph(
                original, changes, axiom, roots=("DedekindZetaZeroFree.Alpha",))
            self.assertEqual(report["categoryCounts"]["axiom-rc3-source-needs-release-port"], 1)
            self.assertEqual(report["categoryCounts"]["original-erh-vendored-axiom-port"], 1)
            self.assertEqual(report["modulesRequiringReleasePort"],
                             ["DedekindZetaZeroFree.Alpha"])
            self.assertTrue(report["sourceGraphComplete"])
            self.assertFalse(report["sourceCompatibleWithRelease"])
            self.assertTrue(report["sourceRecords"]["DedekindZetaZeroFree.Alpha"]["hasModuleHeader"])

    def test_missing_dependency_is_reported_and_never_accepted(self):
        with tempfile.TemporaryDirectory() as tmp:
            original, changes, axiom = prepare(tmp)
            source(axiom, "DedekindZetaZeroFree/Alpha.lean",
                   "import DedekindZetaZeroFree.Absent\n")
            report = audit.resolve_graph(
                original, changes, axiom, roots=("DedekindZetaZeroFree.Alpha",))
            self.assertIn("DedekindZetaZeroFree.Absent", report["missingModules"])
            self.assertFalse(report["accepted"])
            self.assertFalse(report["kernelVerified"])

    def test_large_closure_sets_truncation_instead_of_claiming_completeness(self):
        with tempfile.TemporaryDirectory() as tmp:
            original, changes, axiom = prepare(tmp)
            source(axiom, "DedekindZetaZeroFree/Alpha.lean",
                   "import DedekindZetaZeroFree.Beta\n")
            source(axiom, "DedekindZetaZeroFree/Beta.lean",
                   "import DedekindZetaZeroFree.Gamma\n")
            report = audit.resolve_graph(
                original, changes, axiom,
                roots=("DedekindZetaZeroFree.Alpha",), limit=1)
            self.assertTrue(report["truncated"])
            self.assertFalse(report["sourceGraphComplete"])
            self.assertGreater(report["unexaminedQueueSize"], 0)

    def test_proof_objects_do_not_turn_into_unverified_sources(self):
        with tempfile.TemporaryDirectory() as tmp:
            original, changes, axiom = prepare(tmp)
            report = audit.resolve_graph(
                original, changes, axiom, roots=("HuTransportedCandidate",))
            self.assertEqual(
                report["unprovenObjectDependencies"]["HuTransportedCandidate"]["category"],
                "upstream-provider-object-requires-separate-authentication")
            self.assertFalse(report["accepted"])
            self.assertEqual(report["sourceModules"], 0)

    def test_registered_missing_source_cannot_fall_back_to_axiom(self):
        with tempfile.TemporaryDirectory() as tmp:
            original, changes, axiom = prepare(tmp)
            name = "DedekindZetaZeroFree.MissingRegistered"
            source(axiom, "DedekindZetaZeroFree/MissingRegistered.lean",
                   "import Mathlib\n")
            missing = original / "missing-root/MissingRegistered.lean"
            path, kind = audit.owner(name, original, changes, axiom, {name: missing})
            self.assertIsNone(path)
            self.assertEqual(kind, "declared-original-source-not-materialized")


if __name__ == "__main__":
    unittest.main()
