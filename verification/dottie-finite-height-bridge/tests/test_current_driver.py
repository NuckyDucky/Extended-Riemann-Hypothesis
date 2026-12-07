"""Current shared-driver integration checks; these tests do not execute Lean."""

import importlib.util
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest


CONTROL = Path(__file__).resolve().parents[1]
CHANGES = CONTROL.parents[1]
SPEC = importlib.util.spec_from_file_location("dottie_bridge_current_driver_tests", CONTROL / "run_bridge.py")
BRIDGE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BRIDGE)


class CurrentDriverTests(unittest.TestCase):
    def audit(self, root):
        base = BRIDGE.load_base_driver(CHANGES)
        options = SimpleNamespace(repo=root / "repo", changes=CHANGES,
                                  evidence=root / "evidence", objects=root / "objects")
        options.repo.mkdir()
        return base, base.Audit(options)

    def test_current_shared_driver_identity_and_source_pins(self):
        base = BRIDGE.load_base_driver(CHANGES)
        self.assertEqual(Path(base.__file__), CHANGES / "verification/dottie-certificate-reinforcement/run_audit.py")
        self.assertEqual(BRIDGE.BASE_DRIVER_SHA256,
                         "ae39e7fa4efec6cf347c6d61662b73474cadb831389d13247caf28bad844fd2e")
        self.assertEqual(base.SOURCE_COMMIT, "388230f992d2b49255e26b648716bc497be9a781")
        self.assertEqual(base.LEAN_COMMIT, "eb6cafb7290e8bd5f2937522d8d804f58f02bafc")
        self.assertEqual(base.MATHLIB_COMMIT, "56a005855ea17e0b0958f73ec801ae140b0a1679")
        self.assertEqual(base.ALLOWED_AXIOMS, {"propext", "Classical.choice", "Quot.sound"})
        self.assertEqual(len(BRIDGE.TARGETS), 10)
        self.assertEqual(BRIDGE.ROOT, "DottieFiniteHeightBridge")
        self.assertEqual(BRIDGE.ARTIFACT_ID, 15981995440)
        self.assertEqual(BRIDGE.ARCHIVE_SHA256,
                         "8a87764d656c1729a22cc1591f5254b741ea368d1f32c702467d4fde507fe24a")

    def test_changed_driver_is_rejected_without_fallback(self):
        with tempfile.TemporaryDirectory() as folder:
            changes = Path(folder)
            baseline = changes / BRIDGE.BASE_DRIVER_RELATIVE_PATH
            baseline.parent.mkdir(parents=True)
            baseline.write_bytes((CHANGES / BRIDGE.BASE_DRIVER_RELATIVE_PATH).read_bytes() + b"\n")
            with self.assertRaisesRegex(ValueError, "reviewed current base driver changed"):
                BRIDGE.load_base_driver(changes)
            baseline.unlink()
            with self.assertRaisesRegex(ValueError, "missing or is a symlink"):
                BRIDGE.load_base_driver(changes)

    def test_symlink_driver_is_rejected(self):
        with tempfile.TemporaryDirectory() as folder:
            changes = Path(folder)
            baseline = changes / BRIDGE.BASE_DRIVER_RELATIVE_PATH
            baseline.parent.mkdir(parents=True)
            baseline.symlink_to(CHANGES / BRIDGE.BASE_DRIVER_RELATIVE_PATH)
            with self.assertRaisesRegex(ValueError, "missing or is a symlink"):
                BRIDGE.load_base_driver(changes)

    def test_restore_options_match_current_driver_compiler_arguments(self):
        for package_args in ([], ["--tstack=32768"], ["--tstack", "32768"],
                             ["-j12", "-M99999", "-DmaxRecDepth=4000", "--tstack=16384"]):
            for kind in ("registered", "new-adapter"):
                with self.subTest(args=package_args, kind=kind), tempfile.TemporaryDirectory() as folder:
                    root = Path(folder)
                    base, audit = self.audit(root)
                    source = audit.repo / "Fixture.lean"
                    source.write_text("import Mathlib\n", encoding="utf-8")
                    entry = {"source": source, "root": audit.repo, "kind": kind, "args": package_args}
                    audit.lean = Path("/synthetic/lean")
                    # Capture the real driver's invocation without running Lean.
                    def command(args, label, timed=False):
                        Path(args[args.index("-o") + 1]).write_bytes(b"synthetic object")
                    audit.command = command
                    audit.compile("Fixture", entry)
                    actual = audit.records["Fixture"]
                    self.assertEqual(BRIDGE.semantic_options(actual["compilerArguments"]),
                                     BRIDGE.current_options(entry))
                    self.assertTrue(BRIDGE.matching_record(actual, entry, base.imports(source)))

    def test_legacy_stack_record_does_not_match_current_explicit_stack(self):
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder) / "Fixture.lean"
            source.write_text("import Mathlib\n", encoding="utf-8")
            entry = {"source": source, "root": source.parent, "kind": "registered",
                     "args": ["--tstack=32768"]}
            record = {"sourceSha256": BRIDGE.digest(source), "kind": "registered", "imports": ["Mathlib"],
                      "compilerArguments": ["--tstack=32768", "-j1", "-M11000", "--tstack=65536",
                                            "--root=/old", "-o", "/old/Fixture.olean", "/old/Fixture.lean"]}
            self.assertFalse(BRIDGE.matching_record(record, entry, ["Mathlib"]))

    def test_current_grh_source_configuration_and_options_are_preserved(self):
        with tempfile.TemporaryDirectory() as folder:
            base, audit = self.audit(Path(folder))
            package = audit.repo / ".lake/packages/GRH/grh-compact"
            source_root = package / "src"
            source_root.mkdir(parents=True)
            source = source_root / "Main.lean"
            source.write_text("import Mathlib\n", encoding="utf-8")
            config = package / "lakefile.toml"
            config.write_text('srcDir = "src"\nmoreLeanArgs = ["--tstack=32768"]\n'
                              '[leanOptions]\nmaxRecDepth = 4000\npp.universes = true\n', encoding="utf-8")
            audit.capture = lambda args: base.GRH_COMMIT
            owner = audit.owner("Main")
            self.assertEqual(owner["source"], source.resolve())
            self.assertEqual(owner["root"], source_root.resolve())
            self.assertEqual(owner["kind"], "pinned-GRH-source")
            self.assertEqual(owner["args"], ["--tstack=32768", "-DmaxRecDepth=4000", "-Dpp.universes=true"])
            self.assertEqual(audit.context["GRHSourceConfiguration"]["sha256"], BRIDGE.digest(config))

    def test_grh_source_directory_escape_is_rejected(self):
        with tempfile.TemporaryDirectory() as folder:
            base, audit = self.audit(Path(folder))
            package = audit.repo / ".lake/packages/GRH/grh-compact"
            package.mkdir(parents=True)
            (package / "lakefile.toml").write_text('srcDir = "../outside"\n', encoding="utf-8")
            audit.capture = lambda args: base.GRH_COMMIT
            with self.assertRaisesRegex(ValueError, "source directory escapes its package"):
                audit.owner("Main")


if __name__ == "__main__":
    unittest.main()
