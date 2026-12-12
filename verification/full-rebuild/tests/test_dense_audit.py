"""Check exhaustive fresh-owner audit wiring without running Lean or the network."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch


HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
import registered
import smoke_auditor


def audit_result(modules):
    return {"accepted": True, "rootModules": modules,
            "allTransitivePrivateBodiesLoaded": True,
            "rootDeclarations": [module + ".sound" for module in modules],
            "reachableDeclarations": len(modules) + 10,
            "reachableTheorems": len(modules), "traversedEdges": len(modules) * 2,
            "actualAxioms": [], "additionalAxioms": []}


class FreshOwnerCensus(unittest.TestCase):
    def test_every_project_and_grh_output_is_included_but_foundation_and_sidecars_are_not(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            project, grh, foundation = root / "project", root / "GRH", root / "foundation"
            files = {
                project / "Requested.olean": b"requested",
                project / "Unused/ProjectDependency.olean": b"unused project dependency",
                project / "Requested.olean.private": b"private companion",
                project / "Requested.olean.server": b"server companion",
                project / "Requested.ir": b"interpreter companion",
                grh / "Lib/UnusedDependency.olean": b"unused GRH dependency",
                foundation / "Mathlib.olean": b"same-run foundation, separately authenticated",
            }
            for path, data in files.items():
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
            result = registered.fresh_module_objects((project, grh), ["Requested"])
            self.assertEqual(set(result), {"Requested", "Unused.ProjectDependency", "Lib.UnusedDependency"})
            self.assertEqual(result["Lib.UnusedDependency"], grh / "Lib/UnusedDependency.olean")

    def test_missing_requested_root_is_rejected(self):
        with tempfile.TemporaryDirectory() as folder:
            with self.assertRaisesRegex(ValueError, "no replay owner"):
                registered.fresh_module_objects((Path(folder),), ["AbsentRoot"])

    def test_ambiguous_project_and_grh_owner_is_rejected(self):
        with tempfile.TemporaryDirectory() as folder:
            roots = [Path(folder) / name for name in ("project", "GRH")]
            for root in roots:
                root.mkdir()
                (root / "SameModule.olean").write_bytes(b"ambiguous")
            with self.assertRaisesRegex(ValueError, "same module"):
                registered.fresh_module_objects(roots, ["SameModule"])

    def test_a_report_limited_to_requested_roots_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "every freshly built"):
            registered.validate_declaration_audit(audit_result(["Requested"]),
                                                  ["Requested", "UnusedDependency"])

    def test_private_dependency_axiom_and_missing_private_bodies_are_rejected(self):
        for changed in (
                {"actualAxioms": ["_private.UnusedDependency.dormantHole"],
                 "additionalAxioms": ["_private.UnusedDependency.dormantHole"]},
                {"allTransitivePrivateBodiesLoaded": False}):
            report = audit_result(["Requested", "UnusedDependency"])
            report.update(changed)
            with self.subTest(changed=changed), self.assertRaisesRegex(ValueError, "every freshly built"):
                registered.validate_declaration_audit(report, ["Requested", "UnusedDependency"])

    def test_complete_object_family_binds_absolute_paths_and_all_existing_sidecars(self):
        with tempfile.TemporaryDirectory() as folder:
            obj = Path(folder) / "Dependency.olean"
            paths = [obj, Path(str(obj) + ".private"), Path(str(obj) + ".server")]
            for path in paths:
                path.write_bytes(path.name.encode())
            record = registered.object_record(obj)
            self.assertEqual(set(record["objectFiles"]), {str(path) for path in paths})
            self.assertTrue(all(Path(path).is_absolute() for path in record["objectFiles"]))
            self.assertEqual(record["sha256"], record["objectFiles"][record["object"]])
            for path in paths:
                self.assertEqual(record["objectFiles"][str(path)], registered.digest(path))

    def test_any_symlinked_family_member_or_parent_is_rejected(self):
        for suffix in ("", ".private", ".server"):
            with self.subTest(suffix=suffix), tempfile.TemporaryDirectory() as folder:
                root = Path(folder)
                obj = root / "Dependency.olean"
                obj.write_bytes(b"base")
                target = root / "outside"
                target.write_bytes(b"untrusted")
                link = Path(str(obj) + suffix)
                link.unlink(missing_ok=True)
                link.symlink_to(target)
                with self.assertRaisesRegex(ValueError, "Symlink"):
                    registered.object_record(obj)
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            actual, linked = root / "actual", root / "linked"
            actual.mkdir()
            (actual / "Dependency.olean").write_bytes(b"base")
            linked.symlink_to(actual, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, "Symlink"):
                registered.object_record(linked / "Dependency.olean")


class FreshShardWiring(unittest.TestCase):
    """Simulate tool results; exercise the actual driver, inventory, receipt and replay wiring."""
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.folder = Path(self.temporary.name)
        self.repo, self.out = self.folder / "repo", self.folder / "evidence"
        self.repo.mkdir()
        (self.repo / "Requested.lean").write_text("theorem sound : True := True.intro\n")
        self.project = self.repo / ".lake/build/lib/lean"
        self.grh = self.repo / ".lake/packages/GRH/grh-compact/.lake/build/lib/lean"
        self.dependency_objects = self.folder / "foundation/dependency-objects"
        widget = self.dependency_objects / "package-assets/proofwidgets/widget/js"
        widget.mkdir(parents=True)
        (widget / "lake.trace").write_text("fresh fixture trace")
        self.expected = ["Lib.UnusedDependency", "Requested", "UnusedProjectDependency"]
        self.replays = []
        self.audit_modules = None
        self.aggregate_imports = None
        self.narrow_report = False
        self.extra_after_audit = False
        self.family_mutation = None
        self.late_family_mutation = False

    def tearDown(self):
        self.temporary.cleanup()

    def command(self, arguments, cwd, env, log, deadline):
        arguments = list(map(str, arguments))
        log.parent.mkdir(parents=True, exist_ok=True)
        log.write_text("simulated control execution\n")
        if log.name == "registered-source-build.log":
            for root, module in ((self.project, "Requested"), (self.project, "UnusedProjectDependency"),
                                 (self.grh, "Lib.UnusedDependency")):
                obj = root / Path(*module.split(".")).with_suffix(".olean")
                obj.parent.mkdir(parents=True, exist_ok=True)
                obj.write_bytes(module.encode())
                Path(str(obj) + ".private").write_bytes(b"private " + module.encode())
        elif log.name == "aggregate-build.log":
            self.aggregate_imports = Path(arguments[-1]).read_text().splitlines()
            Path(arguments[arguments.index("-o") + 1]).write_bytes(b"aggregate")
        elif log.name == "auditor-build.log":
            Path(arguments[arguments.index("-o") + 1]).write_bytes(b"auditor")
        elif log.name == "declaration-audit.log":
            self.audit_modules = Path(env["ERH_ROOT_MODULES_FILE"]).read_text().splitlines()
            modules = ["Requested"] if self.narrow_report else self.audit_modules
            registered.save(self.out / "declaration-audit.json", audit_result(modules))
            if self.extra_after_audit:
                (self.project / "Unaccounted.olean").write_bytes(b"not included in audited census")
        elif log.parent.name == "replays":
            module = env["ERH_BATCH_MODULE"]
            obj = Path(env["ERH_BATCH_OLEAN"])
            self.assertTrue(obj.is_file())
            self.assertEqual(Path(arguments[-1]).name, "ReplayOne.lean")
            self.assertEqual(obj.read_bytes(), module.encode())
            self.replays.append(module)
            log.write_text("KERNEL_REPLAY " + module + "\n")
            if module == "UnusedProjectDependency" and self.family_mutation:
                private = Path(str(obj) + ".private")
                if self.family_mutation == "change":
                    private.write_bytes(b"changed private dependency body")
                elif self.family_mutation == "remove":
                    private.unlink()
                elif self.family_mutation == "add":
                    Path(str(obj) + ".server").write_bytes(b"new server sidecar")
                else:
                    self.fail("Unknown object-family mutation")
            if module == "Lib.UnusedDependency" and self.late_family_mutation:
                (self.project / "UnusedProjectDependency.olean.private").write_bytes(b"changed after its own replay")
        else:
            self.fail("Unexpected command escaped fixture: " + repr(arguments))
        return {"arguments": arguments, "exitCode": 0, "seconds": 0.0,
                "logSha256": registered.digest(log)}

    def run_shard(self):
        args = type("Arguments", (), {
            "repo": self.repo, "out": self.out, "shard": "00", "time_budget_seconds": 19800,
            "foundation_receipt": self.folder / "foundation/foundation-receipt.json",
            "dependency_objects": self.dependency_objects,
        })()
        selected = {"shards": [{"id": "00", "roots": ["Requested"]}],
                    "owners": {"Requested": {"library": "Fixture", "source": "Requested.lean"}}}
        foundation = {"accepted": True, "leanPrefix": str(self.folder / "compiler"), "receiptSha256": "f" * 64}
        with patch.object(registered, "campaign", return_value={"runId": "1", "runAttempt": "1", "workflowSha": "a" * 40}), \
                patch.object(registered, "check_config", return_value=[]), \
                patch.object(registered, "inventory", return_value=selected), \
                patch.object(registered, "verify_fresh_environment", return_value=foundation), \
                patch.object(registered, "materialize_sources"), \
                patch.object(registered, "command", side_effect=self.command), \
                patch.object(registered.subprocess, "check_output", return_value=str(self.project)), \
                patch.object(registered.subprocess, "run"):
            registered.run(args)

    def test_audit_inventory_aggregate_replays_and_receipt_cover_the_same_full_census(self):
        self.run_shard()
        receipt = json.loads((self.out / "accepted.json").read_text())
        census = json.loads((self.out / "fresh-module-audit-inventory.json").read_text())
        self.assertEqual(receipt["requestedRoots"], ["Requested"])
        self.assertEqual(self.audit_modules, self.expected)
        self.assertEqual(self.aggregate_imports, ["import " + module for module in self.expected])
        self.assertEqual(sorted(self.replays), self.expected)
        self.assertEqual(len(self.replays), len(self.expected))
        self.assertEqual(receipt["auditedFreshModules"], self.expected)
        self.assertEqual(receipt["auditedFreshModuleCount"], len(self.expected))
        self.assertEqual(receipt["declarationAuditScope"], registered.DECLARATION_SCOPE)
        self.assertEqual(census["freshReplayObjects"], receipt["freshReplayObjects"])
        self.assertEqual(census["auditedFreshModules"], self.expected)
        self.assertEqual(receipt["freshModuleAuditInventorySha256"],
                         registered.digest(self.out / "fresh-module-audit-inventory.json"))
        self.assertEqual(receipt["declarationAuditSha256"], registered.digest(self.out / "declaration-audit.json"))
        for module, record in receipt["freshReplayObjects"].items():
            self.assertEqual(set(record["objectFiles"]), {record["object"], record["object"] + ".private"})
            self.assertEqual(record["sha256"], record["objectFiles"][record["object"]])

    def test_narrow_success_report_cannot_issue_a_full_shard_receipt(self):
        self.narrow_report = True
        with self.assertRaisesRegex(ValueError, "every freshly built"):
            self.run_shard()
        self.assertFalse((self.out / "accepted.json").exists())
        self.assertEqual(self.replays, [])
        self.assertTrue((self.out / "fresh-project-build/lib/lean/UnusedProjectDependency.olean").exists())

    def test_new_object_after_audit_cannot_escape_the_census(self):
        self.extra_after_audit = True
        with self.assertRaisesRegex(ValueError, "inventory changed"):
            self.run_shard()
        self.assertFalse((self.out / "accepted.json").exists())
        self.assertTrue((self.out / "failure.txt").is_file())

    def assert_replay_family_mutation_rejected(self, operation):
        self.family_mutation = operation
        with self.assertRaisesRegex(ValueError, "Replay changed its input object family"):
            self.run_shard()
        self.assertFalse((self.out / "accepted.json").exists())

    def test_changed_dependency_private_body_is_rejected_after_its_replay(self):
        self.assert_replay_family_mutation_rejected("change")

    def test_removed_dependency_private_sidecar_is_rejected_after_its_replay(self):
        self.assert_replay_family_mutation_rejected("remove")

    def test_added_dependency_server_sidecar_is_rejected_after_its_replay(self):
        self.assert_replay_family_mutation_rejected("add")

    def test_later_replay_cannot_change_an_earlier_dependency_private_body(self):
        self.late_family_mutation = True
        with self.assertRaisesRegex(ValueError, "Fresh object family changed after replay"):
            self.run_shard()
        self.assertFalse((self.out / "accepted.json").exists())


class UnusedDependencySemanticControl(unittest.TestCase):
    def reports(self):
        root, dependency = smoke_auditor.CLEAN_DEPENDENT_ROOT, smoke_auditor.UNUSED_DEPENDENCY
        hidden = "_private.UnusedDependencyControl.0.UnusedDependencyControl.dormantHole"
        narrow = audit_result([root])
        wide = audit_result(sorted((root, dependency)))
        wide.update(accepted=False, rootDeclarations=[root + ".sound", dependency + ".independent", hidden],
                    actualAxioms=[hidden], additionalAxioms=[hidden])
        return narrow, wide

    def test_matching_root_only_and_full_owner_outcomes_are_required(self):
        narrow, wide = self.reports()
        smoke_auditor.validate_unused_dependency_control(narrow, narrow["rootModules"], False)
        smoke_auditor.validate_unused_dependency_control(wide, wide["rootModules"], True)

    def test_a_reachable_axiom_without_its_dependency_owner_does_not_satisfy_the_control(self):
        _, wide = self.reports()
        wide["rootDeclarations"] = [name for name in wide["rootDeclarations"] if not name.endswith(".dormantHole")]
        with self.assertRaisesRegex(ValueError, "unused private dependency axiom"):
            smoke_auditor.validate_unused_dependency_control(wide, wide["rootModules"], True)

    def test_accepting_the_full_owner_fixture_is_rejected(self):
        _, wide = self.reports()
        wide["accepted"] = True
        with self.assertRaisesRegex(ValueError, "exact ownership inventory"):
            smoke_auditor.validate_unused_dependency_control(wide, wide["rootModules"], True)


if __name__ == "__main__":
    unittest.main()
