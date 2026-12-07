"""Hosted Lean-only semantic controls before any expensive source build."""
from __future__ import annotations
import argparse
import json
import os
from pathlib import Path
import subprocess

from environment import LEAN_COMMIT, require, save

HERE = Path(__file__).resolve().parent
UNUSED_DEPENDENCY = "UnusedDependencyControl"
CLEAN_DEPENDENT_ROOT = "CleanDependencyRootControl"


def validate_unused_dependency_control(report, audited_modules, includes_dependency):
    """The same imports must expose an unused private axiom only under full owner coverage."""
    require(report.get("accepted") is (not includes_dependency) and
            report.get("rootModules") == audited_modules and
            report.get("allTransitivePrivateBodiesLoaded") is True,
            "Unused-dependency control did not audit the exact ownership inventory")
    declarations = report.get("rootDeclarations", [])
    require(CLEAN_DEPENDENT_ROOT + ".sound" in declarations,
            "The clean requested root was omitted from the dependency control")
    hidden = [name for name in declarations if name.endswith(".dormantHole")]
    additional = report.get("additionalAxioms", [])
    if includes_dependency:
        require(len(hidden) == 1 and additional == hidden and
                UNUSED_DEPENDENCY + ".independent" in declarations,
                "The unused private dependency axiom escaped complete owner coverage")
    else:
        require(not hidden and additional == [],
                "The root-only control unexpectedly depended on the unused axiom")


def run(out):
    out = out.resolve()
    require(not out.exists(), "Auditor smoke output must start absent")
    out.mkdir(parents=True)
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require(LEAN_COMMIT in version and "version 4.35.0," in version, "Wrong smoke compiler")
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    env = dict(os.environ, LEAN_PATH=str(out)+os.pathsep+str(Path(prefix)/"lib/lean"),
               LEAN_SYSROOT=prefix)
    commands = []
    def invoke(arguments, label, ok=True):
        command = ["lean", "-j1", "-M4000", "--tstack=65536", *map(str, arguments)]
        result = subprocess.run(command, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, timeout=180)
        (out/(label+".log")).write_text(result.stdout)
        commands.append({"name": label, "exitCode": result.returncode})
        if (result.returncode == 0) != ok:
            print(result.stdout, flush=True)
            raise ValueError("Unexpected semantic-control outcome: "+label)
    invoke(["--root="+str(HERE), "-o", out/"FullRebuildAudit.olean",
            HERE/"FullRebuildAudit.lean"], "auditor-compile")
    fixtures = {
        "PositiveControl": "namespace PositiveControl\ninductive Witness where\n  | unit : Witness\n"
            "theorem reflexive : (1 : Nat) = 1 := rfl\n"
            "theorem conditional (h : False) : False := h\nend PositiveControl\n",
        "NegativeControl": "namespace NegativeControl\nprivate axiom hiddenHole : False\n"
            "theorem exported : False := hiddenHole\nend NegativeControl\n",
    }
    for module, source in fixtures.items():
        path = out/(module+".lean")
        path.write_text(source)
        invoke(["--root="+str(out), "-o", out/(module+".olean"), path], module+"-compile")
        root_list = out/(module+"-roots.txt")
        root_list.write_text(module+"\n")
        env["ERH_ROOT_MODULES_FILE"] = str(root_list)
        report = out/(module+"-report.json")
        driver = out/(module+"Audit.lean")
        driver.write_text(f"import {module}\nimport FullRebuildAudit\n"+
                          "#full_rebuild_audit "+json.dumps(str(report))+"\n")
        positive = module == "PositiveControl"
        invoke([driver], module+"-audit", ok=positive)
        parsed = json.loads(report.read_text())
        require(parsed["accepted"] is positive and parsed["rootModules"] == [module] and
                parsed["allTransitivePrivateBodiesLoaded"] is True,
                "The auditor did not inspect the exact control module")
        if positive:
            require(parsed["additionalAxioms"] == [] and
                    "PositiveControl.conditional" in parsed["rootDeclarations"],
                    "Ordinary explicit theorem hypotheses were misclassified")
        else:
            require(any(name.endswith("hiddenHole") for name in parsed["additionalAxioms"]),
                    "The hidden proof assumption escaped the traversal")
    # The clean root imports a dependency but uses none of its declarations.
    # Both audit callers import exactly the same modules. Only the ownership
    # inventory changes, proving that the broader audit catches dormant holes.
    unused_sources = {
        UNUSED_DEPENDENCY: f"namespace {UNUSED_DEPENDENCY}\n"
            "private axiom dormantHole : False\n"
            "theorem independent : (2 : Nat) = 2 := rfl\n"
            f"end {UNUSED_DEPENDENCY}\n",
        CLEAN_DEPENDENT_ROOT: f"import {UNUSED_DEPENDENCY}\n"
            f"namespace {CLEAN_DEPENDENT_ROOT}\n"
            "theorem sound : True := True.intro\n"
            f"end {CLEAN_DEPENDENT_ROOT}\n",
    }
    for module, source in unused_sources.items():
        path = out / (module + ".lean")
        path.write_text(source)
        invoke(["--root=" + str(out), "-o", out / (module + ".olean"), path], module + "-compile")
    all_fresh = sorted(unused_sources)
    for label, audited_modules, includes_dependency in (
            ("UnusedDependencyRootOnly", [CLEAN_DEPENDENT_ROOT], False),
            ("UnusedDependencyAllFresh", all_fresh, True)):
        root_list = out / (label + "-roots.txt")
        root_list.write_text("\n".join(audited_modules) + "\n")
        env["ERH_ROOT_MODULES_FILE"] = str(root_list)
        report = out / (label + "-report.json")
        driver = out / (label + "Audit.lean")
        driver.write_text("\n".join("import " + name for name in all_fresh) +
                          "\nimport FullRebuildAudit\n" +
                          "#full_rebuild_audit " + json.dumps(str(report)) + "\n")
        invoke([driver], label + "-audit", ok=not includes_dependency)
        validate_unused_dependency_control(json.loads(report.read_text()),
                                           audited_modules, includes_dependency)
    save(out/"accepted.json", {"passed": True, "compiler": version, "commands": commands,
                               "unusedDependencyPrivateAxiomControlPassed": True,
                               "theoremAcceptanceIssued": False})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    run(parser.parse_args().out)
