"""Hosted Lean-only semantic controls before any expensive source build."""
from __future__ import annotations
import argparse
import json
import os
from pathlib import Path
import subprocess

from environment import LEAN_COMMIT, require, save

HERE = Path(__file__).resolve().parent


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
    save(out/"accepted.json", {"passed": True, "compiler": version, "commands": commands,
                               "theoremAcceptanceIssued": False})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    run(parser.parse_args().out)
