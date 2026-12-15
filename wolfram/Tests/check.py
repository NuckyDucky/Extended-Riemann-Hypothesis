"""Portable checks with no Wolfram license. Run from any directory, Python 3.10+."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
VERIFY = ROOT / "Verification"
EVIDENCE = VERIFY / "evidence"
TARGET = "FieldTarget.FiniteGrid.supplied_erh"
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]


def check(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def equivalent(a, b):
    if isinstance(a, list):
        return isinstance(b, list) and len(a) == len(b) and all(
            equivalent(x, y) for x, y in zip(a, b))
    if type(a) in (float, int) and type(b) in (float, int):
        return math.isfinite(a) and math.isfinite(b) and abs(a - b) < 1e-10
    return type(a) == type(b) and a == b


def check_cylinder():
    reference = ROOT.parent / "docs/figures/sextic-cylinder-2026-12-02.html"
    rows = read(ROOT / "Tests/Reference.json")
    with tempfile.TemporaryDirectory() as tmp:
        generated = Path(tmp) / "reference.json"
        subprocess.run(["node", str(ROOT / "Tests/Reference.cjs"), str(reference),
                        str(generated)], check=True)
        check(len(rows) == 270 and equivalent(rows, read(generated)), "Reference mismatch")
    for row in rows:
        rail, x, mode, prime, slots, score, q, points, speeds, across, along, volumes, blocks, horns, masses = row
        check(sorted(slots) == [1, 2, 3], "Invalid permutation")
        check(abs(math.hypot(*q) - 1) < 1e-12, "Non-unit rotor")
        check(abs(score - (masses[0] - masses[1])) < 1e-10, "Mass difference")
        check(abs(min(volumes) - sum(blocks)) < 1e-12, "Green cancellation")
    pair = {row[1]: row for row in rows if row[0] == 3 and row[2] == "Weighted"}
    check(pair[829][5] > 0 > pair[830][5] and equivalent(
        pair[829][5] - pair[830][5], 2 * math.log(829)), "Wrong 829 boundary")
    check(equivalent(pair[829][6], pair[830][6]), "Split prime changed pose")
    print("PASS  270 HTML reference cases and arithmetic invariants")


def check_evidence():
    data = read(EVIDENCE / "result.json")
    graph = read(EVIDENCE / "graph-summary.json")
    provenance = read(EVIDENCE / "provenance-public.json")
    archive = (EVIDENCE / "proof.wxf").read_bytes()
    check(data["name"] == graph["root"] == TARGET and data["module"] == "FiniteGridERH",
          "Root mismatch")
    check(sorted(graph["axioms"]) == sorted(data["axioms"]) == AXIOMS, "Unexpected axioms")
    check(graph["declarations"] == provenance["LeanProofClosureDeclarationsRecorded"] == 164731
          and graph["modules"] == provenance["LeanProofClosureModulesRecorded"] == 5491,
          "Closure inventory mismatch")
    check(len(archive) == provenance["proof_archive_bytes"] == 394 and
          hashlib.sha256(archive).hexdigest() == provenance["proof_archive_sha256"] ==
          "6f19f7bafcd0a655f0fd838c8159885b68a0bad4f99768a85681d63b52fc51c5",
          "Root archive mismatch")
    print("PASS  Recorded LeanLink and graph metadata, root archive hash")


def replay(lean):
    env = dict(os.environ)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)
    version = subprocess.check_output([lean, "--version"], text=True, env=env)
    check(version.startswith("Lean (version 4.35.0,"), version)
    source = (VERIFY / "FiniteCertificatesGenerated.lean").read_text(encoding="utf-8")
    expected = ([f"gram_{i}_{j}" for i in range(1, 13) for j in range(1, 13)]
                + [f"stage_{i}" for i in range(9)]
                + [f"moment_{i}_{j}" for i in range(9) for j in range(i + 1)])
    lines = source.splitlines()
    check(lines[:2] == ["import Init", "namespace ERHWolfram"]
          and lines[2].startswith("-- ") and lines[-1] == "end ERHWolfram", "Header/footer")
    check(len(lines[3:-1]) == len(expected), "Unexpected declaration count")
    for name, line in zip(expected, lines[3:-1]):
        check(re.fullmatch(r"theorem " + name + r" : \([0-9 ()+*-]+ : (?:Int|Nat)\)"
                           r"[ 0-9>=∧]+ := by decide", line), "Unexpected declaration " + name)
    audit = source + "\n" + "".join(f"#print axioms ERHWolfram.{n}\n" for n in expected)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Certificates.lean"
        path.write_text(audit, encoding="utf-8")
        proc = subprocess.run([lean, "-j1", "--tstack=65536", "-DwarningAsError=true", str(path)],
                              cwd=tmp, env=env, text=True, encoding="utf-8",
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    check(proc.returncode == 0, proc.stdout[-3000:])
    reports = proc.stdout.strip().splitlines()
    check(reports == [f"'ERHWolfram.{n}' does not depend on any axioms" for n in expected],
          "Expected exactly 198 axiom-free reports. Last output " + proc.stdout[-600:])
    print("PASS  Lean 4.35.0 accepted all 198 finite statements with empty axiom lists")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", help="Path to a stock Lean 4.35.0 executable for the finite audit")
    args = parser.parse_args()
    check_cylinder()
    check_evidence()
    subprocess.run([sys.executable, "-I", "-B", str(ROOT / "CylinderLab" / "audit_forecast.py")],
                   check=True)
    if args.lean:
        replay(args.lean)
