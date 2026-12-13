"""Fail-closed inventory and regression runner for *every* tracked verification/*.py.

All tracked verification scripts are syntax checked. Every unittest file in
verification/**/tests/test_*.py is executed in its own isolated Python process.
Source-bound proof-replay/download/issuance scripts are *not* launched as tests:
their proof gates stay in the existing workflows, and their deferred scope is
explicitly recorded rather than falsely reported as passing.

No Lean theorem, mathematical verification, provider receipt, or ERH claim is
issued by a Python test pass.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import time
import traceback

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
REGISTRY = HERE / "registry.json"
TEST_RE = re.compile(r"^verification/(?:[^/]+/)+tests/test_[A-Za-z0-9_]+\.py$")
SUMMARY_RE = re.compile(r"\bRan ([0-9]+) tests? in [0-9.]+s\b")
SKIPPED_RE = re.compile(r"\bskipped=([0-9]+)\b")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def role(relative):
    if TEST_RE.fullmatch(relative):
        return "unit-test"
    if "/evidence/" in relative:
        return "retained-evidence"
    return "verification-driver"


def tracked_verifiers(repo):
    repo = Path(repo).resolve()
    complete = subprocess.check_output(
        ["git", "-C", str(repo), "ls-files", "-z", "--", "verification"],
    )
    paths = []
    for raw in complete.split(b"\0"):
        if not raw:
            continue
        relative = raw.decode("utf-8", errors="strict")
        if not relative.endswith(".py"):
            continue
        check = PurePosixPath(relative)
        require(not check.is_absolute() and ".." not in check.parts and
                check.parts[0] == "verification",
                "Git lists an unsafe Python verification path")
        require((repo / relative).is_file() and not (repo / relative).is_symlink(),
                "Missing or symlinked tracked Python verifier: " + relative)
        paths.append(relative)
    require(len(paths) == len(set(paths)), "Duplicate tracked verification script")
    return sorted(paths)


def validate_registry(repo, paths, registry):
    require(registry.get("schema") == "erh-python-verification-inventory-v1",
            "Unreviewed Python verification inventory schema")
    baseline = registry.get("files", [])
    expected = [row.get("path") for row in baseline]
    require(len(baseline) == registry.get("initialTrackedCount") == len(set(expected)),
            "Registry duplicates or silently omits a historical verifier")
    require(all(isinstance(row.get("gitBlob"), str) and
                re.fullmatch(r"[a-f0-9]{40}", row["gitBlob"])
                for row in baseline),
            "Registry historical Git blobs are missing")
    require(set(expected) <= set(paths), "Previously recorded verifiers were removed: " +
            repr(sorted(set(expected) - set(paths))))
    baseline_tests = sum(role(path) == "unit-test" for path in expected)
    baseline_evidence = sum(role(path) == "retained-evidence" for path in expected)
    require(baseline_tests == registry.get("initialUnitSuiteCount") and
            baseline_evidence == registry.get("initialRetainedEvidenceCount") and
            len(expected) - baseline_tests - baseline_evidence ==
              registry.get("initialExecutableAndControlCount"),
            "Regression inventory class counts changed without review")
    return {
        "initialTracked": len(expected),
        "newlyDiscovered": sorted(set(paths) - set(expected)),
        "initialTestFiles": baseline_tests,
        "initialExecutableAndControls": registry["initialExecutableAndControlCount"],
        "initialRetainedEvidence": baseline_evidence,
    }


def classify_and_compile(repo, relative):
    source = Path(repo) / relative
    data = source.read_bytes()
    record = {
        "path": relative,
        "role": role(relative),
        "bytes": len(data),
        "sha256": sha256(data).hexdigest(),
        "syntaxChecked": False,
    }
    try:
        compile(data, relative, "exec", dont_inherit=True)
        record["syntaxChecked"] = True
    except (SyntaxError, UnicodeError, ValueError) as ex:
        record["syntaxError"] = f"{type(ex).__name__}: {ex}"
    return record


def evaluate_unittest_result(returncode, combined, timed_out=False):
    found = SUMMARY_RE.findall(combined)
    tests = int(found[-1]) if len(found) == 1 else 0
    skipped_match = SKIPPED_RE.findall(combined)
    skipped = int(skipped_match[-1]) if skipped_match else 0
    passed = (returncode == 0 and not timed_out and len(found) == 1
              and tests > 0 and skipped == 0
              and bool(re.search(r"(?m)^OK\s*$", combined))
              and not re.search(r"(?m)^FAILED", combined))
    return tests, skipped, passed


def execute_unittest(repo, relative, log_dir, timeout_seconds=150):
    source = Path(relative)
    logfile = Path(log_dir) / ("_".join(source.with_suffix("").parts) + ".log")
    script = [sys.executable, "-B", "-m", "unittest", "discover", "-s",
              str(Path(repo) / source.parent), "-p", source.name, "-v"]
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONNOUSERSITE="1")
    began = time.monotonic()
    timed_out = False
    try:
        completed = subprocess.run(
            script, cwd=repo, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, encoding="utf-8", errors="replace", timeout=timeout_seconds,
            check=False)
        code, text = completed.returncode, completed.stdout
    except subprocess.TimeoutExpired as exc:
        timed_out = True
        code = 124
        chunk = exc.stdout or b""
        if isinstance(chunk, bytes):
            chunk = chunk.decode("utf-8", errors="replace")
        text = chunk + "\nSUITE_TIMEOUT: no verification acceptance\n"
    logfile.write_text(text, encoding="utf-8")
    number, skipped, passed = evaluate_unittest_result(code, text, timed_out)
    return {
        "file": relative,
        "command": ["python", "-B", "-m", "unittest", "discover", "-s",
                    source.parent.as_posix(), "-p", source.name, "-v"],
        "exitCode": code,
        "testCount": number,
        "skipped": skipped,
        "timedOut": timed_out,
        "passed": passed,
        "durationSeconds": round(time.monotonic() - began, 3),
        "log": str(logfile.name),
        "logSha256": sha256(logfile.read_bytes()).hexdigest(),
    }


def git_clean(repo):
    changed = subprocess.check_output(
        ["git", "-C", str(repo), "status", "--porcelain", "--untracked-files=normal"],
        text=True,
    )
    return changed.strip() == "", changed[:2000]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--timeout-per-suite", type=int, default=150)
    args = parser.parse_args()
    require(1 <= args.timeout_per_suite <= 900, "Invalid per-suite resource bound")
    repo = args.repo.resolve()
    out = args.out.resolve()
    require(out != repo and not out.is_relative_to(repo),
            "Test evidence must be written outside the source checkout")
    out.mkdir(parents=True, exist_ok=False)
    (out / "logs").mkdir()
    receipt = {
        "schema": "erh-python-verification-regression-receipt-v1",
        "accepted": False,
        "leanProofAccepted": False,
        "fullERHAccepted": False,
        "workflowsAndProofRunnersExecuted": False,
        "sourceCommit": None,
        "registeredPaths": [],
        "testSuites": [],
        "errors": [],
    }
    try:
        receipt["sourceCommit"] = subprocess.check_output(
            ["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
        paths = tracked_verifiers(repo)
        registry = json.loads((repo / "verification/python-verification-suite/registry.json")
                              .read_text(encoding="utf-8"))
        receipt["registry"] = validate_registry(repo, paths, registry)
        receipt["trackedPythonVerifierCount"] = len(paths)
        records = [classify_and_compile(repo, name) for name in paths]
        receipt["registeredPaths"] = records
        failures = [row for row in records if not row["syntaxChecked"]]
        if failures:
            receipt["errors"].extend(row["path"] + ": " +
                                     row.get("syntaxError", "unknown syntax failure")
                                     for row in failures)
        suites = [r for r in records if r["role"] == "unit-test"]
        receipt["regressionSuiteFiles"] = len(suites)
        receipt["driverFilesSyntaxChecked"] = sum(
            r["role"] == "verification-driver" and r["syntaxChecked"] for r in records)
        receipt["retainedEvidenceFilesSyntaxChecked"] = sum(
            r["role"] == "retained-evidence" and r["syntaxChecked"] for r in records)
        # Execute ALL registered unittest suites, even if an unrelated syntax
        # failure occurred, so the full set of errors is reported in one pass.
        for entry in suites:
            if not entry["syntaxChecked"]:
                receipt["testSuites"].append({
                    "file": entry["path"], "passed": False, "testCount": 0,
                    "notRun": "Syntax failure",
                })
                continue
            result = execute_unittest(repo, entry["path"], out / "logs",
                                      args.timeout_per_suite)
            receipt["testSuites"].append(result)
            print(("PASS" if result["passed"] else "FAIL") + " " + entry["path"] +
                  " tests=" + str(result["testCount"]), flush=True)
        receipt["totalUnitTests"] = sum(x.get("testCount", 0)
                                       for x in receipt["testSuites"])
        receipt["passedSuiteFiles"] = sum(x["passed"] for x in receipt["testSuites"])
        receipt["failedSuiteFiles"] = len(receipt["testSuites"]) - receipt["passedSuiteFiles"]
        clean, changes = git_clean(repo)
        receipt["sourceCheckoutUnchanged"] = clean
        receipt["checkoutChanges"] = changes
        receipt["verifiedScope"] = ("Every tracked verification/**/*.py syntax checked; "
                                    "every verification/**/tests/test_*.py executed "
                                    "as a separate Python unittest suite.")
        receipt["deferredProofRunnerScope"] = (
            "All non-unittest verification drivers and preserved evidence scripts "
            "are syntax-checked and enumerated but their proof/transport/download "
            "entrypoints execute ONLY inside their named source-bound workflows.")
        receipt["accepted"] = (
            not receipt["errors"] and clean and receipt["failedSuiteFiles"] == 0
            and len(receipt["testSuites"]) >= receipt["registry"]["initialTestFiles"]
            and len(records) >= receipt["registry"]["initialTracked"])
    except BaseException as ex:
        receipt["errors"].append(type(ex).__name__ + ": " + str(ex))
        receipt["traceback"] = traceback.format_exc()
    finally:
        (out / "receipt.json").write_text(
            json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print("PYTHON_VERIFICATION_INVENTORY",
              "scripts=" + str(receipt.get("trackedPythonVerifierCount", 0)),
              "suites=" + str(receipt.get("regressionSuiteFiles", 0)),
              "tests=" + str(receipt.get("totalUnitTests", 0)),
              "failed-suites=" + str(receipt.get("failedSuiteFiles", "?")),
              "accepted=" + str(receipt["accepted"]).lower(), flush=True)
    if not receipt["accepted"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
