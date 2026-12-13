"""Account for every required full-rebuild lane, including failed/skipped runs."""
from __future__ import annotations
import argparse
import json
import math
import os
from pathlib import Path

from environment import campaign, digest, require, save

HERE = Path(__file__).resolve().parent
REQUIRED_JOBS = {"preflight", "foundation", "registered", "hu_candidate", "hu_provider",
                 "axiom_candidate", "axiom_provider", "theta", "one_sided", "dottie"}
AUDIT_SCOPE = "all-fresh-project-and-GRH-modules"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def valid_digest(value):
    return (isinstance(value, str) and len(value) == 64 and
            all(char in "0123456789abcdef" for char in value))


def successful_execution(value):
    if not isinstance(value, dict):
        return False
    arguments = value.get("arguments")
    seconds = value.get("seconds")
    return (type(value.get("exitCode")) is int and value["exitCode"] == 0 and
            value.get("timedOut", False) is False and
            isinstance(arguments, list) and bool(arguments) and
            all(isinstance(argument, str) and argument for argument in arguments) and
            type(seconds) in (int, float) and math.isfinite(seconds) and seconds >= 0 and
            valid_digest(value.get("logSha256")))


def registered_acceptance(value, shard, identity, foundation_sha, audit_record, census_record):
    """Require the same complete module census in the audit and every replay.

    The companion files are independently hashed while reading the summary
    artifact. An accepted flag or a root-only audit cannot stand in for them.
    """
    try:
        modules = value["auditedFreshModules"]
        if (not isinstance(modules, list) or not modules or
                not all(isinstance(name, str) and name for name in modules) or
                modules != sorted(set(modules))):
            return False
        objects, replays = value["freshReplayObjects"], value["independentReplays"]
        if (not valid_digest(foundation_sha) or not isinstance(objects, dict) or
                not isinstance(replays, dict) or set(modules) != set(objects) or
                set(modules) != set(replays)):
            return False
        for name in modules:
            obj = objects[name]
            if (not isinstance(obj, dict) or not valid_digest(obj.get("sha256")) or
                    not isinstance(obj.get("object"), str) or not Path(obj["object"]).is_absolute() or
                    not obj["object"].endswith("/" + name.replace(".", "/") + ".olean") or
                    not successful_execution(replays[name])):
                return False
            files = obj.get("objectFiles")
            if (not isinstance(files, dict) or files.get(obj["object"]) != obj["sha256"] or
                    not set(files) <= {obj["object"], obj["object"] + ".private", obj["object"] + ".server"} or
                    not all(valid_digest(sha) for sha in files.values())):
                return False
        audit = audit_record["data"]
        census = census_record["data"]
        axioms = audit["actualAxioms"]
        if (not isinstance(axioms, list) or not all(isinstance(name, str) for name in axioms) or
                len(axioms) != len(set(axioms))):
            return False
        return (value.get("accepted") is True and value.get("shard") == shard["id"] and
                value.get("requestedRoots") == shard["roots"] and
                all(value.get(key) == item for key, item in identity.items()) and
                value.get("foundation", {}).get("receiptSha256") == foundation_sha and
                value.get("declarationAuditScope") == AUDIT_SCOPE and
                type(value.get("auditedFreshModuleCount")) is int and
                value["auditedFreshModuleCount"] == len(modules) and
                set(shard["roots"]) <= set(modules) and
                valid_digest(audit_record["sha256"]) and valid_digest(census_record["sha256"]) and
                value.get("declarationAuditSha256") == audit_record["sha256"] and
                audit.get("accepted") is True and audit.get("rootModules") == modules and
                audit.get("allTransitivePrivateBodiesLoaded") is True and
                set(axioms) <= ALLOWED_AXIOMS and audit.get("additionalAxioms") == [] and
                value.get("freshModuleAuditInventorySha256") == census_record["sha256"] and
                census.get("schema") == "erh-fresh-module-audit-inventory-v1" and
                census.get("scope") == AUDIT_SCOPE and
                census.get("requestedRoots") == shard["roots"] and
                census.get("auditedFreshModules") == modules and
                census.get("freshReplayObjects") == value["freshReplayObjects"])
    except (AttributeError, KeyError, TypeError, ValueError):
        return False


def run(summaries, out):
    identity = campaign()
    needs = json.loads(os.environ["CAMPAIGN_RESULTS"])
    expected = json.loads((HERE / "registered-inventory.json").read_text())
    out.mkdir(parents=True, exist_ok=False)
    issues = []
    if set(needs) != REQUIRED_JOBS:
        issues.append("The workflow's complete required job inventory changed.")
    jobs = {name: needs.get(name, {}).get("result", "missing") for name in sorted(REQUIRED_JOBS)}
    for name, result in jobs.items():
        if result != "success":
            issues.append(f"{name}: {result}")
    receipts = {}
    for path in summaries.rglob("*.json"):
        try:
            value = json.loads(path.read_text())
        except (ValueError, OSError):
            issues.append("Unreadable evidence: " + str(path.relative_to(summaries)))
            continue
        if isinstance(value, dict):
            receipts[str(path.relative_to(summaries))] = {"sha256": digest(path), "data": value}
    foundation_sha = needs.get("foundation", {}).get("outputs", {}).get("receipt_sha256")
    foundations = [item for name, item in receipts.items() if name.endswith("/foundation-receipt.json")]
    if (len(foundations) != 1 or foundations[0]["sha256"] != foundation_sha or
            foundations[0]["data"].get("accepted") is not True):
        issues.append("There is no unique accepted foundation bound to the producing job's digest.")
    shard_results = {}
    accepted_fresh_modules = set()
    for shard in expected["shards"]:
        matches = [(Path(name).parent, item["data"]) for name, item in receipts.items()
                   if f"summary-registered-{shard['id']}-" in name and name.endswith("/accepted.json")]
        ok = len(matches) == 1
        if ok:
            parent, value = matches[0]
            ok = registered_acceptance(value, shard, identity, foundation_sha,
                  receipts.get(str(parent / "declaration-audit.json")),
                  receipts.get(str(parent / "fresh-module-audit-inventory.json")))
        shard_results[shard["id"]] = {"accepted": ok, "requestedRoots": len(shard["roots"]),
                                       "auditedFreshModules": len(value["auditedFreshModules"]) if ok else 0}
        if ok:
            accepted_fresh_modules.update(value["auditedFreshModules"])
        if not ok:
            issues.append("Registered shard " + shard["id"] + " has no complete fresh acceptance.")
    final_files = {
        "hu_provider": "provider-receipt.json",
        "axiom_provider": "fresh-provider-receipt.json",
        "theta": "accepted-full-clean-theta.json",
        "one_sided": "accepted.json",
        "dottie": "fresh-dottie-receipt.json",
    }
    for job, filename in final_files.items():
        label = job.replace("_", "-")
        matches = [item["data"] for name, item in receipts.items()
                   if f"summary-{label}-" in name and name.endswith("/"+filename)]
        if len(matches) != 1 or matches[0].get("accepted") is not True:
            issues.append(job + " has no unique accepted final receipt.")
    result = {"schema": "erh-complete-source-rebuild-report-v1", **identity,
              "accepted": not issues, "jobs": jobs, "registeredShards": shard_results,
              "expectedLibraries": expected["libraryCount"], "expectedRoots": expected["rootCount"],
              "acceptedRootCount": sum(item["requestedRoots"] for item in shard_results.values()
                                       if item["accepted"]),
              "declarationAuditScope": AUDIT_SCOPE,
              "acceptedUniqueFreshModuleCount": len(accepted_fresh_modules),
              "foundationReceiptSha256": foundation_sha, "issues": issues,
              "evidence": {name: {"sha256": item["sha256"]} for name, item in receipts.items()},
              "acceptanceScope": "All enumerated source builds and exact proof/audit/replay gates in this campaign",
              "previousProjectOrMathlibCompiledObjectsUsed": False,
              "transportSource": "Authenticated original textual proof terms; upstream Lean exports are not regenerated"}
    save(out / "full-rebuild-report.json", result)
    lines = ["# ERH complete source rebuild", "",
             "**Campaign accepted.**" if not issues else "**Campaign incomplete; no full acceptance issued.**", "",
             f"Registered source coverage: {result['acceptedRootCount']} / {expected['rootCount']} roots from {expected['libraryCount']} libraries accepted.", "",
             f"Complete declaration audits and individual kernel replays cover {len(accepted_fresh_modules)} distinct freshly compiled ERH/GRH modules across accepted shards, including their unused declarations.", "",
             "| Lane | Hosted result |", "| --- | --- |"]
    lines += [f"| {name} | {status} |" for name, status in jobs.items()]
    if issues:
        lines += ["", "## Outstanding failures or missing evidence", ""]
        lines += ["- " + issue for issue in issues]
    lines += ["", "Only the exact official compiler is a precompiled starting input. Mathlib/support packages are source-built in this run. Hu/Axiom reconstruction starts from authenticated textual proof terms. All original theorem hypotheses and conclusions remain explicit.", ""]
    summary = "\n".join(lines)
    (out / "README.md").write_text(summary)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as stream:
            stream.write(summary)
    print(summary)
    require(not issues, "The complete source rebuild has unresolved lanes; see the retained report.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--summaries", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    arguments = parser.parse_args()
    run(arguments.summaries, arguments.out)
