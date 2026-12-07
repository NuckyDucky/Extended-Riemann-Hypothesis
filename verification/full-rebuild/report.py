"""Account for every required full-rebuild lane, including failed/skipped runs."""
from __future__ import annotations
import argparse
import json
import os
from pathlib import Path

from environment import campaign, digest, require, save

HERE = Path(__file__).resolve().parent
REQUIRED_JOBS = {"preflight", "foundation", "registered", "hu_candidate", "hu_provider",
                 "axiom_candidate", "axiom_provider", "theta", "one_sided", "dottie"}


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
    for shard in expected["shards"]:
        matches = [item["data"] for name, item in receipts.items()
                   if f"summary-registered-{shard['id']}-" in name and name.endswith("/accepted.json")]
        ok = len(matches) == 1
        if ok:
            value = matches[0]
            ok = (value.get("accepted") is True and value.get("shard") == shard["id"] and
                  value.get("requestedRoots") == shard["roots"] and
                  all(value.get(key) == item for key, item in identity.items()) and
                  value.get("foundation", {}).get("receiptSha256") == foundation_sha and
                  set(value.get("freshReplayObjects", {})) == set(value.get("independentReplays", {})) and
                  set(shard["roots"]) <= set(value.get("independentReplays", {})))
        shard_results[shard["id"]] = {"accepted": ok, "requestedRoots": len(shard["roots"])}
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
              "foundationReceiptSha256": foundation_sha, "issues": issues,
              "evidence": {name: {"sha256": item["sha256"]} for name, item in receipts.items()},
              "acceptanceScope": "All enumerated source builds and exact proof/audit/replay gates in this campaign",
              "previousProjectOrMathlibCompiledObjectsUsed": False,
              "transportSource": "Authenticated original textual proof terms; upstream Lean exports are not regenerated"}
    save(out / "full-rebuild-report.json", result)
    lines = ["# ERH complete source rebuild", "",
             "**Campaign accepted.**" if not issues else "**Campaign incomplete; no full acceptance issued.**", "",
             f"Registered source coverage: {result['acceptedRootCount']} / {expected['rootCount']} roots from {expected['libraryCount']} libraries accepted.", "",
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
