"""Offline receipt audit. The proof replay itself is Release.wls."""
import hashlib
import json
import math
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parent / "evidence" / "proof.wxf"
ROOT = "FieldTarget.FiniteGrid.supplied_erh"
LABEL = "OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.label_slack"
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
MANIFEST_SHA = "51a6b65ccc1758f592a1b50d2808c901882625ee5479de3985589904627d2ee1"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def accepted(r, target, manifest):
    require(r["target"] == target and r["status"] == "TYPE_THEORY_ACCEPTED", "target or verdict")
    require(r["IndependentTypeTheoryVerified"] is True and r["RootTheoremPresent"] is True, "root")
    require(r["programHash"] == manifest["program"], "compiled program")
    require(type(r["holes"]) is int and r["holes"] == 0, "holes")
    allowed = [] if target == "checkpointDemo" else AXIOMS
    require(sorted(r["axioms"]) == sorted(r["leanAxioms"]) == allowed, "axiom set")


def validate(r, manifest, demo=False):
    target = "checkpointDemo" if demo else ROOT
    accepted(r, target, manifest)
    require(r["negativeControl"] == "PropositionExpected", "negative control")
    require(r["direct"] is True and r["demo"] is demo and r["archiveMatch"] is (not demo), "mode")
    require(r["usedCachedPrefix"] is False and r["restoredBatches"] == 0, "cached prefix")
    require(r["checkedLabel"] is (not demo) and r["lastInBatch"] == target, "label or final name")
    if not demo:
        require(r["orderKey"] == manifest["orderKey"], "order signature")
    total, width, entries = (26, 3, 41) if demo else (161882, manifest["width"], 166475)
    release, recursors, after = (1, 7, 7) if demo else (33, 2179, 25)
    groups = math.ceil(total / width)
    require(r["releasedBeforeBatch"] == release and r["prefetched"] == groups + 1 - release,
            "Lean release boundary")
    require(r["recursorGroupsChecked"] == recursors and r["recursorsAfterRelease"] == after,
            "recursor coverage")
    require(r["entries"] == r["declarations"] == entries, "environment size")
    require(r["group"] == r["groups"] == len(r["batches"]) == groups, "batch count")
    done = 0
    for row in r["batches"]:
        require(row["units"] == min(width, total - done) and row["total"] == total, "batch width")
        done += row["units"]
        require(row["done"] == done and 0 < row["seconds"] < math.inf, "batch sequence")
    require(done == r["done"] == r["total"] == total, "coverage")


def audit():
    path = HERE / "manifest.json"
    require(sha(path) == MANIFEST_SHA, "reference manifest digest")
    m = read(path)
    for name, digest in m["files"].items():
        require(sha(HERE / name) == digest, "file digest: " + name)
    provenance = read(ARCHIVE.parent / "provenance-public.json")
    require(sha(ARCHIVE) == m["proof"] == provenance["proof_archive_sha256"], "root archive")
    require(provenance["source_commit"] == m["source_commit"] and
            provenance["root_sha256"] == m["external"]["FiniteGridERH.olean"], "root provenance")
    r, supervisor = read(HERE / "result.json"), read(HERE / "latest.json")
    validate(r, m)
    require(supervisor["session"] == m["session"] and all(supervisor[k] == v for k, v in r.items()),
            "worker/supervisor disagreement")
    validate(read(HERE / "addition-control.json"), m, demo=True)
    label = read(HERE / "isolated-label.json")
    accepted(label, LABEL, m)
    require(label["compiled"] is True and label["archiveMatch"] is True and
            label["checkedPrimaries"] == label["primaryNames"] == 2535, "isolated label")
    events = [line.split(",", 1)[0].lstrip("{") for line in
              (HERE / "console.log").read_text(encoding="utf-8").splitlines()]
    expected = ["START", "IMPORTING", "CHECKING"]
    for i in range(1, 35):
        expected.append("TRANSLATING_BATCH")
        if i == 33:
            expected.append("LEAN_RELEASED")
        expected.extend(["CHECKING_BATCH", "CHECKING_BATCH"])
    require(events == expected + ["CHECKED_ENVIRONMENT", "TYPE_THEORY_ACCEPTED"], "kernel log")
    return m


if __name__ == "__main__":
    audit()
    print("PASS  Recorded Wolfram result, controls, hashes and 34 batches (161882 names).")
    print("Evidence audit only. No Wolfram kernel started.")
