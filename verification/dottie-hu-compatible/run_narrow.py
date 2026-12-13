"""Authenticate prior Hu replays; compile new narrow consumers, never reissue Hu.

No original verifier is modified. The conditional theorem is compiled first.
The actual Hu object is then restored with the existing byte-exact verifier and
its prior four-owner replay receipt, and only the NEW consumer is replayed.
No full Dottie or height-31 acceptance can be issued here.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import traceback
import zipfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "dottie-finite-height-bridge"))
import run_bridge as bridge
import consumer_preflight as gate
import fetch_provider as provider
import prepare_auth_root as auth

CONDITIONAL = "HuDottieFiniteConditional"
ACTUAL = "HuDottieFiniteRightEdge"
PRIOR_RUN = 47926841845
PRIOR_JOB = 147004490288
PRIOR_COMMIT = "6c23422d9df146b4c326233dbd42315379f68ec1"
PRIOR_ARTIFACT = 16110166778
PRIOR_BYTES = 89036
PRIOR_SHA = "d1528597e4d803418ea517525c26a31ee3f38a7c25acece04261f80574523cc4"
PRIOR_RECEIPT = "dottie-hu-evidence/stage-acceptance/HuProvider.json"
PRIOR_RECEIPT_SHA = "f45aba2c8a4b82820180b62f7285ff21733ac6e810b70f16b6534a57bdb52fb9"
HEC = "HeckeSevenEighths.heckeL_zeroFree"
CONDITIONAL_TARGETS = (
    "FieldTarget.eq_mixedThetaContinuation_of_right_match",
    "FieldTarget.hu_trivial_term_eq",
    "FieldTarget.mixedThetaContinuation_ne_zero_of_HuStatement",
)
ACTUAL_TARGETS = (
    HEC,
    "FieldTarget.mixedThetaContinuation_ne_zero_above_seven_eighths",
    "FieldTarget.discriminant23_character_ne_zero_above_seven_eighths",
)

def require(ok, message):
    gate.require(ok, message)

def prior_receipt(work, manifest, audit):
    meta = provider.get_json("actions/artifacts/" + str(PRIOR_ARTIFACT))
    run = provider.get_json("actions/runs/" + str(PRIOR_RUN))
    jobs = provider.get_json("actions/runs/" + str(PRIOR_RUN) + "/attempts/1/jobs")
    origin = meta.get("workflow_run", {})
    require(meta["id"] == PRIOR_ARTIFACT and not meta["expired"] and
            meta["size_in_bytes"] == PRIOR_BYTES and meta["digest"] == "sha256:" + PRIOR_SHA and
            origin.get("id") == PRIOR_RUN and origin.get("head_sha") == PRIOR_COMMIT and
            origin.get("repository_id") == origin.get("head_repository_id") == provider.REPOSITORY_ID,
            "Prior Hu evidence artifact identity differs")
    require(run["id"] == PRIOR_RUN and run["head_sha"] == PRIOR_COMMIT and
            run["status"] == "completed" and run["conclusion"] == "failure" and
            run["repository"]["id"] == provider.REPOSITORY_ID,
            "Prior consumer run identity changed")
    selected = [j for j in jobs["jobs"] if j["id"] == PRIOR_JOB]
    require(len(selected) == 1 and selected[0]["conclusion"] == "failure" and
            selected[0]["head_sha"] == PRIOR_COMMIT,
            "Prior consumer job identity changed")
    archive = work / "prior-hu-stage.zip"
    with archive.open("wb") as stream:
        subprocess.run(["gh", "api",
                        "repos/" + provider.REPO + "/actions/artifacts/" +
                        str(PRIOR_ARTIFACT) + "/zip"], stdout=stream, check=True)
    require(archive.stat().st_size == PRIOR_BYTES and gate.checksum(archive) == PRIOR_SHA,
            "Prior stage evidence ZIP digest mismatch")
    with zipfile.ZipFile(archive) as z:
        members = z.namelist()
        require(members.count(PRIOR_RECEIPT) == 1, "Missing or duplicate prior Hu stage")
        raw = z.read(PRIOR_RECEIPT)
    require(bridge.digest_bytes(raw) == PRIOR_RECEIPT_SHA,
            "Prior Hu stage receipt bytes changed")
    receipt = json.loads(raw)
    require(receipt["accepted"] is True and receipt["stage"] == "HuProvider" and
            receipt["auditedCommit"] == bridge.SOURCE_COMMIT and
            receipt["auditBranchCommit"] == PRIOR_COMMIT and
            receipt["lean"] == audit.context["lean"] and
            receipt["mathlib"] == audit.context["mathlib"] and
            set(receipt["axioms"]) == {HEC} and
            set(receipt["axioms"][HEC]) == gate.STANDARD,
            "Prior stage theorem/environment acceptance differs")
    require(set(receipt["independentReplay"]) == set(gate.MODULES),
            "Prior stage did not replay exactly the four Hu owners")
    for name in gate.MODULES:
        expected = {k: v["sha256"] for k,v in manifest["objects"][name].items()}
        old = receipt["independentReplay"][name]
        require(old["objects"] == expected and len(old["replayLogSha256"]) == 64,
                "Prior replay not bound to exact object family: " + name)
    (audit.evidence / "prior-HuProvider.json").write_bytes(raw)
    return receipt

def stage_owner(audit, manifest, name, source):
    record = manifest["objects"][name]
    for filename, expected in record.items():
        path = source / filename
        target = audit.objects / filename
        require(path.is_file() and not path.is_symlink() and not target.exists() and
                path.stat().st_size == expected["bytes"] and
                gate.checksum(path) == expected["sha256"],
                "Unverified or conflicting Hu object: " + filename)
        try:
            os.link(path, target)
        except OSError:
            shutil.copyfile(path, target)
        require(gate.checksum(target) == expected["sha256"], "Hu staging hash mismatch")
    audit.records[name] = {
        "kind": "authenticated-existing-Hu-owner-prior-replay",
        "priorReplayRun": PRIOR_RUN,
        "priorReplayReceiptSha256": PRIOR_RECEIPT_SHA,
        "providerRun": gate.HOSTED_RUN,
        "objects": {k: v["sha256"] for k,v in record.items()},
    }

def run(args):
    base = bridge.load_base_driver(args.changes)
    audit = base.Audit(args)
    audit.context["scope"] = {"narrowSupplierOnly": True, "fullDottieAccepted": False,
        "height31CountAccepted": False, "originalHuReplayRepeated": False,
        "broaderRayClassOwnerUnresolved": True}
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    try:
        audit.setup()
        provider.download(work / "provider-input")
        p = work / "provider-input/provider"
        m = gate.read_json(p / "object-manifest.json")
        receipt = gate.read_json(p / "provider-receipt.json")
        prior_receipt(work, m, audit)
        stage_owner(audit, m, gate.MODULES[0], p / "objects")
        for name in ("HuDottieRightMatch", CONDITIONAL, ACTUAL):
            src = HERE / "source" / (name + ".lean")
            audit.add(name, src, src.parent, "new-adapter")
        # Reuse the original restoration algorithm, including exact source,
        # import, semantic-option and transitive dependency checks. Its bounded
        # continuation gate is unchanged. Only the selected root changes.
        bridge.ROOT = CONDITIONAL
        bridge.restore(audit, args.checkpoint, base)
        audit.stage("NarrowConditional", [CONDITIONAL], CONDITIONAL_TARGETS,
                    ["HuDottieRightMatch", CONDITIONAL])
        # Fetch the large candidate only after the narrow conditional proof
        # has compiled and passed the existing type/axiom and replay gates.
        auth.compose(args.changes, args.repo, work / "hu-auth-root")
        candidate_script = args.changes / "verification/hu-declaration-probe/candidate_inputs.py"
        subprocess.run([sys.executable, str(candidate_script), str(work / "hu-auth-root"),
                        str(work / "candidate-input")], check=True)
        candidate_root = work / "candidate-input/bundle/quarantine"
        candidate = candidate_root / "HuTransportedCandidate.olean"
        result = gate.validate(receipt, m, p / "objects", candidate)
        require(result["readyForFreshDottieKernelChecks"] is True and
                result["externalCandidatePresentAndHashChecked"] is True and
                result["dottieProviderAccepted"] is False,
                "Exact original candidate was not authenticated")
        for name in gate.MODULES[1:]:
            stage_owner(audit, m, name,
                        candidate_root if name == gate.MODULES[1] else p / "objects")
        audit.context["priorHuStage"] = {"run": PRIOR_RUN, "artifact": PRIOR_ARTIFACT,
            "receiptSha256": PRIOR_RECEIPT_SHA, "originalProviderReissued": False}
        # The actual source closure is planned by the original driver; failure
        # to resolve any additional source stops the run instead of weakening it.
        pending = audit.closure([ACTUAL])
        require(len(pending) <= 30, "Unexpectedly broad finite supplier closure; inspect before rebuilding")
        audit.stage("NarrowActual", [ACTUAL], ACTUAL_TARGETS, [ACTUAL])
        for name in gate.MODULES:
            for filename, item in m["objects"][name].items():
                require(gate.checksum(audit.objects / filename) == item["sha256"],
                        "A previously replayed Hu object changed: " + filename)
        audit.command(["git", "diff", "--exit-code", "--", "lean-toolchain",
                       "lakefile.toml", "lake-manifest.json"], "fixed-config-unchanged")
        audit.state("narrow Hu-Dottie supplier checked")
        base.save(audit.evidence / "narrow-supplier-accepted.json", {
            "schema": "dottie-hu-narrow-supplier-v1", "accepted": True,
            "narrowSupplierOnly": True, "fullDottieAccepted": False,
            "height31CountAccepted": False, "originalHuReplayRepeated": False,
            "broaderRayClassOwnerUnresolved": True,
            "priorHuRun": PRIOR_RUN, "priorHuReceiptSha256": PRIOR_RECEIPT_SHA,
            "sourceCommit": bridge.SOURCE_COMMIT, "currentControl": os.environ.get("GITHUB_SHA"),
            "conditionalStage": gate.checksum(audit.evidence / "stage-acceptance/NarrowConditional.json"),
            "actualStage": gate.checksum(audit.evidence / "stage-acceptance/NarrowActual.json"),
            "actualSourceSha256": gate.checksum(HERE / "source" / (ACTUAL + ".lean")),
            "actualObjectSha256": gate.checksum(audit.objects / (ACTUAL + ".olean")),
        })
        print("NARROW_HU_DOTTIE_SUPPLIER_PASS height31=false", flush=True)
    except BaseException as error:
        audit.context["error"] = str(error)
        audit.state("narrow supplier incomplete")
        (audit.evidence / "failure.txt").write_text(traceback.format_exc(), encoding="utf-8")
        raise

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("repo", "changes", "evidence", "objects", "checkpoint", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    run(parser.parse_args())
