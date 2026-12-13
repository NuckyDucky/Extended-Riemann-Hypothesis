"""Explicit checkpoint diagnostic for the two-line topology compiler repair.

Reuse only authenticated, source-built dependency artifacts from run 47972932602.
The original full clean workflow and all seven root/type/axiom/replay checks
remain separate. This driver never issues a fresh-campaign acceptance receipt.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import signal
import stat
import subprocess
import sys
import traceback
import zipfile

from run_fresh import FreshThetaAudit, base, serial, environment, EXPECTED_ROOTS, TOTAL_TARGET_COUNT

HERE = Path(__file__).resolve().parent
ORIGIN = "4e9c990ff74e7ec2f1aef4b46776b58dd9244651"
RUN = "47972932602"
ATTEMPT = "1"
FOUNDATION_SHA = "6f04ed8dd22f9e6bcfabb7f011a79ee32c9e868cb1c5f917e133d52b9d38d4b0"
THETA_SHA = "5ef699eaf3bd029a0b18af920de688146cdfef350fd33b590ff957a4cdf69467"
RECEIPT_SHA = "079c7c7836d0aaaa38a40f914f6201ab64bda1e5be65529e79dc8d4ad59995dd"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def unpack(archive, destination, size, sha):
    require(archive.stat().st_size == size and digest(archive) == sha,
            "Historical ZIP bytes differ: " + str(archive))
    destination.mkdir(parents=True, exist_ok=False)
    with zipfile.ZipFile(archive) as z:
        infos = z.infolist()
        names = set()
        for info in infos:
            path = PurePosixPath(info.filename)
            require(not path.is_absolute() and ".." not in path.parts and
                    "\\" not in info.filename and bool(path.parts) and
                    ":" not in path.parts[0] and info.filename not in names and
                    stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG, stat.S_IFDIR),
                    "Unsafe or duplicated archive member")
            names.add(info.filename)
        expanded = sum(info.file_size for info in infos)
        require(shutil.disk_usage(destination).free >= expanded + 5 * 1024**3,
                "Insufficient disk headroom to restore exact artifacts")
        z.extractall(destination)


class CheckpointThetaAudit(FreshThetaAudit):
    def verified_foundation(self):
        # The unchanged verifier checks the producing campaign, not the
        # current one. Only its isolated subprocess receives the original
        # campaign variables. Our current workflow identity is never altered.
        env = dict(os.environ, GITHUB_RUN_ID=RUN, GITHUB_RUN_ATTEMPT=ATTEMPT,
                   GITHUB_SHA=ORIGIN, EXPECTED_FOUNDATION_RECEIPT_SHA256=RECEIPT_SHA)
        command = [sys.executable, str(HERE.parent/"full-rebuild/environment.py"), "verify",
                   "--repo", str(self.repo), "--receipt", str(self.options.fresh_environment),
                   "--objects", str(self.options.dependency_objects)]
        result = json.loads(subprocess.check_output(command, env=env, text=True))
        require(result.get("accepted") is True and result.get("runId") == RUN and
                result.get("runAttempt") == ATTEMPT and result.get("workflowSha") == ORIGIN and
                result.get("receiptSha256") == RECEIPT_SHA and
                result.get("sourceCommit") == serial.SOURCE_COMMIT,
                "Historical source-built foundation identity differs")
        return result

    def mark_recovery(self):
        self.context.update(mode="theta-checkpoint-diagnostic",
                            selectedStage="checkpoint-seven",
                            freshRepoBuild=False, checkpointRestorationAllowed=True,
                            priorTheoremAcceptanceReused=False,
                            priorFoundationReused=True, fullCleanThetaAccepted=False,
                            proofAcceptanceIssued=False,
                            originalFailedRun=RUN, originalFailedCommit=ORIGIN)
        if "scope" in self.context:
            self.context["scope"].update(
                proofs="checkpoint continuation of the exact seven theta stages",
                dependencyReuse="authenticated completed historical foundation and unchanged dependency objects",
                acceptance="diagnostic only; full clean acceptance is not issued",
                freshTargets="all seven adapter sources rebuilt and re-audited; no old adapter objects restored")
        if "freshFoundation" in self.context:
            self.context["historicalFoundation"] = self.context.pop("freshFoundation")

    def setup(self):
        # Initial memory policy must match the original successful compiler
        # configuration. Fail before any new expensive elaboration otherwise.
        mem = dict((line.split(":",1)[0], line.split(":",1)[1].strip())
                   for line in Path("/proc/meminfo").read_text().splitlines() if ":" in line)
        available = int(mem["MemAvailable"].split()[0]) // 1024
        cgroup = Path("/sys/fs/cgroup")
        if (cgroup/"memory.max").is_file() and (cgroup/"memory.current").is_file():
            cap = (cgroup/"memory.max").read_text().strip()
            if cap != "max":
                available = min(available, (int(cap)-int((cgroup/"memory.current").read_text()))//1048576)
        require(self.memory_mib == 11000 and available >= self.memory_mib + 2048,
                "Measured memory cannot support the original 11000 MiB compiler budget")
        super().setup()
        self.mark_recovery()
        plan = self.closure(self.roots)
        historical = self.options.historical_theta
        previous = json.loads((historical/"theta/manifest.json").read_text())
        require(previous["auditBranchCommit"] == ORIGIN and
                previous["freshFoundation"]["receiptSha256"] == RECEIPT_SHA and
                previous["completedStages"] == ["AbstractCharacter","Discriminant23Character",
                                               "Discriminant23FiniteIdeleCharacter"],
                "Historical checkpoint is not the recorded failed campaign")
        # Repack with the existing checkpoint implementation; restore excludes
        # new adapter objects and checks every source, option, import and hash.
        bundle = self.options.work/"completed-dependencies.zip"
        packed = base.checkpoint.pack(historical/"theta", historical/"theta-objects", bundle)
        require(packed is not None, "No completed theta dependencies")
        restored, report = base.checkpoint.restore(
            bundle, packed["archiveSha256"],
            {"head_sha":ORIGIN,"runId":RUN,"runAttempt":ATTEMPT,
             "originalArchiveSha256":THETA_SHA,"originalArtifactId":16145053385},
            plan, self.context, self.objects, self.memory_mib, serial.imports)
        self.records.update(restored)
        self.context.update(checkpointRestoration=report,
                            reusedProjectObjects=bool(restored),
                            restoredDependencyCount=len(restored),
                            pendingModuleCount=len(plan)-len(restored))
        serial.save(self.evidence/"checkpoint-restoration.json", report)
        self.state("authenticated historical inputs restored; compiling all seven adapters")
        print("THETA_CHECKPOINT_RESTORED", len(restored), "of", len(plan), flush=True)

    def accept_stage(self, name, roots, replay_roots):
        # Preserve the exact new compiler/axiom/replay records without
        # generating an acceptance receipt for the clean campaign.
        targets = self.context["auditedDeclarations"][name]
        serial.save(self.evidence/"stage-diagnostics"/(name+".json"), {
            "accepted":False, "diagnosticStagePassed":True, "stage":name,
            "roots":list(roots), "axioms":{t:self.axioms[t] for t in targets},
            "replayedRoots":{m:self.records[m] for m in replay_roots},
            "historicalFoundationReceiptSha256":RECEIPT_SHA,
            "currentSourceCommit":self.context["auditBranchCommit"],
        })

    def run(self):
        self.setup()
        for stage,module,targets,_ in self.selected:
            planned=self.closure([module])
            unexpected=base.UNREQUESTED_PROOF_ROOTS.intersection(planned)
            unexpected.update(n for n in planned if n.startswith("ERH.StableCompactDirichlet"))
            require(not unexpected, "Unrelated proof roots entered theta closure")
            self.stage(stage,[module],targets,[module])
        self.command(["git","diff","--exit-code","--","lean-toolchain","lake-manifest.json","lakefile.toml"],
                     "fixed-config-unchanged")
        require(len(self.axioms)==TOTAL_TARGET_COUNT and
                all(self.records[m].get("replayLogSha256") for m in EXPECTED_ROOTS),
                "Incomplete target/replay inventory")
        self.state("checkpoint diagnostic complete")
        serial.save(self.evidence/"checkpoint-diagnostic-complete.json", {
            "schema":"erh-theta-checkpoint-continuation-v1", "accepted":False,
            "diagnosticPassed":True, "fullCleanThetaAccepted":False,
            "originalFailedRun":RUN,"originalFailedCommit":ORIGIN,
            "currentSourceCommit":self.context["auditBranchCommit"],
            "restoredDependencies":self.context["restoredDependencyCount"],
            "all87TargetsAudited":True,"allSevenAdaptersReplayed":True,
            "axioms":self.axioms, "completedStages":self.completed,
            "priorFoundationReceiptSha256":RECEIPT_SHA})
        print("THETA_CHECKPOINT_DIAGNOSTIC_COMPLETE", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("repo","changes","evidence","objects","work","foundation-zip","theta-zip"):
        parser.add_argument("--"+key, type=Path, required=True)
    parser.add_argument("--time-budget-seconds",type=int,default=18000)
    parser.add_argument("--reserve-seconds",type=int,default=900)
    args=parser.parse_args()
    args.work=args.work.resolve()
    args.work.mkdir(parents=True,exist_ok=False)
    foundation=args.work/"foundation"
    previous=args.work/"previous-theta"
    unpack(args.foundation_zip,foundation,2738952374,FOUNDATION_SHA)
    unpack(args.theta_zip,previous,182169347,THETA_SHA)
    args.fresh_environment=foundation/"foundation-receipt.json"
    args.dependency_objects=foundation/"dependency-objects"
    args.historical_theta=previous
    audit=CheckpointThetaAudit(args)
    try:
        audit.run()
    except BaseException as error:
        audit.mark_recovery()
        audit.context["error"]=str(error)
        audit.state("checkpoint diagnostic incomplete")
        (audit.evidence/"failure.txt").write_text(traceback.format_exc())
        raise


if __name__=="__main__":
    def interrupted(signum, frame):
        raise TimeoutError("Checkpoint diagnostic interrupted")
    signal.signal(signal.SIGTERM, interrupted)
    main()
