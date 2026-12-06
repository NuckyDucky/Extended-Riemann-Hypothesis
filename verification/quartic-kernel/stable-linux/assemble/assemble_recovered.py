"""Select, authenticate and join the original Linux quartic producer receipts."""

import argparse
from datetime import datetime, timezone
from hashlib import file_digest, sha256
import importlib.util
import json
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import time
from zipfile import ZipFile


REPOSITORY = "NuckyDucky/Extended-Riemann-Hypothesis"
REPOSITORY_ID = 1462104044
ORIGIN = "54d1dcf9610e18b418ebc24e79a233cc03dbb877"
ORIGIN_RUN = 47307338355
RECOVERY = "8d45b236947e3e4a555b227b021ec2cce23fd5d9"
RECOVERY_RUN = 47316141837
RECOVERY_DRIVER = "601bbfbb1241f09a1860207eadb5eb91f0fb45a9166c5b6de7d613766c7f478e"
FOUNDATION = 15828256045
FOUNDATION_JOB = 144953576636
FOUNDATION_DIGEST = "sha256:90982ac4077f8fe6efe799e8b73e271b9ba82bbbb253de9c998bf14aa9da1c7a"
FAILED_JOB = 144957528909
SHARD = "prefix-03"
PLAN_SHA = "09918f38622fbe6e71850441695bb600463c149c73664d3968dbc105dcc62696"
FULL = "verification/quartic-kernel/stable-linux/full"
PREFIX = f"quartic-435-linux-shard-{ORIGIN}-"
FOUNDATION_NAME = f"quartic-435-linux-foundation-{ORIGIN}"
ROOTS = ["QuarticVerifiedKernel", "QuarticStageCertificate", "QuarticCrossAnalysis",
         "StageAudit", "QuarticDirectSign", "Smoke"]
COMMITMENTS = {
    ORIGIN_RUN: (ORIGIN, ".github/workflows/quartic-435-linux-full.yml"),
    RECOVERY_RUN: (RECOVERY, ".github/workflows/quartic-435-linux-recovery-prefix03.yml"),
}
DIGEST = re.compile(r"sha256:[a-f0-9]{64}")
GIB = 1024 ** 3
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FINAL_SOURCE_FIXES = {
    "QuarticStageCertificate": (
        "d29f1d3c87c478d256b4b3926cfd8c06822634c3daf64cdd9687bfd4e0a47c44",
        "62053d59f36689fafa9d24f811258dd1ca4131de14e7517ee8bbb8fdbdda6779",
        b"  simpa [J, pack, Quaternion.mul_imK] using congrArg Neg.neg him",
        b"  change (J * pack (QuarticSignedOrders.full (_root_.GaussianSideSign.point a t))\n"
        b"      (HiddenQuarticQuaternion.total (_root_.GaussianSideSign.point a t))).imK =\n"
        b"        -(a*t*_root_.GaussianSideIntegral.slope QuarticKernel.kernel a t)\n"
        b"  simpa [J, pack, Quaternion.imK_mul] using congrArg Neg.neg him",
    ),
    "QuarticCrossAnalysis": (
        "11cc2d51c0eaa31b1262e999b571c3f724553a5f84c7fa8d471bebc39544662c",
        "916d0a3b3bda94556dd11869a3121f809703ba2313dd0373feb556b04acaca19",
        b"    simp [ij, ji, I, J, pack, Quaternion.mul_re, Quaternion.mul_imI,\n"
        b"      Quaternion.mul_imJ, Quaternion.mul_imK] <;> ring",
        b"    simp [ij, ji, I, J, pack] <;> ring",
    ),
    "QuarticHeightAssembly": (
        "8c38b060e380a9d81078932a72722f29f27c197645b099294fabc17a72d33a7d",
        "f5520271f199f6cd69982a8a632a078c8ab86e6bbbd5da45d33540a3a0dc4053",
        "  have hgeom : ‖w - GaussianDiskCount.rightCenter T‖ ≤ 31 / 2048 := hw".encode("utf-8"),
        ("  have hgeom : ‖w - GaussianDiskCount.rightCenter T‖ ≤ 31 / 2048 := by\n"
         "    simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hw").encode("utf-8"),
    ),
    "QuarticDirectSign": (
        "8d4a153c5f471448384192e0fbccd8d82a45af09a525043e17f95b835d31e33a",
        "c4f0bb4b523487c8e82e0c90312ac8785f764fb3e12d73f0dfc33c5213e742ec",
        b"  convert Integrable.piecewise hmeas ha.integrableOn hb.integrableOn using 1",
        ("  convert Integrable.piecewise (s := {x : ℝ | 27*x/100 ≤ 4})\n"
         "    hmeas.nullMeasurableSet ha.integrableOn hb.integrableOn using 1").encode("utf-8"),
    ),
}
COMPARATOR_INPUTS = {
    "CompareQuarticExportData.lean": "775b01e02e42d3ec16a393df18952bbc0787ba0acb3367d842d19c485c896232",
    "OriginalQuarticChallenge.lean": "25cace23461481ab13fbcff13619828b55e502c03cd23ec6509546c2fe7e9bd9",
    "PortedQuarticSolution.lean": "b302ee5ed0681a52faaddd5d287a0788c759ed7153a68b0afd645618bd5348e8",
    "comparator.json": "50be1ed87769582c9403abdc04dfd4e10b5a882a450249de04178f030f58940f",
    "quartic-old-statement-boundary.json": "9fdf51d502204283d8a47abf14be7c7325c7784b23023359c66fe2b244b0504f",
}
NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*")
AXIOMS = re.compile(r"(?m)^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
EXPORT_FILES = ("OriginalQuarticChallenge.ndjson", "PortedQuarticSolution.ndjson")
EXPORT_SEAL = "export-seal.json"
COMPARISON_LOG = "export-statements-and-axioms.log"
KERNEL_LOG = "solution-export-kernel.log"
LEAN_VERSION = "Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def load(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def canonical(data):
    return sha256(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def request_github(endpoint, output=None):
    command = ["gh", "api", f"repos/{REPOSITORY}/actions/{endpoint}"]
    for delay in (1, 3, 8, None):
        if output is not None:
            output.seek(0)
            output.truncate()
        result = subprocess.run(command, stdout=output if output is not None else subprocess.PIPE,
                                stderr=subprocess.PIPE)
        if result.returncode == 0:
            return result.stdout
        temporary = re.search(rb"\bHTTP (?:429|500|502|503|504)\b", result.stderr)
        if delay is None or not temporary:
            error = result.stderr.decode("utf-8", errors="replace").strip()
            raise RuntimeError(f"GitHub request failed for {endpoint}: {error}")
        print(f"GitHub returned {temporary.group().decode()} for {endpoint}. Retrying in {delay}s.",
              file=sys.stderr, flush=True)
        time.sleep(delay)


def github(endpoint):
    return json.loads(request_github(endpoint))


def checked_plan(path):
    require(digest(path) == PLAN_SHA, "The original Linux archive plan changed.")
    plan = load(path)
    shard_names = [row["id"] for row in plan["shards"]]
    require(len(shard_names) == len(set(shard_names)) == 44 and SHARD in shard_names
            and plan["final"]["roots"] == ROOTS, "Unexpected original matrix or final roots.")
    return plan


def run_inventory(run_id, api):
    commit, workflow = COMMITMENTS[run_id]
    run = api(f"runs/{run_id}")
    require(run["id"] == run_id and run["head_sha"] == commit and run["path"] == workflow
            and run["repository"]["id"] == REPOSITORY_ID and run["head_repository"]["id"] == REPOSITORY_ID
            and run["run_attempt"] == 1, f"Unexpected run or attempt identity: {run_id}")
    jobs = api(f"runs/{run_id}/attempts/1/jobs?per_page=100")
    registry = api(f"runs/{run_id}/artifacts?per_page=100")
    require(jobs["total_count"] == len(jobs["jobs"]) and registry["total_count"] == len(registry["artifacts"]),
            f"Incomplete registry response: {run_id}")
    by_job = {}
    by_artifact = {}
    for job in jobs["jobs"]:
        name = job["name"]
        require(name not in by_job and job["run_id"] == run_id and job["head_sha"] == commit
                and job["run_attempt"] == 1, f"Unexpected job identity: {run_id}/{name}")
        by_job[name] = job
    for artifact in registry["artifacts"]:
        name = artifact["name"]
        require(name not in by_artifact, f"Duplicate artifact name: {run_id}/{name}")
        by_artifact[name] = artifact
    return {"run": run, "jobs": by_job, "artifacts": by_artifact}


def accept_artifact(artifact, run_id, now):
    origin = artifact["workflow_run"]
    require(not artifact["expired"] and datetime.fromisoformat(artifact["expires_at"]) > now,
            f"Artifact has expired: {artifact['name']}")
    require(origin["id"] == run_id and origin["head_sha"] == COMMITMENTS[run_id][0]
            and origin["repository_id"] == REPOSITORY_ID and origin["head_repository_id"] == REPOSITORY_ID,
            f"Artifact belongs to a different checked run: {artifact['name']}")
    require(isinstance(artifact["id"], int) and artifact["id"] > 0 and artifact["size_in_bytes"] > 0
            and DIGEST.fullmatch(artifact["digest"] or ""), f"Missing artifact byte identity: {artifact['name']}")


def selection(plan, api=github, now=None):
    origin = run_inventory(ORIGIN_RUN, api)
    recovery = run_inventory(RECOVERY_RUN, api)
    now = now or datetime.now(timezone.utc)
    required = [(ORIGIN_RUN, origin, "foundation", FOUNDATION_NAME, "foundation")]
    for row in plan["shards"]:
        name = row["id"]
        if name == SHARD:
            required.append((RECOVERY_RUN, recovery, "prefix-03", PREFIX + name, name))
        else:
            required.append((ORIGIN_RUN, origin, f"generated ({name})", PREFIX + name, name))
    failed = origin["jobs"].get(f"generated ({SHARD})")
    require(failed is not None and failed["id"] == FAILED_JOB and failed["conclusion"] == "failure",
            "The original failed job did not match the recovered assignment.")
    ready = []
    pending = []
    failed_producers = []
    for run_id, inventory, job_name, artifact_name, role in required:
        job = inventory["jobs"].get(job_name, {})
        artifact = inventory["artifacts"].get(artifact_name)
        completed = job.get("status") == "completed"
        if completed and job.get("conclusion") != "success":
            failed_producers.append({"role": role, "jobId": job["id"], "conclusion": job["conclusion"]})
        elif completed and artifact:
            accept_artifact(artifact, run_id, now)
            ready.append({"role": role, "runId": run_id, "jobId": job["id"], "artifact": artifact})
        else:
            pending.append({"role": role, "jobId": job.get("id"), "status": job.get("status"),
                            "artifactPresent": artifact is not None})
    foundation = next((item for item in ready if item["role"] == "foundation"), None)
    require(foundation is not None and foundation["jobId"] == FOUNDATION_JOB
            and foundation["artifact"]["id"] == FOUNDATION and foundation["artifact"]["digest"] == FOUNDATION_DIGEST,
            "The exact checked foundation receipt is missing.")
    identifiers = [item["artifact"]["id"] for item in ready]
    require(len(identifiers) == len(set(identifiers)), "A ZIP cannot provide two different assignments.")
    return {"originalRun": ORIGIN_RUN, "originalCommit": ORIGIN, "recoveryRun": RECOVERY_RUN,
            "recoveryCommit": RECOVERY, "planSha256": PLAN_SHA, "snapshotUtc": now.isoformat(),
            "expectedProducerArtifacts": len(required), "ready": ready, "pending": pending,
            "failedProducers": failed_producers,
            "readyZipBytes": sum(item["artifact"]["size_in_bytes"] for item in ready),
            "earliestReadyExpirationUtc": min(item["artifact"]["expires_at"] for item in ready)}


def extract(zip_path, destination, artifact):
    require(zip_path.stat().st_size == artifact["size_in_bytes"]
            and "sha256:" + digest(zip_path) == artifact["digest"],
            f"The downloaded ZIP differs from the GitHub registry: {artifact['name']}")
    with ZipFile(zip_path) as archive:
        rows = archive.infolist()
        names = set()
        for member in rows:
            name = member.filename.removesuffix("/")
            scope = name.split("/")
            require(name not in names and not set(scope) & {"", ".", ".."}
                    and "\\" not in name and ":" not in name
                    and not stat.S_ISLNK(member.external_attr >> 16)
                    and (scope[0] in {"objects", "logs", "receipts"} or
                         (len(scope) == 1 and scope[0] in {"bundle.json", "recovery.json"})),
                    f"Unexpected ZIP member: {name}")
            names.add(name)
        expanded_bytes = sum(member.file_size for member in rows)
        require(shutil.disk_usage(destination.parent).free >= expanded_bytes + GIB,
                f"Disk headroom is insufficient for {artifact['name']} ({expanded_bytes} bytes expanded).")
        destination.mkdir()
        archive.extractall(destination)
    return expanded_bytes


def fetch(snapshot, plan, root):
    required = {item["id"] for item in plan["shards"]} | {"foundation"}
    entries = snapshot["ready"]
    require(len(entries) == 45 and {item["role"] for item in entries} == required
            and not snapshot["pending"] and not snapshot["failedProducers"]
            and snapshot["planSha256"] == PLAN_SHA and snapshot["originalRun"] == ORIGIN_RUN
            and snapshot["originalCommit"] == ORIGIN and snapshot["recoveryRun"] == RECOVERY_RUN
            and snapshot["recoveryCommit"] == RECOVERY, "Cannot fetch an incomplete producer set.")
    root.mkdir()
    (root / "shards").mkdir()
    for entry in entries:
        role = entry["role"]
        run_id = RECOVERY_RUN if role == SHARD else ORIGIN_RUN
        artifact = entry["artifact"]
        accept_artifact(artifact, run_id, datetime.now(timezone.utc))
        destination = root / "foundation" if role == "foundation" else root / "shards" / (PREFIX + role)
        expected_name = FOUNDATION_NAME if role == "foundation" else destination.name
        require(entry["runId"] == run_id and artifact["name"] == expected_name,
                f"Unexpected artifact role: {role}")
        if role == "foundation":
            require(artifact["id"] == FOUNDATION and artifact["digest"] == FOUNDATION_DIGEST
                    and entry["jobId"] == FOUNDATION_JOB, "The selected foundation changed.")
        require(shutil.disk_usage(root).free >= artifact["size_in_bytes"] + GIB,
                f"Disk headroom is insufficient for downloading {role}.")
        zip_path = root / "artifact.zip"
        with zip_path.open("xb") as output:
            request_github(f"artifacts/{artifact['id']}/zip", output)
        entry["expandedBytes"] = extract(zip_path, destination, artifact)
        zip_path.unlink()
        print(f"Verified ZIP for {role}: {entry['expandedBytes']:,} bytes expanded", flush=True)
        if role == "foundation":
            write(root / "foundation-info.json", artifact)
    require(len({entry["artifact"]["id"] for entry in entries}) == len(entries), "Duplicate input archives.")
    foundation = load(root / "foundation" / "bundle.json")
    for entry in entries:
        role = entry["role"]
        if role == "foundation":
            continue
        destination = root / "shards" / (PREFIX + role)
        bundle = load(destination / "bundle.json")
        require(bundle["role"] == role and bundle["identity"] == foundation["identity"]
                and bundle["foundationManifestSha256"] == foundation["manifestSha256"],
                f"Wrong producer role, identity or common foundation for {role}.")
        entry["manifestSha256"] = bundle["manifestSha256"]
        if role == SHARD:
            record = load(destination / "recovery.json")
            require(record["recoveryWorkflowCommit"] == RECOVERY and record["recoveryDriverSha256"] == RECOVERY_DRIVER
                    and record["originRun"] == ORIGIN_RUN and record["recoveredShardManifestSha256"] == bundle["manifestSha256"],
                    "Recovery metadata does not match the exact accepted run, driver and shard.")
    snapshot["foundationManifestSha256"] = foundation["manifestSha256"]
    snapshot["expandedBytes"] = sum(entry["expandedBytes"] for entry in entries)
    snapshot["producerSnapshotSha256"] = canonical(snapshot)
    write(root / "verified-artifacts.json", snapshot)


def comparator_targets(plan):
    base = Path(__file__).resolve().parent
    for name, expected in COMPARATOR_INPUTS.items():
        require(digest(base / name) == expected, f"The exact old-statement input changed: {name}")
    config = load(base / "comparator.json")
    statements = load(base / "quartic-old-statement-boundary.json")
    rows = {row["path"]: row for phase in ("foundation", "final") for row in plan[phase]["modules"]}
    targets = config["theorem_names"]
    require(len(targets) == len(set(targets)) == 14 and all(NAME.fullmatch(name) for name in targets)
            and targets == [row["compareAs"] for row in statements["originalTargets"]]
            and set(config["permitted_axioms"]) == STANDARD_AXIOMS and not config["definition_names"]
            and statements["sixWorkspaceImports"] == ROOTS and statements["archiveHash"] == plan["archive"]["sha256"],
            "The comparator scope differs from the exact 14 original theorem declarations.")
    for record in statements["originalTargets"]:
        require(rows[record["source"]]["sourceSha256"] == record["archivedGitSourceSha256"]
                and sha256(record["originalType"].encode()).hexdigest() == record["originalTypeSha256"],
                f"Original proof source or statement bytes differ for {record['oldStatement']}.")
    return targets


def final_source_overlay(producer, graph):
    plan, rows, sources, external, foundation, matrix, final = graph
    final_names = {row["module"] for row in final}
    producer_names = {row["module"] for phase in [foundation, *matrix.values()] for row in phase}
    require(len(final) == 102 and FINAL_SOURCE_FIXES.keys() <= final_names
            and not FINAL_SOURCE_FIXES.keys() & producer_names,
            "Only exact final consumer modules may have a new compatibility overlay.")
    adapted_rows = dict(rows)
    adapted_sources = dict(sources)
    for name, (archived, effective, old, new) in FINAL_SOURCE_FIXES.items():
        row = rows[name]
        original = sources[name]
        require(row["path"] == f"verification/quartic-kernel/source/{name}.lean"
                and name not in plan["overlays"] and "member" not in row
                and row["sourceSha256"] == row["effectiveSourceSha256"] == archived
                and sha256(original).hexdigest() == archived and original.count(old) == 1,
                f"The exact original final proof body differs: {name}")
        adapted = original.replace(old, new, 1)
        require(sha256(adapted).hexdigest() == effective
                and producer.checked.imports(adapted) == producer.checked.imports(original),
                f"The stable proof compatibility bytes or imports differ: {name}")
        adapted_rows[name] = dict(row, effectiveSourceSha256=effective)
        adapted_sources[name] = adapted
        print(f"Final proof compatibility only: {name} {archived} -> {effective}", flush=True)
    return plan, adapted_rows, adapted_sources, external, foundation, matrix, final


def final_overlay_receipt(final_dir):
    accepted = load(final_dir / "accepted.json")
    require(accepted["identity"]["planSha256"] == PLAN_SHA,
            "The final proof receipts do not name the pinned producer plan.")
    modules = {}
    for name, (archived, effective, _, _) in FINAL_SOURCE_FIXES.items():
        path = final_dir / "receipts" / f"{name}.json"
        record = load(path)
        expected_hash = accepted["mergedGraph"]["receipts"][name]
        require(digest(path) == expected_hash and record["module"] == name
                and record["archivedSourceSha256"] == archived and record["sourceSha256"] == effective
                and record["objectSha256"] == accepted["mergedGraph"]["objects"][name]
                and record["buildAttempts"][-1]["exitCode"] == 0
                and record["replayAttempts"][-1]["exitCode"] == 0
                and record["replayAttempts"][-1]["namedKernelReplay"] is True,
                f"The final object graph did not replay the exact compatibility source: {name}")
        modules[name] = {key: record[key] for key in ("archivedSourceSha256", "sourceSha256", "objectSha256")}
        modules[name]["receiptSha256"] = expected_hash
    return {"originalPlanSha256": PLAN_SHA, "modules": modules}


def assemble_final(repo, inputs, work, recovery_driver):
    recovery_driver = recovery_driver.resolve(strict=True)
    require(digest(recovery_driver) == RECOVERY_DRIVER, "The pinned producer recovery driver changed.")
    spec = importlib.util.spec_from_file_location("checked_quartic_recovery", recovery_driver)
    recovery = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(recovery)
    foundation = inputs / "foundation"
    recovery.verified_workflow_artifact(inputs / "foundation-info.json", FOUNDATION,
                                        FOUNDATION_DIGEST.removeprefix("sha256:"), "foundation")
    producer = recovery.original_producer(repo)
    graph = final_source_overlay(producer, producer.checked_graph(repo))
    recovery.assemble(producer, repo, work, graph, foundation, inputs / "shards")
    write(work / "final-source-overlay.json", final_overlay_receipt(work))


def comparison_archive(final_dir, producer_receipt):
    accepted = load(final_dir / "accepted.json")
    producer = load(producer_receipt)
    require(len(producer["ready"]) == producer["expectedProducerArtifacts"] == 45
            and not producer["pending"] and not producer["failedProducers"]
            and producer["planSha256"] == PLAN_SHA
            and producer["producerSnapshotSha256"] == canonical({
                key: value for key, value in producer.items() if key != "producerSnapshotSha256"
            })
            and accepted["modules"] == 7106 and accepted["roots"] == ROOTS
            and accepted["mergedGraphSha256"] == canonical(accepted["mergedGraph"])
            and accepted["mergedGraph"]["inputBundles"]["foundation"] == producer["foundationManifestSha256"]
            and {entry["role"]: entry["manifestSha256"] for entry in producer["ready"] if entry["role"] != "foundation"}
                == {role: h for role, h in accepted["mergedGraph"]["inputBundles"].items() if role != "foundation"},
            "The final archive did not consume the exact verified producer bundle set.")
    compatibility = final_dir / "final-source-overlay.json"
    require(load(compatibility) == final_overlay_receipt(final_dir),
            "The final checked compatibility receipt differs from its replayed object graph.")
    return {"archiveAcceptedSha256": digest(final_dir / "accepted.json"),
            "mergedGraphSha256": accepted["mergedGraphSha256"],
            "producerSnapshotSha256": producer["producerSnapshotSha256"],
            "finalSourceOverlaySha256": digest(compatibility)}


def comparison_export_scope(plan, final_dir, compared, producer_receipt):
    targets = comparator_targets(plan)
    archive = comparison_archive(final_dir, producer_receipt)
    version = (compared / "export-lean-version.log").read_text(encoding="utf-8").strip()
    require(version == LEAN_VERSION, "Wrong official Lean installation for the authored exports.")
    binary_log = (compared / "export-toolchain-sha256.log").read_text(encoding="ascii").splitlines()
    binaries = dict(tuple(reversed(line.split())) for line in binary_log
                    if re.fullmatch(r"[0-9a-f]{64}  (?:lean|leanexport|leanchecker)", line))
    require(len(binary_log) == 3 and set(binaries) == {"lean", "leanexport", "leanchecker"},
            "The export and replay binaries do not have complete SHA-256 identities.")
    return {**archive, "lean": version, "comparatorInputs": COMPARATOR_INPUTS,
            "toolchainBinarySha256": binaries,
            "theoremTargets": targets, "permittedAxioms": sorted(STANDARD_AXIOMS)}


def export_file_identity(directory, name):
    path = directory / name
    require(path.is_file() and not path.is_symlink() and path.stat().st_size > 0,
            f"Expected the trusted nonempty authored export: {name}")
    return {"bytes": path.stat().st_size, "sha256": digest(path)}


def seal_exports(plan, final_dir, compared, producer_receipt):
    seal = compared / EXPORT_SEAL
    require(not seal.exists(), "Refusing to overwrite an existing export checkpoint.")
    scope = comparison_export_scope(plan, final_dir, compared, producer_receipt)
    exports = {name: export_file_identity(compared, name) for name in EXPORT_FILES}
    write(seal, {**scope, "exports": exports})
    for name in EXPORT_FILES:
        (compared / name).chmod(stat.S_IRUSR)
    print(f"Sealed {len(scope['theoremTargets'])} named targets in two authored exports.", flush=True)


def check_exports(plan, final_dir, compared, producer_receipt, *, solution_only=False):
    seal = load(compared / EXPORT_SEAL)
    scope = comparison_export_scope(plan, final_dir, compared, producer_receipt)
    require({key: val for key, val in seal.items() if key != "exports"} == scope
            and set(seal["exports"]) == set(EXPORT_FILES),
            "The export checkpoint scope differs from the exact checked archive and controls.")
    names = EXPORT_FILES[1:] if solution_only else EXPORT_FILES
    for name in names:
        require(seal["exports"][name] == export_file_identity(compared, name),
                f"The authenticated export bytes changed: {name}")
    return seal


def comparator_receipt(plan, final_dir, compared, producer_receipt):
    seal = check_exports(plan, final_dir, compared, producer_receipt)
    targets = seal["theoremTargets"]
    reports = {}
    for alias in ("OriginalQuarticChallenge", "PortedQuarticSolution"):
        report = AXIOMS.findall((compared / f"{alias}.axioms.log").read_text(encoding="utf-8"))
        factors = {name: sorted(part.strip() for part in raw.split(",") if part.strip())
                   if raw else [] for name, raw in report}
        require(set(factors) == set(targets) and len(report) == len(targets)
                and all(set(facts) <= STANDARD_AXIOMS for facts in factors.values()),
                f"Missing or nonstandard transitive axioms for {alias}.")
        reports[alias] = factors
    checks = {
        "statementAndAxiomComparison": (COMPARISON_LOG, f"QUARTIC_EXPORT_STATEMENTS_AND_AXIOMS_OK {len(targets)}",
                                        ["Lake.Check.compareAt", "Lake.Check.checkAxioms"]),
        "solutionKernelReplay": (KERNEL_LOG, "QUARTIC_SOLUTION_EXPORT_KERNEL_OK",
                                 ["leanchecker --silent --from-export"]),
    }
    verdicts = {}
    for kind, (name, marker, entry_points) in checks.items():
        path = compared / name
        require(path.read_text(encoding="utf-8").splitlines().count(marker) == 1,
                f"The exact successful data-check marker is missing: {kind}.")
        verdicts[kind] = {"entryPoints": entry_points, "exitCode": 0, "logSha256": digest(path)}
    verdicts["solutionKernelReplay"]["solutionExportSha256"] = seal["exports"][EXPORT_FILES[1]]["sha256"]
    proof_files = [*EXPORT_FILES, "OriginalQuarticChallenge.axioms.log", "PortedQuarticSolution.axioms.log",
                   COMPARISON_LOG, KERNEL_LOG]
    result = {**comparison_archive(final_dir, producer_receipt),
              "comparatorInputs": COMPARATOR_INPUTS, "theorems": reports,
              "exportCheckpointSha256": digest(compared / EXPORT_SEAL), "sealedExports": seal["exports"],
              "dataVerification": verdicts,
              "proofFileSha256": {name: seal["exports"][name]["sha256"] if name in EXPORT_FILES
                                  else digest(compared / name) for name in proof_files}}
    write(compared / "accepted-comparison.json", result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["inspect", "fetch", "assemble", "targets", "seal-exports",
                                          "check-exports", "check-solution-export", "comparison-receipt"])
    parser.add_argument("--plan", type=Path, required=True)
    parser.add_argument("--snapshot", type=Path)
    parser.add_argument("--root", type=Path)
    parser.add_argument("--final", type=Path)
    parser.add_argument("--compared", type=Path)
    parser.add_argument("--repo", type=Path)
    parser.add_argument("--recovery-driver", type=Path)
    args = parser.parse_args()
    plan = checked_plan(args.plan)
    comparison_actions = {"seal-exports", "check-exports", "check-solution-export", "comparison-receipt"}
    if args.action in {"inspect", "fetch", *comparison_actions} and args.snapshot is None:
        parser.error(f"{args.action} requires --snapshot")
    if args.action == "targets":
        print("\n".join(comparator_targets(plan)))
    elif args.action == "assemble":
        if None in (args.repo, args.root, args.final, args.recovery_driver):
            parser.error("assemble requires --repo, --root, --final and --recovery-driver")
        repo = args.repo.resolve(strict=True)
        require(args.plan.resolve(strict=True) == (repo / FULL / "plan.json").resolve(strict=True),
                "Assembly must use the original checkout's pinned producer plan.")
        assemble_final(repo, args.root.resolve(strict=True), args.final.resolve(), args.recovery_driver)
    elif args.action in comparison_actions:
        if args.final is None or args.compared is None:
            parser.error(f"{args.action} requires --final and --compared")
        if args.action == "seal-exports":
            seal_exports(plan, args.final, args.compared, args.snapshot)
        elif args.action == "comparison-receipt":
            comparator_receipt(plan, args.final, args.compared, args.snapshot)
        else:
            check_exports(plan, args.final, args.compared, args.snapshot,
                          solution_only=args.action == "check-solution-export")
    elif args.action == "inspect":
        data = selection(plan)
        write(args.snapshot, data)
        print(f"{len(data['ready'])}/45 producer artifacts ready. "
              f"{len(data['pending'])} pending, {len(data['failedProducers'])} producer failures.", flush=True)
        require(not data["pending"] and not data["failedProducers"], "The pinned producer set is still incomplete.")
    elif args.root is None:
        parser.error("fetch requires a new --root")
    else:
        fetch(load(args.snapshot), plan, args.root)


if __name__ == "__main__":
    main()

