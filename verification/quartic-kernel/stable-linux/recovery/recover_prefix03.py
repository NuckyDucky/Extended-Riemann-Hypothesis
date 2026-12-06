"""Recover the exact prefix-03 assignment using the unchanged Linux proof producer."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


ORIGIN = "54d1dcf9610e18b418ebc24e79a233cc03dbb877"
ORIGIN_RUN = 47307338355
FAILED_JOB = 144957528909
FOUNDATION_ARTIFACT = 15828256045
FOUNDATION_DIGEST = "90982ac4077f8fe6efe799e8b73e271b9ba82bbbb253de9c998bf14aa9da1c7a"
FAILURE_ARTIFACT = 15829840582
FAILURE_DIGEST = "3780b9eb65b34c46e8f3d02f6bb1bdb88fde069af8ef7f4b31b7af70cb4ba28c"
ORIGINAL_PLAN = "09918f38622fbe6e71850441695bb600463c149c73664d3968dbc105dcc62696"
SHARD = "prefix-03"
TARGET = "KernelPrefixes.Block30"
TARGET_SOURCE = "3492830206037ebc3089988723068ea1906913fb11fe8d11720364177d76ec8b"
RECOVERY_ROOTS = {TARGET, "KernelPrefixes.Block35", "KernelPrefixes.Block81",
                  "KernelPrefixes.Block114", "KernelPrefixes.Block140"}
FAILED_OBJECTS = {"Block30.olean": "343c133cd43250039041142c9bbf1d1fc38866518b602fcf4202f3a65330160f"}
FAILED_REPLAY_LOGS = {
    5000: "b8c36b1fb5d74849640b00d9ada4e5a01655c8a37c122a63b8559d2ec9b0fb64",
    7500: "b8c36b1fb5d74849640b00d9ada4e5a01655c8a37c122a63b8559d2ec9b0fb64",
    10000: "df5531c78d08d1480abdfb7e2efdb5519a15d87a03449faf84fa5d26ca1b9811",
}
RECOVERY_CAP = 12500
REQUIRED_AVAILABLE_MIB = 14 * 1024


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def exact_failed_attempts(folder):
    record = read_json(folder / f"{TARGET}.replay-attempts.json")
    if record["module"] != TARGET or record["objectFiles"] != FAILED_OBJECTS:
        raise ValueError("The retained failed attempts describe a different compiled object.")
    attempts = record["attempts"]
    if [attempt["memoryMiB"] for attempt in attempts] != list(FAILED_REPLAY_LOGS):
        raise ValueError("The retained failed attempts have a different cap sequence.")
    for attempt in attempts:
        cap = attempt["memoryMiB"]
        name = f"{TARGET}.replay-M{cap}.log"
        log = folder / name
        if (attempt["exitCode"] != 1 or attempt["tstackKiB"] != 65536 or not attempt["kernelMemoryFailure"]
                or attempt["log"] != name or attempt["logSha256"] != FAILED_REPLAY_LOGS[cap]
                or digest(log) != FAILED_REPLAY_LOGS[cap]
                or not log.read_text(encoding="utf-8").rstrip().endswith("(kernel) excessive memory consumption detected")):
            raise ValueError(f"Retained failure log did not match the original typed diagnostic: {cap}")
    return attempts


def read_plan(path):
    if digest(path) != ORIGINAL_PLAN:
        raise ValueError("The original hosted sharding plan differs from the failed run.")
    plan = read_json(path)
    shard = next(item for item in plan["shards"] if item["id"] == SHARD)
    first = shard["members"][0]
    if (len(shard["members"]) != 181 or set(shard["roots"]) != RECOVERY_ROOTS
            or first["module"] != TARGET or first["sourceSha256"] != TARGET_SOURCE):
        raise ValueError("The exact failed assignment or its first original source changed.")
    return shard


def verified_workflow_artifact(path, artifact_id, expected_digest, component):
    info = read_json(path)
    expected_name = f"quartic-435-linux-{component}-{ORIGIN}"
    if component == "failure":
        expected_name += "-" + SHARD
    if (info["id"] != artifact_id or info["name"] != expected_name or info["digest"] != "sha256:" + expected_digest
            or info["expired"] or info["workflow_run"]["id"] != ORIGIN_RUN or info["workflow_run"]["head_sha"] != ORIGIN):
        raise ValueError(f"The GitHub registry returned a different {component} artifact.")


def memory_headroom():
    line = re.search(r"(?m)^MemAvailable:\s+(\d+) kB$", Path("/proc/meminfo").read_text(encoding="ascii"))
    if line is None:
        raise RuntimeError("Could not measure available Linux memory before the single elevated retry.")
    available = int(line[1]) // 1024
    if available < REQUIRED_AVAILABLE_MIB:
        raise RuntimeError(f"Elevated replay needs {REQUIRED_AVAILABLE_MIB} MiB available, measured {available} MiB.")
    return available


def original_producer(repo):
    head = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
    if head != ORIGIN:
        raise ValueError("Recovery must run the original failed-workflow checkout.")
    stable = repo / "verification/quartic-kernel/stable-linux/full"
    read_plan(stable / "plan.json")
    sys.path.insert(0, str(stable))
    import replay_shards as producer
    if Path(producer.__file__).resolve() != (stable / "replay_shards.py").resolve():
        raise ValueError("The recovered job must use the original producer code.")
    os.environ["GITHUB_SHA"] = ORIGIN
    return producer


def preserve_checkpoint(producer, graph, work, foundation, workflow_sha):
    _, rows, _, _, _, matrix, _ = graph
    checkpoint = work / "checkpoint-staging"
    receipt_dir = work / "receipts"
    if not receipt_dir.is_dir():
        return
    assigned = [row["module"] for row in matrix[SHARD]]
    actual = {file.stem for file in receipt_dir.glob("*.json")}
    if not actual:
        return
    names = assigned[:len(actual)]
    if actual != set(names):
        raise ValueError("The failed recovery left a noncontiguous or unassigned receipt set.")
    foundation_bundle = read_json(foundation / "bundle.json")
    known = {name: read_json(foundation / "receipts" / f"{name}.json")["objectSha256"]
             for name in foundation_bundle["topologicalModules"]}
    accepted_hashes = {}
    for name in names:
        source_receipt = receipt_dir / f"{name}.json"
        receipt = read_json(source_receipt)
        row = rows[name]
        expected_edges = {dep: known[dep] for dep in row["imports"]}
        module_obj = producer.object_at(work / "objects", name)
        parts = producer.checked.object_hashes(module_obj)
        if (receipt["module"] != name or receipt["identity"] != foundation_bundle["identity"]
                or receipt["archivedSourceSha256"] != row["sourceSha256"]
                or receipt["sourceSha256"] != row["effectiveSourceSha256"]
                or receipt["dependencies"] != expected_edges or parts != receipt["objectFiles"]
                or parts.get(module_obj.name) != receipt["objectSha256"]):
            raise ValueError(f"Cannot checkpoint a receipt with mismatched source, object or graph: {name}")
        replay_success = receipt["replayAttempts"][-1]
        if (receipt["buildAttempts"][-1]["exitCode"] != 0 or replay_success["exitCode"] != 0
                or not replay_success.get("namedKernelReplay")):
            raise ValueError(f"Missing kernel acceptance for partial checkpoint input: {name}")
        for kind in ("build", "replay"):
            for attempt in receipt[f"{kind}Attempts"]:
                expected = f"{name}.{kind}-M{attempt['memoryMiB']}.log"
                if attempt["log"] != expected:
                    raise ValueError(f"Unexpected transcript path in the partial checkpoint: {name}")
                source_log = work / "logs" / expected
                producer.checked.check_file(source_log, attempt["logSha256"])
                target_log = checkpoint / "logs" / expected
                target_log.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source_log, target_log)
        if f"KERNEL_REPLAY {name}" not in (checkpoint / "logs" / replay_success["log"]).read_text(encoding="utf-8").splitlines():
            raise ValueError(f"The partial checkpoint lacks a named successful kernel replay: {name}")
        target = producer.object_at(checkpoint / "objects", name)
        producer.stage_object_family(module_obj, target, parts)
        target_receipt = checkpoint / "receipts" / source_receipt.name
        target_receipt.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source_receipt, target_receipt)
        accepted_hashes[name] = digest(target_receipt)
        known[name] = receipt["objectSha256"]
    status = {"role": "prefix-03-failure-checkpoint", "completeShardAccepted": False,
              "originCommit": ORIGIN, "originRun": ORIGIN_RUN, "recoveryWorkflowCommit": workflow_sha,
              "foundationArtifactId": FOUNDATION_ARTIFACT, "foundationArtifactSha256": FOUNDATION_DIGEST,
              "foundationManifestSha256": foundation_bundle["manifestSha256"], "identity": foundation_bundle["identity"],
              "assignedModules": len(assigned), "checkedPrefix": names, "receipts": accepted_hashes}
    producer.checked.write_json(checkpoint / "checkpoint.json", {**status, "checkpointSha256": producer.canonical_sha(status)})
    checkpoint.rename(work / "checkpoint")
    print(f"Saved {len(names)}/{len(assigned)} checked inputs in a separate partial artifact.", flush=True)


def recover(producer, repo, work, graph, foundation, failure_folder, initial_attempts, workflow_sha):
    if work.exists():
        raise ValueError(f"Use a clean isolated recovery directory: {work}")
    base_build = producer.build_module
    base_replay = producer.checked.replay_object
    base_capture = producer.checked.capture
    base_caps = producer.checked.REPLAY_MEMORY_CAPS
    policy = {"compiledObjectMatchesFailedAttempt": False, "elevatedReplayAttempts": []}

    def build(compiler, source_root, working, env, logs, module, source, obj):
        if module != TARGET:
            return base_build(compiler, source_root, working, env, logs, module, source, obj)
        if digest(source) != TARGET_SOURCE:
            raise ValueError("Refusing to recover a changed Block30 source.")
        log = logs / f"{module}.build-M10000.log"
        output = base_capture([compiler, "-j1", "-M10000", "--tstack=65536", f"--root={source_root}",
                               "-o", obj, source], working, env, log)
        producer.checked.audit_axioms(output)
        return [{"memoryMiB": 10000, "log": log.name, "logSha256": digest(log), "exitCode": 0}]

    def replay(compiler, working, env, logs, module, obj, parts):
        if module not in RECOVERY_ROOTS:
            return base_replay(compiler, working, env, logs, module, obj, parts)
        same = module == TARGET and parts == FAILED_OBJECTS
        cap_sequence = (RECOVERY_CAP,) if same else (*base_caps, RECOVERY_CAP)
        if module == TARGET:
            policy["compiledObjectMatchesFailedAttempt"] = same

        def guarded_capture(command, cwd, scoped_env, log):
            if f"-M{RECOVERY_CAP}" in command:
                if any(item["module"] == module for item in policy["elevatedReplayAttempts"]):
                    raise ValueError(f"The single elevated replay has already been attempted: {module}")
                available = memory_headroom()
                policy["elevatedReplayAttempts"].append({"module": module, "memoryMiB": RECOVERY_CAP,
                                                         "availableBeforeMiB": available})
                producer.checked.write_json(logs / f"{module}.memory-admission.json", policy)
            return base_capture(command, cwd, scoped_env, log)

        retained = []
        if same:
            for attempt in initial_attempts:
                source = failure_folder / attempt["log"]
                target = logs / attempt["log"]
                shutil.copyfile(source, target)
                if digest(target) != attempt["logSha256"]:
                    raise ValueError("A copied old failure transcript changed.")
                retained.append({**attempt, "priorRun": ORIGIN_RUN, "priorArtifact": FAILURE_ARTIFACT})
        producer.checked.REPLAY_MEMORY_CAPS = cap_sequence
        producer.checked.capture = guarded_capture
        try:
            accepted, attempts, checkpoint = base_replay(compiler, working, env, logs, module, obj, parts)
        except Exception:
            checkpoint = logs / f"{module}.replay-attempts.json"
            if retained and checkpoint.is_file():
                partial = read_json(checkpoint)
                producer.checked.write_json(checkpoint, {**partial, "attempts": [*retained, *partial["attempts"]]})
            raise
        finally:
            producer.checked.capture = base_capture
            producer.checked.REPLAY_MEMORY_CAPS = base_caps
        combined = [*retained, *attempts]
        producer.checked.write_json(checkpoint, {"module": module, "objectFiles": parts, "attempts": combined})
        return accepted, combined, checkpoint

    producer.build_module = build
    producer.checked.replay_object = replay
    try:
        producer.run("shard", repo, work, graph, SHARD, foundation, None)
    except Exception:
        preserve_checkpoint(producer, graph, work, foundation, workflow_sha)
        raise
    finally:
        producer.build_module = base_build
        producer.checked.replay_object = base_replay
    elevated = {name for name in RECOVERY_ROOTS if read_json(work / "receipts" / f"{name}.json")["replayAttempts"][-1]["memoryMiB"] == RECOVERY_CAP}
    if ({item["module"] for item in policy["elevatedReplayAttempts"]} != elevated
            or len(policy["elevatedReplayAttempts"]) != len(elevated)
            or (policy["compiledObjectMatchesFailedAttempt"] and TARGET not in elevated)):
        raise ValueError("The accepted prefix replays differ from their recorded recovery policy.")
    bundle = read_json(work / "bundle.json")
    producer.checked.write_json(work / "recovery.json", {"policy": policy, "originCommit": ORIGIN,
        "originRun": ORIGIN_RUN, "failedJob": FAILED_JOB, "failureArtifactId": FAILURE_ARTIFACT,
        "failureArtifactSha256": FAILURE_DIGEST, "foundationArtifactId": FOUNDATION_ARTIFACT,
        "foundationArtifactSha256": FOUNDATION_DIGEST, "foundationManifestSha256": bundle["foundationManifestSha256"],
        "recoveredShardManifestSha256": bundle["manifestSha256"], "recoveryWorkflowCommit": workflow_sha,
        "recoveryDriverSha256": digest(Path(__file__).resolve()), "target": TARGET, "sourceSha256": TARGET_SOURCE,
        "exactEligibleRoots": sorted(RECOVERY_ROOTS)})


def assemble(producer, repo, work, graph, foundation, shards):
    folder = shards / f"quartic-435-linux-shard-{ORIGIN}-{SHARD}"
    record = read_json(folder / "recovery.json")
    bundle = read_json(folder / "bundle.json")
    if (record["originCommit"] != ORIGIN or record["originRun"] != ORIGIN_RUN or record["failedJob"] != FAILED_JOB
            or record["target"] != TARGET or record["sourceSha256"] != TARGET_SOURCE
            or record["foundationArtifactId"] != FOUNDATION_ARTIFACT or record["foundationArtifactSha256"] != FOUNDATION_DIGEST
            or record["failureArtifactId"] != FAILURE_ARTIFACT or record["failureArtifactSha256"] != FAILURE_DIGEST
            or record["recoveredShardManifestSha256"] != bundle["manifestSha256"]
            or record["foundationManifestSha256"] != read_json(foundation / "bundle.json")["manifestSha256"]):
        raise ValueError("The recovered shard does not match the exact old matrix and common foundation.")
    if record["recoveryDriverSha256"] != digest(Path(__file__).resolve()):
        raise ValueError("The recovered shard uses a different recovery policy implementation.")
    base_verify = producer.verify_bundle
    base_caps = producer.checked.REPLAY_MEMORY_CAPS

    def verify(path, role, expected, identity, inherited, rows, external, libraries, destination, foundation_hash):
        if role != SHARD:
            return base_verify(path, role, expected, identity, inherited, rows, external, libraries, destination, foundation_hash)
        high_caps = []
        old_failures = []
        for member in expected:
            name = member["module"]
            receipt = read_json(path / "receipts" / f"{name}.json")
            for attempt in receipt["replayAttempts"]:
                cap = attempt["memoryMiB"]
                if cap > base_caps[-1]:
                    high_caps.append((name, cap))
                if "priorRun" in attempt or "priorArtifact" in attempt:
                    if (name != TARGET or receipt["objectFiles"] != FAILED_OBJECTS
                            or attempt.get("priorRun") != ORIGIN_RUN or attempt.get("priorArtifact") != FAILURE_ARTIFACT
                            or attempt["logSha256"] != FAILED_REPLAY_LOGS.get(cap)):
                        raise ValueError("A prior failure does not match the authenticated exact Block30 object and log.")
                    old_failures.append(cap)
        admitted = record["policy"]["elevatedReplayAttempts"]
        admitted_modules = {item["module"] for item in admitted}
        if (set(record["exactEligibleRoots"]) != RECOVERY_ROOTS or not admitted_modules <= RECOVERY_ROOTS
                or len(admitted_modules) != len(admitted)
                or any(item["memoryMiB"] != RECOVERY_CAP or item["availableBeforeMiB"] < REQUIRED_AVAILABLE_MIB for item in admitted)
                or sorted(high_caps) != sorted((name, RECOVERY_CAP) for name in admitted_modules)):
            raise ValueError("The recovery artifact exceeded the five exact named single-attempt budgets.")
        reused = record["policy"]["compiledObjectMatchesFailedAttempt"]
        if old_failures != (list(FAILED_REPLAY_LOGS) if reused else []) or (reused and TARGET not in admitted_modules):
            raise ValueError("The recovery record differs from the preserved Block30 attempt sequence.")
        producer.checked.REPLAY_MEMORY_CAPS = (*base_caps, RECOVERY_CAP)
        try:
            return base_verify(path, role, expected, identity, inherited, rows, external, libraries, destination, foundation_hash)
        finally:
            producer.checked.REPLAY_MEMORY_CAPS = base_caps

    producer.verify_bundle = verify
    try:
        producer.run("final", repo, work, graph, None, foundation, shards)
    finally:
        producer.verify_bundle = base_verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("plan", "recover", "assemble"))
    parser.add_argument("--original-plan", type=Path)
    parser.add_argument("--failure", type=Path)
    parser.add_argument("--repo", type=Path)
    parser.add_argument("--work", type=Path)
    parser.add_argument("--foundation", type=Path)
    parser.add_argument("--foundation-info", type=Path)
    parser.add_argument("--failure-info", type=Path)
    parser.add_argument("--shards", type=Path)
    args = parser.parse_args()
    if args.action == "plan":
        if args.original_plan is None or args.failure is None:
            parser.error("plan requires --original-plan and --failure")
        planned = read_plan(args.original_plan)
        failures = exact_failed_attempts(args.failure)
        print(json.dumps({"originCommit": ORIGIN, "originRun": ORIGIN_RUN, "shard": SHARD,
                          "assignedModules": len(planned["members"]), "target": TARGET,
                          "exactElevatedReplayRoots": sorted(RECOVERY_ROOTS),
                          "archivedSourceSha256": TARGET_SOURCE, "priorFailedAttemptCount": len(failures),
                          "recoveryCapMiB": RECOVERY_CAP, "requiredAvailableMiB": REQUIRED_AVAILABLE_MIB,
                          "kernelStarted": False}, indent=2))
        return
    if args.repo is None or args.work is None or args.foundation is None or args.foundation_info is None:
        parser.error("exact original checkout, clean output and named foundation artifact plus metadata are required")
    if args.action == "recover" and (args.failure is None or args.failure_info is None):
        parser.error("recover requires the original failure transcript artifact and metadata")
    if args.action == "assemble" and args.shards is None:
        parser.error("assemble requires all original shard artifacts plus the complete recovery shard")
    workflow_sha = os.environ.get("GITHUB_SHA")
    verified_workflow_artifact(args.foundation_info, FOUNDATION_ARTIFACT, FOUNDATION_DIGEST, "foundation")
    repo = args.repo.resolve(strict=True)
    producer = original_producer(repo)
    graph = producer.checked_graph(repo)
    if args.action == "recover":
        verified_workflow_artifact(args.failure_info, FAILURE_ARTIFACT, FAILURE_DIGEST, "failure")
        failures = exact_failed_attempts(args.failure)
        recover(producer, repo, args.work.resolve(), graph, args.foundation, args.failure, failures, workflow_sha)
    else:
        assemble(producer, repo, args.work.resolve(), graph, args.foundation, args.shards)


if __name__ == "__main__":
    main()
