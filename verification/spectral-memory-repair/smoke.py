"""Hosted Lean-only smoke before fetching any project dependency artifact."""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

from checkpoint import json_bytes
import checkpoint_inputs as inputs
import source_guard

HERE = Path(__file__).resolve().parent


def main():
    inputs.require(os.environ.get("GITHUB_ACTIONS") == "true", "Run Lean only in GitHub Actions.")
    changes = HERE.parents[1]
    head = subprocess.check_output(["git", "-C", str(changes), "rev-parse", "HEAD"], text=True).strip()
    inputs.require(head == os.environ["GITHUB_SHA"], "The source checkout differs from this run.")
    evidence = Path(sys.argv[1]).resolve()
    evidence.mkdir(parents=True, exist_ok=False)
    objects = evidence / "objects"
    objects.mkdir()
    guard = source_guard.verify(changes)
    toolchain = "leanprover/lean4:v4.35.0"
    version = subprocess.check_output(["lean", "+" + toolchain, "--version"], text=True).strip()
    inputs.require(version == inputs.VERSION, "Unexpected Lean smoke compiler: " + version)
    prefix = Path(subprocess.check_output(
        ["lean", "+" + toolchain, "--print-prefix"], text=True).strip())
    env = dict(os.environ, LEAN_PATH=str(objects), LEAN_SYSROOT=str(prefix))
    flags = [str(prefix / "bin/lean"), "-j1", "-M4000", "--tstack=65536", "-DwarningAsError=true"]
    manifest = {"audit": "spectral-memory-repair-small-smoke", "auditBranchCommit": head,
                "runId": os.environ["GITHUB_RUN_ID"], "runAttempt": os.environ["GITHUB_RUN_ATTEMPT"],
                "lean": version, "sourceGuard": guard,
                "projectDependenciesFetched": False, "actualApplicationControlClaimed": False,
                "sourceSha256": guard["repairedAuditorSha256"], "executions": []}
    for source in HERE.glob("*.lean"):
        shutil.copyfile(source, evidence / source.name)
    def run(command, label):
        log = evidence / (label + ".log")
        manifest_path = evidence / "manifest.json"
        manifest_path.write_bytes(json_bytes(manifest))
        started = time.monotonic()
        with log.open("wb") as stream:
            result = subprocess.run(command, cwd=changes, env=env,
                                    stdout=stream, stderr=subprocess.STDOUT, timeout=300)
        print(log.read_text(), end="", flush=True)
        manifest["executions"].append({"command": command, "exitCode": result.returncode,
                                       "seconds": time.monotonic() - started,
                                       "logSha256": sha256(log.read_bytes()).hexdigest()})
        manifest_path.write_bytes(json_bytes(manifest))
        inputs.require(result.returncode == 0, "Hosted smoke failed: " + label)
    for module in ("SpectralDependencyAudit", "MemorySmoke"):
        run([*flags, "--root=" + str(HERE), "-o", str(objects / (module + ".olean")),
             str(HERE / (module + ".lean"))], "compile-" + module)
    driver = evidence / "RunMemorySmoke.lean"
    driver.write_text("import MemorySmoke\nset_option maxHeartbeats 0\n"
                      "#spectral_memory_smoke " + json.dumps(str(evidence / "streamed-fixture.json")) + "\n")
    run([*flags, str(driver)], "run-memory-smoke")
    inputs.require("SPECTRAL_MEMORY_SMOKE_PASS" in (evidence / "run-memory-smoke.log").read_text(),
                   "The complete smoke success marker is missing.")
    receipt = dict(manifest, accepted=True,
                   claim="small graph/serialization and rejection fixtures only",
                   objects={p.name: sha256(p.read_bytes()).hexdigest() for p in objects.iterdir() if p.is_file()})
    (evidence / "accepted.json").write_bytes(json_bytes(receipt))
    with open(os.environ["GITHUB_OUTPUT"], "a") as output:
        output.write("source_sha256=" + manifest["sourceSha256"] + "\n")


if __name__ == "__main__":
    main()
