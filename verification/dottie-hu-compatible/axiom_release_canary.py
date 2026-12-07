"""Pinned single-module AxiomMath -> Lean 4.35.0 release ABI canary.

This *diagnostic* builds one low-level module from Axiom's transitive Dottie
dependency graph. It checks source hashes, permits ONLY the known module/
public-import header conversion, and preserves the complete original proof
body byte-for-byte. A compilation failure is recorded as an incomplete
compatibility result, not relabelled as proof acceptance. No Hu/2GB objects.
"""
from __future__ import annotations

import argparse
from hashlib import sha1, sha256, file_digest
import json
import os
from pathlib import Path
import re
import subprocess

MODULE = "DedekindZetaZeroFree.Algebra.PowerQuotientModules"
RELATIVE = Path("DedekindZetaZeroFree/Algebra/PowerQuotientModules.lean")
AXIOM_COMMIT = "09afbb4ce6570c1615d58509dc197fc9f0956b7d"
ERH_COMMIT = "388230f992d2b49255e26b648716bc497be9a781"
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB_COMMIT = "56a005855ea17e0b0958f73ec801ae140b0a1679"
ORIGINAL_SHA256 = "044036b145c927c47efb5f415d2fd474ff50b83140b9790a5e1a0276f3ea2a72"
ORIGINAL_GIT_BLOB = "644863eb8d2f478717c2b2137fd561c99b3b7c68"
ORIGINAL_BYTES = 1128
PUBLIC_HEADER = (
    b"module\n\n"
    b"public import Mathlib.Algebra.Module.Equiv.Defs\n"
    b"public import Mathlib.Algebra.Module.ZMod\n\n"
    b"@[expose] public section\n\n"
)
REGULAR_HEADER = (
    b"import Mathlib.Algebra.Module.Equiv.Defs\n"
    b"import Mathlib.Algebra.Module.ZMod\n\n"
)
DECLARATIONS = (
    "DedekindZetaZeroFree.powerQuotient_pow_eq_one",
    "DedekindZetaZeroFree.instPowerQuotientModule",
    "DedekindZetaZeroFree.addEquivToZModLinearEquiv",
)
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_REPORT = re.compile(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as source:
        return file_digest(source, "sha256").hexdigest()


def check_upstream(data):
    require(len(data) == ORIGINAL_BYTES and sha256(data).hexdigest() == ORIGINAL_SHA256,
            "AxiomMath original module source bytes changed")
    blob = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    require(blob == ORIGINAL_GIT_BLOB, "Axiom source Git blob changed")


def transform(data):
    check_upstream(data)
    require(data.startswith(PUBLIC_HEADER) and data.count(PUBLIC_HEADER) == 1,
            "Original module/header differs from reviewed exact conversion")
    body = data[len(PUBLIC_HEADER):]
    require(re.search(rb"(?m)^\\s*(?:sorry|admit)\\b", body) is None,
            "Original proof body contains an unfinished obligation")
    adapted = REGULAR_HEADER + body
    require(adapted[len(REGULAR_HEADER):] == body and
            adapted.count(b"import Mathlib.Algebra.Module.Equiv.Defs") == 1 and
            adapted.count(b"import Mathlib.Algebra.Module.ZMod") == 1,
            "Adaptation would modify an original proof body or import twice")
    return adapted


def prepare(axiom, target):
    source = Path(axiom) / RELATIVE
    require(source.is_file() and not source.is_symlink(), "Missing pinned Axiom source")
    prepared = transform(source.read_bytes())
    dest = Path(target)
    require(not dest.exists(), "Canary source output must start absent")
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(prepared)
    result = {
        "schema": "dottie-axiom-release-canary-source-v1",
        "accepted": False, "proofAcceptanceIssued": False,
        "originalRepo": "AxiomMath/DedekindZetaZeroFree",
        "originalCommit": AXIOM_COMMIT, "originalSourceSHA256": ORIGINAL_SHA256,
        "originalBlob": ORIGINAL_GIT_BLOB, "originalBytes": ORIGINAL_BYTES,
        "transformation": "only module/public-import/public-section header",
        "sourceProofBodyPreservedExactly": True, "adaptedSha256": sha256(prepared).hexdigest(),
        "adaptedBytes": len(prepared), "leanCompilationPerformed": False,
        "module": MODULE,
    }
    (dest.parent / "source-identity.json").write_text(
        json.dumps(result, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print("AXIOM_CANARY_ORIGINAL_PROOF_BODY_UNCHANGED", flush=True)
    return result


def git_head(folder):
    return subprocess.check_output(
        ["git", "-C", str(folder), "rev-parse", "HEAD"], text=True).strip()


def invoke(cmd, path, cwd, env, timeout_s):
    with Path(path).open("wb") as output:
        try:
            result = subprocess.run([str(x) for x in cmd], cwd=cwd,
                                    env=env, stdout=output,
                                    stderr=subprocess.STDOUT, timeout=timeout_s,
                                    check=False)
            return result.returncode
        except subprocess.TimeoutExpired:
            output.write(b"\nCANARY_TIMEOUT: no proof acceptance\n")
            return 124


def run(original, axiom, work):
    original, axiom, work = (Path(x).resolve() for x in (original, axiom, work))
    require(git_head(original) == ERH_COMMIT and git_head(axiom) == AXIOM_COMMIT,
            "Original mathematical checkout or Axiom upstream source changed")
    require((original / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0",
            "Canary must use the official Lean release, not Axiom RC3")
    require(git_head(original / ".lake/packages/mathlib") == MATHLIB_COMMIT,
            "Canary Mathlib does not match the Dottie proof environment")
    source = work / "ported" / RELATIVE
    identity = prepare(axiom, source)
    obj = work / "objects" / RELATIVE.with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    logs = work / "logs"
    logs.mkdir()
    prefix = Path(subprocess.check_output(
        ["lake", "env", "lean", "--print-prefix"], cwd=original, text=True).strip())
    lean = prefix / "bin/lean"
    version = subprocess.check_output([str(lean), "--version"], cwd=original, text=True)
    require("Lean (version 4.35.0," in version and LEAN_COMMIT in version,
            "Canary is not using the pinned official Lean compiler")
    path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=original, text=True).strip()
    require(bool(path), "Lake did not supply an import environment")
    environment = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_SYSROOT=str(prefix),
                       LEAN_PATH=str(work / "objects") + os.pathsep + path)
    result = {
        "schema": "dottie-axiom-release-compiler-diagnostic-v1",
        "accepted": False, "dottieSupplierAccepted": False,
        "module": MODULE, "sourceIdentity": identity,
        "lean": version.strip(), "mathlib": MATHLIB_COMMIT,
        "compiled": False, "axiomsPassed": False, "independentKernelReplayPassed": False,
    }
    source_log = logs / "build.log"
    code = invoke([lean, "-j1", "-M5000", "--tstack=65536",
                   "--root=" + str(work / "ported"), "-o", obj, source],
                  source_log, original, environment, 12 * 60)
    result["compilerExitCode"] = code
    result["compilerLogSHA256"] = sha(source_log)
    if code == 0 and obj.is_file() and not obj.is_symlink():
        result["compiled"] = True
        result["objectSHA256"] = sha(obj)
        audit = work / "axioms.lean"
        audit.write_text("import " + MODULE + "\n"
                         + "\n".join(f"#check @{name}\n#print axioms {name}"
                                     for name in DECLARATIONS) + "\n", encoding="utf-8")
        audit_log = logs / "axioms.log"
        code = invoke([lean, "-j1", "-M5000", "--tstack=65536", audit],
                      audit_log, original, environment, 5 * 60)
        result["axiomAuditExitCode"] = code
        result["axiomLogSHA256"] = sha(audit_log)
        if code == 0:
            text = audit_log.read_text(encoding="utf-8", errors="replace")
            matches = AXIOM_REPORT.findall(text)
            parsed = {name: [part.strip() for part in value.split(",") if part.strip()]
                      for name, value in matches}
            require(len(matches) == len(DECLARATIONS) and
                    set(parsed) == set(DECLARATIONS),
                    "Compiled canary has incomplete axiom reports")
            require(all(set(names) <= STANDARD for names in parsed.values()),
                    "Compiled canary uses nonstandard axioms")
            result["axiomReports"] = parsed
            result["axiomsPassed"] = True
            replay_log = logs / "independent-replay.log"
            driver = original / "verification/stable-prime-horn-all-ranks/ReplayOne.lean"
            replay_env = dict(environment, ERH_BATCH_MODULE=MODULE,
                              ERH_BATCH_OLEAN=str(obj))
            code = invoke([lean, "-j1", "-M5000", "--tstack=65536", driver],
                          replay_log, original, replay_env, 10 * 60)
            result["replayExitCode"] = code
            result["replayLogSHA256"] = sha(replay_log)
            result["independentKernelReplayPassed"] = (
                code == 0 and
                replay_log.read_text(errors="replace").splitlines().count(
                    "KERNEL_REPLAY " + MODULE) == 1 and
                sha(obj) == result["objectSHA256"])
    result["scope"] = ("Independent ABI diagnostic for one small Axiom module. "
                       "No complete Axiom port, Hu replay, Dottie theorem, "
                       "height31 census, or ERH acceptance is claimed.")
    (work / "result.json").write_text(
        json.dumps(result, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print("AXIOM_RELEASE_CANARY",
          "compiled=" + str(result["compiled"]).lower(),
          "axioms=" + str(result["axiomsPassed"]).lower(),
          "kernelReplay=" + str(result["independentKernelReplayPassed"]).lower(),
          "dottieAccepted=false", flush=True)
    if not result["compiled"]:
        print("AXIOM_COMPILER_INCOMPATIBILITY_RETAINED_IN_BUILD_LOG", flush=True)
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--axiom", type=Path, required=True)
    cli.add_argument("--original", type=Path, required=True)
    cli.add_argument("--work", type=Path, required=True)
    options = cli.parse_args()
    require(not options.work.exists(), "Use a fresh, absent canary work directory")
    options.work.mkdir(parents=True)
    run(options.original, options.axiom, options.work)


if __name__ == "__main__":
    main()
