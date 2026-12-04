"""Bind the standalone AxiomMath Main kernel replay to the accepted original export."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

import native_gate as source_gate


HERE = Path(__file__).resolve().parent
PREFIX_BYTES = 3688178481
PREFIX_SHA = "15b23c58ead1b2a808c95d951f1284ec1a97ca8360d697a472fa17db2c637d79"
UPSTREAM = "09afbb4ce6570c1615d58509dc197fc9f0956b7d"
MAIN_SOURCE_SHA = "832d4396b54bcda18eb310e8de4f9c8ff1dd2a2d8b3e328d123ea69bee7c075b"
CHALLENGE_SHA = "edfaa2f7bb7e8ec42565b30ce8add022f2396d281d3a9f980d5ad6f758ee3c46"
MAIN = "DedekindZetaZeroFree.Main"
CHALLENGE = "AxiomDedekindStableChallenge"
DELTA = "AxiomDedekindTransportedProof"
QUANTITATIVE = "DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.DedekindZetaNonvanishing"
OUTER = "DedekindZetaZeroFree.dedekindZeta_ne_zero"
INNER = "DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero"
STATEMENT = "AxiomDedekindStableChallenge.statement"
PROVIDERS = (CHALLENGE, DELTA, QUANTITATIVE, MAIN)
LEGACY_SOURCES = {"DedekindZetaZeroFree/Main.lean": MAIN_SOURCE_SHA,
                  "AxiomDedekindStableChallenge.lean": CHALLENGE_SHA,
                  "archived-main-preflight.json": "4d728de6bc73492617fe9155e067bd786a11e4ff6771f016f1f5a6dc9d6b1025",
                  "LICENSE": "c95bae1d1ce0235ecccd3560b772ec1efb97f348a79f0fbe0a634f0c2ccefe2c"}


def exact_sources():
    for file, pinned in LEGACY_SOURCES.items():
        source_gate.require(source_gate.digest(HERE / file) == pinned, f"The exact original/native source differs: {file}")
    boundary = source_gate.read(HERE / "archived-main-preflight.json")
    outer = boundary["roots"][OUTER]
    inner = boundary["roots"][INNER]
    source_gate.require(
        boundary["acceptedSourceExportSha256"] == source_gate.EXPORT_SHA
        and boundary["authenticatedCompressedSha256"] == source_gate.COMPRESSED_SHA
        and outer["prefixBytes"] == PREFIX_BYTES and outer["prefixSha256"] == PREFIX_SHA
        and outer["declaration"]["type"] == inner["declaration"]["type"] == 65469041
        and outer["declaration"]["value"] == 65469495 and inner["declaration"]["value"] == 65469488,
        "The measured exact AxiomMath roots and verified export boundary differ.")


def stream(work, full):
    """Send trusted original bytes to Lean without materializing the raw export to disk."""
    received = source_gate.read(work / "authenticated.json")
    source_gate.require(received["originalExportSha256"] == source_gate.EXPORT_SHA
                        and received["originalExportBytes"] == source_gate.EXPORT_BYTES
                        and received["compressedInputWritten"], "The accepted original input is missing.")
    path = work / "original.ndjson.zst"
    source_gate.require(source_gate.digest(path) == source_gate.COMPRESSED_SHA, "The exact compressed input changed.")
    raw, prefix = sha256(), sha256()
    total, prefix_left = 0, PREFIX_BYTES
    with subprocess.Popen(["zstd", "--quiet", "-d", "-c", path], stdout=subprocess.PIPE) as decoder:
        try:
            while chunk := decoder.stdout.read(1024 * 1024):
                raw.update(chunk)
                total += len(chunk)
                portion = chunk[:prefix_left]
                prefix.update(portion)
                prefix_left -= len(portion)
                sys.stdout.buffer.write(chunk if full else portion)
            sys.stdout.buffer.flush()
        except (BrokenPipeError, KeyboardInterrupt):
            decoder.terminate()
            raise
        source_gate.require(decoder.wait() == 0, "The original proof export did not decompress completely.")
    source_gate.require(prefix_left == 0 and prefix.hexdigest() == PREFIX_SHA
                        and total == source_gate.EXPORT_BYTES and raw.hexdigest() == source_gate.EXPORT_SHA,
                        "AxiomMath root prefix or accepted original export verification failed.")


def transport_evidence(work, full):
    exact_sources()
    logs = work / "logs"
    auth = source_gate.read(work / "input/authenticated.json")
    source_gate.require(auth["officialRun"] == source_gate.ORIGINAL_RUN and auth["officialJob"] == source_gate.ORIGINAL_JOB
                        and auth["checkpointArtifact"] == source_gate.CHECKPOINT_ID
                        and auth["verdictArtifact"] == source_gate.VERDICT_ID
                        and auth["originalExportSha256"] == source_gate.EXPORT_SHA
                        and auth["stableKernelReceipt"]["accepted"] is True,
                        "The independently replayed transported proof is missing its original accepted artifact identity.")
    version = (work / "lean-version.txt").read_text(encoding="utf-8").strip()
    expected_version = f"Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit {source_gate.LEAN}, Release)"
    source_gate.require(version == expected_version, "The transported proof has a different official Linux toolchain.")
    transported = (logs / "transport.log").read_text(encoding="utf-8").splitlines()
    source_gate.require(f"AXIOM_MAIN_ORIGINAL_NATIVE_TYPE {OUTER} {STATEMENT}" in transported,
                        "The original theorem statement never matched the stable native challenge.")
    for name in (INNER, OUTER):
        archived = f"AxiomMainArchived.{name}"
        source_gate.require(f"AXIOM_MAIN_EXACT_TYPE {archived} {STATEMENT}" in transported
                            and any(line.startswith(f"AXIOM_MAIN_PROOF_REPLAY {archived} ")
                                    for line in transported),
                            f"The exact archived proof was not issued by the stable kernel: {name}")
    transport_modules = (CHALLENGE, DELTA)
    for module in transport_modules:
        source_gate.require(source_gate.named_replay(logs / f"{module}.replay.log", module),
                            f"Missing independent transport object replay: {module}")
    return {
        "scope": "independently checked standalone AxiomMath transport objects",
        "publicMainIssued": False, "fullInputStream": full,
        "sourceExportSha256": source_gate.EXPORT_SHA, "sourcePrefixBytes": PREFIX_BYTES,
        "sourcePrefixSha256": PREFIX_SHA, "originalStableReceiptArtifact": source_gate.VERDICT_ID,
        "stableLeanCommit": source_gate.LEAN, "stableMathlibCommit": source_gate.MATHLIB, "platform": version,
        "archivedTheorems": [INNER, OUTER], "nativeType": STATEMENT,
        "authenticatedOriginalSha256": source_gate.digest(work / "input/authenticated.json"),
        "transportLogSha256": source_gate.digest(logs / "transport.log"),
        "namedReplayLogs": {name: source_gate.digest(logs / f"{name}.replay.log") for name in transport_modules},
        "objects": {name: source_gate.objects(work / "objects", name) for name in transport_modules},
        "proofDriverSha256": source_gate.digest(HERE / "AxiomMainNativeReplay.lean"),
        "namedReplayDriverSha256": source_gate.digest(HERE / "ReplayOne.lean"),
    }


def verify_transport(work):
    actual = source_gate.read(work / "axiom-main-transport-checkpoint.json")
    full = actual["fullInputStream"]
    source_gate.require(isinstance(full, bool) and actual == transport_evidence(work, full),
                        "The accepted standalone transport checkpoint differs from the original proof inputs or logs.")
    return full


def issue(work):
    full = verify_transport(work)
    logs = work / "logs"
    for module in PROVIDERS:
        source_gate.require(source_gate.named_replay(logs / f"{module}.replay.log", module),
                            f"Missing exact independent native module replay: {module}")
    formulas = source_gate.theorem_axioms(logs / "audit.log")
    source_gate.require(set(formulas) == {INNER, OUTER}
                        and all(set(axioms) == source_gate.STANDARD for axioms in formulas.values()),
                        "The stable public source proofs have unexpected transitive axioms.")
    source_gate.write(work / "axiom-main-receipt.json", {
        "accepted": True, "scope": "standalone AxiomMath Main stable kernel and exact public type",
        "sourceExportSha256": source_gate.EXPORT_SHA,
        "originalStableReceiptArtifact": source_gate.VERDICT_ID,
        "sourcePrefixBytes": PREFIX_BYTES, "sourcePrefixSha256": PREFIX_SHA, "fullInputStream": full,
        "upstreamMainCommit": UPSTREAM, "upstreamMainSourceSha256": MAIN_SOURCE_SHA,
        "stableLeanCommit": source_gate.LEAN, "stableMathlibCommit": source_gate.MATHLIB,
        "outerAxiomTheorem": OUTER, "nativeTheoremInterfaces": {name: STATEMENT for name in (INNER, OUTER)},
        "acceptedTransportCheckpointSha256": source_gate.digest(work / "axiom-main-transport-checkpoint.json"),
        "axiomReports": formulas, "transportLogSha256": source_gate.digest(logs / "transport.log"),
        "auditLogSha256": source_gate.digest(logs / "audit.log"),
        "sourceSha256": {file: source_gate.digest(HERE / file) for file in (
            "AxiomMainNativeReplay.lean", "AxiomDedekindStableChallenge.lean", "DedekindZetaZeroFree/Main.lean",
            "DedekindZetaZeroFree/Nonvanishing/Mellin/Quantitative/DedekindZetaNonvanishing.lean",
            "AuditAxiomMain.lean", "ReplayOne.lean", "axiom_main_gate.py", "run-axiom-main.sh")},
        "namedReplayLogs": {name: source_gate.digest(logs / f"{name}.replay.log") for name in PROVIDERS},
        "objects": {name: source_gate.objects(work / "objects", name) for name in PROVIDERS},
    })


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("stream", "seal-transport", "verify-transport", "issue", "sources"))
    parser.add_argument("work", nargs="?", type=Path)
    parser.add_argument("--full-stream", action="store_true")
    args = parser.parse_args()
    if args.phase == "sources":
        exact_sources()
        print("AXIOM_MAIN_SOURCE_PINS verified")
    elif args.work is None:
        parser.error("The stream and issue steps require a work directory.")
    elif args.phase == "stream":
        stream(args.work, args.full_stream)
    elif args.phase == "seal-transport":
        source_gate.write(args.work / "axiom-main-transport-checkpoint.json",
                          transport_evidence(args.work, args.full_stream))
    elif args.phase == "verify-transport":
        verify_transport(args.work)
    else:
        issue(args.work)


if __name__ == "__main__":
    main()
