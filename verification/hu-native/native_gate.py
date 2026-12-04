"""Authenticate the real Hu export and audit the native proof bridge receipts."""

import argparse
from hashlib import file_digest, sha256
import json
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent
ORIGINAL_RUN = 47328804222
ORIGINAL_JOB = 145026803859
CHECKPOINT_ID = 15839238982
VERDICT_ID = 15843690701
CHECKPOINT_ZIP = "65a161f35aa265aebcd31f5cfe72aa51c89485fe22ff19d3f5c0ee53fb84bc80"
VERDICT_ZIP = "28ad7ca231219e714fa276aec93430b63f83c87dbddde506ac3a7fe8080a954f"
COMPRESSED_SHA = "7b84296dc88151dd2386d301001c138e284b0023772678e7aa6f67b54adf483a"
EXPORT_SHA = "0b5d603685aa6785090d5cd192cc658f36910579b30da7d9bf787737059603ee"
EXPORT_BYTES = 4154021888
PREFIX_SHA = "5709b7cbfe71bdd14d8b03552ab36763ee3cb7d6aa2d395ce2fff75327954d87"
PREFIX_BYTES = 217997747
LEAN = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
CHALLENGE_SHA = "0d42698e5a89be15ed15ca0eb76d4300f7d82a18ee85b5327bcfcb92125c5a55"
CHALLENGE_OWNER = "HeckeStableChallenge"
SOLUTION = "HeckeSevenEighthsSolution"
DELTA = "HuTransportedProof"
THEOREM = "HeckeSevenEighths.heckeL_zeroFree"
AXIOM_CHALLENGE = "AxiomDedekindStableChallenge"
AXIOM_PROVIDER = "DedekindZetaZeroFree.Main"
AXIOM_THEOREM = "DedekindZetaZeroFree.dedekindZeta_ne_zero"
PROVIDERS = (CHALLENGE_OWNER, AXIOM_CHALLENGE, DELTA, SOLUTION, AXIOM_PROVIDER)
HELPERS = [f"HeckeSevenEighths.{name}" for name in ("HeckeCharacter", "IsUnramifiedAt", "primeValue", "coeff")]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def require(condition, error):
    if not condition:
        raise ValueError(error)


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write(path, data):
    with path.open("x", encoding="utf-8") as stream:
        json.dump(data, stream, indent=2)
        stream.write("\n")


def unpack(checkpoint, proof_verdict, workspace, audit_only=False):
    require(digest(checkpoint) == CHECKPOINT_ZIP and digest(proof_verdict) == VERDICT_ZIP,
            "The producer ZIP bytes do not match the two accepted GitHub artifacts.")
    workspace.mkdir()
    with ZipFile(proof_verdict) as archive:
        verdict = json.loads(archive.read("stable-kernel-receipt.json"))
        verified_export = archive.read("export-receipt.json")
        phase = json.loads(archive.read("replay-phase.json"))
    require(verdict["accepted"] is True and verdict["exitCode"] == phase["exitCode"] == 0
            and verdict["check"] == "leanchecker --from-export"
            and LEAN in verdict["toolchain"] and verdict["exportSha256"] == EXPORT_SHA
            and verdict["exportBytes"] == EXPORT_BYTES and verdict["declarations"] == [THEOREM, *HELPERS]
            and verdict["exportReceiptSha256"] == sha256(verified_export).hexdigest()
            and set(verdict["axiomsInExport"]) == STANDARD
            and "Lean default kernel accepts the solution" in verdict["checkerOutputTail"].splitlines(),
            "The original full proof does not have its exact successful stable-kernel receipt.")
    with ZipFile(checkpoint) as archive:
        require(archive.read("export-receipt.json") == verified_export,
                "The portable checkpoint and stable verdict refer to different full export bytes.")
        zst = workspace / "original.ndjson.zst"
        hasher = sha256()
        size = 0
        with archive.open("HeckeSevenEighths.ndjson.zst") as source:
            output = None if audit_only else zst.open("xb")
            try:
                while block := source.read(1024 * 1024):
                    size += len(block)
                    hasher.update(block)
                    if output:
                        output.write(block)
            finally:
                if output:
                    output.close()
    require(size == 587800845 and hasher.hexdigest() == COMPRESSED_SHA, "The original compressed export bytes differ.")
    write(workspace / "authenticated.json", {"officialRun": ORIGINAL_RUN, "officialJob": ORIGINAL_JOB,
          "checkpointArtifact": CHECKPOINT_ID, "verdictArtifact": VERDICT_ID,
          "originalExportSha256": EXPORT_SHA, "originalExportBytes": EXPORT_BYTES,
          "stableKernelReceipt": verdict, "namedReplayPhase": phase, "compressedInputWritten": not audit_only})


def decode(workspace, prefix):
    if prefix:
        out = workspace / "helpers.ndjson"
        process = subprocess.Popen(["zstd", "--quiet", "-d", "-c", workspace / "original.ndjson.zst"],
                                   stdout=subprocess.PIPE)
        remaining = PREFIX_BYTES
        try:
            with out.open("xb") as target:
                while remaining > 0:
                    block = process.stdout.read(min(remaining, 1024 * 1024))
                    require(block, "Unexpected end before the four original helper definitions.")
                    target.write(block)
                    remaining -= len(block)
        finally:
            process.stdout.close()
            process.terminate()
            process.wait(timeout=10)
        require(out.stat().st_size == PREFIX_BYTES and digest(out) == PREFIX_SHA,
                "The exact first four helper declaration bytes do not match.")
    else:
        out = workspace / "original.ndjson"
        with out.open("xb") as target:
            subprocess.run(["zstd", "--quiet", "-d", "-c", workspace / "original.ndjson.zst"],
                           stdout=target, check=True)
        require(out.stat().st_size == EXPORT_BYTES and digest(out) == EXPORT_SHA,
                "The original full portable proof bytes do not match.")


def objects(directory, module):
    obj = directory.joinpath(*module.split(".")).with_suffix(".olean")
    require(obj.is_file(), f"Missing independently checked object: {module}")
    return {part.name: digest(part) for suffix in ("", ".server", ".private")
            if (part := Path(str(obj) + suffix)).is_file()}


def named_replay(log, module):
    return f"KERNEL_REPLAY {module}" in log.read_text(encoding="utf-8").splitlines()


def theorem_axioms(log):
    return {name: sorted(word.strip() for word in bits.split(",") if word.strip())
            for name, bits in AXIOMS.findall(log.read_text(encoding="utf-8"))}


def issue(workspace):
    interface = workspace / "interface.log"
    full = workspace / "transport.log"
    logs = workspace / "logs"
    require(digest(HERE / f"{CHALLENGE_OWNER}.lean") == CHALLENGE_SHA,
            "The exact stable source statement and original helper definitions differ.")
    for name in PROVIDERS:
        require(named_replay(logs / f"{name}.replay.log", name), f"Missing named independent replay: {name}")
    data = interface.read_text(encoding="utf-8").splitlines()
    require([line for line in data if line.startswith("HU_NATIVE_HELPER_AGREEMENT ")]
            == [f"HU_NATIVE_HELPER_AGREEMENT {name}" for name in HELPERS]
            and "HU_NATIVE_INTERFACE_AGREEMENT" in data, "The four exact native helper definitions did not agree.")
    lines = full.read_text(encoding="utf-8").splitlines()
    interfaces = {THEOREM: "HeckeSevenEighths.heckeL_zeroFreeStatement",
                  AXIOM_THEOREM: "AxiomDedekindStableChallenge.statement"}
    for theorem, interface_name in interfaces.items():
        require(any(line.startswith(f"HU_NATIVE_PROOF_REPLAY HuArchived.{theorem} ") for line in lines)
                and f"HU_NATIVE_EXACT_TYPE HuArchived.{theorem} {interface_name}" in lines,
                f"The stable transport is missing the actual theorem or exact native type: {theorem}")
    formulas = {**theorem_axioms(logs / f"{SOLUTION}.build.log"),
                **theorem_axioms(logs / f"{AXIOM_PROVIDER}.build.log")}
    require(set(formulas) == {THEOREM, AXIOM_THEOREM} and all(set(used) == STANDARD for used in formulas.values()),
            "A native solution theorem has an unexpected transitive axiom report.")
    write(workspace / "native-proof-receipt.json", {
        "accepted": True, "scope": "stable native proof provider",
        "sourceExportSha256": EXPORT_SHA, "originalStableReceiptArtifact": VERDICT_ID,
        "stableLeanCommit": LEAN, "stableMathlibCommit": MATHLIB, "nativeDefinitionOwner": CHALLENGE_OWNER,
        "nativeHelpers": HELPERS, "originalTheorem": THEOREM,
        "outerAxiomTheorem": AXIOM_THEOREM, "nativeTheoremInterfaces": interfaces, "axiomReports": formulas,
        "sourceSha256": {filename: digest(HERE / filename) for filename in
            ("HuNativeReplay.lean", "HeckeStableChallenge.lean", "HeckeSevenEighthsSolution.lean",
             "AxiomDedekindStableChallenge.lean", "DedekindZetaZeroFree/Main.lean", "ReplayOne.lean")},
        "helperAgreementLogSha256": digest(interface), "transportLogSha256": digest(full),
        "namedReplayLogs": {name: digest(logs / f"{name}.replay.log") for name in PROVIDERS},
        "objects": {name: objects(workspace / "objects", name) for name in PROVIDERS},
    })


def verify_transfer_inputs(workspace, right_band, source):
    provider = read(workspace / "native-proof-receipt.json")
    require(provider["accepted"] and provider["originalTheorem"] == THEOREM
            and provider["sourceExportSha256"] == EXPORT_SHA and provider["stableLeanCommit"] == LEAN
            and provider["stableMathlibCommit"] == MATHLIB and set(provider["axiomReports"][THEOREM]) == STANDARD,
            "The exact native Hu provider has no accepted proof receipt.")
    require(provider["objects"] == {name: objects(workspace / "objects", name) for name in PROVIDERS},
            "The staged native Hu objects differ from the checked proof receipts.")
    band = read(right_band / "receipt.json")
    evidence = band["verifiedInputs"]
    require(band["module"] == "RayHeckeRightBand" and LEAN in evidence["compiler"]
            and evidence["mathlib"] == MATHLIB and evidence["sourceSha256"] == digest(source)
            and band["objects"] == objects(right_band / "objects", band["module"]),
            "The actual RayHeckeRightBand source and object-family receipt are missing or different.")
    log_name = band["log"]
    require(Path(log_name).name == log_name, "Invalid right-band replay log path.")
    log = right_band / log_name
    require(digest(log) == band["logSha256"] and named_replay(log, band["module"]),
            "The actual right-band kernel replay marker is missing.")
    checkpoint = sha256(json.dumps([band["key"], band["objects"], band["logSha256"]],
                                   sort_keys=True).encode()).hexdigest()
    require(checkpoint == band["checkpoint"] and evidence["dependencies"],
            "The right-band proof checkpoint and its direct dependency gates are required.")
    print(f"HU_TRANSFER_INPUTS_READY right-band-checkpoint={checkpoint}")


def transfer_result(workspace, source, provider_receipt):
    build_log = workspace / "transfer.build.log"
    replay = workspace / "transfer.replay.log"
    band_replay = workspace / "right-band.replay.log"
    expected = {THEOREM, *(f"FieldTarget.{name}" for name in (
        "hecke_trivial_coeff_eq_principal", "mixedThetaContinuation_ne_zero_above_seven_eighths",
        "rayHeckeContinuation_ne_zero_above_seven_eighths", "allDedekindRH_iff_rayHecke_seven_eighths_band",
        "allDedekindRH_iff_mixedTheta_seven_eighths_band"))}
    formulas = theorem_axioms(build_log)
    require(named_replay(replay, "HeckeSevenEighthsTransfer") and named_replay(band_replay, "RayHeckeRightBand")
            and set(formulas) == expected and all(set(used) <= STANDARD for used in formulas.values()),
            "The unchanged transfer or right-band import did not pass its named stable replay and axiom checks.")
    write(workspace / "transfer-receipt.json", {"accepted": True, "sourceSha256": digest(source),
          "nativeProviderReceiptSha256": digest(provider_receipt), "axiomReports": formulas,
          "objects": objects(workspace, "HeckeSevenEighthsTransfer"),
          "replaySha256": digest(replay), "rightBandReplaySha256": digest(band_replay)})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    co = parser.add_subparsers(dest="phase", required=True)
    part = co.add_parser("unpack")
    part.add_argument("checkpoint", type=Path)
    part.add_argument("receipt", type=Path)
    part.add_argument("work", type=Path)
    part.add_argument("--audit-only", action="store_true")
    for name in ("prefix", "full", "issue"):
        co.add_parser(name).add_argument("work", type=Path)
    part = co.add_parser("transfer-inputs")
    part.add_argument("work", type=Path)
    part.add_argument("right_band", type=Path)
    part.add_argument("right_band_source", type=Path)
    part = co.add_parser("transfer-result")
    part.add_argument("work", type=Path)
    part.add_argument("transfer_source", type=Path)
    part.add_argument("native_provider_receipt", type=Path)
    args = parser.parse_args()
    if args.phase == "unpack":
        unpack(args.checkpoint, args.receipt, args.work, args.audit_only)
    elif args.phase in ("prefix", "full"):
        decode(args.work, args.phase == "prefix")
    elif args.phase == "issue":
        issue(args.work)
    elif args.phase == "transfer-inputs":
        verify_transfer_inputs(args.work, args.right_band, args.right_band_source)
    else:
        transfer_result(args.work, args.transfer_source, args.native_provider_receipt)


if __name__ == "__main__":
    main()
