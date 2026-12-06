"""Run the spectral dependency audit in an already prepared, pinned Lean environment.

This runner does not download dependencies, rebuild the proof closure, or claim
independent kernel replay. The surrounding GitHub job must prepare the source
dependencies (and may reuse its existing authenticated build/replay process).
Use --mode core for the independent construction alone, or with-application to
require the actual imported-RH application as an additional positive control.
"""

from __future__ import annotations

import argparse
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import subprocess
import time


SOURCE_COMMIT = "388230f992d2b49255e26b648716bc497be9a781"
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB_COMMIT = "56a005855ea17e0b0958f73ec801ae140b0a1679"
GRH_COMMIT = "72fead102f663d5c7a407964a13dc0cf9d977207"

# Observed GitHub content-blob identities. No theorem source is transformed.
PROTECTED = {
    "lean-ideal73/SuperZeta/UnitSpectrum.lean": "ca65bc6545c10a3275e8076e88decc0d81bbefa1",
    "stable-ports/lean/SuperZeta/MellinRootPeeling.lean": "33184918a3d64176e58671194e7b348a21f0f145",
    "stable-ports/lean-ideal73/SuperZeta/Spectrum.lean": "587de719db632662bd95b8a3aba6dbf1a76aecfb",
    "lean/SuperZeta/CorrectionHighBand.lean": "7fc69e0b86af360c4def869c943ead1830b4bfb4",
}
APPLICATION_SOURCE = (
    "stable-ports/validation/alpoge-super-zeta/SpectralDirichletApplication.lean",
    "e0171008556304e6033261fba37f4e92b4dc3ff4",
)
APPLICATION_TARGET = "AlpogeSuperZeta.spectral_contact_on_quarter_line"
EXPECTED_CORE = (
    "SuperZeta.Spectrum.determinant_hasSum",
    "SuperZeta.Spectrum.newton_convolution",
    "SuperZeta.Spectrum.first_four_unit_coupling_traces",
    "SuperZeta.UnitSpectrum.determinant_product",
    "SuperZeta.UnitSpectrum.root_hasSum",
    "SuperZeta.UnitSpectrum.continuation_analytic",
    "SuperZeta.UnitSpectrum.equality_iff_riemann_zero",
    "SuperZeta.UnitSpectrum.difference_order",
    "SuperZeta.CorrectionHighBand.reference_bound",
    "SuperZeta.CorrectionHighBand.relative_error",
    "SuperZeta.CorrectionHighBand.nonzero",
    "SuperZeta.MellinRootPeeling.angle_order",
    "SuperZeta.MellinRootPeeling.finite_decomposition",
    "SuperZeta.MellinRootPeeling.relative_error_bound",
    "SuperZeta.MellinRootPeeling.recover_each_root",
    "SuperZeta.MellinRootPeeling.residual_shift_limit",
    "SuperZeta.MellinRootPeeling.read_residual",
    "SuperZeta.MellinRootPeeling.recover_from_mellin_alone",
)


def digest(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()


def git_blob(data: bytes) -> str:
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def write_json(path: Path, value) -> None:
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)


def captured(command, *, repo: Path, env=None) -> str:
    return subprocess.check_output(
        [str(x) for x in command], cwd=repo, env=env, text=True,
        stderr=subprocess.STDOUT,
    ).strip()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--mode", required=True, choices=("core", "with-application"))
    parser.add_argument("--lean", type=Path, help="Exact compiler; defaults to lake env lean --print-prefix/bin/lean")
    parser.add_argument("--objects", type=Path, help="Existing verified project object directory to prepend to LEAN_PATH")
    parser.add_argument("--dependency-provenance", type=Path,
                        help="Existing build/replay manifest to preserve, without asserting more than it reports")
    parser.add_argument("--memory-mib", type=int, default=5000)
    args = parser.parse_args()
    repo = args.repo.resolve(strict=True)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if (out / "accepted.json").exists() or (out / "dependency-report.json").exists():
        raise ValueError("Use a fresh output directory; stale acceptance cannot be reused.")
    include_application = args.mode == "with-application"
    source = Path(__file__).with_name("SpectralDependencyAudit.lean").resolve(strict=True)
    tool_objects = out / "audit-objects"
    tool_objects.mkdir()
    context = {
        "schemaVersion": 1, "mode": args.mode, "sourcePin": SOURCE_COMMIT,
        "checkout": captured(["git", "rev-parse", "HEAD"], repo=repo),
        "auditSourceSha256": digest(source), "runnerSha256": digest(Path(__file__)),
        "kernelReplayClaimedByThisRunner": False,
        "preparedDependencyBuildRequired": True,
    }
    write_json(out / "context.json", context)

    expected = dict(PROTECTED)
    if include_application:
        expected[APPLICATION_SOURCE[0]] = APPLICATION_SOURCE[1]
    source_records = {}
    for relative, blob in expected.items():
        path = repo / relative
        data = path.read_bytes()
        actual = git_blob(data)
        if actual != blob:
            raise ValueError(f"Protected theorem source differs from the reviewed pin: {relative}: {actual}")
        source_records[relative] = {"gitBlob": actual, "sha256": sha256(data).hexdigest()}
    context["protectedSources"] = source_records
    manifest = json.loads((repo / "lake-manifest.json").read_text())
    pins = {p["name"]: p.get("rev") for p in manifest["packages"]}
    if pins.get("mathlib") != MATHLIB_COMMIT:
        raise ValueError("Unexpected Mathlib pin.")
    if include_application and pins.get("GRH") != GRH_COMMIT:
        raise ValueError("Unexpected compact Dirichlet pin.")
    context["manifestPins"] = pins
    if args.dependency_provenance:
        dependency_manifest = args.dependency_provenance.resolve(strict=True)
        (out / "input-dependency-provenance.json").write_bytes(dependency_manifest.read_bytes())
        context["inputDependencyProvenanceSha256"] = digest(dependency_manifest)

    lean = args.lean.resolve(strict=True) if args.lean else (
        Path(captured(["lake", "env", "lean", "--print-prefix"], repo=repo)) / "bin/lean"
    )
    version = captured([lean, "--version"], repo=repo)
    if "Lean (version 4.35.0," not in version or LEAN_COMMIT not in version:
        raise ValueError(f"Unexpected Lean runtime: {version}")
    context["leanVersion"] = version
    env = dict(os.environ)
    base_search = env.get("LEAN_PATH") or captured(["lake", "env", "printenv", "LEAN_PATH"], repo=repo)
    search = [str(tool_objects)]
    if args.objects:
        search.append(str(args.objects.resolve(strict=True)))
    search.append(base_search)
    env["LEAN_PATH"] = os.pathsep.join(search)
    context["leanPath"] = env["LEAN_PATH"]
    write_json(out / "context.json", context)

    executions = []
    def run(command, label):
        command = [str(x) for x in command]
        print(f"Spectral provenance: {label}", flush=True)
        start = time.monotonic()
        log = out / f"{label}.log"
        with log.open("w", encoding="utf-8") as stream:
            result = subprocess.run(command, cwd=repo, env=env, stdout=stream, stderr=subprocess.STDOUT)
        executions.append({"label": label, "command": command, "exitCode": result.returncode,
                           "seconds": time.monotonic() - start, "logSha256": digest(log)})
        write_json(out / "executions.json", executions)
        if result.returncode:
            raise RuntimeError(f"{label} failed with exit {result.returncode}; see {log}")

    flags = [lean, "-j1", f"-M{args.memory_mib}", "--tstack=65536"]
    run([*flags, f"--root={source.parent}", "-o", tool_objects / "SpectralDependencyAudit.olean", source],
        "compile-auditor")
    target_report = out / "dependency-report.json"
    driver = out / "RunSpectralDependencyAudit.lean"
    modules = ["SpectralDependencyAudit", "SuperZeta.UnitSpectrum", "SuperZeta.MellinRootPeeling"]
    if include_application:
        modules.append("SpectralDirichletApplication")
    # JSON string quoting is appropriate here: this is a Lean string literal,
    # not shell text. All process invocations above use argument arrays.
    driver.write_text(
        "\n".join(f"import {module}" for module in modules)
        + "\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"
        + "#spectral_dependency_audit " + json.dumps(str(target_report))
        + (" with_application\n" if include_application else " core\n"),
        encoding="utf-8",
    )
    run([*flags, driver], "run-audit")
    report = json.loads(target_report.read_text())
    expected_targets = set(EXPECTED_CORE) | ({APPLICATION_TARGET} if include_application else set())
    actual_targets = [r["declaration"]["name"] for r in report["targets"]]
    if (report.get("schemaVersion") != 1 or report.get("passed") is not True
            or report.get("allTransitivePrivateBodiesLoaded") is not True
            or report.get("applicationControlIncluded") is not include_application
            or set(actual_targets) != expected_targets or len(actual_targets) != len(expected_targets)
            or any(r.get("passed") is not True for r in report["targets"])):
        raise ValueError("The emitted audit report does not cover the exact requested targets and policy.")
    if "SPECTRAL_DEPENDENCY_AUDIT_PASS" not in (out / "run-audit.log").read_text():
        raise ValueError("Compiler success marker missing.")
    write_json(out / "accepted.json", {
        "schemaVersion": 1, "accepted": True,
        "claim": "The listed core declarations have no transitive dependency on the recorded RH/GRH boundary declarations or propositions.",
        "scope": "declaration proof/type dependencies, not mathematical novelty or universal semantic independence",
        "coreTargetCount": len(EXPECTED_CORE),
        "actualApplicationPositiveControlChecked": include_application,
        "independentKernelReplayClaimed": False,
        "graphDeclarationCount": len(report["graph"]),
        "contextSha256": digest(out / "context.json"),
        "reportSha256": digest(target_report), "executionsSha256": digest(out / "executions.json"),
        "auditorObjects": {p.name: digest(p) for p in tool_objects.iterdir() if p.is_file()},
    })
    print(f"Spectral provenance accepted; application positive control checked: {include_application}", flush=True)


if __name__ == "__main__":
    main()
