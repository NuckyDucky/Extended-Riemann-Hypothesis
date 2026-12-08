"""Tenth pass B: exact all-field prime-cylinder/ERH joint proof.
Reuse accepted tenth-A and ninth-pass archives. Preserve all earlier graphs.
No new cofinal estimate, global certificate cover, or ERH proof is asserted.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import tomllib
import traceback

ORIGINAL = "388230f992d2b49255e26b648716bc497be9a781"
BASELINE = "1fe4d2f87d7e52241fe37d0a9991a4f9cb9ca743"
ACTUAL_CONTROL = "618bd7ae871fdb76e143a81d99fd1356ab56396f"
LEAN = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
PILOT = "verification/formal-target-integration/local/sixth-pass/"
SEVENTH = "verification/formal-target-integration/local/seventh-pass/"
EIGHTH = "verification/formal-target-integration/local/eighth-pass/"
TENTH = "verification/formal-target-integration/local/tenth-pass/"
JOINT = "verification/formal-target-integration/local/tenth-pass-joint/"
GREEN_CONTROL = "8d944b61bf7185c2f95a1a27bbf209305e3d8afa"
NINTH_CONTROL = "7312ecd8360237603c314dc5eb90a7a4ce1d6f5e"
NINTH_TAG = "ninth-pass-erh-assembly-20261208-131907-windows"
NINTH_SIZE = 1421116
NINTH_SHA = "fb9e55aa90793064de7081fb5e2f98ae4c9a18a79f780e93ac2b7de6adab0bcf"
RESIDUE_CONTROL = "86b7f4f4eeebdb3576a0d5730c765f74253db785"
AXIOM_PROVIDER_CONTROL = "488e48108395365c57f9f3ae57a84053dab59e7c"
AXIOM_FAMILIES = {"AxiomDedekindStableChallenge", "AxiomDedekindTransportedCandidate",
    "AxiomDifferentiabilityCompatibility",
    "DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.DedekindZetaNonvanishing",
    "DedekindZetaZeroFree.Main"}
NINTH_ROOTS = ["FormalTargets.ExtendedRiemannHypothesis", "Exploratory.ERHFieldOverlap",
    "ERHPoleResidue", "DedekindZetaRegularization", "ERHAssemblyLinked"]
EIGHTH_CONTROL = "91202e04c007f8c546133865d9624e8dfaa1a3d3"
EIGHTH_TAG = "eighth-pass-global-bridges-20261208-124801-windows"
SEVENTH_CONTROL = "9504fd55b5c78ed1e1915751c8c27f858bccac0f"
SEVENTH_TAG = "seventh-pass-reinforcement-20261208-122915-windows"
SEVENTH_SIZE = 528872
SEVENTH_SHA = "a06b3b2e153f4ee8fa064b8cc9f8eeac861336fe83e5ab409a00617e9411ce22"
SIXTH_CONTROL = "26957df2f3d7a653796f7c3744fa79d93c22d05a"
SIXTH_TAG = "sixth-pass-linked31-20261208-121041-windows"
SIXTH_SHA = "e0ac26ed4651409c6cf031540797ababc3225fce7051215d928847c0beac7eea"
SIXTH_SIZE = 474021
COUNT_CONTROL = "66da27c1f2292383da12b835b8e2b8e843279dfd"
COUNT_TAG = "count31-hu-audit-retry-20261208-115015-windows"
COUNT_SIZE = 1847222
COUNT_SHA = "ff2d683994fbfad4f8cf271ff68de9c5696b458a4d9d3fbcdb9f57fb63d694d2"
COUNT_AUDIT = "cde7f77ccbdefc2eef84440d8e8d736bcda2c8367de31bd1da9282bb2338cb5a"
GRH = "72fead102f663d5c7a407964a13dc0cf9d977207"
WEIGHTED = "verification/stable-weighted-dottie-scope/"
REINFORCEMENT = "verification/dottie-certificate-reinforcement/source/"
REPO = "NuckyDucky/Extended-Riemann-Hypothesis"
TAG = "hu-dottie-actual-windows-20261208-111248"
FOURTH = "fourth-pass-windows-20261208-111248"
ARCHIVES = {
    TAG: (142681, "e292bbe27322b99f9ed052226431b8041d2fe846d2ef94ee46657c6fac5fa854"),
    FOURTH: (629265, "0df5ff7ca5b154c85e44247c3bafe055acc180e37b03b5201756335570a56ae4"),
}
HU = {
    "HeckeStableChallenge.olean": "d41360f9cb1e63016a27f54b03827aaf1611d0835f34b9085f0267df14e0e7e0",
    "HeckeStableChallenge.olean.private": "e72d3ab6f81df6215a0dfb00b501e5d959b1c017fed5d7a48d7103482f269097",
    "HeckeStableChallenge.olean.server": "8efc8b67f0ef77e730a8f97c6aa1e8fd8b2e2ad9886429da541076c0cb498230",
    "HuTransportedCandidate.olean": "89c396476a097c498862ebd3c68c75f5d0c3c95f4e060a313153cc0a9ab31c22",
    "HuDifferentiabilityCompatibility.olean": "d81936e7081f4d782237fbe6631679d7c13628bd906e87896c46972f403a29e5",
    "HeckeSevenEighthsSolution.olean": "ac91396122550907e216f285915a707fb4d9375c29734ff44e3a39129358dfb1",
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
COUNT = "DedekindDiscriminant23ThirtyOneCount"
EXCLUSION = "Discriminant23FiniteClassExclusion"
SIXTH_ROOTS = ["DirectAbelianScope", "DottieReinforcementCore", "DottieHeight31Reinforcement", "DottieHeight31Linked"]
SIXTH_MODULES = {"CompactDirichletFieldStatements", "ERH.StableCompactDirichlet",
    "CompactDirichletFieldLink", "DirectAbelianScope", "DedekindWeightedDottieSamples",
    "DedekindWeightedDottieCompleteness", "DottieReinforcementCore",
    "DottieHeight31Reinforcement", "DottieHeight31Linked"}
NEW_ROOTS = ["DottieLowHeightReinforcement", "DottieHeight100Reinforcement", "DottieCertificateReinforcement"]
SEVENTH_ROOTS = SIXTH_ROOTS + NEW_ROOTS
SEVENTH_MODULES = SIXTH_MODULES | set(NEW_ROOTS)
EIGHTH_ROOTS = SEVENTH_ROOTS + ["DottieGlobalTailLinked"]
GREEN_ROOTS = ["PrimeHornAllRanks", "PrimeHornMarkerQuadrature", "SexticRootWindow",
    "SexticRootWindowAnalyticBridge", "GreenBlockVolume", "SexticGreenRotations",
    "PrimeHornFlip829", "SexticJoinedWindows", "TenthPassGreenLinked"]
STAGE_A_ROOTS = EIGHTH_ROOTS + GREEN_ROOTS
JOINT_ROOTS = ["AllFieldGreenRanks", "CylinderPrimePairOverlap", "DirichletFieldApplications",
    "CylinderDyadicWindows", "FieldResults", "ERHAssemblyLinked", "TenthPassERHLinked"]
ROOTS = STAGE_A_ROOTS + JOINT_ROOTS
ACTUAL = "HuDottieFiniteRightEdgeLegacy"
SUPPLIER = "DedekindDiscriminant23SevenEighths"
COVERAGE = "DedekindSevenEighthsCoverage"
BLOCKED = {"HeckeSevenEighthsTransfer", "HuTransportedProof"}
IMPORT = re.compile(r"(?m)^(?:(?:public|private|meta) )*import[ \t]+([^\n]+)")
BAD = re.compile(r"sorryAx|declaration uses .sorry.", re.IGNORECASE)

def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(8 * 1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()

def blob(data):
    return hashlib.sha1(("blob %d\0" % len(data)).encode() + data).hexdigest()

def imports(data):
    # Remove nested Lean block comments so commented import examples are not owners.
    s = data.decode("utf-8-sig")
    depth = 0
    buf = []
    i = 0
    while i < len(s):
        if s.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and s.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if s[i] == "\n":
                buf.append("\n")
            i += 1
        else:
            buf.append(s[i])
            i += 1
    return [w for line in IMPORT.findall("".join(buf))
            for w in line.split("--", 1)[0].split() if w != "all"]

def load(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))

def save(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

def module_path(name):
    return Path(*name.split("."))

def flags(options, prefix=""):
    out = []
    for k, v in options.items():
        name = prefix + "." + k if prefix else k
        if isinstance(v, dict):
            out.extend(flags(v, name))
        else:
            out.append("-D" + name + "=" + (str(v).lower() if isinstance(v, bool) else str(v)))
    return out

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--pilot-commit", required=True)
    ap.add_argument("--actual-root", type=Path)
    ap.add_argument("--count-root", type=Path)
    ap.add_argument("--sixth-root", type=Path)
    ap.add_argument("--seventh-root", type=Path)
    ap.add_argument("--eighth-root", type=Path)
    ap.add_argument("--green-root", type=Path, help="Completed stage A run directory; auto-select a unique latest accepted run.")
    ap.add_argument("--ninth-root", type=Path)
    ap.add_argument("--rebuild-eighth", action="store_true", help="Only if the previous local archive is unavailable; rebuild the small eighth-pass bridge.")
    ap.add_argument("--memory-mib", type=int, default=18000)
    ap.add_argument("--plan-only", action="store_true")
    ap.add_argument("--resume-from", type=Path, help="Resume a stage-B checkpoint at this exact control commit.")
    ap.add_argument("--upload", action="store_true")
    a = ap.parse_args()
    require(not (a.resume_from and a.plan_only), "--resume-from and --plan-only are mutually exclusive")
    checkpoint = a.resume_from.resolve(strict=True) if a.resume_from else None
    repo = Path.cwd().resolve()
    actual_root = (a.actual_root or Path.home() / "ERH-Local/RESULTS/hu-dottie-actual-20261208-111248").resolve()
    count_root = (a.count_root or actual_root.parent / "count31-hu-audit-retry-20261208-115015").resolve()
    sixth_root = (a.sixth_root or actual_root.parent / "sixth-pass-linked31-20261208-121041").resolve()
    seventh_root = (a.seventh_root or actual_root.parent / "seventh-pass-reinforcement-20261208-122915").resolve()
    eighth_root = (a.eighth_root or actual_root.parent / "eighth-pass-global-bridges-20261208-124801").resolve()
    ninth_root = (a.ninth_root or actual_root.parent / "ninth-pass-erh-assembly-20261208-131907").resolve()
    green_root = a.green_root.resolve() if a.green_root else None
    out = actual_root.parent / ("tenth-pass-joint-erh-" + time.strftime("%Y%m%d-%H%M%S"))
    out.mkdir()
    src = out / "source"
    objs = out / "objects"
    logs = out / "logs"
    for p in (src, objs, logs):
        p.mkdir()
    summary = {"schema": "erh-windows-tenth-pass-joint-erh-v1", "controlCommit": a.pilot_commit,
               "original": ORIGINAL, "actualControl": ACTUAL_CONTROL,
               "count31InputAuthenticated": False, "sixthPassInputAuthenticated": False, "reinforcementAccepted": False, "seventhPassInputAuthenticated": False, "globalConditionalBridgesAccepted": False, "greenBlockRefinementsAccepted": False, "eighthPassInputAuthenticated": False, "linkedHeight31Accepted": False,
               "weightedCertificateIntegrationAccepted": False, "fullERHAccepted": False,
               "originalHuReplayRepeated": False, "originalAxiomTransportRepeated": False,
               "stageAInputAuthenticated": False, "ninthInputAuthenticated": False,
               "jointERHConditionalBridgesAccepted": False, "records": {}}
    summary_path = out / "summary.json"
    env = dict(os.environ)

    def state():
        save(summary_path, summary)

    def capture(argv):
        return subprocess.check_output([str(x) for x in argv], cwd=repo, env=env)

    def git(*argv):
        return capture(["git", *argv])

    def show(ref, path):
        return git("show", ref + ":" + path)

    def pinned(ref, path):
        raw = show(ref, path)
        expected = git("rev-parse", ref + ":" + path).decode().strip()
        require(blob(raw) == expected, "Source blob mismatch: " + path)
        return raw

    def logrun(argv, label, *, strict=True):
        print("\n" + label, flush=True)
        target = logs / (label + ".txt")
        with target.open("wb") as f:
            p = subprocess.Popen([str(x) for x in argv], cwd=repo, env=env,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            for line in iter(p.stdout.readline, b""):
                f.write(line)
                f.flush()
                print(line.decode("utf-8", errors="replace").rstrip(), flush=True)
            rc = p.wait()
        if strict:
            require(rc == 0, label + " failed with exit " + str(rc))
            require(not BAD.search(target.read_text(encoding="utf-8", errors="replace")),
                    label + " reported an untrusted declaration")
        return target, rc

    def lean(argv, label):
        return logrun(["lean", "-j1", "-M" + str(a.memory_mib), "--tstack=65536", *argv], label)

    def check_receipt(s, r, expected_roots):
        report = load(r)
        require(s["denseAuditPassed"] is True and digest(r) == s["auditReportSHA256"],
                "Prior dense audit report mismatch")
        require(report["accepted"] is True and report["allTransitivePrivateBodiesLoaded"] is True
                and not report["additionalAxioms"] and set(report["actualAxioms"]) <= AXIOMS
                and report["rootModules"] == expected_roots, "Prior dense audit scope mismatch")

    def object_family(p):
        return {x.name: digest(x) for x in sorted(p.parent.glob(p.name + "*"))
                if x.is_file() and (x.name == p.name or x.name.startswith(p.name + "."))}

    def verify_family_records(records, root):
        for rec in records:
            primary = root / module_path(rec["module"]).with_suffix(".olean")
            items = {x["name"]: x["sha256"] for x in rec["objectFamily"]}
            require(primary.name in items, "Missing object receipt: " + rec["module"])
            for name, sha in items.items():
                require(Path(name).name == name and
                        (name == primary.name or name.startswith(primary.name + ".")),
                        "Invalid object family name")
                require(digest(primary.parent / name) == sha, "Prior object changed: " + name)

    try:
        state()
        require(re.fullmatch(r"[0-9a-f]{40}", a.pilot_commit), "Use full pilot commit")
        require(git("rev-parse", "HEAD").decode().strip() == ORIGINAL, "Original checkout changed")
        require(git("-C", str(repo / ".lake/packages/mathlib"), "rev-parse", "HEAD").decode().strip() == MATHLIB,
                "Mathlib checkout changed")
        subprocess.run(["git", "merge-base", "--is-ancestor", COUNT_CONTROL, a.pilot_commit], cwd=repo, check=True)
        subprocess.run(["git", "merge-base", "--is-ancestor", SIXTH_CONTROL, a.pilot_commit], cwd=repo, check=True)
        subprocess.run(["git", "merge-base", "--is-ancestor", SEVENTH_CONTROL, a.pilot_commit], cwd=repo, check=True)
        subprocess.run(["git", "merge-base", "--is-ancestor", EIGHTH_CONTROL, a.pilot_commit], cwd=repo, check=True)
        require(git("-C", str(repo / ".lake/packages/GRH"), "rev-parse", "HEAD").decode().strip() == GRH,
                "Compact Dirichlet package revision changed")
        version = capture(["lean", "--version"]).decode().strip()
        require(LEAN in version and "version 4.35.0," in version, "Compiler mismatch")
        summary["lean"] = version
        seven = shutil.which("7z.exe") or str(Path(os.environ["ProgramFiles"]) / "7-Zip/7z.exe")
        evidence = out / "authenticated-evidence"
        evidence.mkdir()
        for tag, (size, sha) in ARCHIVES.items():
            archive = actual_root / (tag + ".7z")
            require(archive.is_file() and archive.stat().st_size == size and digest(archive) == sha,
                    "Local release archive not present or wrong digest: " + str(archive))
            dest = evidence / tag
            dest.mkdir()
            logrun([seven, "t", archive], "test-" + tag)
            logrun([seven, "x", "-y", "-o" + str(dest), archive], "extract-" + tag)
        actual = evidence / TAG
        fourth = evidence / FOURTH
        old = fourth / "previous"
        retry = fourth / "retry"
        actual_s = load(actual / "summary.json")
        retry_s = load(retry / "summary.json")
        prior = load(old / "summary.json")
        require(actual_s["pilotCommit"] == ACTUAL_CONTROL and actual_s["actualCompileOK"] is True
                and actual_s["actualReplayOK"] is True and actual_s["finished"] is True,
                "Actual supplier receipt differs")
        check_receipt(actual_s, actual / "declaration-audit.json", [ACTUAL])
        check_receipt(retry_s, retry / "declaration-audit.json", ["SzpiroFieldMonotone",
                      "BombieriHypersurfaceTransport", "HuDottieRightMatch",
                      "SzpiroConstantComparison", "HuDottieFiniteConditionalLegacy"])
        require(digest(actual / "objects" / (ACTUAL + ".olean")) == actual_s["actualObjectSHA256"],
                "Actual consumer object digest mismatch")
        require((actual / "logs" / (ACTUAL + ".replay.txt")).read_text(encoding="utf-8-sig").splitlines().count(
                    "KERNEL_REPLAY " + ACTUAL) == 1, "Actual replay marker missing")
        verify_family_records(retry_s["reused"], old / "objects")
        verify_family_records(retry_s["records"], retry / "objects")
        hu_root = actual_root / "hu-inputs"
        for name, sha in HU.items():
            p = (old / "objects" if name.startswith("HeckeStableChallenge.") else hu_root) / name
            require(p.is_file() and digest(p) == sha, "Authenticated Hu input missing or changed: " + str(p))
            if name == "HuTransportedCandidate.olean":
                require(p.stat().st_size == 2035415096, "Wrong Hu candidate size")
        summary["priorArchives"] = {tag: {"bytes": n, "sha256": h} for tag, (n,h) in ARCHIVES.items()}
        summary["actualObjectSHA256"] = actual_s["actualObjectSHA256"]
        summary["priorActualAuditSHA256"] = actual_s["auditReportSHA256"]
        summary["priorArchivesAuthenticated"] = True
        state()
        print("Both uploaded fourth-pass evidence archives authenticated; actual Hu input and prior audit verified.", flush=True)
        count_archive = count_root / (COUNT_TAG + ".7z")
        require(count_archive.is_file() and count_archive.stat().st_size == COUNT_SIZE and
                digest(count_archive) == COUNT_SHA, "Height-31 archive absent or wrong digest: " + str(count_archive))
        count_evidence = evidence / COUNT_TAG
        count_evidence.mkdir()
        logrun([seven, "t", count_archive], "test-" + COUNT_TAG)
        logrun([seven, "x", "-y", "-o" + str(count_evidence), count_archive], "extract-" + COUNT_TAG)
        count_s = load(count_evidence / "summary.json")
        require(count_s["controlCommit"] == COUNT_CONTROL and count_s["original"] == ORIGINAL
                and count_s["actualControl"] == ACTUAL_CONTROL and count_s["lean"] == version
                and count_s["count31Accepted"] is True and count_s["actualHuDependencyVerified"] is True
                and count_s["finished"] is True and count_s["auditReportSHA256"] == COUNT_AUDIT
                and count_s["actualObjectSHA256"] == actual_s["actualObjectSHA256"]
                and count_s["priorActualAuditSHA256"] == actual_s["auditReportSHA256"]
                and count_s["huInputSHA256"] == HU, "Height-31 acceptance receipt mismatch")
        check_receipt(count_s, count_evidence / "declaration-audit.json", [COUNT, EXCLUSION])
        count_plan = load(count_evidence / "build-plan.json")
        count_modules = count_s["plannedRebuild"]
        require(len(count_modules) == 39 and set(count_modules) == set(count_s["records"])
                and len(set(count_modules)) == 39 and set(count_s["replays"]) == {COUNT, EXCLUSION},
                "Height-31 compiled/replayed inventory incomplete")
        for n in count_modules:
            rec = count_s["records"][n]
            file = count_evidence / "source" / module_path(n).with_suffix(".lean")
            raw = file.read_bytes()
            require(blob(raw) == rec["sourceBlob"] and digest(file) == rec["sourceSHA256"]
                    and count_plan[n]["source"] == rec["source"] and count_plan[n]["sourceBlob"] == rec["sourceBlob"],
                    "Count source receipt mismatch: " + n)
            ref = COUNT_CONTROL if rec["source"].startswith("verification/") else ORIGINAL
            require(git("rev-parse", ref + ":" + rec["source"]).decode().strip() == rec["sourceBlob"],
                    "Count source no longer matches exact pinned Git blob: " + n)
            dest = count_evidence / "objects" / module_path(n).with_suffix(".olean")
            require(dest.is_file() and object_family(dest) == rec["objects"], "Count object family changed: " + n)
            log = count_evidence / "logs" / ("compile-" + n + ".txt")
            require(digest(log) == rec["compileLogSha256"]
                    and not BAD.search(log.read_text(encoding="utf-8", errors="replace")),
                    "Count compilation log differs: " + n)
        for n in (COUNT, EXCLUSION):
            log = count_evidence / "logs" / ("replay-" + n + ".txt")
            require(digest(log) == count_s["replays"][n] and
                    log.read_text(encoding="utf-8", errors="replace").splitlines().count("KERNEL_REPLAY " + n) == 1,
                    "Count replay log mismatch: " + n)
        require(digest(actual / "objects/FullRebuildAudit.olean") == count_s["auditorObjectSHA256"],
                "Prior auditor object differs")
        summary["count31InputAuthenticated"] = True
        summary["count31Input"] = {"tag": COUNT_TAG, "archiveSHA256": COUNT_SHA,
                                   "auditSHA256": COUNT_AUDIT, "preservedModules": count_modules,
                                   "replays": count_s["replays"]}
        summary["count31SourceCommit"] = COUNT_CONTROL
        state()
        print("COUNT31_INPUT_AUTHENTICATED: 39 object families and both independent replays", flush=True)
        summary["huInputSHA256"] = HU
        config_path = repo / "lakefile.dottie-local.toml"
        require(config_path.is_file(), "Existing Dottie Lake config missing")
        summary["localLakeSHA256"] = digest(config_path)
        require(summary["localLakeSHA256"] == count_s["localLakeSHA256"], "Dottie Lake configuration changed since count verification")
        sixth_archive = sixth_root / (SIXTH_TAG + ".7z")
        require(sixth_archive.is_file() and sixth_archive.stat().st_size == SIXTH_SIZE
                and digest(sixth_archive) == SIXTH_SHA, "Sixth-pass archive absent or wrong digest")
        sixth_evidence = evidence / SIXTH_TAG
        sixth_evidence.mkdir()
        logrun([seven, "t", sixth_archive], "test-" + SIXTH_TAG)
        logrun([seven, "x", "-y", "-o" + str(sixth_evidence), sixth_archive], "extract-" + SIXTH_TAG)
        sixth_s = load(sixth_evidence / "summary.json")
        require(sixth_s["schema"] == "erh-windows-linked31-certificates-v1"
                and sixth_s["controlCommit"] == SIXTH_CONTROL and sixth_s["original"] == ORIGINAL
                and sixth_s["actualControl"] == ACTUAL_CONTROL and sixth_s["lean"] == version
                and sixth_s["localLakeSHA256"] == summary["localLakeSHA256"]
                and sixth_s["count31Input"] == summary["count31Input"]
                and sixth_s["huInputSHA256"] == HU
                and sixth_s["auditorObjectSHA256"] == digest(actual / "objects/FullRebuildAudit.olean")
                and all(sixth_s.get(k) is True for k in (
                    "count31InputAuthenticated", "linkedHeight31Accepted", "weightedCertificateIntegrationAccepted",
                    "actualHuDependencyVerified", "actualDirichletDependencyVerified", "finished"))
                and sixth_s["fullERHAccepted"] is False, "Sixth-pass acceptance receipt mismatch")
        check_receipt(sixth_s, sixth_evidence / "declaration-audit.json", SIXTH_ROOTS)
        sixth_plan = load(sixth_evidence / "build-plan.json")
        require(set(sixth_s["plannedRebuild"]) == SIXTH_MODULES
                and len(sixth_s["plannedRebuild"]) == len(SIXTH_MODULES)
                and set(sixth_s["records"]) == SIXTH_MODULES
                and set(sixth_s["replays"]) == set(SIXTH_ROOTS), "Sixth-pass inventory differs")
        require((sixth_evidence / "root-modules.txt").read_bytes() == "\n".join(SIXTH_ROOTS).encode("ascii")
                and digest(sixth_evidence / "root-modules.txt") == sixth_s["rootInventorySHA256"],
                "Sixth-pass root inventory differs")
        for n in sixth_s["plannedRebuild"]:
            rec = sixth_s["records"][n]
            file = sixth_evidence / "source" / module_path(n).with_suffix(".lean")
            require(blob(file.read_bytes()) == rec["sourceBlob"] and digest(file) == rec["sourceSHA256"]
                    and all(rec[k] == sixth_plan[n][k] for k in ("source", "sourceBlob", "sourceSHA256")),
                    "Sixth-pass source mismatch: " + n)
            ref = SIXTH_CONTROL if n == "DottieHeight31Linked" else (
                COUNT_CONTROL if n in ("DottieReinforcementCore", "DottieHeight31Reinforcement") else ORIGINAL)
            require(pinned(ref, rec["source"]) == file.read_bytes(), "Pinned source mismatch: " + n)
            primary = sixth_evidence / "objects" / module_path(n).with_suffix(".olean")
            require(primary.is_file() and object_family(primary) == rec["objects"], "Sixth-pass object mismatch: " + n)
            log = sixth_evidence / "logs" / ("compile-" + n + ".txt")
            require(digest(log) == rec["compileLogSha256"]
                    and not BAD.search(log.read_text(encoding="utf-8", errors="replace")), "Sixth-pass compile log mismatch: " + n)
        for n in SIXTH_ROOTS:
            log = sixth_evidence / "logs" / ("replay-" + n + ".txt")
            require(digest(log) == sixth_s["replays"][n]
                    and log.read_text(encoding="utf-8", errors="replace").splitlines().count(
                        "KERNEL_REPLAY " + n) == 1, "Sixth-pass replay mismatch: " + n)
        summary["sixthPassInputAuthenticated"] = True
        summary["sixthPassInput"] = {"tag": SIXTH_TAG, "archiveSHA256": SIXTH_SHA,
            "summarySHA256": digest(sixth_evidence / "summary.json"),
            "auditSHA256": sixth_s["auditReportSHA256"], "replays": sixth_s["replays"]}
        state()
        print("SIXTH_PASS_INPUT_AUTHENTICATED: nine object families and four replays", flush=True)
        seventh_archive = seventh_root / (SEVENTH_TAG + ".7z")
        require(seventh_archive.is_file() and seventh_archive.stat().st_size == SEVENTH_SIZE
                and digest(seventh_archive) == SEVENTH_SHA, "Seventh-pass archive absent or wrong digest")
        seventh_evidence = evidence / SEVENTH_TAG
        seventh_evidence.mkdir()
        logrun([seven, "t", seventh_archive], "test-" + SEVENTH_TAG)
        logrun([seven, "x", "-y", "-o" + str(seventh_evidence), seventh_archive], "extract-" + SEVENTH_TAG)
        seventh_s = load(seventh_evidence / "summary.json")
        require(seventh_s["schema"] == "erh-windows-dottie-reinforcement-v1"
                and seventh_s["controlCommit"] == SEVENTH_CONTROL and seventh_s["original"] == ORIGINAL
                and seventh_s["actualControl"] == ACTUAL_CONTROL and seventh_s["lean"] == version
                and seventh_s["localLakeSHA256"] == summary["localLakeSHA256"]
                and seventh_s["sixthPassInput"] == summary["sixthPassInput"]
                and seventh_s["count31Input"] == summary["count31Input"] and seventh_s["huInputSHA256"] == HU
                and seventh_s["auditorObjectSHA256"] == digest(actual / "objects/FullRebuildAudit.olean")
                and all(seventh_s.get(k) is True for k in ("sixthPassInputAuthenticated",
                    "count31InputAuthenticated", "reinforcementAccepted", "linkedHeight31Accepted",
                    "weightedCertificateIntegrationAccepted", "actualHuDependencyVerified",
                    "actualDirichletDependencyVerified", "finished"))
                and seventh_s["fullERHAccepted"] is False, "Seventh-pass acceptance receipt mismatch")
        check_receipt(seventh_s, seventh_evidence / "declaration-audit.json", SEVENTH_ROOTS)
        seventh_plan = load(seventh_evidence / "build-plan.json")
        require(set(seventh_s["plannedRebuild"]) == SEVENTH_MODULES
                and len(seventh_s["plannedRebuild"]) == len(SEVENTH_MODULES)
                and set(seventh_s["records"]) == SEVENTH_MODULES
                and set(seventh_s["replays"]) == set(SEVENTH_ROOTS), "Seventh-pass inventory differs")
        require((seventh_evidence / "root-modules.txt").read_bytes() == "\n".join(SEVENTH_ROOTS).encode("ascii")
                and digest(seventh_evidence / "root-modules.txt") == seventh_s["rootInventorySHA256"],
                "Seventh-pass root inventory differs")
        for n in seventh_s["plannedRebuild"]:
            rec = seventh_s["records"][n]
            file = seventh_evidence / "source" / module_path(n).with_suffix(".lean")
            require(blob(file.read_bytes()) == rec["sourceBlob"] and digest(file) == rec["sourceSHA256"]
                    and all(rec[k] == seventh_plan[n][k] for k in ("source", "sourceBlob", "sourceSHA256")),
                    "Seventh-pass source mismatch: " + n)
            if n in SIXTH_MODULES:
                require(rec == sixth_s["records"][n], "Earlier object receipt changed: " + n)
            else:
                require(pinned(SIXTH_CONTROL, rec["source"]) == file.read_bytes(), "Pinned source mismatch: " + n)
            primary = seventh_evidence / "objects" / module_path(n).with_suffix(".olean")
            require(primary.is_file() and object_family(primary) == rec["objects"], "Seventh-pass object mismatch: " + n)
            log = seventh_evidence / "logs" / ("compile-" + n + ".txt")
            require(digest(log) == rec["compileLogSha256"]
                    and not BAD.search(log.read_text(encoding="utf-8", errors="replace")), "Seventh-pass compile log mismatch: " + n)
        for n in SEVENTH_ROOTS:
            log = seventh_evidence / "logs" / ("replay-" + n + ".txt")
            require(digest(log) == seventh_s["replays"][n]
                    and log.read_text(encoding="utf-8", errors="replace").splitlines().count(
                        "KERNEL_REPLAY " + n) == 1, "Seventh-pass replay mismatch: " + n)
            if n in SIXTH_ROOTS:
                require(seventh_s["replays"][n] == sixth_s["replays"][n], "Earlier replay changed: " + n)
        summary["seventhPassInputAuthenticated"] = True
        summary["seventhPassInput"] = {"tag": SEVENTH_TAG, "archiveSHA256": SEVENTH_SHA,
            "summarySHA256": digest(seventh_evidence / "summary.json"),
            "auditSHA256": seventh_s["auditReportSHA256"], "replays": seventh_s["replays"]}
        state()
        print("SEVENTH_PASS_INPUT_AUTHENTICATED: twelve object families and seven replays", flush=True)
        eighth_s = None
        eighth_plan = None
        eighth_evidence = None
        if not a.rebuild_eighth:
            eighth_archive = eighth_root / (EIGHTH_TAG + ".7z")
            checksum = eighth_root / (EIGHTH_TAG + ".sha256.txt")
            require(eighth_archive.is_file() and checksum.is_file(),
                    "Local eighth-pass archive/checksum absent; use --rebuild-eighth only if unavailable")
            fields = checksum.read_text(encoding="utf-8-sig").strip().split()
            require(len(fields) == 2 and fields[1] == eighth_archive.name
                    and re.fullmatch(r"[0-9a-fA-F]{64}", fields[0])
                    and digest(eighth_archive) == fields[0].lower(), "Local eighth-pass checksum mismatch")
            eighth_evidence = evidence / EIGHTH_TAG
            eighth_evidence.mkdir()
            logrun([seven, "t", eighth_archive], "test-" + EIGHTH_TAG)
            logrun([seven, "x", "-y", "-o" + str(eighth_evidence), eighth_archive], "extract-" + EIGHTH_TAG)
            eighth_s = load(eighth_evidence / "summary.json")
            require(eighth_s["schema"] == "erh-windows-dottie-global-bridges-v1"
                    and eighth_s["controlCommit"] == EIGHTH_CONTROL and eighth_s["original"] == ORIGINAL
                    and eighth_s["actualControl"] == ACTUAL_CONTROL and eighth_s["lean"] == version
                    and eighth_s["localLakeSHA256"] == summary["localLakeSHA256"]
                    and eighth_s["count31Input"] == summary["count31Input"]
                    and eighth_s["sixthPassInput"] == summary["sixthPassInput"]
                    and eighth_s["seventhPassInput"] == summary["seventhPassInput"]
                    and eighth_s["huInputSHA256"] == HU
                    and eighth_s["auditorObjectSHA256"] == digest(actual / "objects/FullRebuildAudit.olean")
                    and all(eighth_s.get(k) is True for k in ("seventhPassInputAuthenticated",
                        "count31InputAuthenticated", "sixthPassInputAuthenticated",
                        "reinforcementAccepted", "linkedHeight31Accepted",
                        "weightedCertificateIntegrationAccepted", "globalConditionalBridgesAccepted",
                        "actualHuDependencyVerified", "actualDirichletDependencyVerified", "finished"))
                    and eighth_s["fullERHAccepted"] is False, "Eighth-pass acceptance receipt mismatch")
            check_receipt(eighth_s, eighth_evidence / "declaration-audit.json", EIGHTH_ROOTS)
            eighth_plan = load(eighth_evidence / "build-plan.json")
            require(SEVENTH_MODULES | {"DottieGlobalTailLinked"} <= set(eighth_s["plannedRebuild"])
                    and set(eighth_s["records"]) == set(eighth_s["plannedRebuild"])
                    and len(eighth_s["plannedRebuild"]) == len(eighth_s["records"])
                    and set(eighth_s["replays"]) == set(EIGHTH_ROOTS), "Eighth-pass inventory differs")
            require((eighth_evidence / "root-modules.txt").read_bytes() == "\n".join(EIGHTH_ROOTS).encode("ascii")
                    and digest(eighth_evidence / "root-modules.txt") == eighth_s["rootInventorySHA256"],
                    "Eighth-pass root inventory differs")
            for n in eighth_s["plannedRebuild"]:
                rec = eighth_s["records"][n]
                file = eighth_evidence / "source" / module_path(n).with_suffix(".lean")
                require(blob(file.read_bytes()) == rec["sourceBlob"] and digest(file) == rec["sourceSHA256"]
                        and all(rec[k] == eighth_plan[n][k] for k in ("source", "sourceBlob", "sourceSHA256")),
                        "Eighth-pass source mismatch: " + n)
                if n in SEVENTH_MODULES:
                    require(rec == seventh_s["records"][n], "Earlier object receipt changed: " + n)
                else:
                    ref = EIGHTH_CONTROL if n == "DottieGlobalTailLinked" else ORIGINAL
                    require(pinned(ref, rec["source"]) == file.read_bytes(), "Pinned source mismatch: " + n)
                primary = eighth_evidence / "objects" / module_path(n).with_suffix(".olean")
                require(primary.is_file() and object_family(primary) == rec["objects"], "Eighth-pass object mismatch: " + n)
                log = eighth_evidence / "logs" / ("compile-" + n + ".txt")
                require(digest(log) == rec["compileLogSha256"]
                        and not BAD.search(log.read_text(encoding="utf-8", errors="replace")),
                        "Eighth-pass compile log mismatch: " + n)
            for n in EIGHTH_ROOTS:
                log = eighth_evidence / "logs" / ("replay-" + n + ".txt")
                require(digest(log) == eighth_s["replays"][n]
                        and log.read_text(encoding="utf-8", errors="replace").splitlines().count(
                            "KERNEL_REPLAY " + n) == 1, "Eighth-pass replay mismatch: " + n)
                if n in SEVENTH_ROOTS:
                    require(eighth_s["replays"][n] == seventh_s["replays"][n], "Earlier replay changed: " + n)
            summary["eighthPassInputAuthenticated"] = True
            summary["eighthPassInput"] = {"tag": EIGHTH_TAG, "archiveSHA256": fields[0].lower(),
                "localChecksumAndInternalReceiptsVerified": True, "remoteMetadataIndependentlyVerified": False,
                "summarySHA256": digest(eighth_evidence / "summary.json"),
                "auditSHA256": eighth_s["auditReportSHA256"], "replays": eighth_s["replays"]}
            state()
            print("EIGHTH_PASS_LOCAL_INPUT_AUTHENTICATED: prior source/object/replay receipts preserved", flush=True)
        else:
            summary["eighthPassInput"] = {"rebuildRequested": True}
            state()
        # Never substitute a provisional green for a completed audit.
        if green_root is None:
            eligible = []
            for folder in sorted(actual_root.parent.glob("tenth-pass-green-blocks-*")):
                receipt_path = folder / "summary.json"
                if not receipt_path.is_file():
                    continue
                candidate = load(receipt_path)
                tag = folder.name + "-windows"
                if (candidate.get("controlCommit") == GREEN_CONTROL
                        and candidate.get("greenBlockRefinementsAccepted") is True
                        and candidate.get("denseAuditPassed") is True
                        and candidate.get("finished") is True
                        and (folder / (tag + ".7z")).is_file()
                        and (folder / (tag + ".sha256.txt")).is_file()):
                    eligible.append(folder)
            require(eligible, "Stage A must finish its dense audit and produce the local archive before stage B.")
            green_root = eligible[-1]
        green_tag = green_root.name + "-windows"
        green_archive = green_root / (green_tag + ".7z")
        green_checksum = green_root / (green_tag + ".sha256.txt")
        require(green_archive.is_file() and green_checksum.is_file(), "Stage-A archive/checksum missing")
        fields = green_checksum.read_text(encoding="utf-8-sig").strip().split()
        require(len(fields) == 2 and fields[1] == green_archive.name
                and re.fullmatch(r"[0-9a-fA-F]{64}", fields[0])
                and digest(green_archive) == fields[0].lower(), "Stage-A local checksum mismatch")
        green_evidence = evidence / green_tag
        green_evidence.mkdir()
        logrun([seven, "t", green_archive], "test-" + green_tag)
        logrun([seven, "x", "-y", "-o" + str(green_evidence), green_archive], "extract-" + green_tag)
        green_s = load(green_evidence / "summary.json")
        require(green_s["schema"] == "erh-windows-tenth-pass-green-blocks-v1"
                and green_s["controlCommit"] == GREEN_CONTROL and green_s["original"] == ORIGINAL
                and green_s["actualControl"] == ACTUAL_CONTROL and green_s["lean"] == version
                and green_s["localLakeSHA256"] == summary["localLakeSHA256"]
                and green_s["count31Input"] == summary["count31Input"]
                and green_s["sixthPassInput"] == summary["sixthPassInput"]
                and green_s["seventhPassInput"] == summary["seventhPassInput"]
                and green_s["eighthPassInput"] == summary["eighthPassInput"]
                and green_s["huInputSHA256"] == HU
                and green_s["auditorObjectSHA256"] == digest(actual / "objects/FullRebuildAudit.olean")
                and all(green_s.get(k) is True for k in ("count31InputAuthenticated",
                    "sixthPassInputAuthenticated", "seventhPassInputAuthenticated",
                    "globalConditionalBridgesAccepted", "greenBlockRefinementsAccepted",
                    "actualHuDependencyVerified", "actualDirichletDependencyVerified", "finished"))
                and green_s["fullERHAccepted"] is False, "Stage-A acceptance receipt mismatch")
        check_receipt(green_s, green_evidence / "declaration-audit.json", STAGE_A_ROOTS)
        green_plan = load(green_evidence / "build-plan.json")
        require(set(green_s["plannedRebuild"]) == set(green_s["records"])
                and len(green_s["plannedRebuild"]) == len(green_s["records"])
                and set(STAGE_A_ROOTS) <= set(green_s["records"])
                and set(green_s["replays"]) == set(STAGE_A_ROOTS), "Stage-A inventory differs")
        require((green_evidence / "root-modules.txt").read_bytes() ==
                "\n".join(STAGE_A_ROOTS).encode("ascii")
                and digest(green_evidence / "root-modules.txt") == green_s["rootInventorySHA256"],
                "Stage-A root inventory differs")
        require(digest(green_evidence / "namespace-import-manifest.json") ==
                green_s["namespaceImportManifestSHA256"], "Stage-A namespace manifest differs")
        for n in green_s["plannedRebuild"]:
            rec = green_s["records"][n]
            source = green_evidence / "source" / module_path(n).with_suffix(".lean")
            require(blob(source.read_bytes()) == rec["sourceBlob"] and digest(source) == rec["sourceSHA256"]
                    and all(rec[k] == green_plan[n][k] for k in ("source", "sourceBlob", "sourceSHA256")),
                    "Stage-A source record differs: " + n)
            primary = green_evidence / "objects" / module_path(n).with_suffix(".olean")
            require(primary.is_file() and object_family(primary) == rec["objects"],
                    "Stage-A object family differs: " + n)
            log = green_evidence / "logs" / ("compile-" + n + ".txt")
            require(digest(log) == rec["compileLogSha256"]
                    and not BAD.search(log.read_text(encoding="utf-8", errors="replace")),
                    "Stage-A compile log differs: " + n)
        for n in STAGE_A_ROOTS:
            log = green_evidence / "logs" / ("replay-" + n + ".txt")
            require(digest(log) == green_s["replays"][n]
                    and log.read_text(encoding="utf-8", errors="replace").splitlines().count(
                        "KERNEL_REPLAY " + n) == 1, "Stage-A replay differs: " + n)
        if eighth_s is not None:
            for n, rec in eighth_s["records"].items():
                require(green_s["records"][n] == rec, "Stage-A changed prior compilation record: " + n)
            for n, sha in eighth_s["replays"].items():
                require(green_s["replays"][n] == sha, "Stage-A changed prior replay: " + n)
        summary["stageAInputAuthenticated"] = True
        summary["stageAInput"] = {"tag":green_tag, "archiveSHA256":fields[0].lower(),
            "summarySHA256":digest(green_evidence / "summary.json"),
            "auditSHA256":green_s["auditReportSHA256"],
            "source":"local checksum, archived receipts, exact object families and replay logs"}
        state()
        print("STAGE_A_GREEN_AUDIT_AUTHENTICATED", flush=True)

        # Authenticate the already accepted exact final-target assembly and
        # its unified provider namespace. Do not retransport its supplier.
        ninth_archive = ninth_root / (NINTH_TAG + ".7z")
        require(ninth_archive.is_file() and ninth_archive.stat().st_size == NINTH_SIZE
                and digest(ninth_archive) == NINTH_SHA, "Pinned ninth-pass archive bytes differ")
        ninth_evidence = evidence / NINTH_TAG
        ninth_evidence.mkdir()
        logrun([seven, "t", ninth_archive], "test-" + NINTH_TAG)
        logrun([seven, "x", "-y", "-o" + str(ninth_evidence), ninth_archive], "extract-" + NINTH_TAG)
        ninth_s = load(ninth_evidence / "summary.json")
        require(ninth_s["schema"] == "erh-windows-ninth-pass-assembly-v1"
                and ninth_s["controlCommit"] == NINTH_CONTROL and ninth_s["original"] == ORIGINAL
                and ninth_s["lean"] == version and ninth_s["localLakeSHA256"] == summary["localLakeSHA256"]
                and ninth_s["providerControl"] == AXIOM_PROVIDER_CONTROL
                and all(ninth_s.get(k) is True for k in ("providerArtifactAuthenticated",
                    "providerFamiliesAuthenticated", "providerWindowsEntryReplayPassed",
                    "unifiedImportPreflightPassed", "actualAxiomProviderDependencyVerified",
                    "actualResidueDependencyVerified", "assemblyEquivalenceAccepted", "finished"))
                and ninth_s["fullERHAccepted"] is False, "Ninth-pass acceptance receipt mismatch")
        check_receipt(ninth_s, ninth_evidence / "declaration-audit.json", NINTH_ROOTS)
        require(set(ninth_s["records"]) == set(NINTH_ROOTS) | {"FullRebuildAudit"},
                "Ninth-pass object inventory differs")
        for n, rec in ninth_s["records"].items():
            source = ninth_evidence / "source" / module_path(n).with_suffix(".lean")
            require(source.read_bytes() == pinned(rec["sourceCommit"], rec["source"])
                    and digest(source) == rec["sourceSHA256"], "Ninth source mismatch: " + n)
            primary = ninth_evidence / "objects" / module_path(n).with_suffix(".olean")
            require(primary.is_file() and object_family(primary) == rec["objects"],
                    "Ninth object family differs: " + n)
            log = ninth_evidence / "logs" / ("compile-" + n + ".txt")
            require(digest(log) == rec["compileLogSHA256"] and
                    not BAD.search(log.read_text(encoding="utf-8", errors="replace")),
                    "Ninth compile log differs: " + n)
        for n, sha in ninth_s["replays"].items():
            log = ninth_evidence / "logs" / ("replay-" + n + ".txt")
            require(digest(log) == sha and log.read_text(encoding="utf-8", errors="replace").splitlines().count(
                "KERNEL_REPLAY " + n) == 1, "Ninth replay differs: " + n)
        require(set(NINTH_ROOTS) <= set(ninth_s["replays"]), "Ninth replay inventory missing")
        provider_receipt = ninth_evidence / "axiom-compatible-provider-receipt.json"
        provider = load(provider_receipt)
        require(digest(provider_receipt) == ninth_s["providerReceiptSHA256"]
                and provider["schema"] == "erh-axiom-compatible-provider-v1"
                and provider["accepted"] is True and provider["providerIssued"] is True
                and provider["currentCommit"] == AXIOM_PROVIDER_CONTROL
                and provider["objectFamiliesSha256"] == ninth_s["providerObjectFamilies"]
                and set(provider["objectFamiliesSha256"]) == AXIOM_FAMILIES,
                "Actual Axiom provider receipt differs")
        overlay_file = ninth_evidence / "unified-import-manifest.json"
        require(digest(overlay_file) == ninth_s["unifiedImportManifestSHA256"],
                "Ninth unified namespace receipt differs")
        ninth_overlay = ninth_root / "unified-imports"
        overlay_records = load(overlay_file)
        require(ninth_overlay.is_dir(), "Original ninth unified-imports directory missing")
        for relative, rec in overlay_records.items():
            rel = Path(relative)
            require(not rel.is_absolute() and ".." not in rel.parts
                    and (ninth_overlay / rel).is_file(), "Unsafe or missing ninth namespace member")
            file = ninth_overlay / rel
            require(not file.is_symlink() and file.stat().st_size == rec["bytes"]
                    and digest(file) == rec["sha256"], "Ninth namespace object changed: " + relative)
        actual_overlay = {p.relative_to(ninth_overlay).as_posix() for p in ninth_overlay.rglob("*")
                          if p.is_file() or p.is_symlink()}
        require(actual_overlay == set(overlay_records), "Unexpected ninth unified namespace members")
        for n, family in provider["objectFamiliesSha256"].items():
            for relative, sha in family.items():
                require(overlay_records[relative]["role"] == "authenticated-axiom-provider"
                        and overlay_records[relative]["sha256"] == sha,
                        "Provider object is not the authenticated ninth-pass object")
        summary["ninthInputAuthenticated"] = True
        summary["ninthInput"] = {"tag":NINTH_TAG,"archiveSHA256":NINTH_SHA,
            "summarySHA256":digest(ninth_evidence / "summary.json"),
            "auditSHA256":ninth_s["auditReportSHA256"],
            "unifiedImportManifestSHA256":digest(overlay_file),
            "providerObjectFamilies":provider["objectFamiliesSha256"]}
        state()
        print("NINTH_PASS_EXACT_ASSEMBLY_AND_PROVIDER_AUTHENTICATED", flush=True)
        local = capture(["lake", "-f", str(config_path), "env", "pwsh", "-NoProfile",
                         "-Command", "$env:LEAN_PATH"]).decode().strip()
        require(local, "Empty existing LEAN_PATH")
        prefix = Path(capture(["lean", "--print-prefix"]).decode().strip())
        cache_paths = [Path(x).resolve() for x in local.split(os.pathsep) if x]
        prior_paths = [count_evidence / "objects", actual / "objects", hu_root, retry / "objects", old / "objects"]
        search = [objs, *prior_paths, *cache_paths, prefix / "lib/lean"]
        env["LEAN_PATH"] = os.pathsep.join(map(str, search))

        def find_object(name):
            rel = module_path(name).with_suffix(".olean")
            if name in AXIOM_FAMILIES:
                file = ninth_overlay / rel
                require(file.is_file(), "Authenticated Axiom object absent: " + name)
                return file
            return next((p / rel for p in search[1:] if (p / rel).is_file()), None)

        # Source ownership: actual local Lake registry takes precedence, followed
        # by the pinned original registry and the original count roots. All
        # rebuilt source bytes must come from the exact Git trees.
        tree = {}
        for row in git("ls-tree", "-r", "-z", ORIGINAL).split(b"\0"):
            if row:
                meta, path = row.split(b"\t", 1)
                tree[path.decode("utf-8")] = meta.decode().split()[2]
        configs = [tomllib.loads(config_path.read_text(encoding="utf-8-sig")),
                   tomllib.loads(show(ORIGINAL, "lakefile.toml").decode("utf-8-sig"))]
        registry = []
        for config in configs:
            entries = []
            for lib in config.get("lean_lib", []):
                root = repo / lib.get("srcDir", ".")
                names = list(lib.get("roots", [lib["name"]])) + list(lib.get("globs", []))
                args = list(lib.get("moreLeanArgs", [])) + flags(lib.get("leanOptions", {}))
                entries.append((root.resolve(), names, args))
            registry.append(entries)

        scoped = {}
        weighted_plan = json.loads(pinned(ORIGINAL, WEIGHTED + "plan.json"))
        for entry in weighted_plan["modules"]:
            n = entry["module"]
            if n not in {"DedekindWeightedDottieSamples", "DedekindWeightedDottieCompleteness"}:
                continue
            path = WEIGHTED + entry["isolatedSource"]
            raw = pinned(ORIGINAL, path)
            require(hashlib.sha256(raw).hexdigest() == entry["stableSha256"]
                    and imports(raw) == entry["imports"], "Weighted scope provenance mismatch: " + n)
            require(hashlib.sha256(pinned(ORIGINAL, entry["source"])).hexdigest() == entry["upstreamSha256"],
                    "Weighted upstream source mismatch: " + n)
            scoped[n] = (path, raw, [], "pinned-weighted-scope")
        require(len(scoped) == 2, "Weighted source scope missing")
        # The stable compact Dirichlet ports are exact, already published owners.
        for n, path in {
            "ERH.StableCompactDirichlet": "stable-ports/lean/ERH/StableCompactDirichlet.lean",
            "CompactDirichletFieldStatements": "stable-ports/validation/prime-cylinder/CompactDirichletFieldStatements.lean",
            "CompactDirichletFieldLink": "stable-ports/validation/prime-cylinder/CompactDirichletFieldLink.lean",
            "DirectAbelianScope": "stable-ports/validation/prime-cylinder/DirectAbelianScope.lean",
        }.items():
            scoped[n] = (path, pinned(ORIGINAL, path), [], "pinned-compact-dirichlet-port")
        for n in ("DottieReinforcementCore", "DottieHeight31Reinforcement"):
            path = REINFORCEMENT + n + ".lean"
            scoped[n] = (path, pinned(COUNT_CONTROL, path), [], "pinned-reinforcement")
        n = "DottieHeight31Linked"
        path = PILOT + n + ".lean"
        scoped[n] = (path, pinned(SIXTH_CONTROL, path), [], "sixth-pass-linked-consumer")
        for n in NEW_ROOTS:
            path = REINFORCEMENT + n + ".lean"
            scoped[n] = (path, pinned(SIXTH_CONTROL, path), [], "pinned-reinforcement")
        n = "DottieGlobalTailLinked"
        path = EIGHTH + n + ".lean"
        scoped[n] = (path, pinned(EIGHTH_CONTROL, path), [], "eighth-pass-global-bridge")
        # Every imported count object is held fixed as an authenticated input.
        fixed = set(count_modules) | {ACTUAL, "HuDottieFiniteConditionalLegacy", "HuDottieRightMatch",
                 "HeckeStableChallenge", "HuTransportedCandidate",
                 "HuDifferentiabilityCompatibility", "HeckeSevenEighthsSolution"} | AXIOM_FAMILIES

        # The existing source-preserving release ports are the first choice.
        # Their source/ordered-import digests are checked against the pinned
        # plans before any recompilation. Do not overwrite a prior graph owner.
        prior_plan = eighth_plan if eighth_plan is not None else seventh_plan
        def add_green_scope(n, path, raw, kind):
            require(n not in fixed and n not in scoped, "Green scope conflicts with fixed owner: " + n)
            if n in prior_plan:
                require(prior_plan[n].get("sourceBlob") == blob(raw),
                        "Green scope would change an existing verified dependency: " + n)
                return
            scoped[n] = (path, raw, [], kind)

        for folder, selected in (
            ("verification/stable-prime-horn-all-ranks/", None),
            ("verification/stable-sextic-root-window/", {"SexticRootWindow", "SexticRootWindowAnalyticBridge"}),
        ):
            stable_plan = json.loads(pinned(ORIGINAL, folder + "plan.json"))
            for row in stable_plan["modules"]:
                n = row["module"]
                if selected is not None and n not in selected:
                    continue
                path = folder + row.get("isolatedSource", "source/" + n + ".lean")
                raw = pinned(ORIGINAL, path)
                require(hashlib.sha256(raw).hexdigest() == row.get("stableSha256", row.get("sourceSha256"))
                        and imports(raw) == row["imports"], "Published stable green source differs: " + n)
                add_green_scope(n, path, raw, "published-release-green-port")

        for n, path in {
            "PrimeHornMarkerQuadrature": "validation/prime-cylinder/PrimeHornMarkerQuadrature.lean",
            "PrimeHornFlip829": "verification/stable-prime-cylinder-finite/source/PrimeHornFlip829.lean",
            "SexticJoinedWindows": "validation/prime-cylinder/SexticJoinedWindows.lean",
        }.items():
            add_green_scope(n, path, pinned(ORIGINAL, path), "pinned-green-source")

        for n, added in {
            "GreenBlockVolume": b"import PrimeHornMarkerQuadrature\nimport SexticRootWindowAnalyticBridge\nimport CompactDirichletFieldLink\n",
            "SexticGreenRotations": b"import SexticRootWindowAnalyticBridge\nimport CompactDirichletFieldLink\n",
        }.items():
            path = TENTH + "source/" + n + ".lean"
            raw = pinned(a.pilot_commit, path)
            historical = pinned(ORIGINAL, "validation/prime-cylinder/" + n + ".lean")
            anchor = b"import SexticRootWindow\n"
            require(historical.count(anchor) == 1 and raw == historical.replace(anchor, anchor + added),
                    "Historical green proof body or source header changed: " + n)
            add_green_scope(n, path, raw, "historical-green-proof-body-preserved")
        n = "TenthPassGreenLinked"
        path = TENTH + n + ".lean"
        add_green_scope(n, path, pinned(a.pilot_commit, path), "new-green-consumer")

        # Exact published release scopes, checked against their own plans.
        def add_joint_scope(n, path, raw, kind):
            if n in green_plan:
                require(green_plan[n].get("sourceBlob") == blob(raw),
                        "Joint scope would replace prior stage-A source: " + n)
                return
            require(n not in fixed and n not in scoped, "Joint source owner conflict: " + n)
            scoped[n] = (path, raw, [], kind)

        for folder in ("verification/stable-all-field-green-ranks/",
                       "verification/stable-cylinder-readouts/",
                       "verification/stable-field-results/"):
            stable_plan = json.loads(pinned(ORIGINAL, folder + "plan.json"))
            for row in stable_plan["modules"]:
                n = row["module"]
                path = folder + row.get("isolatedSource", "source/" + n + ".lean")
                raw = pinned(ORIGINAL, path)
                require(hashlib.sha256(raw).hexdigest() == row.get("stableSha256", row.get("sourceSha256"))
                        and imports(raw) == row["imports"], "Published joint scope differs: " + n)
                add_joint_scope(n, path, raw, "published-release-joint-port")

        # Restore the exact source of each previously accepted ninth-pass
        # interface. Recompile small affected receivers in the shared graph;
        # if a source already belongs to stage A, keep that owner unchanged.
        for n in NINTH_ROOTS:
            rec = ninth_s["records"][n]
            add_joint_scope(n, rec["source"], pinned(rec["sourceCommit"], rec["source"]),
                            "verified-ninth-assembly-source")
        n = "TenthPassERHLinked"
        path = JOINT + n + ".lean"
        add_joint_scope(n, path, pinned(a.pilot_commit, path), "new-exact-joint-consumer")

        def registry_match(name, entries):
            matches = {}
            for root, patterns, args in entries:
                if not any(name == q or (q.endswith((".+", ".*")) and name.startswith(q[:-1]))
                           for q in patterns):
                    continue
                p = root / module_path(name).with_suffix(".lean")
                try:
                    relative = p.relative_to(repo).as_posix()
                except ValueError:
                    continue
                if relative in tree or p.is_file():
                    matches[relative] = args
            require(len(matches) <= 1, "Ambiguous configured source owner: " + name + " " + str(list(matches)))
            return next(iter(matches.items()), None)

        def raw_original(relative):
            path = repo / relative
            if path.is_file():
                raw = path.read_bytes()
                if blob(raw) == tree[relative]:
                    return raw
                lf = raw.replace(b"\r\n", b"\n")
                if blob(lf) == tree[relative]:
                    return lf
            return pinned(ORIGINAL, relative)

        owners = {}
        def owner(name):
            if name in owners:
                return owners[name]
            if name in scoped:
                e = scoped[name]
            else:
                match = next((x for reg in registry if (x := registry_match(name, reg))), None)
                if not match:
                    suffix = module_path(name).with_suffix(".lean").as_posix()
                    for root in ("validation/dottie-score/dedekind-mixed-theta", "lean-ideal73",
                                 "vendor/dedekind-zeta-zero-free", ".", "validation/prime-cylinder", "lean"):
                        rel = (Path(root) / suffix).as_posix()
                        if rel in tree:
                            match = (rel, [])
                            break
                if not match:
                    return None
                rel, args = match
                if rel not in tree:
                    # Generated local owners may be reused but cannot be rebuilt
                    # under a claim of original-source provenance.
                    e = (rel, (repo / rel).read_bytes(), args, "local-generated-existing")
                else:
                    e = (rel, raw_original(rel), args, "pinned-original")
            owners[name] = e
            return e

        plan = {}
        visiting = set()
        def visit(name):
            require(name not in BLOCKED, "Unexpected broad original Hu owner needed: " + name +
                    "; inspect its actual declarations before porting")
            if name in plan:
                return plan[name]["rebuild"]
            require(name not in visiting, "Import cycle at " + name)
            existing = find_object(name)
            if name in fixed:
                require(existing is not None, "Missing authenticated leaf: " + name)
                if name in count_modules:
                    require(existing.is_relative_to(count_evidence / "objects"), "Count owner was shadowed: " + name)
                plan[name] = {"rebuild": False, "kind": "authenticated-prior", "existing": str(existing)}
                return False
            # Upstream installed package/toolchain modules cannot import project
            # count sources. Actual final module inventory and proof audit remain
            # decisive, including transitive bodies of all used dependencies.
            if name not in scoped and existing is not None and (".lake/packages/" in existing.as_posix()
                    or existing.is_relative_to(prefix / "lib/lean")):
                plan[name] = {"rebuild": False, "kind": "installed-package", "existing": str(existing)}
                return False
            entry = owner(name)
            require(entry is not None, "No explicitly resolved source owner for " + name +
                    " (existing object " + str(existing) + "); inspect before continuing")
            path, raw, args, kind = entry
            visiting.add(name)
            deps = imports(raw)
            children = [visit(dep) for dep in deps]
            visiting.remove(name)
            dirty = name in scoped or existing is None or any(children)
            require(not dirty or kind != "local-generated-existing",
                    "Generated local owner needs rebuild, but provenance must be established: " + name)
            plan[name] = {"rebuild": dirty, "kind": kind, "source": path,
                          "sourceBlob": blob(raw), "sourceSHA256": hashlib.sha256(raw).hexdigest(),
                          "imports": deps, "existing": str(existing) if existing else None,
                          "reason": "scoped/new owner" if name in scoped else "missing object" if existing is None
                              else "affected importer" if dirty else "unchanged existing object"}
            return dirty
        for root in ROOTS:
            visit(root)
        build = [n for n, e in plan.items() if e["rebuild"]]
        require(set(ROOTS) <= set(build) and COUNT in plan and EXCLUSION in plan
                and set(build).isdisjoint(count_modules),
                "The linked certificate plan must preserve the verified count owners and build all new roots")
        require(set(sixth_plan) <= set(plan) and SIXTH_MODULES <= set(build), "Sixth-pass graph missing")
        for n, prior_entry in sixth_plan.items():
            for key in ("rebuild", "kind", "source", "sourceBlob", "sourceSHA256", "imports"):
                require(plan[n].get(key) == prior_entry.get(key), "Sixth-pass graph changed: " + n + " " + key)
        require(set(seventh_plan) <= set(plan) and SEVENTH_MODULES <= set(build), "Seventh-pass graph missing")
        for n, prior_entry in seventh_plan.items():
            for key in ("rebuild", "kind", "source", "sourceBlob", "sourceSHA256", "imports"):
                require(plan[n].get(key) == prior_entry.get(key), "Seventh-pass graph changed: " + n + " " + key)
        if eighth_plan is not None:
            require(set(eighth_plan) <= set(plan) and set(eighth_s["records"]) <= set(build),
                    "Prior eighth-pass graph missing")
            for n, prior_entry in eighth_plan.items():
                for key in ("rebuild", "kind", "source", "sourceBlob", "sourceSHA256", "imports"):
                    require(plan[n].get(key) == prior_entry.get(key), "Eighth-pass graph changed: " + n + " " + key)
        require(set(green_plan) <= set(plan) and set(green_s["records"]) <= set(build),
                "Prior stage-A graph missing")
        for n, prior_entry in green_plan.items():
            for key in ("rebuild", "kind", "source", "sourceBlob", "sourceSHA256", "imports"):
                require(plan[n].get(key) == prior_entry.get(key), "Stage-A graph changed: " + n + " " + key)
        # Provider module families must remain external authenticated owners.
        require(all(not n.startswith("DedekindZetaZeroFree.") for n in build),
                "Unexpected rebuild inside the accepted Axiom namespace")
        save(out / "build-plan.json", plan)
        summary["plannedRebuild"] = build
        prior_modules = set(green_s["records"])
        summary["plannedFreshCompile"] = [n for n in build if n not in prior_modules]
        summary["plannedReuseCount"] = len(plan) - len(build)
        print("\nRebuild plan (%d modules; %d existing imports reused):" % (len(build), len(plan)-len(build)), flush=True)
        for n in build:
            print("  " + n + ": " + plan[n]["reason"], flush=True)
        state()
        if a.plan_only:
            summary["finished"] = True
            state()
            print("PLAN ONLY; no joint assembly acceptance issued.")
            return
        # All previous object families and replay logs are copied, not rebuilt.
        resume = green_evidence
        prev = green_s
        if checkpoint:
            old_s = load(checkpoint / "summary.json")
            require(old_s["schema"] == summary["schema"] and old_s["controlCommit"] == a.pilot_commit
                    and old_s["original"] == ORIGINAL and old_s["plannedRebuild"] == build
                    and old_s["seventhPassInput"] == summary["seventhPassInput"]
                    and old_s["eighthPassInput"] == summary["eighthPassInput"]
                    and old_s["stageAInput"] == summary["stageAInput"]
                    and old_s["ninthInput"] == summary["ninthInput"]
                    and old_s["count31Input"] == summary["count31Input"]
                    and old_s["localLakeSHA256"] == summary["localLakeSHA256"] and old_s["lean"] == version
                    and prior_modules <= set(old_s["records"]) <= set(build)
                    and set(old_s.get("replays", {})) <= set(ROOTS),
                    "Tenth-pass checkpoint mismatch")
            oldplan = load(checkpoint / "build-plan.json")
            require(set(oldplan) == set(plan), "Previous graph changed")
            for n, entry in plan.items():
                for key in ("rebuild", "kind", "source", "sourceBlob", "sourceSHA256", "imports"):
                    require(entry.get(key) == oldplan[n].get(key), "Previous owner changed: " + n)
            for n in prior_modules:
                require(old_s["records"][n] == prev["records"][n], "Prior compiled receipt changed: " + n)
            for n in prev["replays"]:
                if n in old_s.get("replays", {}):
                    require(old_s["replays"][n] == prev["replays"][n], "Prior replay receipt changed: " + n)
            resume = checkpoint
            prev = old_s
        summary["resumeFrom"] = str(resume)
        summary["priorSummarySHA256"] = digest(resume / "summary.json")
        state()
        print("Preserving %d authenticated prior object families." % len(prior_modules), flush=True)
        # A dotted module can hide its whole root namespace. Use a separate
        # union for rebuilt dotted roots, preserving exact selected old
        # object families and sidecars without altering either old store.
        dotted_roots = {n.split(".")[0] for n in build if "." in n}
        union = out / "namespace-imports"
        union.mkdir()
        namespace_manifest = {}
        rebuilt_paths = {module_path(n).with_suffix(".olean").as_posix() for n in build}
        def compiled_file(p):
            return p.name.endswith((".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"))
        def is_rebuilt(rel):
            value = rel.as_posix()
            return any(value == x or value.startswith(x + ".")
                       or value in {x[:-6] + ".ir", x[:-6] + ".ir.sig"} for x in rebuilt_paths)
        def link_exact(source, target):
            target.parent.mkdir(parents=True, exist_ok=True)
            require(source.is_file() and not source.is_symlink() and not target.exists(),
                    "Unsafe or conflicting namespace object: " + str(source))
            sha = digest(source)
            try:
                os.link(source, target)
            except OSError:
                shutil.copyfile(source, target)
                require(digest(target) == sha, "Namespace staging hash differs")
            namespace_manifest[target.relative_to(union).as_posix()] = {
                "source": str(source), "sha256": sha, "bytes": source.stat().st_size}
        for root in sorted(dotted_roots):
            base = next((p for p in search[1:] if (p / root).is_dir() or
                         (p / (root + ".olean")).is_file()), None)
            if base is None:
                continue
            files = list((base / root).rglob("*")) if (base / root).is_dir() else []
            files += list(base.glob(root + ".*"))
            for file in sorted(set(files)):
                if file.is_file() and compiled_file(file):
                    rel = file.relative_to(base)
                    if not is_rebuilt(rel):
                        link_exact(file, union / rel)
            # Fill only absent, planned imported families from their explicitly
            # selected owner. Never merge conflicting same-named objects.
            for n, entry in plan.items():
                if n.split(".")[0] != root or entry["rebuild"] or not entry.get("existing"):
                    continue
                file = Path(entry["existing"])
                rel = module_path(n).with_suffix(".olean")
                if (union / rel).is_file():
                    require(digest(union / rel) == digest(file),
                            "Effective namespace owner disagrees with planned import: " + n)
                    continue
                for member in file.parent.glob(file.name + "*"):
                    if member.is_file() and compiled_file(member):
                        link_exact(member, union / rel.parent / member.name)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [union, ninth_overlay, *search]))
        summary["namespaceOverlayRoots"] = sorted(dotted_roots)
        state()
        for i, n in enumerate(build, 1):
            path, raw, args, kind = owners[n]
            rel = module_path(n).with_suffix(".lean")
            source = src / rel
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(raw)
            dest = objs / module_path(n).with_suffix(".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            log = logs / ("compile-" + n + ".txt")
            if prev is not None and n in prev["records"]:
                rec = prev["records"][n]
                require(rec["sourceBlob"] == blob(raw) and rec["sourceSHA256"] == digest(source)
                        and rec["source"] == path and (resume / "source" / rel).read_bytes() == raw,
                        "Resume source differs: " + n)
                prev_obj = resume / "objects" / rel.with_suffix(".olean")
                require(prev_obj.is_file() and object_family(prev_obj) == rec["objects"],
                        "Resume object family differs: " + n)
                for name, sha in rec["objects"].items():
                    require(Path(name).name == name and (name == dest.name or name.startswith(dest.name+".")),
                            "Invalid resume object filename")
                    shutil.copyfile(prev_obj.parent / name, dest.parent / name)
                    require(digest(dest.parent / name) == sha, "Resume object staging failed")
                priorlog = resume / "logs" / log.name
                require(digest(priorlog) == rec["compileLogSha256"]
                        and not BAD.search(priorlog.read_text(encoding="utf-8", errors="replace")),
                        "Resume compilation receipt differs: " + n)
                shutil.copyfile(priorlog, log)
                summary["records"][n] = rec
                print("[%d/%d] REUSED %s" % (i, len(build), n), flush=True)
            else:
                args = [str(v) for v in args if not re.match(r"^-[jM]\d+$|^--tstack=", str(v))]
                print("\n[%d/%d] %s" % (i, len(build), n), flush=True)
                log, _ = lean([*args, "--root=" + str(src), "-o", dest, source], "compile-" + n)
                require(dest.is_file(), "No compiled object: " + n)
                summary["records"][n] = {"source": path, "sourceBlob": blob(raw),
                    "sourceSHA256": hashlib.sha256(raw).hexdigest(), "objects": object_family(dest),
                    "compileLogSha256": digest(log)}
            if n.split(".")[0] in dotted_roots:
                relobj = module_path(n).with_suffix(".olean")
                for member in sorted(dest.parent.glob(dest.name + "*")):
                    if member.is_file() and compiled_file(member):
                        link_exact(member, union / relobj.parent / member.name)
            state()
        save(out / "namespace-import-manifest.json", namespace_manifest)
        summary["namespaceImportManifestSHA256"] = digest(out / "namespace-import-manifest.json")
        state()
        replay_src = src / "ReplayOne.lean"
        replay_src.write_bytes(pinned(BASELINE, "verification/stable-prime-horn-all-ranks/ReplayOne.lean"))
        summary["replays"] = {}
        for n in ROOTS:
            dest = objs / module_path(n).with_suffix(".olean")
            env["ERH_BATCH_MODULE"] = n
            env["ERH_BATCH_OLEAN"] = str(union / module_path(n).with_suffix(".olean") if n.split(".")[0] in dotted_roots else dest)
            log = logs / ("replay-" + n + ".txt")
            if prev is not None and n in prev.get("replays", {}):
                old_log = resume / "logs" / log.name
                require(digest(old_log) == prev["replays"][n], "Resume replay log differs")
                shutil.copyfile(old_log, log)
                print("REUSED independent replay " + n, flush=True)
            else:
                log, _ = lean([replay_src], "replay-" + n)
            require(log.read_text(encoding="utf-8", errors="replace").splitlines().count("KERNEL_REPLAY " + n) == 1,
                    "Missing independent replay marker: " + n)
            require(object_family(dest) == summary["records"][n]["objects"], "Replay object changed")
            summary["replays"][n] = digest(log)
            state()
        # Reuse the exact previous auditor; the legacy caller loads private bodies.
        require((actual / "objects/FullRebuildAudit.olean").is_file(), "Previous auditor object absent")
        auditor_source = pinned(BASELINE, "verification/full-rebuild/FullRebuildAudit.lean")
        (src / "FullRebuildAudit.lean").write_bytes(auditor_source)
        summary["auditorObjectSHA256"] = digest(actual / "objects/FullRebuildAudit.olean")
        caller = src / "AuditJointERH.lean"
        code = pinned(a.pilot_commit, JOINT + "AuditJointERH.lean")
        report = out / "declaration-audit.json"
        roots_file = out / "root-modules.txt"
        roots_file.write_bytes("\n".join(JOINT_ROOTS).encode("ascii"))
        require(roots_file.read_bytes() == b"\n".join(n.encode("ascii") for n in JOINT_ROOTS), "Root inventory bytes differ")
        summary["rootInventorySHA256"] = digest(roots_file)
        env["ERH_ROOT_MODULES_FILE"] = str(roots_file)
        caller.write_bytes(code + ("\n#full_rebuild_audit " + json.dumps(report.as_posix()) + "\n").encode())
        log, _ = lean([caller], "audit-joint-erh")
        audit = load(report)
        require(audit["accepted"] is True and audit["allTransitivePrivateBodiesLoaded"] is True
                and set(audit["actualAxioms"]) <= AXIOMS and not audit["additionalAxioms"]
                and audit["rootModules"] == JOINT_ROOTS, "Dense joint audit did not pass")
        text = log.read_text(encoding="utf-8", errors="replace")
        for theorem in ("FieldTarget.TenthPassJoint.supplied_erh_of_field_dyadic_cylinders",
                        "FieldTarget.TenthPassJoint.supplied_erh_of_relative_area",
                        "FieldTarget.TenthPassJoint.supplied_erh_iff_nonabelian_weighted_cover",
                        "FieldTarget.TenthPassJoint.character_tail_of_pair_budget"):
            require(text.count("JOINT_ERH_PATH_PASS " + theorem) == 1,
                    "Missing actual proof dependency: " + theorem)
        for n, family in provider["objectFamiliesSha256"].items():
            for relative, sha in family.items():
                require(digest(ninth_overlay / Path(relative)) == sha,
                        "Actual Axiom provider changed during joint build")
        summary["denseAuditPassed"] = True
        summary["auditReportSHA256"] = digest(report)
        summary["actualAxioms"] = audit["actualAxioms"]
        summary["actualHuDependencyVerified"] = True
        summary["actualDirichletDependencyVerified"] = True
        summary["linkedHeight31Accepted"] = True
        summary["weightedCertificateIntegrationAccepted"] = True
        summary["reinforcementAccepted"] = True
        summary["globalConditionalBridgesAccepted"] = True
        summary["greenBlockRefinementsAccepted"] = True
        summary["jointERHConditionalBridgesAccepted"] = True
        summary["actualAxiomProviderDependencyVerified"] = True
        summary["finished"] = True
        state()
        print("EXACT_PRIME_CYLINDER_ERH_JOINT_PASS", flush=True)
        if a.upload:
            tag = out.name + "-windows"
            archive = out / (tag + ".7z")
            members = ["summary.json", "build-plan.json", "declaration-audit.json", "root-modules.txt",
                       "source", "objects", "logs", "namespace-import-manifest.json"]
            subprocess.run([seven, "a", "-t7z", "-mx=5", str(archive), *members], cwd=out, check=True)
            subprocess.run([seven, "t", str(archive)], cwd=out, check=True)
            sha = digest(archive)
            checksum = out / (tag + ".sha256.txt")
            checksum.write_text(sha + "  " + archive.name + "\n", encoding="ascii")
            subprocess.run(["gh", "release", "create", tag,
                            "--repo", REPO, "--target", a.pilot_commit,
                            "--title", "Joint all-field prime-cylinder and exact ERH assembly on Lean 4.35.0",
                            "--notes", "Exact checked conditional ERH consumers; all-field area and weighted-cover premises remain open."], check=True)
            subprocess.run(["gh", "release", "upload", tag, str(archive), str(checksum), "--repo", REPO], check=True)
            remote = json.loads(capture(["gh", "api", "repos/" + REPO + "/releases/tags/" + tag]))
            asset = next(x for x in remote["assets"] if x["name"] == archive.name)
            require(asset["size"] == archive.stat().st_size and asset.get("digest") == "sha256:" + sha,
                    "Release metadata digest mismatch")
            summary["release"] = {"tag": tag, "url": remote["html_url"], "assetId": asset["id"], "sha256": sha}
            state()
    except Exception:
        error = traceback.format_exc()
        if summary.get("jointERHConditionalBridgesAccepted") is True:
            summary["publicationError"] = error
            state()
            (out / "UPLOAD-ERROR.txt").write_text(error, encoding="utf-8")
            print("UPLOAD FAILED; MATHEMATICAL ACCEPTANCE PRESERVED", flush=True)
        else:
            summary["error"] = error
            summary["finished"] = False
            state()
            (out / "ERROR.txt").write_text(error, encoding="utf-8")
        print(error, file=sys.stderr, flush=True)
        raise
    finally:
        print("RESULT DIRECTORY: " + str(out), flush=True)
        print("SUMMARY: " + str(summary_path), flush=True)

if __name__ == "__main__":
    main()
