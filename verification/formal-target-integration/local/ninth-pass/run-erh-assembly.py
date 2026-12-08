"""Ninth-pass exact ERH assembly, using the previously accepted Axiom provider.

No Hu replay, no new Axiom transport, no previous source modifications.
The hosted Linux provider's exact object bytes are authenticated and its
public entries must load/replay on pinned Windows Lean before any new
mathematical acceptance. Reuse exact local copies when available.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import time
import traceback
import zipfile

REPO = "NuckyDucky/Extended-Riemann-Hypothesis"
ORIGINAL = "388230f992d2b49255e26b648716bc497be9a781"
BASELINE = "1fe4d2f87d7e52241fe37d0a9991a4f9cb9ca743"
LEAN = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
RESIDUE = "86b7f4f4eeebdb3576a0d5730c765f74253db785"
PROVIDER_CONTROL = "488e48108395365c57f9f3ae57a84053dab59e7c"
PROVIDER_RUN = "47712239783"
NINTH = "verification/formal-target-integration/local/ninth-pass/"
FORMAL = "verification/formal-target-integration/"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
ARTIFACTS = {
    "provider": (16014068043, 1707100, "43979f4c67cc00af42e4ea7770de6c9502819173f5826b6771409859d463a6e5"),
    "candidate": (15982458325, 609026025, "17acd0a699a52c48a853a51ead793fbe124ec3385b7f81c2a07b0f9966c69370"),
    "adapter": (16006072622, 217222, "5552d65bf81a2ab86545a9ffae31db72727b29e44795acd4e9ff6a531b6a22a2"),
}
CHALLENGE = "AxiomDedekindStableChallenge"
CANDIDATE = "AxiomDedekindTransportedCandidate"
ADAPTER = "AxiomDifferentiabilityCompatibility"
QUANT = "DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.DedekindZetaNonvanishing"
MAIN = "DedekindZetaZeroFree.Main"
FAMILIES = (CHALLENGE, CANDIDATE, ADAPTER, QUANT, MAIN)
CANDIDATE_SHA = "5b5e42b2cc61e903a39c1ecc0a8e1d69bf1c51f03c96fa10192968688596021d"
ADAPTER_SHA = "15d16a6986ab26ff6d02d48fa704b7f00b64f88b2747bbf83e3f74bc918aed95"
BAD = re.compile(r"sorryAx|declaration uses .sorry.", re.IGNORECASE)


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def save(p, data):
    p.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def read(p):
    return json.loads(p.read_text(encoding="utf-8-sig"))


def relmod(n):
    return Path(*n.split(".")).with_suffix(".olean")


def family_path(n):
    return relmod(n).as_posix()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--pilot-commit", required=True)
    ap.add_argument("--artifact-dir", type=Path)
    ap.add_argument("--memory-mib", type=int, default=18000)
    ap.add_argument("--preflight-only", action="store_true")
    ap.add_argument("--upload", action="store_true")
    a = ap.parse_args()
    require(re.fullmatch(r"[0-9a-f]{40}", a.pilot_commit), "Use the full pinned commit")
    repo = Path.cwd().resolve()
    local_root = Path.home() / "ERH-Local"
    cache = (a.artifact_dir or local_root / "axiom-provider-inputs").resolve()
    cache.mkdir(parents=True, exist_ok=True)
    staged = cache / "objects"
    staged.mkdir(exist_ok=True)
    out = local_root / "RESULTS" / ("ninth-pass-erh-assembly-" + time.strftime("%Y%m%d-%H%M%S"))
    out.mkdir(parents=True)
    src, objs, logs = (out / n for n in ("source", "objects", "logs"))
    for p in (src, objs, logs):
        p.mkdir()
    summary = {"schema":"erh-windows-ninth-pass-assembly-v1",
               "controlCommit":a.pilot_commit, "original":ORIGINAL,
               "providerRun":PROVIDER_RUN, "providerControl":PROVIDER_CONTROL,
               "providerArtifactAuthenticated":False, "providerFamiliesAuthenticated":False,
               "providerWindowsEntryReplayPassed":False, "assemblyEquivalenceAccepted":False,
               "fullERHAccepted":False, "originalAxiomTransportRepeated":False,
               "originalHuReplayRepeated":False, "finished":False,
               "records":{}, "replays":{}, "artifactDownloads":{}}
    env = dict(os.environ, LEAN_NUM_THREADS="1")

    def state():
        save(out / "summary.json", summary)

    def cap(*args):
        return subprocess.check_output([str(x) for x in args], cwd=repo, env=env)

    def git(*args):
        return cap("git", *args)

    def pinned(ref, path):
        raw = git("show", ref + ":" + path)
        expected = git("rev-parse", ref + ":" + path).decode().strip()
        got = hashlib.sha1(("blob %d\0" % len(raw)).encode() + raw).hexdigest()
        require(got == expected, "Git blob mismatch: " + path)
        return raw

    def logrun(args, label):
        print("\n" + label, flush=True)
        path = logs / (label + ".txt")
        with path.open("wb") as f:
            p = subprocess.Popen([str(x) for x in args], cwd=repo, env=env,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            for line in iter(p.stdout.readline, b""):
                f.write(line)
                f.flush()
                print(line.decode("utf-8", errors="replace").rstrip(), flush=True)
            rc = p.wait()
        require(rc == 0, label + " failed with exit " + str(rc))
        require(not BAD.search(path.read_text(encoding="utf-8", errors="replace")),
                label + " reported an untrusted declaration")
        return path

    def lean(args, label):
        return logrun(["lean", "-j1", "-M" + str(a.memory_mib), "--tstack=65536", *args], label)

    def artifact(label):
        ident, size, sha = ARTIFACTS[label]
        dest = cache / (label + "-" + str(ident) + ".zip")
        if not dest.is_file():
            tmp = dest.with_suffix(".part")
            if tmp.exists():
                tmp.unlink()
            print("Downloading existing accepted-proof input " + label + " (" + str(size) + " bytes)", flush=True)
            with tmp.open("wb") as f:
                subprocess.run(["gh", "api", "repos/" + REPO + "/actions/artifacts/" + str(ident) + "/zip"],
                               cwd=repo, env=env, stdout=f, check=True)
            require(tmp.stat().st_size == size and digest(tmp) == sha, "Artifact bytes differ: " + label)
            tmp.rename(dest)
            summary["artifactDownloads"][label] = "downloaded"
        else:
            summary["artifactDownloads"][label] = "reused-cached"
        require(dest.stat().st_size == size and digest(dest) == sha, "Cached artifact bytes differ: " + label)
        state()
        return dest

    def members(z):
        names = {}
        seen = set()
        total = 0
        for info in z.infolist():
            p = PurePosixPath(info.filename)
            require(not p.is_absolute() and ".." not in p.parts and p.parts
                    and "\\" not in info.filename and ":" not in p.parts[0],
                    "Unsafe ZIP member: " + info.filename)
            kind = stat.S_IFMT(info.external_attr >> 16)
            require(kind in (0, stat.S_IFREG, stat.S_IFDIR), "Non-file ZIP member")
            canonical = str(p)
            require(canonical.casefold() not in seen, "Duplicate/colliding ZIP member")
            seen.add(canonical.casefold())
            require(info.file_size <= 4 * 1024**3, "Oversized ZIP member")
            total += info.file_size
            if not info.is_dir():
                names[canonical] = info
        require(len(seen) <= 6000 and total <= 8 * 1024**3, "ZIP exceeds bounded scope")
        return names

    def stage_member(label, member, target, expected):
        archive = artifact(label)
        with zipfile.ZipFile(archive) as z:
            inventory = members(z)
            require(member in inventory, "Required ZIP member not found: " + member)
            target.parent.mkdir(parents=True, exist_ok=True)
            tmp = target.with_name(target.name + ".part")
            if tmp.exists():
                tmp.unlink()
            with z.open(inventory[member]) as inp, tmp.open("wb") as dest:
                shutil.copyfileobj(inp, dest, 8 * 1024 * 1024)
            require(digest(tmp) == expected, "Artifact object member differs: " + member)
            tmp.rename(target)

    def compile_source(name, ref, path):
        relative = relmod(name).with_suffix(".lean")
        file = src / relative
        dest = objs / relmod(name)
        file.parent.mkdir(parents=True, exist_ok=True)
        dest.parent.mkdir(parents=True, exist_ok=True)
        raw = pinned(ref, path)
        file.write_bytes(raw)
        log = lean(["--root=" + str(src), "-o", dest, file], "compile-" + name)
        require(dest.is_file(), "Missing compiled object: " + name)
        family = {p.name:digest(p) for p in sorted(dest.parent.glob(dest.name + "*"))
                  if p.is_file() and (p.name == dest.name or p.name.startswith(dest.name + "."))}
        summary["records"][name] = {"sourceCommit":ref, "source":path,
            "sourceSHA256":digest(file), "objects":family, "compileLogSHA256":digest(log)}
        state()
        return dest

    def replay(name, obj):
        env["ERH_BATCH_MODULE"] = name
        env["ERH_BATCH_OLEAN"] = str(obj)
        log = lean([src / "ReplayOne.lean"], "replay-" + name)
        require(log.read_text(encoding="utf-8", errors="replace").splitlines().count(
                "KERNEL_REPLAY " + name) == 1, "Exact independent replay marker missing: " + name)
        summary["replays"][name] = digest(log)
        state()

    try:
        state()
        require(git("rev-parse", "HEAD").decode().strip() == ORIGINAL, "Original checkout changed")
        require(git("-C", repo / ".lake/packages/mathlib", "rev-parse", "HEAD").decode().strip()
                == MATHLIB, "Mathlib checkout changed")
        subprocess.run(["git", "merge-base", "--is-ancestor", RESIDUE, a.pilot_commit],
                       cwd=repo, check=True)
        version = cap("lean", "--version").decode().strip()
        require(LEAN in version and "version 4.35.0," in version and "windows" in version.lower(),
                "Unexpected pinned Windows Lean version: " + version)
        summary["lean"] = version
        config = repo / "lakefile.dottie-local.toml"
        require(config.is_file(), "Existing Dottie Lake configuration missing")
        summary["localLakeSHA256"] = digest(config)
        local_path = cap("lake", "-f", config, "env", "pwsh", "-NoProfile",
                         "-Command", "$env:LEAN_PATH").decode().strip()
        require(local_path, "Empty existing LEAN_PATH")
        prefix = Path(cap("lean", "--print-prefix").decode().strip())
        cache_paths = [Path(p).resolve() for p in local_path.split(os.pathsep) if p]
        search = [objs, staged, *cache_paths, prefix / "lib/lean"]
        env["LEAN_PATH"] = os.pathsep.join(map(str, search))
        summary["leanPath"] = list(map(str, search))
        # Authenticate the existing provider artifact, not a new proof transport.
        provider_zip = artifact("provider")
        with zipfile.ZipFile(provider_zip) as z:
            inv = members(z)
            receipt_name = "axiom-compatible-provider-receipt.json"
            require(receipt_name in inv, "Original provider receipt missing")
            receipt_raw = z.read(inv[receipt_name])
            receipt = json.loads(receipt_raw)
            (out / receipt_name).write_bytes(receipt_raw)
            manifest_name = "import-object-manifest.json"
            require(manifest_name in inv, "Original provider import manifest missing")
            manifest_raw = z.read(inv[manifest_name])
            require(hashlib.sha256(manifest_raw).hexdigest() == receipt["importObjectManifestSha256"],
                    "Provider import manifest digest differs")
            (out / manifest_name).write_bytes(manifest_raw)
        require(receipt["schema"] == "erh-axiom-compatible-provider-v1"
                and receipt["accepted"] is True and receipt["providerIssued"] is True
                and receipt["currentRun"] == PROVIDER_RUN
                and receipt["currentCommit"] == PROVIDER_CONTROL
                and LEAN in receipt["lean"] and receipt["mathlib"] == MATHLIB
                and receipt["bothOriginalWrapperObligationsRetained"] is True
                and set(receipt["freshEntryReplayedModules"]) == {QUANT, MAIN}
                and receipt["importedModuleCount"] == 5214
                and set(receipt["allFiveModuleFamilies"]) == set(FAMILIES),
                "Provider acceptance receipt differs")
        exact = receipt["newPublicEntryNativeComparison"]
        require(set(exact) == {"DedekindZetaZeroFree.dedekindZeta_ne_zero",
                              "DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero"}
                and all(x == {"status":"match","comparisonCompleted":True,"matches":True}
                        for x in exact.values()), "Provider exact native statement gates differ")
        families = receipt["objectFamiliesSha256"]
        require(set(families) == set(FAMILIES)
                and families[CANDIDATE] == {family_path(CANDIDATE): CANDIDATE_SHA}
                and families[ADAPTER] == {family_path(ADAPTER): ADAPTER_SHA}
                and receipt["retainedNewObjectFamiliesSha256"] ==
                    {n:families[n] for n in (QUANT, MAIN)}, "Provider object family inventory differs")
        summary["providerReceiptSHA256"] = hashlib.sha256(receipt_raw).hexdigest()
        summary["providerArtifactAuthenticated"] = True
        summary["providerSourcePlatform"] = "Linux x86_64"
        summary["consumerPlatform"] = "Windows x86_64"
        state()
        # Reuse exact previously downloaded/staged objects, if present, before
        # requesting the 609 MB candidate archive. Never stage a conflicting file.
        for n in FAMILIES:
            primary = family_path(n)
            family = families[n]
            require(primary in family and set(family) <=
                    {primary, primary + ".private", primary + ".server"}, "Unexpected provider family: " + n)
            label, folder = ("candidate", "quarantine") if n == CANDIDATE else (
                ("candidate", "objects") if n == CHALLENGE else (
                ("adapter", "objects") if n == ADAPTER else ("provider", "new-objects")))
            for relative, sha in family.items():
                require(re.fullmatch(r"[0-9a-f]{64}", sha), "Invalid receipt digest")
                target = staged / Path(relative)
                if target.exists():
                    require(target.is_file() and not target.is_symlink() and digest(target) == sha,
                            "Existing staged object conflicts: " + relative)
                    print("REUSED authenticated Axiom object " + relative, flush=True)
                    continue
                matches = [p / Path(relative) for p in cache_paths if (p / Path(relative)).is_file()]
                existing = next((p for p in matches if not p.is_symlink() and digest(p) == sha), None)
                if existing:
                    target.parent.mkdir(parents=True, exist_ok=True)
                    try:
                        os.link(existing, target)
                    except OSError:
                        shutil.copyfile(existing, target)
                    require(digest(target) == sha, "Local object staging differs")
                    print("REUSED exact local Axiom object " + relative, flush=True)
                else:
                    stage_member(label, folder + "/" + relative, target, sha)
                    print("STAGED authenticated Axiom object " + relative, flush=True)
            present = {p.relative_to(staged).as_posix() for p in
                       (staged / primary).parent.glob((staged / primary).name + "*") if p.is_file()}
            require(present == set(family), "Unexpected Axiom object sidecar: " + n)
        summary["providerFamiliesAuthenticated"] = True
        summary["providerObjectFamilies"] = families
        state()
        print("AXIOM_EXISTING_FIVE_FAMILIES_AUTHENTICATED", flush=True)
        # This preflight is the actual platform compatibility test. No original
        # 113k-declaration candidate replay is repeated. Replay the two small
        # public entry objects and require their exact paths under Windows Lean.
        (src / "ReplayOne.lean").write_bytes(pinned(BASELINE,
            "verification/stable-prime-horn-all-ranks/ReplayOne.lean"))
        preflight = src / "ProviderWindowsPreflight.lean"
        preflight.write_text("import DedekindZetaZeroFree.Main\n"
            "#check @DedekindZetaZeroFree.dedekindZeta_ne_zero\n"
            "#print axioms DedekindZetaZeroFree.dedekindZeta_ne_zero\n",
            encoding="utf-8")
        lean([preflight], "axiom-windows-import-preflight")
        for n in (QUANT, MAIN):
            replay(n, staged / relmod(n))
        summary["providerWindowsEntryReplayPassed"] = True
        state()
        print("AXIOM_PROVIDER_WINDOWS_ENTRY_REPLAY_PASS", flush=True)
        if a.preflight_only:
            summary["preflightOnly"] = True
            summary["finished"] = True
            state()
            return
        # Compile just the small exact target/adapter sources in a separate
        # object directory. All existing analytic dependencies remain in the
        # original Dottie Lake environment. No package/source edit.
        roots = ["FormalTargets.ExtendedRiemannHypothesis", "Exploratory.ERHFieldOverlap",
                 "ERHPoleResidue", "DedekindZetaRegularization", "ERHAssemblyLinked"]
        compile_source(roots[0], RESIDUE, FORMAL + "FormalTargets/ExtendedRiemannHypothesis.lean")
        compile_source(roots[1], RESIDUE, FORMAL + "Exploratory/ERHFieldOverlap.lean")
        compile_source(roots[2], RESIDUE, FORMAL + "hosted/seventh-pass/ERHPoleResidue.lean")
        compile_source(roots[3], ORIGINAL,
            "stable-ports/validation/dottie-score/dedekind-mixed-theta/DedekindZetaRegularization.lean")
        compile_source(roots[4], a.pilot_commit, NINTH + "ERHAssemblyLinked.lean")
        for n in roots:
            replay(n, objs / relmod(n))
        compile_source("FullRebuildAudit", BASELINE, "verification/full-rebuild/FullRebuildAudit.lean")
        report = out / "declaration-audit.json"
        inventory = out / "root-modules.txt"
        inventory.write_bytes("\n".join(roots).encode("ascii"))
        env["ERH_ROOT_MODULES_FILE"] = str(inventory)
        audit_src = src / "AuditERHAssembly.lean"
        audit_src.write_bytes(pinned(a.pilot_commit, NINTH + "AuditERHAssembly.lean") +
            ("\n#full_rebuild_audit " + json.dumps(report.as_posix()) + "\n").encode())
        log = lean([audit_src], "audit-erh-assembly")
        audit = read(report)
        require(audit["accepted"] is True and audit["allTransitivePrivateBodiesLoaded"] is True
                and audit["rootModules"] == roots and set(audit["actualAxioms"]) <= STANDARD
                and not audit["additionalAxioms"], "Dense assembly audit did not pass")
        text = log.read_text(encoding="utf-8", errors="replace")
        for n in ("regularized_field_data", "supplied_erh_iff_all_field_rh"):
            require(text.count("ERH_ASSEMBLY_PATH_PASS FieldTarget.NinthPass." + n) == 1,
                    "Missing actual proof dependency path: " + n)
        for n in FAMILIES:
            for relative, sha in families[n].items():
                require(digest(staged / Path(relative)) == sha, "Provider object changed: " + relative)
        summary.update(denseAuditPassed=True, auditReportSHA256=digest(report),
            actualAxioms=audit["actualAxioms"], reachableDeclarations=audit["reachableDeclarations"],
            actualAxiomProviderDependencyVerified=True, actualResidueDependencyVerified=True,
            assemblyEquivalenceAccepted=True, finished=True)
        state()
        print("ERH_EXACT_ASSEMBLY_EQUIVALENCE_PASS", flush=True)
    except Exception:
        summary["error"] = traceback.format_exc()
        summary["finished"] = False
        state()
        (out / "ERROR.txt").write_text(summary["error"], encoding="utf-8")
        print(summary["error"], file=sys.stderr, flush=True)
        raise
    finally:
        print("RESULT DIRECTORY: " + str(out), flush=True)
        print("SUMMARY: " + str(out / "summary.json"), flush=True)

    # Publication is deliberately separate from mathematical acceptance.
    if a.upload:
        try:
            tag = out.name + "-windows"
            archive = out / (tag + ".7z")
            checksum = out / (tag + ".sha256.txt")
            seven = shutil.which("7z.exe") or str(Path(os.environ["ProgramFiles"]) / "7-Zip/7z.exe")
            subprocess.run([seven, "a", "-t7z", "-mx=5", str(archive),
                "summary.json", "declaration-audit.json", "root-modules.txt", "source", "objects", "logs",
                "axiom-compatible-provider-receipt.json", "import-object-manifest.json"],
                cwd=out, check=True)
            subprocess.run([seven, "t", str(archive)], cwd=out, check=True)
            sha = digest(archive)
            checksum.write_text(sha + "  " + archive.name + "\n", encoding="ascii")
            summary["archiveSHA256"] = sha
            summary["archiveBytes"] = archive.stat().st_size
            state()
            subprocess.run(["gh", "release", "create", tag, "--repo", REPO, "--target", a.pilot_commit,
                "--title", "Exact ERH assembly equivalence with accepted Axiom provider",
                "--notes", "Conditional exact target equivalence. Universal strip-zero RH remains unproved."], check=True)
            subprocess.run(["gh", "release", "upload", tag, str(archive), str(checksum), "--repo", REPO], check=True)
            remote = json.loads(cap("gh", "api", "repos/" + REPO + "/releases/tags/" + tag))
            asset = next(x for x in remote["assets"] if x["name"] == archive.name)
            require(asset["size"] == archive.stat().st_size and asset.get("digest") == "sha256:" + sha,
                    "Remote release digest differs")
            summary["publication"] = {"accepted":True,"tag":tag,"assetId":asset["id"],"sha256":sha}
            state()
            print("NINTH_PASS_UPLOAD_VERIFIED", flush=True)
        except Exception:
            summary["publication"] = {"accepted":False,"error":traceback.format_exc()}
            state()
            (out / "UPLOAD-ERROR.txt").write_text(summary["publication"]["error"], encoding="utf-8")
            print("UPLOAD FAILED; MATHEMATICAL ACCEPTANCE AND LOCAL ARCHIVE PRESERVED", flush=True)
            raise


if __name__ == "__main__":
    main()
