"""Windows count-31 integration: exact sources, authenticated Hu input, isolated objects.

No historical owner is edited. Rebuild the count-only ports, their affected
importers, and missing objects; retain all other existing project objects.
Acceptance requires fresh named replay and a dense audit, plus an explicit
proof-dependency walk from the count to the actual Hu owner.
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
PILOT = "verification/formal-target-integration/local/fifth-pass/"
SCOPE = "verification/dottie-certificate-reinforcement/scoped-count31/"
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
ROOTS = [COUNT, EXCLUSION]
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
    ap.add_argument("--memory-mib", type=int, default=18000)
    ap.add_argument("--plan-only", action="store_true")
    ap.add_argument("--resume-audit", type=Path, help="Reuse all completed, hash-checked compiled and replayed modules; run the final audit only.")
    ap.add_argument("--upload", action="store_true")
    a = ap.parse_args()
    require(not (a.resume_audit and a.plan_only), "--resume-audit and --plan-only are mutually exclusive")
    resume = a.resume_audit.resolve(strict=True) if a.resume_audit else None
    repo = Path.cwd().resolve()
    actual_root = (a.actual_root or Path.home() / "ERH-Local/RESULTS/hu-dottie-actual-20261208-111248").resolve()
    out = actual_root.parent / (("count31-hu-audit-retry-" if resume else "count31-hu-") + time.strftime("%Y%m%d-%H%M%S"))
    out.mkdir()
    src = out / "source"
    objs = out / "objects"
    logs = out / "logs"
    for p in (src, objs, logs):
        p.mkdir()
    summary = {"schema": "erh-windows-count31-hu-v1", "controlCommit": a.pilot_commit,
               "original": ORIGINAL, "actualControl": ACTUAL_CONTROL,
               "count31Accepted": False, "fullERHAccepted": False,
               "originalHuReplayRepeated": False, "records": {}}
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
        subprocess.run(["git", "merge-base", "--is-ancestor", ACTUAL_CONTROL, a.pilot_commit], cwd=repo, check=True)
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
        print("Both uploaded evidence archives authenticated; actual Hu input and prior audit verified.", flush=True)
        summary["huInputSHA256"] = HU
        config_path = repo / "lakefile.dottie-local.toml"
        require(config_path.is_file(), "Existing Dottie Lake config missing")
        summary["localLakeSHA256"] = digest(config_path)
        local = capture(["lake", "-f", str(config_path), "env", "pwsh", "-NoProfile",
                         "-Command", "$env:LEAN_PATH"]).decode().strip()
        require(local, "Empty existing LEAN_PATH")
        prefix = Path(capture(["lean", "--print-prefix"]).decode().strip())
        cache_paths = [Path(x).resolve() for x in local.split(os.pathsep) if x]
        prior_paths = [actual / "objects", hu_root, retry / "objects", old / "objects"]
        search = [objs, *prior_paths, *cache_paths, prefix / "lib/lean"]
        env["LEAN_PATH"] = os.pathsep.join(map(str, search))

        def find_object(name):
            rel = module_path(name).with_suffix(".olean")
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

        scoped_manifest = json.loads(pinned(a.pilot_commit, SCOPE + "provenance.json"))
        scoped = {}
        for entry in scoped_manifest["files"]:
            name = entry["module"]
            original = pinned(ORIGINAL, entry["original_path"])
            raw = pinned(a.pilot_commit, entry["scoped_path"])
            require(hashlib.sha256(original).hexdigest() == entry["original_sha256"]
                    and hashlib.sha256(raw).hexdigest() == entry["scoped_sha256"],
                    "Count-only provenance mismatch: " + name)
            for chunk in entry["retained_chunks"]:
                require(original[chunk["original_start"]:chunk["original_end"]] ==
                        raw[chunk["scoped_start"]:chunk["scoped_end"]], "Retained count proof changed: " + name)
            scoped[name] = (entry["scoped_path"], raw, [], "original-count-scope")
        for n in (SUPPLIER, COVERAGE):
            scoped[n] = (PILOT + n + ".lean", pinned(a.pilot_commit, PILOT + n + ".lean"),
                         [], "actual-Hu-import-port")
        # The optional coverage port changes precisely one import, no statements.
        original_cov = pinned(ORIGINAL, "validation/dottie-score/dedekind-mixed-theta/" + COVERAGE + ".lean")
        require(scoped[COVERAGE][1] == original_cov.replace(b"import HeckeSevenEighthsTransfer\n",
                b"import HuDottieFiniteRightEdgeLegacy\n", 1), "Coverage port body differs")
        scoped[EXCLUSION] = (REINFORCEMENT + EXCLUSION + ".lean",
                             pinned(a.pilot_commit, REINFORCEMENT + EXCLUSION + ".lean"),
                             [], "finite-class-adapter")
        # These four already-audited owners are immutable leaves, not rebuilt.
        fixed = {ACTUAL, "HuDottieFiniteConditionalLegacy", "HuDottieRightMatch",
                 "HeckeStableChallenge", "HuTransportedCandidate",
                 "HuDifferentiabilityCompatibility", "HeckeSevenEighthsSolution"}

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
                                 "vendor/dedekind-zeta-zero-free", "."):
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
                plan[name] = {"rebuild": False, "kind": "authenticated-prior", "existing": str(existing)}
                return False
            # Upstream installed package/toolchain modules cannot import project
            # count sources. Actual final module inventory and proof audit remain
            # decisive, including transitive bodies of all used dependencies.
            if existing is not None and (".lake/packages/" in existing.as_posix()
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
        require(SUPPLIER in build and ACTUAL in plan and COUNT in build and EXCLUSION in build,
                "The planned census does not consume the actual proof-bearing Hu supplier")
        save(out / "build-plan.json", plan)
        summary["plannedRebuild"] = build
        summary["plannedReuseCount"] = len(plan) - len(build)
        print("\nRebuild plan (%d modules; %d existing imports reused):" % (len(build), len(plan)-len(build)), flush=True)
        for n in build:
            print("  " + n + ": " + plan[n]["reason"], flush=True)
        state()
        if a.plan_only:
            summary["finished"] = True
            state()
            print("PLAN ONLY; no count acceptance issued.")
            return
        if resume:
            prev = load(resume / "summary.json")
            require(prev["schema"] == "erh-windows-count31-hu-v1"
                    and prev["controlCommit"] == "300e608faaa5a0076a41e2d54d0a8b54d8ddb214"
                    and prev["original"] == ORIGINAL and prev["actualControl"] == ACTUAL_CONTROL
                    and prev["finished"] is False and prev["count31Accepted"] is False,
                    "Unexpected prior count receipt")
            require("audit-count31 failed with exit 1" in prev.get("error", ""),
                    "Prior execution did not reach the expected final audit failure")
            require(prev["plannedRebuild"] == build and set(prev["records"]) == set(build)
                    and set(prev["replays"]) == set(ROOTS),
                    "Prior build or replay inventory incomplete or changed; refusing audit-only resume")
            for key in ("lean", "localLakeSHA256", "priorArchives", "actualObjectSHA256",
                        "priorActualAuditSHA256", "huInputSHA256"):
                require(prev[key] == summary[key], "Prior environment changed: " + key)
            previous_plan = load(resume / "build-plan.json")
            require(set(previous_plan) == set(plan), "Source closure changed")
            for n, entry in plan.items():
                before = previous_plan[n]
                for key in ("rebuild", "kind", "source", "sourceBlob", "sourceSHA256", "imports"):
                    require(entry.get(key) == before.get(key), "Prior plan changed: " + n + " " + key)
            require(digest(actual / "objects/FullRebuildAudit.olean") == prev["auditorObjectSHA256"],
                    "Prior auditor object changed")
            replay_src = src / "ReplayOne.lean"
            replay_raw = pinned(BASELINE, "verification/stable-prime-horn-all-ranks/ReplayOne.lean")
            require((resume / "source/ReplayOne.lean").read_bytes() == replay_raw,
                    "Prior replay source differs")
            replay_src.write_bytes(replay_raw)
            shutil.copyfile(resume / "summary.json", out / "prior-audit-failure-summary.json")
            shutil.copyfile(resume / "build-plan.json", out / "prior-build-plan.json")
            shutil.copyfile(resume / "logs/audit-count31.txt", logs / "prior-audit-count31.txt")
            shutil.copyfile(resume / "root-modules.txt", out / "prior-root-modules.txt")
            summary["resumeFrom"] = str(resume)
            summary["priorSummarySHA256"] = digest(resume / "summary.json")
            summary["priorAuditFailureLogSHA256"] = digest(logs / "prior-audit-count31.txt")
            summary["originalRootInventorySHA256"] = digest(out / "prior-root-modules.txt")
            summary["priorRootInventoryCRLF"] = b"\r\n" in (out / "prior-root-modules.txt").read_bytes()
            print("Prior inventory contained CRLF:", summary["priorRootInventoryCRLF"], flush=True)
            for n in build:
                path, raw, args, kind = owners[n]
                rec = prev["records"][n]
                rel = module_path(n).with_suffix(".lean")
                source = resume / "source" / rel
                require(rec["source"] == path and rec["sourceBlob"] == blob(raw)
                        and rec["sourceSHA256"] == hashlib.sha256(raw).hexdigest()
                        and source.read_bytes() == raw, "Prior compiled source differs: " + n)
                old_obj = resume / "objects" / module_path(n).with_suffix(".olean")
                require(old_obj.is_file() and object_family(old_obj) == rec["objects"],
                        "Prior object family differs: " + n)
                dest = objs / module_path(n).with_suffix(".olean")
                dest.parent.mkdir(parents=True, exist_ok=True)
                for name, sha in rec["objects"].items():
                    require(Path(name).name == name and
                            (name == dest.name or name.startswith(dest.name + ".")),
                            "Invalid prior object filename")
                    before = old_obj.parent / name
                    after = dest.parent / name
                    try:
                        os.link(before, after)
                    except OSError:
                        shutil.copyfile(before, after)
                    require(digest(after) == sha, "Staged prior object differs: " + n)
                target = src / rel
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(raw)
                old_log = resume / "logs" / ("compile-" + n + ".txt")
                require(digest(old_log) == rec["compileLogSha256"] and
                        not BAD.search(old_log.read_text(encoding="utf-8", errors="replace")),
                        "Prior compiler receipt differs: " + n)
                shutil.copyfile(old_log, logs / old_log.name)
                summary["records"][n] = rec
                print("Reused hash-checked compiled module " + n, flush=True)
                state()
            summary["replays"] = {}
            for n in ROOTS:
                old_log = resume / "logs" / ("replay-" + n + ".txt")
                require(digest(old_log) == prev["replays"][n]
                        and old_log.read_text(encoding="utf-8", errors="replace").splitlines().count(
                            "KERNEL_REPLAY " + n) == 1, "Prior independent replay receipt differs: " + n)
                shutil.copyfile(old_log, logs / old_log.name)
                summary["replays"][n] = prev["replays"][n]
            summary["reusedCompiledModules"] = len(build)
            summary["reusedIndependentReplays"] = ROOTS
            summary["recompiledModules"] = 0
            state()
            print("All compiled modules and both independent replays authenticated. Resuming final audit.", flush=True)
        else:
            for i, n in enumerate(build, 1):
                path, raw, args, kind = owners[n]
                rel = module_path(n).with_suffix(".lean")
                source = src / rel
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_bytes(raw)
                dest = objs / module_path(n).with_suffix(".olean")
                dest.parent.mkdir(parents=True, exist_ok=True)
                args = [str(v) for v in args if not re.match(r"^-[jM]\d+$|^--tstack=", str(v))]
                print("\n[%d/%d] %s" % (i, len(build), n), flush=True)
                log, _ = lean([*args, "--root=" + str(src), "-o", dest, source], "compile-" + n)
                require(dest.is_file(), "No compiled object: " + n)
                summary["records"][n] = {"source": path, "sourceBlob": blob(raw),
                    "sourceSHA256": hashlib.sha256(raw).hexdigest(), "objects": object_family(dest),
                    "compileLogSha256": digest(log)}
                state()
            replay_src = src / "ReplayOne.lean"
            replay_src.write_bytes(pinned(BASELINE, "verification/stable-prime-horn-all-ranks/ReplayOne.lean"))
            summary["replays"] = {}
            for n in ROOTS:
                dest = objs / module_path(n).with_suffix(".olean")
                env["ERH_BATCH_MODULE"] = n
                env["ERH_BATCH_OLEAN"] = str(dest)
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
        caller = src / "AuditCount31.lean"
        code = pinned(a.pilot_commit, PILOT + "AuditCount31.lean")
        report = out / "declaration-audit.json"
        roots_file = out / "root-modules.txt"
        roots_file.write_bytes("\n".join(ROOTS).encode("ascii"))
        require(roots_file.read_bytes() == b"\n".join(n.encode("ascii") for n in ROOTS), "Root inventory bytes differ")
        summary["rootInventorySHA256"] = digest(roots_file)
        env["ERH_ROOT_MODULES_FILE"] = str(roots_file)
        caller.write_bytes(code + ("\n#full_rebuild_audit " + json.dumps(report.as_posix()) + "\n").encode())
        log, _ = lean([caller], "audit-count31")
        audit = load(report)
        require(audit["accepted"] is True and audit["allTransitivePrivateBodiesLoaded"] is True
                and set(audit["actualAxioms"]) <= AXIOMS and not audit["additionalAxioms"]
                and audit["rootModules"] == ROOTS, "Dense count audit did not pass")
        text = log.read_text(encoding="utf-8", errors="replace")
        for theorem in ("discriminant23_character_counts_at_thirty_one",
                        "discriminant23_character_line_through_thirty_one",
                        "discriminant23_field_counts_at_thirty_one_add_eighty_four",
                        "discriminant23_character_off_line_count_through_thirty_one_eq_zero"):
            require(text.count("COUNT31_HU_PATH_PASS FieldTarget." + theorem) == 1,
                    "Missing explicit Hu dependency witness: " + theorem)
        summary["denseAuditPassed"] = True
        summary["auditReportSHA256"] = digest(report)
        summary["actualAxioms"] = audit["actualAxioms"]
        summary["actualHuDependencyVerified"] = True
        summary["count31Accepted"] = True
        summary["finished"] = True
        state()
        print("COUNT31_ACTUAL_HU_PASS", flush=True)
        if a.upload:
            tag = out.name + "-windows"
            archive = out / (tag + ".7z")
            members = ["summary.json", "build-plan.json", "declaration-audit.json", "root-modules.txt",
                       "source", "objects", "logs"]
            if resume:
                members += ["prior-audit-failure-summary.json", "prior-build-plan.json", "prior-root-modules.txt"]
            subprocess.run([seven, "a", "-t7z", "-mx=5", str(archive), *members], cwd=out, check=True)
            subprocess.run([seven, "t", str(archive)], cwd=out, check=True)
            sha = digest(archive)
            checksum = out / (tag + ".sha256.txt")
            checksum.write_text(sha + "  " + archive.name + "\n", encoding="ascii")
            subprocess.run(["gh", "release", "create", tag, str(archive), str(checksum),
                            "--repo", REPO, "--target", a.pilot_commit,
                            "--title", "Height-31 character census with actual Hu supplier",
                            "--notes", "Finite count, exact dependency walk, independent replay, dense axiom audit. Not full ERH."], check=True)
            remote = json.loads(capture(["gh", "api", "repos/" + REPO + "/releases/tags/" + tag]))
            asset = next(x for x in remote["assets"] if x["name"] == archive.name)
            require(asset["size"] == archive.stat().st_size and asset.get("digest") == "sha256:" + sha,
                    "Release metadata digest mismatch")
            summary["release"] = {"tag": tag, "url": remote["html_url"], "assetId": asset["id"], "sha256": sha}
            state()
    except Exception:
        summary["error"] = traceback.format_exc()
        summary["finished"] = False
        state()
        (out / "ERROR.txt").write_text(summary["error"], encoding="utf-8")
        print(summary["error"], file=sys.stderr, flush=True)
        raise
    finally:
        print("RESULT DIRECTORY: " + str(out), flush=True)
        print("SUMMARY: " + str(summary_path), flush=True)

if __name__ == "__main__":
    main()
