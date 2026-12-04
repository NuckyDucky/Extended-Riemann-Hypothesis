"""Build a named part of the stable Lake project and replay its public roots."""

import argparse
from contextlib import contextmanager
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tomllib


LEAN = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"(?m)^(?:(?:public|private|meta) )*import[ \t]+([^\n]+)")
REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
TARGETS = {
    "spectral": ("StableResults", "SuperZeta", "SuperZeta.Results"),
    "field": ("FieldTarget", "DedekindEulerByRationalPrime", "DedekindMixedTheta",
              "DedekindDiscriminant23ThetaProfiles", "DedekindCyclotomicContinuation"),
}
MEMORY_MIB = {"spectral": 9000, "field": 11000}


@contextmanager
def linux_memory_limits(config, memory):
    original = config.read_bytes()
    # Keep the package, sources and proof options fixed. The serial Linux
    # replay needs more memory for FieldTarget and DedekindEulerByRationalPrime.
    effective = re.sub(
        rb"(?m)^moreLeanArgs[ \t]*=[ \t]*\[[^\r\n]+\]",
        lambda line: re.sub(rb'"-M[0-9]+"', f'"-M{memory}"'.encode("ascii"), line.group(0)),
        original,
    )
    config.write_bytes(effective)
    try:
        yield {"sourceSha256": sha256(original).hexdigest(), "effectiveSha256": sha256(effective).hexdigest(),
               "perModuleMemoryMiB": memory}
    finally:
        config.write_bytes(original)


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def plan(repo, scope):
    config = tomllib.loads((repo / "lakefile.toml").read_text(encoding="utf-8"))
    owners = {}
    for lib in config["lean_lib"]:
        base = repo / lib.get("srcDir", ".")
        roots = lib.get("roots", [lib["name"]])
        exact_globs = [name for name in lib.get("globs", []) if not name.endswith((".+", ".*"))]
        for name in dict.fromkeys([*roots, *exact_globs]):
            if name in owners:
                raise ValueError(f"More than one Lake library owns {name}.")
            owners[name] = (base / Path(*name.split("."))).with_suffix(".lean")

    def imports(file):
        text = file.read_text(encoding="utf-8-sig")
        return [name for line in IMPORT.findall(text) for name in line.split("--", 1)[0].split()]

    output = {}
    mathlib = set()
    visiting = set()

    def visit(name):
        if name in output:
            return
        if name in visiting:
            raise ValueError(f"Import cycle at {name}.")
        if name not in owners:
            package = name.split(".", 1)[0]
            if package in {"Mathlib", "Batteries", "Aesop", "Qq"}:
                mathlib.add(name)
            elif package not in {"Init", "Lean", "Std"}:
                raise ValueError(f"No stable Lake owner for {name}.")
            return
        source = owners[name].resolve(strict=True)
        if not source.is_relative_to(repo):
            raise ValueError(f"Source lies outside the stable project: {source}.")
        visiting.add(name)
        for dependency in imports(source):
            visit(dependency)
        visiting.remove(name)
        output[name] = source

    audit = repo / "verification/stable-release" / (
        "OriginalSpectralStatements.lean" if scope == "spectral" else "FieldInterfaceAudit.lean")
    # Exercise the import that stopped both original jobs before the larger library build.
    for name in ("FieldTarget", *TARGETS[scope], *imports(audit)):
        visit(name)
    if not set(TARGETS[scope]) <= output.keys() or not mathlib:
        raise ValueError("The selected stable roots did not resolve to local source.")
    return output, sorted(mathlib), audit


def run_logged(args, repo, log, *, env=None, timed=False):
    if timed:
        args = ["/usr/bin/time", "-v", "-o", log.with_suffix(".resources.txt"), *args]
    with log.open("wb") as stream:
        result = subprocess.run(args, cwd=repo, env=env, stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        for line in log.read_text(encoding="utf-8", errors="replace").splitlines()[-14:]:
            print(line[:600], flush=True)
        result.check_returncode()


def audit_axioms(log, expected):
    reports = REPORT.findall(log.read_text(encoding="utf-8"))
    accepted = {name: [word.strip() for word in value.split(",") if word.strip()] for name, value in reports}
    if len(reports) != expected or len(accepted) != expected:
        raise ValueError(f"Expected {expected} distinct axiom reports in {log.name}.")
    for name, actual in accepted.items():
        if set(actual) - AXIOMS:
            raise ValueError(f"{name} needs extra axioms: {actual}.")
    return accepted


def save_checkpoint(evidence, lib, context, records):
    folder = evidence / "checkpoint"
    if not records:
        return
    for name, record in records.items():
        module = Path(*name.split("."))
        source_dir = lib / module.parent
        target_dir = folder / module.parent
        target_dir.mkdir(parents=True, exist_ok=True)
        files = {**record["objects"], module.with_suffix(".trace").name: record["traceSha256"]}
        for filename, expected in files.items():
            source = source_dir / filename
            if digest(source) != expected:
                raise ValueError(f"Checked Lake artifact changed: {source}.")
            shutil.copyfile(source, target_dir / filename)
    (folder / "checkpoint.json").write_text(
        json.dumps({**context, "modules": records}, indent=2) + "\n", encoding="utf-8")


def build(repo, scope, evidence, lake_config):
    sources, imports, audit = plan(repo, scope)
    evidence.mkdir(parents=True, exist_ok=False)
    version = subprocess.check_output(["lean", "--version"], cwd=repo, encoding="utf-8").strip()
    if "Lean (version 4.35.0, x86_64-unknown-linux-gnu," not in version or LEAN not in version:
        raise ValueError("The clean replay needs the exact stable Linux Lean.")
    run_logged(["lake", "exe", "cache", "get", *imports], repo, evidence / "Mathlib.log")
    mathlib = subprocess.check_output(["git", "-C", repo / ".lake/packages/mathlib", "rev-parse", "HEAD"],
                                      encoding="utf-8").strip()
    if mathlib != MATHLIB:
        raise ValueError("The stable Lake project resolved a different Mathlib revision.")
    context = {"sourceCommit": os.environ["GITHUB_SHA"], "scope": scope, "lean": version, "mathlib": mathlib,
               "lakeManifestSha256": digest(repo / "lake-manifest.json"), "lakeConfiguration": lake_config}
    lib = repo / ".lake/build/lib/lean"
    records = {}
    for position, (name, source) in enumerate(sources.items(), 1):
        print(f"[{position}/{len(sources)}] {name}", flush=True)
        try:
            run_logged(["lake", "build", "--no-build", f"+{name}:deps"], repo, evidence / f"{name}.deps.log")
            run_logged(["lake", "build", f"+{name}:olean"], repo, evidence / f"{name}.build.log", timed=True)
        except subprocess.CalledProcessError:
            save_checkpoint(evidence, lib, context, records)
            raise
        obj = (lib / Path(*name.split("."))).with_suffix(".olean")
        trace = obj.with_suffix(".trace")
        trace_data = json.loads(trace.read_text(encoding="utf-8"))
        if trace_data["synthetic"] or not obj.is_file():
            raise ValueError(f"The clean build did not produce native Lake artifacts for {name}.")
        rows = [obj, Path(str(obj) + ".private"), Path(str(obj) + ".server")]
        records[name] = {"source": source.relative_to(repo).as_posix(), "sourceSha256": digest(source),
                         "lakeDependencyHash": trace_data["depHash"], "traceSha256": digest(trace),
                         "objects": {part.name: digest(part) for part in rows if part.is_file()}}

    prefix = Path(subprocess.check_output(["lake", "env", "lean", "--print-prefix"], cwd=repo,
                                          encoding="utf-8").strip())
    lean = prefix / "bin/lean"
    memory_arg = f"-M{MEMORY_MIB[scope]}"
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=repo, encoding="utf-8").strip()
    env = dict(os.environ, LEAN_PATH=path, LEAN_SYSROOT=str(prefix))
    driver = repo / "verification/quartic-kernel/stable-linux/ReplayOne.lean"
    audit_obj = evidence / audit.with_suffix(".olean").name
    audit_log = evidence / f"{audit.stem}.log"
    run_logged([lean, "-j1", memory_arg, "--tstack=65536", f"--root={audit.parent}", "-o", audit_obj, audit],
               repo, audit_log, env=env, timed=True)
    axioms = audit_axioms(audit_log, 11 if scope == "spectral" else 8)
    replay_targets = TARGETS[scope]
    if scope == "spectral":
        names = re.findall(r"(?m)^#check ([A-Za-z0-9_'.]+)$",
                           sources["SuperZeta.Results"].read_text(encoding="utf-8"))
        if len(names) != 43 or len(set(names)) != 43:
            raise ValueError("The public spectral index must provide its 43 named declarations.")
        public_audit = evidence / "PublicSpectralAxioms.lean"
        public_audit.write_text("import SuperZeta.Results\n" +
                                "".join(f"#print axioms {name}\n" for name in names), encoding="utf-8")
        public_log = evidence / "PublicSpectralAxioms.log"
        run_logged([lean, "-j1", memory_arg, public_audit], repo, public_log, env=env, timed=True)
        public_axioms = audit_axioms(public_log, 43)
        if set(public_axioms) != set(names):
            raise ValueError("The axiom audit reported different public spectral declarations.")
        axioms.update(public_axioms)
        replay_targets = (*replay_targets, audit.stem)

    roots = {}
    for root in replay_targets:
        obj = audit_obj if root == audit.stem else (lib / Path(*root.split("."))).with_suffix(".olean")
        replay_env = dict(env, LEAN_PATH=f"{evidence}{os.pathsep}{path}", ERH_BATCH_MODULE=root,
                          ERH_BATCH_OLEAN=str(obj))
        log = evidence / f"{root}.replay.log"
        run_logged([lean, "-j1", memory_arg, "--tstack=65536", driver], repo, log, env=replay_env, timed=True)
        if f"KERNEL_REPLAY {root}" not in log.read_text(encoding="utf-8").splitlines():
            raise ValueError(f"Exact independent kernel replay is missing for {root}.")
        roots[root] = {"objectSha256": digest(obj), "replaySha256": digest(log)}
    result = {**context, "auditSourceSha256": digest(audit), "modules": records,
              "independentReplay": roots, "axioms": axioms}
    (evidence / "accepted.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("plan", "replay"))
    parser.add_argument("scope", choices=TARGETS)
    parser.add_argument("--evidence", type=Path)
    options = parser.parse_args()
    project = Path(__file__).resolve().parents[2]
    if options.action == "plan":
        own, library, _ = plan(project, options.scope)
        print(f"{len(own)} canonical sources and {len(library)} dependency cache roots for {options.scope}.")
    elif options.evidence is None:
        parser.error("replay requires --evidence")
    else:
        with linux_memory_limits(project / "lakefile.toml", MEMORY_MIB[options.scope]) as lake_config:
            build(project, options.scope, options.evidence.resolve(), lake_config)
