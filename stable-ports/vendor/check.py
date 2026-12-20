"""Build a historical source group against the shared Lean 4.37 packages."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "verification/lean437"))
import check as base


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load_sources(group, stage):
    folder = HERE / ("class-field-theory" if group == "local-definitions" else group)
    # Both historical libraries use the same exact, zero-context patch format.
    engine = HERE / "class-field-theory" if group == "grh-compact" else folder
    spec = importlib.util.spec_from_file_location("overlay", engine / "materialize.py")
    overlay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(overlay)
    if group == "openai-math":
        if not stage:
            raise ValueError("Pass --stage with the prepared 4.35 src directory")
        edits = overlay.sources(stage)
        vendor = None
        expected = 798
    elif group == "grh-compact":
        vendor = ROOT / "vendor/grh-compact/src"
        overlay.HERE, overlay.VENDOR = folder, vendor
        edits = overlay.sources()
        expected = 447
        # Pin the unchanged sources too. Every module must appear in exactly one index.
        unchanged = {}
        for row in (folder / "unchanged.tsv").read_text(encoding="utf-8").splitlines():
            name, digest = row.split("\t")
            if name in unchanged or name in edits:
                raise ValueError(f"Duplicate source record for {name}")
            unchanged[name] = digest
        if len(unchanged) + len(edits) != expected:
            raise ValueError("Incomplete source indices")
    elif group == "local-definitions":
        edits = {}
        vendor = overlay.VENDOR
        expected = 3
    else:
        edits = overlay.sources()
        vendor = overlay.VENDOR
        expected = 1030
    listing = "local.txt" if group == "local-definitions" else "roots.txt"
    roots = (folder / listing).read_text(encoding="utf-8").splitlines()
    if not roots or len(set(roots)) != len(roots):
        raise ValueError("Invalid root list")
    order = {}
    visiting = set()

    def visit(name):
        if name in order or name.split(".")[0] in base.UPSTREAM:
            return
        if name in visiting:
            raise ValueError(f"Dependency cycle at {name}")
        visiting.add(name)
        rel = base.module_path(name)
        if name in edits:
            data = edits[name]
        elif vendor:
            data = (vendor / rel).read_text(encoding="utf-8").encode("utf-8")
        else:
            raise ValueError(f"Unlisted dependency {name}")
        if group == "grh-compact" and name not in edits and sha(data) != unchanged.get(name):
            raise ValueError(f"Unreviewed library dependency {name}")
        for line in base.IMPORT.findall(data.decode("utf-8-sig")):
            for dependency in line.split("--", 1)[0].split():
                if dependency != "all":
                    visit(dependency)
        visiting.remove(name)
        order[name] = data

    for root in roots:
        visit(root)
    if len(order) != expected or set(edits) - set(order):
        raise ValueError("Incomplete import closure")
    return roots, order


def replay_source(group):
    # Module lists for these groups exceed the Windows environment limit.
    # Read names from the audit directory. Keep both exclusion checks in the
    # ordinary cylinder runner. Only an explicitly listed historical OAI
    # module may be new here and the preloaded environment must remain clean.
    text = (ROOT / "verification/liu-cylinder/ReplayLiu.lean").read_text(encoding="utf-8")
    key = '  let some input ← IO.getEnv "LIU_MODULES" | throw <| IO.userError "expected LIU_MODULES"'
    if text.count(key) != 1:
        raise ValueError("Unexpected module input in replay checker")
    text = text.replace(key, '  let some auditDir ← IO.getEnv "LIU_AUDIT" | throw <| IO.userError "expected LIU_AUDIT"\n'
                             '  let input ← IO.FS.readFile (System.FilePath.mk auditDir / "names.txt")')
    if group == "openai-math":
        guard = "for m in env.header.moduleNames ++ names.toArray do"
        if text.count(guard) != 1:
            raise ValueError("Unexpected import check in replay checker")
        text = text.replace(guard, "for m in env.header.moduleNames do")
    return text.encode()


def build_group(group, roots, order, packages, out):
    paths = base.packages(packages.resolve(), False)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    build, audit = out / "lib", out / "audit"
    build.mkdir()
    audit.mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="2",
               LEAN_PATH=os.pathsep.join(map(str, [build, *paths])),
               LIU_BUILD=str(build), LIU_AUDIT=str(audit))
    lean = ["lean", "-j2", "-M10000", "--tstack=65536", "-DmaxHeartbeats=3600000"]

    def run(label, args, data=None):
        proc = subprocess.run([*lean, *args], env=env, cwd=build, input=data,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (audit / (label + ".log")).write_bytes(proc.stdout)
        if proc.returncode or b"sorryAx" in proc.stdout or b"uses 'sorry'" in proc.stdout:
            raise RuntimeError(f"Failed {label}, see {audit / (label + '.log')}")
        return proc.stdout.decode("utf-8", errors="replace")

    hashes = {}
    for index, (name, data) in enumerate(order.items(), 1):
        src = base.module_path(name)
        obj = src.with_suffix(".olean")
        (build / src).parent.mkdir(parents=True, exist_ok=True)
        (build / src).write_bytes(data)
        run(name, ["-o", obj.as_posix(), src.as_posix()])
        hashes[name] = {"source": sha(data), "object": sha((build / obj).read_bytes())}
        print(f"{index}/{len(order)} {name}", flush=True)

    run("roots", ["--stdin"], "".join("import " + r + "\n" for r in roots).encode())
    (audit / "names.txt").write_bytes(",".join(order).encode())
    checker = replay_source(group)
    log = run("kernel", ["--stdin"], checker)
    match = re.search(r"^KERNEL_REPLAY (\d+) modules, (\d+) declarations\r?$", log, re.M)
    if not match or int(match[1]) != len(order):
        raise ValueError("Incomplete kernel replay")
    loaded = (audit / "modules.txt").read_text(encoding="utf-8").splitlines()
    archived = {n for n in loaded if n.split(".")[0] in {"OAI", "OpenAI"}}
    expected = set(order) if group == "openai-math" else set()
    if archived != expected or set(order) - set(loaded):
        raise ValueError("Unexpected import inventory")
    report = dict(group=group, roots=roots, compiler=base.COMPILER, mathlib=base.MATHLIB,
                  modules=hashes, checker=sha(checker), declarations=int(match[2]))
    (audit / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(match[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=["class-field-theory", "local-definitions", "openai-math", "grh-compact"])
    parser.add_argument("--stage", type=Path, help="Historical grid source folder containing OAI/")
    parser.add_argument("--plan", action="store_true", help="Verify hashes and print the source order")
    parser.add_argument("--package-root", type=Path, default=ROOT)
    parser.add_argument("--out", type=Path, help="New output directory for this group")
    args = parser.parse_args()
    base.manifest()
    roots, order = load_sources(args.group, args.stage)
    if args.plan:
        for name, data in order.items():
            print(name, sha(data))
        print(f"{len(order)} modules, {len(roots)} roots")
        return
    if not args.out:
        parser.error("pass --out for a fresh source build or use --plan")
    build_group(args.group, roots, order, args.package_root, args.out)


if __name__ == "__main__":
    main()
