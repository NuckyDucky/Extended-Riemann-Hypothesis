"""Test original GRH files on a dedicated runner after its authenticated library replay."""
import argparse
from collections import Counter
import importlib.util
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("vendor_check", HERE.parent / "check.py")
vendor = importlib.util.module_from_spec(spec)
spec.loader.exec_module(vendor)
base, sha = vendor.base, vendor.sha


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def plan():
    base.manifest()
    roots, order = vendor.load_sources("grh-compact", None)
    inputs = {}
    for row in (HERE / "compare.tsv").read_text(encoding="utf-8").splitlines():
        name, digest = row.split("\t")
        require(name.startswith("Lib.") and name not in inputs and name not in order,
                f"Invalid candidate {name}")
        src = vendor.ROOT / "vendor/grh-compact/src" / base.module_path(name)
        data = src.read_text(encoding="utf-8").encode()
        require(sha(data) == digest, f"Original changed for {name}")
        for line in base.IMPORT.findall(data.decode("utf-8-sig")):
            for dep in line.split("--", 1)[0].split():
                require(dep == "all" or dep in order or dep.split(".")[0] in base.UPSTREAM,
                        f"Unbuilt dependency {dep} of {name}")
        inputs[name] = data
    require(inputs, "Empty comparison")
    return roots, order, inputs


def verify_build(out, roots, order):
    report = json.loads((out / "audit/report.json").read_bytes())
    require(report["compiler"] == base.COMPILER and report["mathlib"] == base.MATHLIB
            and report["group"] == "grh-compact" and report["roots"] == roots
            and report["checker"] == sha(vendor.replay_source("grh-compact"))
            and list(report["modules"]) == list(order), "Wrong comparison build")
    for name, data in order.items():
        obj = out / "lib" / base.module_path(name).with_suffix(".olean")
        require(report["modules"][name] == dict(source=sha(data), object=sha(obj.read_bytes())),
                f"Source or object mismatch for {name}")
    return report["declarations"]


def test_one(name, data, env, work, logs):
    src = base.module_path(name)
    (work / src).parent.mkdir(parents=True, exist_ok=True)
    with (work / src).open("xb") as f:
        f.write(data)
    command = ["lean", "-j1", "-M9600", "--tstack=65536", "-DmaxHeartbeats=3600000", src.as_posix()]
    try:
        p = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=300)
        text, code = p.stdout, p.returncode
        if code:
            status = "compiler-error" if code > 0 else "interrupted"
        elif b"sorryAx" in text or b"uses 'sorry'" in text:
            status = "placeholder"
        else:
            status = "typechecked"
    except subprocess.TimeoutExpired as err:
        text, code, status = err.stdout or b"", None, "timeout"
    (logs / (name + ".log")).write_bytes(text)
    print(status, name, flush=True)
    return dict(source=sha(data), status=status, exitcode=code, log=sha(text))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--plan", action="store_true")
    mode.add_argument("--built", type=Path, help="the fresh grh-compact output of this job")
    parser.add_argument("--package-root", type=Path, help="the same runner's pinned packages")
    args = parser.parse_args()
    roots, order, inputs = plan()
    print(f"{len(inputs)} original modules with imports in the {len(order)}-module library", flush=True)
    if args.plan:
        return
    if not args.package_root:
        parser.error("--built requires --package-root")
    out = args.built.resolve()
    paths = base.packages(args.package_root.resolve(), False)
    declarations = verify_build(out, roots, order)
    work, logs = out / "compare", out / "audit/compare"
    work.mkdir()
    logs.mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join(map(str, [out / "lib", *paths])))
    rows = {name: test_one(name, data, env, work, logs) for name, data in inputs.items()}
    counts = dict(Counter(row["status"] for row in rows.values()))
    report = dict(compiler=base.COMPILER, mathlib=base.MATHLIB, baselineModules=len(order),
                  baselineDeclarations=declarations, counts=counts, candidates=rows)
    (logs / "results.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    summary = "## Original files outside the replay\n\n" + "\n".join(
        f"* {count} {status}" for status, count in sorted(counts.items()))
    print(summary)
    if "GITHUB_STEP_SUMMARY" in os.environ:
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as f:
            print(summary, file=f)
    if counts.get("typechecked", 0) != len(inputs):
        print("::warning::Some originals did not typecheck. See compare/results.json in the audit.")


if __name__ == "__main__":
    main()
