"""Follow the pinned 31/32 proof imports. Report independent 4.37 diagnostics."""
import argparse
from collections import Counter
from contextlib import nullcontext
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import threading
import time
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("historical", HERE / "build.py")
b = importlib.util.module_from_spec(spec)
spec.loader.exec_module(b)
check, digest, lf = b.check, b.digest, b.lf
ROOT = "DedekindZetaZeroFree.Main"


def resolve(paths):
    """Keep the published versions of shared dependencies. Test the other files unchanged."""
    published = b.inventory()[0]
    probes, boundary, visiting = {}, set(), set()

    def visit(name):
        if name in published:
            boundary.add(name)
            return
        if name in probes:
            return
        check(name.startswith("DedekindZetaZeroFree."), f"Unexpected dependency {name}")
        check(name not in visiting, f"Cycle at {name}")
        visiting.add(name)
        rel = b.base.module_path(name).as_posix()
        root = next((p for p in paths if (p / rel).is_file()), None)
        check(root is not None, f"Need --dedekind for {name}")
        source = lf(b.grid.source_path(root, rel))
        for parent in b.parse_imports(source):
            visit(parent)
        probes[name] = source
        visiting.remove(name)

    visit(ROOT)
    check(boundary and ROOT in probes, "No new source selection")
    args = SimpleNamespace(root=sorted(boundary), dedekind=paths, archive=None, openai=None,
                           tau=None, grh=None, landau=[], core=False, native=False,
                           extended=False, dirichlet=False)
    shared = b.sources(args)[1]
    check(boundary <= shared.keys() and not probes.keys() & shared.keys(), "Invalid boundary")
    data = {**shared, **probes}
    graph = {n: b.parse_imports(t) for n, t in data.items()}
    seen = set()
    for n, parents in graph.items():
        check(set(parents) <= seen, f"Missing or unordered parent of {n}")
        seen.add(n)
    check(seen - {p for parents in graph.values() for p in parents} == {ROOT}, "Wrong root")
    pins = dict(compiler=b.base.COMPILER, mathlib=b.base.MATHLIB, root=ROOT,
                shared=len(shared), probes=len(probes),
                sources=digest(b.lines(n + "\t" + digest(data[n]) for n in sorted(data))),
                imports=digest(b.lines(n + "\t" + ",".join(graph[n]) for n in sorted(data))))
    check(pins == json.loads(lf(HERE / "dedekind.json")), "Unexpected sources or imports")
    print(f"Matched {len(shared)} shared files and {len(probes)} other sources for {ROOT}", flush=True)
    return data, graph, set(probes), pins


def scan(data, graph, trial, jobs, compile_one, record, expired):
    """When a parent fails, record all direct blockers and keep checking other paths."""
    results = {}
    lock = threading.Lock()

    def run(n):
        with lock:
            blockers = [p for p in graph[n] if results[p]["status"] != "passed"]
        if blockers:
            item = dict(status="blocked", parents=blockers)
        elif expired():
            item = dict(status="waiting")
        else:
            item = compile_one(n)
        item.update(module=n, group="original" if n in trial else "shared", source=digest(data[n]))
        with lock:
            results[n] = item
            record(len(results), item)

    b.compile_order(data, jobs, run)
    check(results.keys() == data.keys(), "Incomplete scan")
    return [results[n] for n in data]


def examine(args, data, graph, trial, pins):
    gate = b.load("gate", args.gate).slot if args.gate else lambda _: nullcontext()
    with gate("provider-preflight"):
        packages = b.base.packages(args.package_root.resolve(), False)
    out = args.out.resolve()
    lib = b.export(out, [ROOT], data)
    audit = out / "audit"
    audit.mkdir()
    (audit / "order.tsv").write_bytes((out / "order.tsv").read_bytes())
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, [lib, *packages])))
    start = time.monotonic()

    def compile_one(n):
        src = b.base.module_path(n)
        obj = src.with_suffix(".olean")
        check((lib / src).read_bytes() == data[n] and not (lib / obj).exists(), f"Changed input for {n}")
        with gate("provider"):
            t = time.monotonic()
            try:
                proc = subprocess.run(
                    ["lean", "-j1", "-M6000", "--tstack=65536", "-DmaxHeartbeats=3600000",
                     "-DmaxRecDepth=4096", "-o", obj.as_posix(), src.as_posix()],
                    cwd=lib, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=360)
                code, log = proc.returncode, proc.stdout
            except subprocess.TimeoutExpired as exc:
                code, log = None, exc.stdout or b""
            elapsed = round(time.monotonic() - t, 2)
        status = "passed"
        if code is None:
            status = "timeout"
        elif code or not (lib / obj).is_file():
            status = "error"
        elif b"sorryAx" in log or b"uses 'sorry'" in log:
            status = "admission"
        if status != "passed":
            (audit / (n + ".log")).write_bytes(log)
        return dict(status=status, seconds=elapsed, code=code, log=digest(log))

    def expired():
        return bool(args.minutes and time.monotonic() - start >= 60 * args.minutes)

    with (audit / "progress.jsonl").open("x", encoding="utf-8", newline="\n") as stream:
        def record(k, item):
            print(json.dumps(item), file=stream, flush=True)
            if k % 50 == 0 or item["status"] in ("error", "timeout", "admission"):
                print(k, "/", len(data), item["status"], item["module"], flush=True)

        results = scan(data, graph, trial, args.jobs, compile_one, record, expired)
    counts = {g: dict(Counter(r["status"] for r in results if r["group"] == g))
              for g in ("shared", "original")}
    report = dict(pins=pins, counts=counts, root=results[-1]["status"], modules=results)
    (audit / "diagnosis.json").write_bytes((json.dumps(report, indent=1) + "\n").encode())
    print("Compile diagnostics only", counts, flush=True)
    check(counts["shared"] == {"passed": pins["shared"]}, "Incomplete shared library")
    check("admission" not in counts["original"], "A probe admitted a proof")
    check(any(r["group"] == "original" and r["status"] in ("passed", "error", "timeout")
              for r in results), "No original source reached Lean")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--dedekind", type=Path, required=True, action="append")
    p.add_argument("--package-root", type=Path)
    p.add_argument("--gate", type=Path)
    p.add_argument("--jobs", type=int, default=1, choices=(1, 2))
    p.add_argument("--minutes", type=int, default=0, help="stop starting new checks after this budget")
    choice = p.add_mutually_exclusive_group(required=True)
    choice.add_argument("--plan", action="store_true")
    choice.add_argument("--out", type=Path)
    a = p.parse_args()
    if a.jobs > 1 and (a.gate or not a.out):
        p.error("--jobs 2 requires a dedicated build machine without --gate")
    if a.out and not a.package_root:
        p.error("--out requires --package-root")
    if a.minutes < 0:
        p.error("--minutes must be nonnegative")
    resolved = resolve(a.dedekind)
    if a.out:
        examine(a, *resolved)


if __name__ == "__main__":
    main()
