"""Check the joint import of the two replay inventories, reusing verified Lean objects."""
import argparse
from contextlib import nullcontext
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("liu_replay", HERE / "build.py")
liu = importlib.util.module_from_spec(spec)
spec.loader.exec_module(liu)
shared, check, lf, digest = liu.shared, liu.check, liu.lf, liu.digest


def plan():
    """Bind both ordered inventories to their separate replay results."""
    expected = json.loads(lf(HERE / "coexistence.json"))
    roots, inputs = [], {}
    count = 0
    for folder, rows in ((shared.HERE, shared.inventory()), (HERE, list(liu.inventory()))):
        claimed = json.loads(lf(folder / "result.json"))
        targets = lf(folder / "targets.txt").decode().splitlines()
        check(claimed["joint"] == digest(shared.joint(targets)), "Changed entry points")
        check(claimed["inventory"] == digest(("\n".join(rows) + "\n").encode()),
              "Changed source inventory")
        check(claimed["ownerAudit"] == digest(lf(shared.HERE / "CheckNames.lean")),
              "Changed name checker")
        roots.extend(targets)
        for line in rows:
            name, _, _, _, final = line.split("\t")
            check(inputs.setdefault(name, final) == final, f"Different sources for {name}")
            count += 1
    check(len(set(roots)) == len(roots) == expected["targets"], "Wrong target set")
    check(len(inputs) == expected["modules"] and count-len(inputs) == expected["shared"],
          "Wrong overlap")
    check(expected["joint"] == digest(shared.joint(roots)), "Changed joint import")
    return roots, inputs, expected


def verify(out, inputs, expected):
    loaded = lf(out / "loaded.txt").decode().splitlines()
    other = set(loaded) - inputs.keys()
    check(len(loaded) == len(set(loaded)) == len(inputs) + expected["upstream"] and
          len(other) == expected["upstream"] and
          all(n.split(".")[0] in shared.grid.LIBRARIES for n in other), "Wrong import closure")
    check(digest("\n".join(sorted(loaded)).encode()) == expected["moduleNames"],
          "Changed import names")
    check(lf(out / "names.txt") == ",".join(inputs).encode(), "Unexpected module order")
    log = lf(out / "import.log").decode()
    check(re.findall(r"^JOINTLY IMPORTED (\d+)$", log, re.M) == [str(len(loaded))],
          "Missing joint import")
    shared.verify_names(inputs, expected, lf(out / "owners.log").decode())
    print(f'{expected["targets"]} targets loaded together, {expected["declarations"]} distinct names')


def file_hash(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").digest()


def link(lib, previous, recent, inputs, older):
    """The two verified output trees must be on the same volume as the new directory."""
    lib.mkdir()
    objects, linked = [], {}
    for name, h in inputs.items():
        rel = shared.base.module_path(name)
        source = (previous if name in older else recent) / rel
        check(source == source.resolve() and digest(lf(source)) == h, f"Wrong source {name}")
        obj = (lib / rel).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        for suffix in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"):
            src = source.with_suffix(suffix)
            if suffix != ".olean" and not src.is_file():
                continue
            dst = obj.with_suffix(suffix)
            check(src == src.resolve() and dst == dst.resolve() and dst.is_relative_to(lib),
                  f"Indirect object path {name}")
            value = file_hash(src)
            dst.hardlink_to(src)
            check(dst.samefile(src), f"Invalid hardlink {name}")
            linked[dst] = (src, value)
        objects.append(obj.as_posix())
    return objects, linked


def run(args):
    roots, inputs, expected = plan()
    if args.inspect:
        verify(args.inspect, inputs, expected)
        return
    if not args.out:
        print(f'{len(roots)} targets with {len(inputs)} modules, {expected["shared"]} shared')
        return
    for folder, directory, rows in ((shared.HERE, args.previous, shared.inventory()),
                                    (HERE, args.recent, list(liu.inventory()))):
        data = dict.fromkeys(line.split("\t", 1)[0] for line in rows)
        result = json.loads(lf(folder / "result.json"))
        audit = directory / "audit"
        shared.verify_names(data, result, lf(audit / "owners.log").decode())
        shared.verify(data, result, audit, audit)
    gate = shared.load("gate", args.gate).slot if args.gate else lambda _: nullcontext()
    with gate("joint-preflight"):
        packages = shared.base.packages(args.package_root.resolve(), False)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lib = out / "lib"
    older = {row.split("\t", 1)[0] for row in shared.inventory()}
    objs, linked = link(lib, args.previous.resolve() / "lib", args.recent.resolve() / "lib", inputs, older)
    check(not any("\n" in p for p in objs), "Invalid object path")
    (out / "objects.txt").write_bytes("\n".join(objs).encode())
    (out / "names.txt").write_bytes(",".join(inputs).encode())
    env = dict(os.environ, REPLAY_PROOF_OWNERS="1", LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join(map(str, [lib, *packages])))
    for kind, source in [("import", shared.joint(roots)), ("owners", lf(shared.HERE / "CheckNames.lean"))]:
        with gate("joint-" + kind):
            proc = subprocess.run(["lean", "-j1", "-M8500", "--tstack=65536", "-DmaxHeartbeats=3600000",
                                   "-DmaxRecDepth=4096", "--stdin"], cwd=out, input=source, env=env,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = out / (kind + ".log")
        log.write_bytes(proc.stdout)
        check(proc.returncode == 0 and b"sorryAx" not in proc.stdout and b"uses 'sorry'" not in proc.stdout,
              f"Joint check failed, see {log}")
    for dst, (src, h) in linked.items():
        check(dst.samefile(src) and file_hash(dst) == h, f"Object changed during import {dst}")
    verify(out, inputs, expected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--plan", action="store_true")
    mode.add_argument("--inspect", type=Path, help="compare logs from an existing joint check")
    mode.add_argument("--out", type=Path, help="new directory for a joint import and name check")
    parser.add_argument("--previous", type=Path, help="completed 126-target build")
    parser.add_argument("--recent", type=Path, help="completed 14-target build")
    parser.add_argument("--package-root", type=Path)
    parser.add_argument("--gate", type=Path)
    args = parser.parse_args()
    if args.out and not (args.previous and args.recent and args.package_root):
        parser.error("--out needs --previous, --recent and --package-root")
    run(args)
