"""Build the original Super Zeta imports and replay the comparison modules.

Use lake env python3 -B replay_spectrum.py with the repository toolchain.
With --hoffman, also load the pinned external Hoffman proof from LEAN_PATH.
"""
from pathlib import Path
from graphlib import TopologicalSorter
import argparse
import json
import os
import re
import subprocess
import tempfile
from verify import audit, base, root, records, replay, sha, read, source


def check(hoffman, export=None):
    if export is not None and export.exists():
        raise FileExistsError("Use a new directory for --save-objects")
    order, _ = audit()
    inputs = json.loads(read(base/"evidence/spectrum.json"))
    linked = set(inputs)
    modules = []
    if hoffman:
        linked.add("OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis")
    for n in order:
        if not n.startswith("Odd"):
            continue
        deps = re.findall(r"(?m)^(?:public )?import (?:all )?(\S+)", read(base/records[n]["path"]))
        if all(d.startswith("Mathlib.") or d in linked for d in deps):
            linked.add(n)
            modules.append(n)
        elif hoffman or n != "OddHoffman":
            raise ValueError(f"unexpected dependency in {n}")
    expected = {"OddCutoff", "OddHalfBracket", "OddRelative", "OddBoundary",
                "OddTwoGrids", "OddScaleFree", "OddClosure", "OddFirstDigits", "OddShuffledLimit"}
    assert expected <= set(modules), expected - set(modules)
    if hoffman:
        assert "OddHoffman" in modules
    lean = Path(subprocess.check_output(["lean","--print-prefix"]).decode().strip())/"bin"/(
        "lean.exe" if os.name == "nt" else "lean")
    assert subprocess.check_output([lean,"--version"]).decode().split(",")[0] == source["compiler"].split(",")[0]
    assert "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in subprocess.check_output([lean,"--version"]).decode()
    libs = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for n, item in inputs.items():
            assert re.fullmatch(r"SuperZeta\.\w+", n)
            p = root/item["path"]
            assert p.resolve().is_relative_to(root) and p.stem == n.split(".")[-1]
            data = p.read_bytes().replace(b"\r\n", b"\n")
            assert sha(data) == item["sha256"], n
            dest = work/(n.replace(".","/")+".lean")
            dest.parent.mkdir(exist_ok=True, parents=True)
            dest.write_bytes(data)
        os.environ["LEAN_PATH"] = os.pathsep.join([tmp,*libs])
        graph = {n:item["imports"] for n,item in inputs.items()}
        for n in TopologicalSorter(graph).static_order():
            f = n.replace(".","/")
            r = subprocess.run([lean,"-j2","--tstack=65536","-DmaxHeartbeats=4000000",
                                "-o", f+".olean", f+".lean"],cwd=work,stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
            if r.returncode:
                print(r.stdout.decode(errors="replace"))
                r.check_returncode()
            assert b"sorryAx" not in r.stdout and b"uses 'sorry'" not in r.stdout
            print("SPECTRUM_INPUT",n,"warnings",r.stdout.count(b"warning:"),flush=True)
        if export is not None:
            import shutil
            shutil.copytree(work,export)
        replay(modules,export)
        print("SPECTRUM_REPLAY_PASS",len(inputs),"originals",len(modules),"new modules")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hoffman",action="store_true")
    parser.add_argument("--save-objects",type=Path,help="New directory for a subsequent fresh replay")
    args=parser.parse_args()
    check(args.hoffman,args.save_objects)
