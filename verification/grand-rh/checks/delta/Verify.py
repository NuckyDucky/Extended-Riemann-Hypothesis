"""Scoped publication checks. Default verifies saved evidence. --replay regenerates inputs."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
RUN = "coefficients audit paired ordered Transport Dip TowerTest NestedTest CompareShort EnergyTest ProbeTest".split()

def read(name, folder=ROOT):
    return json.loads((folder / (name + ".json")).read_bytes())

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def saved():
    a, t = read("audit"), read("Transport")
    assert a["primes"] == 82025 and a["prime_powers"] == 82267
    assert t["unramified"] == a["primes"]-1 == read("paired")["matched"]
    assert all(a["classes"][k] == v for k,v in t["byTrace"].items())
    assert t["B3_zero_mod23"] == 40934 and t["B4_zero_mod23"] == 82024
    assert read("ordered")["exact"] == a["primes"]
    for name in ("TowerTest", "NestedTest", "Dip"):
        d = read(name)
        assert d["coefficients"] == a["sha256"]
        for file, expected in d["hashes"].items():
            assert digest(ROOT / file) == expected, file
    h, v = read("Dip"), read("TowerTest")
    assert h["scaledLower"] < read("EnergyTest")["data"][-1]["scaled"]*h["scale"] < h["scaledUpper"] < h["scale"]
    b = v["interval"]
    assert 42810816*10**10 < b["lower"] <= b["upper"] < 42810833*10**10 and b["scale"] == 10**18
    assert max(x["absDifference"] for x in v["numerical"]) < 6e-16
    assert read("CompareShort")["maxDifference"] < 1.19e-12
    p = read("ProbeTest")
    assert digest(ROOT / "ProbeTest.py") == p["source"]
    for name, expected in p["input_hashes"].items():
        if name.endswith((".json",".py")):
            assert digest(ROOT / name) == expected
    assert p["input_hashes"]["primes.csv"] == read("EnergyTest")["inputSHA256"]
    assert p["input_hashes"]["tau-1048576.txt"] == a["sha256"]
    gaps = [r["cumulative"]["total"]-r["equal_full"]["total"]
            for block in p["blocks"] for r in block.get("budgets", [])]
    assert (len(gaps), sum(g<0 for g in gaps), sum(g==0 for g in gaps)) == (12,2,1)
    print("Saved evidence passed", flush=True)

def compare(a, b, key):
    if isinstance(a, dict):
        assert a.keys() == b.keys(), key
        for k in a:
            compare(a[k], b[k], key+"."+k)
    elif isinstance(a, list):
        for i,(x,y) in enumerate(zip(a,b,strict=True)):
            compare(x,y,f"{key}[{i}]")
    elif isinstance(a, float):
        assert math.isclose(a,b,rel_tol=1e-9,abs_tol=1e-10), (key,a,b)
    else:
        assert a == b, (key,a,b)

def replay():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name in RUN:
            shutil.copyfile(ROOT / (name+".py"), work / (name+".py"))
        for name in RUN:
            print("Running",name,flush=True)
            subprocess.run([sys.executable, "-B", name+".py"],cwd=work,check=True,stdout=subprocess.DEVNULL)
            if name == "coefficients":
                assert digest(work/"tau-1048576.txt") == read("audit")["sha256"]
                continue
            compare(read(name),read(name,work),name)
            if name == "EnergyTest":
                # ProbeTest pins the original receipt bytes including platform line endings.
                # The recomputed energy has already passed the comparison above.
                shutil.copyfile(ROOT/"EnergyTest.json",work/"EnergyTest.json")
    print("Replayed all ten receipts")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay",action="store_true")
    args = parser.parse_args()
    saved()
    if args.replay:
        replay()
