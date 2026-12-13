"""Check the reading archive and independently prepare the finite-grid sources offline."""
import argparse
from collections import Counter
import csv
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

sys.dont_write_bytecode = True
from verify import HERE, require

REPO = HERE.parent
GRID = REPO / "verification/cylinder-channels/comparison/axis/collision/radix/phase/grid"
SOURCE_SHA = "67d4ee4b08b9b51177f3bb899cda75334ac63ff4c9b40f8186aeadcc75bfc62d"


def lf(path):
    return path.read_bytes().replace(b"\r\n", b"\n")


def check(stage):
    archive = HERE / "sources.zip"
    require(hashlib.sha256(archive.read_bytes()).hexdigest() == SOURCE_SHA, "Bad archive hash")
    report = json.loads((GRID / "evidence/report.json").read_bytes())
    require(not stage.exists(), "Choose an unused staging path")
    subprocess.run([sys.executable, "-B", "-X", "utf8", GRID / "verify_grid.py",
                    "--upstream", REPO / "vendor/openai-math/lean", "--prepare", stage],
                   cwd=REPO, check=True)
    files = {p.relative_to(stage / "src").as_posix() for p in (stage / "src").rglob("*.lean")}
    require(len(files) == 993, "Unexpected number of prepared files")
    counts = Counter()
    modules, grid, members = set(), set(), set()
    declarations = 0
    with zipfile.ZipFile(archive) as z:
        require(len(z.namelist()) == len(set(z.namelist())), "Duplicate archive member")
        index = lf(HERE / "modules.tsv")
        require(index == z.read("modules.tsv"), "Archive index mismatch")
        for row in csv.DictReader(io.StringIO(index.decode("utf-8")), delimiter="\t"):
            name = row["module"]
            require(name not in modules, "Duplicate module " + name)
            modules.add(name)
            path = row["path"]
            key = row["origin"]
            rel = name.replace(".", "/") + ".lean"
            member = "src/" + rel
            members.add(member)
            data = z.read(member)
            require(hashlib.sha256(data).hexdigest() == row["sha256_lf"], "Bad source " + name)
            if key == "repo":
                require(data == lf(REPO / path), "Repository mismatch " + name)
            elif key == "grid":
                require(path == rel and path in files, "Bad grid path " + name)
                require(data == lf(stage / "src" / path), "Grid mismatch " + name)
                grid.add(name)
            else:
                require(key == "library" and rel == path, "Unknown origin " + name)
            counts[key] += 1
            declarations += int(row["declarations"])
        require({x for x in z.namelist() if x.endswith(".lean")} == members, "Source list mismatch")
    require(grid == set(report["objects"]), "Grid inventory mismatch")
    require(sum(n.startswith("OAI.") for n in grid) == report["upstreamModules"] == 761,
            "OpenAI module count mismatch")
    require(counts == {"grid": 942, "repo": 1036, "library": 3513}, "Unexpected breakdown")
    require(len(modules) == report["modules"] == 5491, "Module count mismatch")
    require(declarations == report["declarations"] == 164731, "Declaration count mismatch")
    print("SOURCE_INVENTORY_PASS", len(modules), "modules,", declarations, "declarations")
    print("Source and record checks only. Run standalone/verify.py for kernel replay.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--prepare", type=Path, help="Keep the 993 staged sources in a fresh directory")
    args = ap.parse_args()
    if args.prepare:
        check(args.prepare.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="grid-") as tmp:
            check(Path(tmp) / "stage")
