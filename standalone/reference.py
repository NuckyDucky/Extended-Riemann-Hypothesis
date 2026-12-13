"""Optional independent target export using already-built pinned Mathlib packages."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from verify import HERE, TARGET_SHA, TYPE, checker, require

ROOT = HERE.parent
MODULE = "FormalTargets.ExtendedRiemannHypothesis"
SOURCE = Path("FormalTargets/ExtendedRiemannHypothesis.lean")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("packages", type=Path, help="Lake .lake/packages directory")
    ap.add_argument("output", type=Path, help="New statement.ndjson file")
    args = ap.parse_args()
    exe, env = checker()
    packages = args.packages.resolve()
    lean = exe.with_name("lean" + exe.suffix)
    exporter = exe.with_name("leanexport" + exe.suffix)
    pins = json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]
    paths = []
    # Restrict imports to Mathlib and its dependencies. No other project packages.
    for pkg in reversed(pins):
        if pkg["name"] in ("GRH", "Cli"):
            continue
        base = packages / pkg["name"]
        commit = subprocess.check_output(
            ["git", "-C", base, "rev-parse", "HEAD"], text=True).strip()
        require(commit == pkg["rev"], f"Wrong revision for {base}")
        lib = base / ".lake/build/lib/lean"
        require(lib.is_dir(), f"Missing compiled library {lib}")
        paths.append(str(lib))
    with tempfile.TemporaryDirectory(prefix="erh-reference-") as t:
        d = Path(t)
        (d / SOURCE).parent.mkdir()
        shutil.copyfile(ROOT / "verification/formal-target-integration" / SOURCE, d / SOURCE)
        env["LEAN_PATH"] = os.pathsep.join([t, *paths])
        subprocess.run([lean, "-j2", "--tstack=65536", "-o", SOURCE.with_suffix(".olean"),
                        SOURCE], cwd=d, env=env, check=True)
        with args.output.open("xb") as out:
            subprocess.run([exporter, MODULE, "--", TYPE], cwd=d, env=env,
                           stdout=out, check=True)
    digest = hashlib.sha256()
    with args.output.open("rb") as f:
        while chunk := f.read(1 << 20):
            digest.update(chunk)
    print("REFERENCE_SHA256", digest.hexdigest())
    require(digest.hexdigest() == TARGET_SHA, "Statement export differs from the pinned bytes")
    print("REFERENCE_PASS", TYPE)


if __name__ == "__main__":
    main()
