"""Run public prime-cylinder checks from any working directory, with assertions on."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def run(relative, *options, capture=False):
    script = HERE / relative
    print(f"Checking {relative} {' '.join(options)}", flush=True)
    return subprocess.run([sys.executable, "-B", script.name, *options],
                          cwd=script.parent, check=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def main():
    if not __debug__:
        raise RuntimeError("Run without -O or PYTHONOPTIMIZE")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true",
                        help="also regenerate the sign catalogue, Delta inputs and all supplements")
    args = parser.parse_args()
    run("BudgetTest.py")
    run("Seams.py")
    if args.full:
        got = json.loads(run("SignAtlas.py", capture=True))
        expected = json.loads((HERE / "SignAtlas.json").read_bytes())
        assert got == expected, "SignAtlas.json differs"
        print("Verified sign atlas", got["strings"], got["orbits"], got["polynomials"], flush=True)
        run("delta/Verify.py", "--replay")
        run("supplement/Replay.py")
    else:
        run("delta/Verify.py")
        print("Quick check only. Use --full to rebuild all numerical evidence.")
    print("Prime-cylinder checks passed.")


if __name__ == "__main__":
    main()
