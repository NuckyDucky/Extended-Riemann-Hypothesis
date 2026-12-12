"""Compare PARI's independent eta-product line scan with the certified dyadic brackets."""

from fractions import Fraction
import json
from pathlib import Path
import subprocess


def main():
    gp = """default(realprecision, 56);
L = lfunetaquo([1,1;23,1]);
zs = lfunzeros(L, [34,39], 32);
for (j=1, #zs, print(zs[j]));
quit;
"""
    run = subprocess.run(["gp", "-fq"], input=gp, capture_output=True, text=True, check=True)
    if "***" in run.stderr or "***" in run.stdout:
        raise RuntimeError(run.stderr + run.stdout)
    roots = [Fraction(s.strip()) for s in run.stdout.splitlines() if s.strip()]
    receipt = json.loads(Path(__file__).with_name("census.json").read_text())
    fresh = json.loads(Path(__file__).with_name("flipped_census.json").read_text())
    brackets = [r for band in receipt["bands"]+fresh["bands"] for r in band["critical_line_root_brackets"]]
    if len(roots) != len(brackets):
        raise ArithmeticError("PARI line-scan count differs from the saved brackets")
    for root, bracket in zip(roots, brackets):
        a, b = bracket["numerators"]
        if not a < root * bracket["denominator"] < b:
            raise ArithmeticError("PARI candidate outside its certified bracket")
    print(f"PARI line candidates in certified brackets: {len(roots)}")


if __name__ == "__main__":
    main()
