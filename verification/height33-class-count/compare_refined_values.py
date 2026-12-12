"""Check the two unresolved line values at height 34 with the refined quadrature."""

import argparse
import json
from pathlib import Path
import re
import sys

from flint import acb, arb, arb_poly, ctx

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "painted-disk-203"))
from field_check_sextic_203 import GammaSum, forms, theta_tail


def compare(repo):
    ctx.prec = 320
    table = repo / "validation/dottie-score/dedekind-mixed-theta/Gauss24RefinedTable.lean"
    section = table.read_text(encoding="utf-8").split("def gauss24RefinedTable", 1)[1].split("]", 1)[0]
    nodes = [(arb(int(x)) / 10**80, arb(int(y)) / 10**80)
             for x, y in re.findall(r"\((-?\d+), (\d+)\)", section)]
    if len(nodes) != 24:
        raise ValueError("Expected 24 refined rational nodes and weights")
    alpha = 2 * arb.pi() / arb(23).sqrt()
    coefficients = forms()
    polynomial = arb_poly(coefficients[1][:129])
    readings = [arb(0), arb(0)]
    heights = [arb(67)/2, arb(34)]
    half_panel = arb(5)/256
    for j in range(128):
        for node, weight in nodes:
            u = (2*j + 1 + node) * half_panel
            heat = (-alpha * u.exp()).exp()
            # Twice the signed class quadrature gives the zero count's fold.
            amplitude = 2 * half_panel * weight * (u/2).exp() * polynomial(heat)
            for i, height in enumerate(heights):
                readings[i] += amplitude * (height*u).cos()

    gamma = GammaSum(alpha, coefficients, theta_tail(alpha))
    output = []
    for label, height, estimate in zip(("67/2", "34"), heights, readings):
        actual = estimate + arb(0, arb(2) / 10**48)
        independent = (2 * gamma.factors(acb(arb(1)/2, height))[1]).real
        if not actual.overlaps(independent) or not actual > 0:
            raise ArithmeticError(f"Unconfirmed value at {label}")
        scaled = actual * 10**30
        output.append({"height": label, "fold_real_lower_in_1e-30": int(scaled.lower().floor().unique_fmpz()),
                       "fold_real_upper_in_1e-30": int(scaled.upper().ceil().unique_fmpz())})
    return {"real_part": "1/2", "analytic_value_allowance": "2/10^48", "values": output}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = compare(HERE.parents[1])
    if args.check and result != json.loads((HERE / "refined_values_34.json").read_text()):
        raise SystemExit("Height-34 sign calculation differs from stored enclosure")
    print(json.dumps(result, indent=2))
