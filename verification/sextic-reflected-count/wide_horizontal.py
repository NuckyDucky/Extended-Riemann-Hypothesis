"""Enclose the horizontal turns on eight height bands with exterior vertical sides."""

import argparse
import json
from pathlib import Path

from flint import acb, acb_poly, arb

from phase_turns import complex_error, model_on_slab, outward_interval


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    coefficients, error, _ = model_on_slab(35, wide=True)
    p = acb_poly(coefficients)
    deriv = p.derivative()
    value_error, slope_error = complex_error(error), complex_error(32*error)
    cells, scale = 512, 2**24
    # Reflection gives identical slopes at x and 1-x. One half-edge runs from 1/2 to 2.
    dx = arb(3)/(2*cells)
    edges = []
    for k in range(9):
        y = arb(k-4)/8
        floors, ceilings = [], []
        for j in range(cells):
            z = acb(arb((arb(j)+arb(1)/2)*dx, dx/2), y)
            value = p(z) + value_error
            if value.contains(0):
                raise ArithmeticError(f"Unresolved horizontal edge {k}, cell {j}")
            speed = ((deriv(z) + slope_error) / value).imag
            if not speed.is_finite():
                raise ArithmeticError("Unbounded phase slope")
            floors.append(int((scale*speed.lower()).floor().unique_fmpz()))
            ceilings.append(int((scale*speed.upper()).ceil().unique_fmpz()))
        edges.append((floors, ceilings))
    bands = []
    for k in range(8):
        bottom, top = edges[k][1], edges[k+1][0]
        ordered = sorted(bottom + top)
        m = (ordered[cells-1]+ordered[cells])//2
        if any(not min(u,v) <= m <= max(u,v)
               for u,v in zip(sorted(bottom), sorted(top, reverse=True))):
            raise ArithmeticError("Median bracketing failed")
        cost = sum(max(u-m, 0) for u in bottom) + sum(max(m-v, 0) for v in top)
        horizontal = 2*dx*cost/(2*arb.pi()*scale)
        b = arb(34)+arb(k+1)/8
        vertical = ((b+2).log()+7)/(8*arb.pi())
        if not vertical < arb(1)/2:
            raise ArithmeticError("Width exceeds the half-turn allowance")
        bands.append({"height_numerators_over_8": [272+k, 273+k],
                      "median_over_2pow24": m,
                      "horizontal_upper_millionths": outward_interval(horizontal)[1],
                      "vertical_upper_millionths": outward_interval(vertical)[1],
                      "total_upper_millionths": outward_interval(horizontal+vertical)[1],
                      "excludes_reflected_pair": bool(horizontal+vertical < 2)})
    result = {"real_parts": [-1,2], "half_edge_cells": cells, "bands": bands}
    if args.check and result != json.loads(Path(__file__).with_name("wide_horizontal.json").read_text()):
        raise SystemExit("Wide rectangle certificate differs from the saved result")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
