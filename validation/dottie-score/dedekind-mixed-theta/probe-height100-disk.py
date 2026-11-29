"""Compute interval witnesses for the discriminant -23 disk at height 100."""

import argparse
import json
import re
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from flint import acb, acb_poly, arb, ctx


def encode(z, denominator):
    coordinates = [(component * denominator).unique_fmpz() for component in (z.real, z.imag)]
    if any(component is None for component in coordinates):
        raise ArithmeticError("A proposed coefficient is off its declared grid")
    return [str(component) for component in coordinates]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--precision", type=int, default=512)
    parser.add_argument("--witness", type=Path)
    args = parser.parse_args()
    ctx.prec = args.precision
    radius = arb(63) / 256

    folder = Path(__file__).resolve().parent
    spec = spec_from_file_location("height29_replay", folder / "check-discriminant23-height29-weighted.py")
    replay = module_from_spec(spec)
    spec.loader.exec_module(replay)
    text = (folder / "Gauss24RefinedTable.lean").read_text(encoding="utf-8")
    table = [(int(x), int(w)) for x, w in re.findall(r"^  \((-?\d+), (\d+)\),?$", text, re.M)]
    if len(table) != 24 or "gauss24RefinedDenominator : ℤ := 10 ^ 80" not in text:
        raise ArithmeticError("The quadrature table does not match the Lean definitions")

    center = acb(arb(3) / 4, 100)
    panels, norms, order = 768, 200, 64
    halfwidth = arb(5) / (2 * panels)
    grid = 10**80
    scale = 2**384
    alpha = 2 * arb.pi() / arb(23).sqrt()
    forms = replay.coeffs(norms)
    coeffs = [[acb(0) for _ in range(order)] for _ in forms]
    for panel in range(panels):
        for node, weight in table:
            u = halfwidth * (2 * panel + 1 + arb(node) / grid)
            exp_u = u.exp()
            heat = (-alpha * exp_u).exp()
            amplitude = [halfwidth * arb(weight) * exp_u * form(heat) / (2 * grid)
                         for form in forms]
            plus, minus = ((center - 1) * u).exp(), (-center * u).exp()
            moment = arb(1)
            for k in range(order):
                phase_moment = moment * (plus + (-1)**k * minus)
                for values, value in zip(coeffs, amplitude):
                    values[k] += value * phase_moment
                moment = moment * u / (k + 1)

    saved = [[replay.rational_midpoint(z, scale) for z in values] for values in coeffs]
    analytic_error = arb(1) / 10**75
    pole = acb_poly([center * (1 - center), 1 - 2 * center, -1])
    pole_bound = replay.polynomial_bound(pole, radius, True)
    output = {"height": 100, "coefficientDenominator": str(scale), "readings": {}}
    for index, name in enumerate(("base", "character")):
        saved_poly = acb_poly(saved[index])
        rounding = replay.polynomial_bound([a - b for a, b in zip(coeffs[index], saved[index])],
                                           radius, True)
        error = analytic_error + rounding
        if index == 0:
            saved_poly = pole * saved_poly - arb(3) / 2
            error *= pole_bound
        degree = 48
        weight = replay.inverse_weight(saved_poly, degree)
        residual = replay.polynomial_bound(acb_poly(weight) * saved_poly + replay.I, radius, True)
        error_charge = replay.polynomial_bound(weight, radius, True) * error
        budget = (residual + error_charge).upper()
        print(f"{name} degree {degree}: residual {residual.str(12)}, "
              f"error charge {error_charge.upper().str(12)}, sum {budget.str(12)}", flush=True)
        if not budget < 1:
            raise ArithmeticError(f"A whole-disk reciprocal weight failed for {name}")
        output["readings"][name] = {
            "coefficients": [encode(z, scale) for z in saved[index]],
            "analyticError": "1e-75",
            "coefficientWeightedRoundingUpper": rounding.upper().str(16),
            "inverseWeightDegree": degree,
            "inverseWeight": [encode(z, 1) for z in weight],
            "weightedErrorUpper": budget.str(16),
        }
    if args.witness is not None:
        args.witness.write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
