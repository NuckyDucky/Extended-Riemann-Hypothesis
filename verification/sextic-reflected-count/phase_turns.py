"""Enclose forward phase travel of the class fold around a positive-height rectangle."""

import argparse
import json
from pathlib import Path
import sys

from flint import acb, acb_poly, arb

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "painted-disk-203"))
from count32 import model_on_slab
from field_check_sextic_203 import complex_error


def outward_interval(value, digits=6):
    scale = 10**digits
    lo = int((value.lower() * scale).floor().unique_fmpz())
    hi = int((value.upper() * scale).ceil().unique_fmpz())
    return [lo, hi]


def add_travel(totals, speed):
    forward, backward = totals
    return forward + speed.max(arb(0)), backward + (-speed).max(arb(0))


def angular_travel(polynomial, derivative, error, lower_offset, upper_offset, cells):
    """Integrate rigorous interval ranges for max(angular velocity,0) on directed edges."""
    angles = {"original": (arb(0), arb(0)), "quarter_turn": (arb(0), arb(0))}
    vertical = (arb(0), arb(0))
    horizontal = []
    bottom_ceilings, top_floors = [], []
    scale = 2**24
    corners = [acb(x, y) for x, y in [
        (-arb(1)/2, lower_offset), (arb(1)/2, lower_offset),
        (arb(1)/2, upper_offset), (-arb(1)/2, upper_offset), (-arb(1)/2, lower_offset),
    ]]
    # For every point on this contour, its radius-1/32 disk fits in |z|<=3/4.
    # Cauchy's formula bounds the derivative error everywhere on the contour.
    value_error = complex_error(error)
    derivative_error = complex_error(32 * error)
    h = acb(0, arb.pi()/2)
    for edge, (start, end) in enumerate(zip(corners, corners[1:])):
        step = (end - start) / cells
        for j in range(cells):
            mid = start + (arb(j) + arb(1)/2) * step
            z = acb(arb(mid.real, abs(step.real)/2), arb(mid.imag, abs(step.imag)/2))
            value = polynomial(z) + value_error
            if value.contains(0):
                raise ArithmeticError(f"Cannot certify nonvanishing on edge {start} to {end}, cell {j}")
            slope = (derivative(z) + derivative_error) / value
            if not slope.is_finite():
                raise ArithmeticError("Unbounded logarithmic derivative")
            # An exponential paint exp(-h*z) has no zeros and subtracts h from F'/F.
            speed = (step * slope).imag
            angles["original"] = add_travel(angles["original"], speed)
            angles["quarter_turn"] = add_travel(angles["quarter_turn"], (step * (slope - h)).imag)
            if edge in (1, 3):
                vertical = add_travel(vertical, speed)
            else:
                horizontal.append((speed, step.real))
                # Both horizontal edges have length one. On the top edge
                # the orientation is reversed, so its speed upper bound
                # gives a lower bound for the left-to-right phase slope.
                ceiling = int((speed.upper() * (scale*cells)).ceil().unique_fmpz())
                if edge == 0:
                    bottom_ceilings.append(ceiling)
                else:
                    top_floors.append(-ceiling)
    # This minimizes the rounded upper bound for positive horizontal travel.
    # Vertical travel is invariant under exp(-i*beta*z).
    endpoints = sorted(bottom_ceilings + top_floors)
    numerator = (endpoints[cells-1] + endpoints[cells]) // 2
    for bottom, top in zip(sorted(bottom_ceilings), sorted(top_floors, reverse=True)):
        if not min(bottom, top) <= numerator <= max(bottom, top):
            raise ArithmeticError("Median failed the horizontal_paint_minimum hypothesis")
    beta = arb(numerator) / scale
    angles["median"] = vertical
    for speed, width in horizontal:
        angles["median"] = add_travel(angles["median"], speed - width * beta)
    result = {"median_radians_per_unit": [numerator, scale]}
    for index, direction in enumerate(("forward", "backward")):
        result[f"{direction}_turns_in_millionths"] = {
            name: outward_interval(pair[index] / (2 * arb.pi())) for name, pair in angles.items()}
    return result


def check(top, cells):
    coefficients, error, _ = model_on_slab(top)
    p = acb_poly(coefficients)
    derivative = p.derivative()
    half = arb(1)/2
    band = {"height": [top - 1, top], **angular_travel(p, derivative, error, -half, half, cells)}
    turns = band["forward_turns_in_millionths"]
    if min(turns[name][1] for name in ("original", "quarter_turn")) >= 2_000_000:
        # A common midpoint, chosen without a line scan or a root location.
        band["lower_half"] = angular_travel(p, derivative, error, -half, arb(0), cells)
        band["upper_half"] = angular_travel(p, derivative, error, arb(0), half, cells)
    leaves = (band["lower_half"], band["upper_half"]) if "lower_half" in band else (band,)
    band["off_line_pair_excluded"] = all(
        min(v[1] for v in leaf["forward_turns_in_millionths"].values()) < 2_000_000 for leaf in leaves)
    return band


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ceiling", type=int, action="append")
    parser.add_argument("--cells", type=int, default=1024, help="subintervals per edge")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.cells < 1:
        parser.error("--cells must be positive")
    ceilings = args.ceiling or [33, 34, 35, 36, 37]
    result = {"cells_per_edge": args.cells, "bands": [check(t, args.cells) for t in ceilings]}
    # Insert an exact off-line quartet at Re=1/4,3/4, Im=±34.5. In coordinates
    # about 1/2+34.5i, the top pair is at ±1/4 and the bottom pair at -69i±1/4.
    z = acb_poly([0, 1])
    control = (z**2-arb(1)/16) * ((z+acb(0, 69))**2-arb(1)/16)
    derivative = control.derivative()
    if control(acb(1)/4) != 0 or control(-acb(1)/4) != 0:
        raise ArithmeticError("Unexpected control polynomial")
    # The original midpoint cut would pass through both planted zeros. An
    # offset cut at height 34.375 has a nonvanishing boundary and keeps both above it.
    fake = {}
    for label, bottom in (("whole_band", -arb(1)/2), ("above_34_375", -arb(1)/8)):
        fake[label] = angular_travel(control, derivative, arb(0), bottom, arb(1)/2, args.cells)
        if min(bounds[1] for bounds in fake[label]["forward_turns_in_millionths"].values()) < 2_000_000:
            raise ArithmeticError("Accepted the off-line control")
    result["off_line_quartet_control"] = fake
    if args.check and result != json.loads((HERE / "phase_turns.json").read_text()):
        raise SystemExit("Phase certificates differ from the stored results")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
