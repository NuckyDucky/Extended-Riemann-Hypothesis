"""Signed horizontal cuts, shared-edge cancellation, and the exterior Euler argument."""

import argparse
from fractions import Fraction
import json
from pathlib import Path

from flint import acb, arb, ctx

from phase_turns import outward_interval
from wide_horizontal import CELLS, SCALE, edge_slopes


def exterior_phase(t):
    """Continuous gamma phase plus the canonical Euler phases for p=2,3,5, in units of pi."""
    w = acb(2, t)
    gamma = w.lgamma().imag + t*(arb(23).sqrt()/(2*arb.pi())).log()
    euler = arb(0)
    for p in (2, 3, 5):
        z = (-w*arb(p).log()).exp()
        denominator = 1+z+z*z if p in (2, 3) else 1-z*z
        if not denominator.real > 0:
            raise ArithmeticError("Cannot use the principal local Euler argument")
        euler -= denominator.arg()
    return (gamma+euler)/arb.pi()


def horizontal_difference(bottom, top):
    # The slopes use the same x on both edges. Reflection supplies the other half-edge.
    step = arb(3)/(2*CELLS*SCALE*arb.pi())
    lo = sum(bottom[0])-sum(top[1])
    hi = sum(bottom[1])-sum(top[0])
    paired = sum(max(u-v, 0) for u, v in zip(bottom[1], top[0]))
    signed = (step*lo).union(step*hi)
    return signed, step*paired


def count_from_ends(edges, phases, a, b, tail):
    horizontal, paired = horizontal_difference(edges[a], edges[b])
    reading = phases[b]-phases[a]+horizontal
    count_ball = reading + arb(0, tail)
    count = count_ball.unique_fmpz()
    if count is None or count < 0:
        raise ArithmeticError(f"Unresolved count between heights {a}/8 and {b}/8: {count_ball}")
    return {"heights_over_8": [a, b], "signed_horizontal_millionths": outward_interval(horizontal),
            "paired_positive_upper_millionths": outward_interval(paired)[1],
            "endpoint_reading_millionths": outward_interval(reading), "zeros": int(count)}


def planted_control():
    # The polynomial's four roots have Re=1/4,3/4 and Im=±34.5.
    # Its logarithmic derivative is the sum of the four simple reciprocals.
    xmid = arb(1)/2
    center = arb(69)/2
    roots = [acb(x,y) for x in (arb(1)/4, arb(3)/4) for y in (center, -center)]
    dx = arb(3)/(2*CELLS)
    horizontal = arb(0)
    for j in range(CELLS):
        x = arb(xmid+(arb(j)+arb(1)/2)*dx, dx/2)
        bottom, top = acb(x, center-arb(1)/16), acb(x, center+arb(1)/16)
        horizontal += dx/arb.pi()*sum((1/(bottom-r) - 1/(top-r)).imag for r in roots)
    vertical_bound = arb(12)/(35*arb.pi())
    if not horizontal > arb(3)/2 or not vertical_bound < arb(1)/2:
        raise ArithmeticError("Control did not distinguish the two directions")
    return {"width": "1/8", "vertical_upper_millionths": outward_interval(vertical_bound)[1],
            "signed_horizontal_millionths": outward_interval(horizontal), "planted_zeros": 2}


def omitted_prime_allowance():
    ctx.prec = 320
    # zeta(2) * (1-1/4)*(1-1/9)*(1-1/25) = 8*pi^2/75.
    tail = 4/arb.pi()*(8*arb.pi()**2/75).log()
    if not 0 < tail < arb(66)/1000:
        raise ArithmeticError("Cannot certify the exterior tail allowance")
    return tail


def endpoints_only(a, b):
    """Access only the two requested horizontal cuts, with no data from intermediate heights."""
    if a >= b or a < 8:
        raise ValueError("Expected increasing positive heights starting at one or higher")
    tail = omitted_prime_allowance()
    first_ceiling, last_ceiling = a//8+1, (b+7)//8
    requests = {}
    for cut, ceiling in ((a, first_ceiling), (b, last_ceiling)):
        requests.setdefault(ceiling, []).append(cut-8*(ceiling-1))
    edges = {}
    for ceiling, offsets in requests.items():
        for k, bounds in edge_slopes(ceiling, offsets=offsets).items():
            edges[8*(ceiling-1)+k] = bounds
    result = count_from_ends(edges, {k: exterior_phase(arb(k)/8) for k in edges}, a, b, tail)
    return {"evaluated_cuts_over_8": sorted(edges), "result": result}


def check():
    tail = omitted_prime_allowance()
    edges = {}
    for ceiling in range(35, 40):
        for k, bounds in edge_slopes(ceiling).items():
            cut = 8*(ceiling-1)+k
            if cut in edges:
                lower, upper = edges[cut]
                if any(max(l,v) > min(u,w) for l,u,v,w in zip(lower,upper,*bounds)):
                    raise ArithmeticError("Disjoint enclosures on a shared unit boundary")
            else:
                edges[cut] = bounds
    phases = {k: exterior_phase(arb(k)/8) for k in edges}
    first, last = min(edges), max(edges)
    bands = [count_from_ends(edges, phases, k, k+1, tail) for k in range(first, last)]
    whole = count_from_ends(edges, phases, first, last, tail)
    fresh = count_from_ends(edges, phases, 37*8, last, tail)
    if sum(b["zeros"] for b in bands) != whole["zeros"] or sum(b["zeros"] for b in bands[-16:]) != fresh["zeros"]:
        raise ArithmeticError("Endpoint count disagrees with the sum over the pieces")
    return {"real_parts": [-1,2], "exterior_primes": [2,3,5], "half_edge_cells": CELLS,
            "exterior_tail_millionths": outward_interval(tail), "bands": bands,
            "whole_from_ends": whole, "fresh_from_ends": fresh, "control": planted_control()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--endpoints", nargs=2, type=Fraction, metavar=("LOW", "HIGH"),
                        help="evaluate only these two heights, on the eighth grid")
    args = parser.parse_args()
    if args.endpoints:
        cuts = [8*h for h in args.endpoints]
        if any(k.denominator != 1 for k in cuts):
            parser.error("both endpoints must be multiples of 1/8")
        result = endpoints_only(*map(int, cuts))
        if args.check:
            saved = json.loads(Path(__file__).with_suffix(".json").read_text())
            a, b = map(int, cuts)
            if not 272 <= a < b <= 312:
                parser.error("the saved check covers heights 34 through 39")
            subtotal = sum(band["zeros"] for band in saved["bands"] if a <= band["heights_over_8"][0] < b)
            if result["result"]["zeros"] != subtotal or result["evaluated_cuts_over_8"] != [a,b]:
                raise SystemExit("Two-cut count differs from the sum over the saved subdivisions")
            if [a,b] == [272,312] and result["result"] != saved["whole_from_ends"]:
                raise SystemExit("Standalone full-band enclosures differ from the saved calculation")
    else:
        result = check()
        if args.check and result != json.loads(Path(__file__).with_suffix(".json").read_text()):
            raise SystemExit("Signed edge certificate differs from the saved result")
    print(json.dumps(result, indent=2))
