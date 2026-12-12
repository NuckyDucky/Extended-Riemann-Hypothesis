"""Test the square-bin dual quaternion endpoint against every distinct late shell.

python check_dual_triplet_gains.py SCAN.tsv ORIENTATIONS.tsv [--check]
"""
import argparse
from array import array
from functools import cache
from heapq import merge
import json
from math import isqrt
from pathlib import Path

from check_late_cylinder import (FINE, SCALE, WHOLE_WINDOWS, ceil_div, fine_reciprocal_sqrt_bounds,
                                 log_bounds, put_json, read_scan)
from check_late_cycle_paint import orientation_table
from check_triplet_gains import reverse_events


HERE = Path(__file__).resolve().parent
PIVOT_LOG = cache(log_bounds)
POWERS = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))  # 2*h^k, basis 1,V


class SquarePaint:
    def __init__(self, primes, directions):
        self.tangent = array("q")
        self.estimate = array("q")
        self.rounding = array("q")
        self.lower = array("q")
        self.upper = array("q")
        for p, direction in zip(primes, directions, strict=True):
            a = isqrt(p)**2
            difference = (p-a)*SCALE
            al, ah = PIVOT_LOG(a)
            tl, th = al + difference//a, ah + ceil_div(difference, a)
            ll = al + difference//p
            c = 8 if direction else -16
            self.tangent.append(tl)
            self.estimate.append(c*tl)
            self.rounding.append(abs(c)*(th-tl))
            lo, hi = sorted((c*ll, c*th))
            self.lower.append(lo)
            self.upper.append(hi)


def move(state, direction, tangent, sign):
    # Enter with u + eps*16*T*u^2, leave with u^-1 - eps*16*T.
    # The raw dual part of the stored product is expressed in 1,V (V^2=-3).
    phase, real, axial = state
    k = direction if direction else 3
    a, b = POWERS[(sign*k) % 6]
    c, d = POWERS[(phase+(sign+1)*k) % 6]
    scalar, transverse = a*real-3*b*axial, a*axial+b*real
    assert scalar % 2 == transverse % 2 == 0
    t = sign*8*tangent
    return (phase+sign*k) % 6, scalar//2+t*c, transverse//2+t*d


def dual_product(paint, directions, active):
    state = (0, 0, 0)
    for j in active:
        state = move(state, directions[j], paint.tangent[j], 1)
    return state


def read_product(state):
    phase, real, axial = state
    a, b = POWERS[-phase % 6]
    scalar, transverse = a*real-3*b*axial, a*axial+b*real
    assert scalar % 2 == transverse % 2 == 0
    return phase, scalar//2, transverse//2


def enclosure(values, scale):
    return [values[0]//scale, ceil_div(values[1], scale)]


def check_shells(field, directions, paint):
    windows = [(t, t**4, t**5) for t in WHOLE_WINDOWS]
    first, last = windows[0][1], windows[-1][2]
    cuts = sorted({x for _, a, b in windows for x in (a, b)})
    reference_areas = json.loads((HERE/"late-cylinder-areas.json").read_text())["wholeWindows"]
    rotor_rows = json.loads((HERE/"triplet-gains.json").read_text())["windows"][-1]
    samples = {b for _, _, b in windows} | {s["x"] for s in rotor_rows["identityHeightExtrema"]}
    active = field.active(first)
    arrays = (paint.estimate, paint.rounding, paint.lower, paint.upper, field.lows, field.highs)
    estimate, rounding, lo, hi, ref_lo, ref_hi = (sum(v[active.start:active.stop]) for v in arrays)
    raw_product = dual_product(paint, directions, active)
    axial = sum(8*directions[j]*paint.tangent[j] for j in active)
    phases, scalars, transverse = bytearray(), array("q"), array("q")
    cells = 0
    worst = [0, first]
    widest = [0, first]
    negative_from = None
    negative_count = 0
    negative_max = 0
    previous = first
    old_l, old_h = fine_reciprocal_sqrt_bounds(first)
    area_l = area_h = 0
    prefixes, suffixes = {}, {}

    def check_state(x):
        nonlocal cells, worst, widest, negative_from, negative_count, negative_max
        phase, product_real, product_axial = read_product(raw_product)
        assert (product_real, product_axial) == (estimate, axial)
        phases.append(phase)
        scalars.append(product_real)
        transverse.append(product_axial)
        assert lo <= ref_lo <= ref_hi <= hi
        err = max(abs(ref_lo-estimate), abs(ref_hi-estimate))
        assert err <= 64*SCALE + rounding
        cells += 1
        if err > worst[0]:
            worst = [err, x]
        if hi-lo > widest[0]:
            widest = [hi-lo, x]
        # This test uses only the dual tangent, its directed rounding error
        # and the uniform 64 bound. It never queries the reference score.
        universal_upper = estimate + rounding + 64*SCALE
        if universal_upper < 0:
            if negative_from is None:
                negative_from, negative_count, negative_max = x, 0, universal_upper
            negative_count += 1
            negative_max = max(negative_max, universal_upper)
        else:
            negative_from = None

    check_state(first)
    markers = ((x, -1, 0) for x in cuts)
    for x, j, sign in merge(field.events(first, last+1), markers):
        new_l, new_h = fine_reciprocal_sqrt_bounds(x)
        if x > previous:
            area_l += 2*max(lo, 0)*max(0, old_l-new_h)//SCALE
            area_h += ceil_div(2*max(hi, 0)*(old_h-new_l), SCALE)
        previous, old_l, old_h = x, new_l, new_h
        if sign:
            raw_product = move(raw_product, directions[j], paint.tangent[j], sign)
            axial += sign*8*directions[j]*paint.tangent[j]
            estimate += sign*paint.estimate[j]
            rounding += sign*paint.rounding[j]
            lo += sign*paint.lower[j]
            hi += sign*paint.upper[j]
            ref_lo += sign*field.lows[j]
            ref_hi += sign*field.highs[j]
            check_state(x)
        else:
            # All eight power endpoints are composites and are not twice a prime.
            prefixes[x] = (area_l, area_h)
            if negative_from is not None:
                suffixes[x] = {"from": negative_from, "to": x, "shellStates": negative_count,
                               "uniformUpperScoreScaled": negative_max,
                               "testedWidthDenominatorsFitting": [
                                   q for q in (256, 512, 1024) if x**q >= negative_from**(q+1)]}

    # Rebuild the final product from the high end, then undo shell changes.
    # Compare both surviving dual coordinates and the rotor at every state.
    raw_product = dual_product(paint, directions, reversed(field.active(last)))
    index = cells-1
    for _, j, sign in reverse_events(field.primes, first, last):
        assert read_product(raw_product) == (phases[index], scalars[index], transverse[index])
        raw_product = move(raw_product, directions[j], paint.tangent[j], -sign)
        index -= 1
    assert index == 0 and read_product(raw_product) == (phases[0], scalars[0], transverse[0])

    result = {"distinctStates": cells, "dualStatesComparedInBothDirections": cells,
              "maxDirectErrorUpperScaledAndCutoff": worst,
              "maxScoreIntervalWidthScaledAndCutoff": widest, "windows": [], "dualProducts": []}
    assert cells == 2_629_194
    for (t, a, b), original in zip(windows, reference_areas, strict=True):
        assert (original["cutoffStart"], original["cutoffEnd"]) == (a, b)
        area = enclosure([v-u for u, v in zip(prefixes[a], prefixes[b])], FINE//SCALE)
        ref = original["positiveAreaScaled"]
        assert area[0] <= ref[0] <= ref[1] <= area[1]
        result["windows"].append({"t": t, "start": a, "end": b, "dualPositiveAreaScaled": area,
                                  "originalPositiveAreaScaled": ref,
                                  "negativeSuffixFromUniformBound": suffixes.get(b)})
    for x in sorted(samples):
        active = field.active(x)
        raw = dual_product(paint, directions, active)
        assert raw == dual_product(paint, directions, reversed(active))
        forward = read_product(raw)
        assert forward[1] == sum(paint.estimate[active.start:active.stop])
        assert forward[2] == sum(8*directions[j]*paint.tangent[j] for j in active)
        result["dualProducts"].append({"x": x, "primalExponent": forward[0],
                                       "realScaled": forward[1], "axialScaled": forward[2],
                                       "originalScoreScaled": list(field.score(x))})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan", type=Path)
    parser.add_argument("orientations", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    _, field, metadata = read_scan(args.scan, whole=True)
    directions = orientation_table(args.orientations, field)
    paint = SquarePaint(field.primes, directions)
    result = {"scale": SCALE, "classifiedThrough": metadata["classifiedThrough"],
              "rawUniformErrorBound": 64, "testedRelativeLogWidthDenominators": [256, 512, 1024],
              **check_shells(field, directions, paint)}
    fixture = HERE/"dual-triplet-gains.json"
    if args.check:
        assert result == json.loads(fixture.read_text())
    else:
        put_json(fixture, result)
    print("DUAL_TRIPLET_GAINS_OK", result["distinctStates"], result["windows"][-1])


if __name__ == "__main__":
    main()
