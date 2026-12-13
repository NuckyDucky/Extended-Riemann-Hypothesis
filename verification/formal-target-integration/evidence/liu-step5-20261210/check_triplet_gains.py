"""Replay both signed-axis triplets on full late windows and bound sampled shell scores.

Usage: python check_triplet_gains.py SCAN.tsv ORIENTATIONS.tsv [--check]
The raw product is a multiplicative diagnostic. The tower score is additive.
"""
import argparse
from bisect import bisect_right
from hashlib import sha256
from heapq import merge
import json
from math import fsum, log, sqrt
from pathlib import Path

from check_late_cylinder import SCALE, WHOLE_WINDOWS, ceil_div, log_bounds, put_json, read_scan
from check_late_cycle_paint import orientation_table


HERE = Path(__file__).resolve().parent
ANCHOR_DIVISIONS = 16


def multiply(u, v):
    """Hamilton product of integer coordinates, leaving the scale to the caller."""
    a, b, c, d = u
    e, f, g, h = v
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def axis_word(triplet):
    return multiply(multiply(triplet[0], triplet[1]), triplet[2])


def rotor_tables():
    # Store twice each unit quaternion, in the order 1,h,...,h^5.
    powers = [(2, 0, 0, 0)]
    h = (1, 1, 1, -1)
    for _ in range(5):
        product = multiply(h, powers[-1])
        assert all(v % 2 == 0 for v in product)
        powers.append(tuple(v//2 for v in product))
    assert powers[3] == (-2, 0, 0, 0) and multiply(powers[-1], h) == (4, 0, 0, 0)
    targets = [tuple(2*v for v in p) for p in powers]
    left, right = {}, {}
    for mark, exponent in ((1, 1), (-1, 5), (0, 3)):
        left[mark] = [targets.index(multiply(powers[exponent], p)) for p in powers]
        right[mark] = [targets.index(multiply(p, powers[exponent])) for p in powers]
    axis = ((0, 1, 0, 0), (0, 0, 0, -1), (0, 0, 1, 0))
    for sign in (1, -1):
        triplet = [tuple(sign*v for v in a) for a in axis]
        for j, p in enumerate(powers):
            conjugate = (p[0], -p[1], -p[2], -p[3])
            rotated = []
            for k, a in enumerate(triplet):
                actual = multiply(multiply(p, a), conjugate)
                assert actual == tuple(4*v for v in triplet[(k+j) % 3])
                rotated.append(tuple(v//4 for v in actual))
            assert axis_word(rotated) == (-sign, 0, 0, 0)
            assert axis_word(rotated[::-1]) == (sign, 0, 0, 0)
    return left, right


def initial_state(field, directions, x, tables, descending):
    active = field.active(x)
    indices = reversed(active) if descending else active
    phase = lo = hi = 0
    for j in indices:
        phase = tables[directions[j]][phase]
        lo += field.lows[j]
        hi += field.highs[j]
    return phase, lo, hi


def reverse_events(primes, a, b):
    arrivals = range(bisect_right(primes, b)-1, bisect_right(primes, a)-1, -1)
    departures = range(bisect_right(primes, b//2)-1, bisect_right(primes, a//2)-1, -1)
    return merge(((primes[j], j, 1) for j in arrivals),
                 ((2*primes[j], j, -1) for j in departures), reverse=True)


def walk(field, directions, a, b, left, right):
    a_state = initial_state(field, directions, a, left, False)
    b_state = initial_state(field, directions, b, right, True)
    phase, lo, hi = a_state
    phases = bytearray()
    # Signs are certified by the separately computed outward log intervals.
    signs = [[0, 0, 0] for _ in range(6)]
    extremes = [None, None]

    def record(x):
        phases.append(phase)
        signs[phase][0 if hi < 0 else 2 if lo > 0 else 1] += 1
        if phase == 0:
            height = (lo+hi)/(2*SCALE*sqrt(x))
            point = (height, x, lo, hi)
            if extremes[0] is None or height < extremes[0][0]:
                extremes[0] = point
            if extremes[1] is None or height > extremes[1][0]:
                extremes[1] = point

    record(a)
    for x, j, sign in field.events(a, b+1):
        direction = directions[j]
        phase = left[direction if sign == 1 else -direction][phase]
        lo += sign*field.lows[j]
        hi += sign*field.highs[j]
        record(x)
    assert (phase, lo, hi) == b_state

    # Start independently at b, walking primes high-to-low. Then undo every
    # shell change in descending cutoff order and compare every visited phase.
    phase, lo, hi = b_state
    index = len(phases)-1
    for _, j, sign in reverse_events(field.primes, a, b):
        assert phase == phases[index]
        direction = directions[j]
        phase = right[-direction if sign == 1 else direction][phase]
        lo -= sign*field.lows[j]
        hi -= sign*field.highs[j]
        index -= 1
    assert index == 0 and (phase, lo, hi) == a_state and phases[0] == phase
    return {"shellStates": len(phases), "phaseSequenceSha256": sha256(phases).hexdigest(),
            "byExponentNegativeUnresolvedPositive": signs,
            "identityHeightExtrema": [
                {"x": x, "scoreScaled": [l, u], "heightApprox": round(height, 8)}
                for height, x, l, u in extremes]}


def unmatched_bounds(primes):
    """Sum of unmatched log primes about one reference per nonempty class."""
    if not primes:
        return 0, 0
    pivot = sum(primes)//len(primes)
    lower, upper = log_bounds(pivot)
    lower *= len(primes)
    upper *= len(primes)
    for p in primes:
        delta = (p-pivot)*SCALE
        lower += delta//p
        upper += ceil_div(delta, pivot)
    return lower, upper


def rank_bounds(turns, fixed, descending):
    if descending:
        turns = turns[::-1]
        fixed = fixed[::-1]
    count = min(len(turns)//2, len(fixed))
    lower = upper = 0
    for j in range(count):
        n = turns[2*j]*turns[2*j+1]
        d = fixed[j]**2
        delta = (n-d)*SCALE
        lower += delta//n
        upper += ceil_div(delta, d)
    tlo, thi = unmatched_bounds(turns[2*count:])
    flo, fhi = unmatched_bounds(fixed[count:])
    matched = [8*lower, 8*upper]
    unmatched = [8*(tlo-2*fhi), 8*(thi-2*flo)]
    return {"totalScaled": [matched[0]+unmatched[0], matched[1]+unmatched[1]],
            "matchedScaled": matched, "unmatchedScaled": unmatched,
            "firstTriple": [turns[0], turns[1], fixed[0]] if count else []}


def audit_anchor(field, directions, x, keep_details):
    active = field.active(x)
    turns, fixed = [], []
    plus = 0
    for j in active:
        mark = directions[j]
        (turns if mark else fixed).append(field.primes[j])
        plus += mark == 1
    phase_sum = 2*plus-len(turns)+3*len(fixed)
    front = rank_bounds(turns, fixed, False)
    back = rank_bounds(turns, fixed, True)
    forward, backward = front["totalScaled"], back["totalScaled"]
    interval = [max(forward[0], backward[0]), min(forward[1], backward[1])]
    reference = list(field.score(x))
    # Both methods rigorously enclose the mathematical score. The independently
    # computed direct interval is narrow enough to fit inside each in these data.
    assert interval[0] <= reference[0] <= reference[1] <= interval[1]
    row = {"x": x, "phase": phase_sum % 6, "scoreScaled": reference,
           "rankIntersectionScaled": interval, "forwardScaled": forward, "backwardScaled": backward}
    if keep_details:
        triples = min(len(turns)//2, len(fixed))
        row.update({"forwardParts": front, "backwardParts": back,
                    "marks": {"plus": plus, "minus": len(turns)-plus, "fixed": len(fixed)},
                    "triples": triples, "unmatchedTurns": len(turns)-2*triples,
                    "unmatchedFixed": len(fixed)-triples,
                    "rawProductLogNormApprox": round(
                        fsum(log(16*log(field.primes[j])) for j in active), 5)})
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan", type=Path)
    parser.add_argument("orientations", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    left, right = rotor_tables()
    _, field, metadata = read_scan(args.scan, whole=True)
    directions = orientation_table(args.orientations, field)
    assert len(directions) == 1_737_381 and field.primes[-1] == 254_803_921
    result = {"scale": SCALE, "classifiedThrough": metadata["classifiedThrough"],
              "eligibleRowsInInput": len(directions), "anchorDivisions": ANCHOR_DIVISIONS,
              "tripletsInPositiveTurnOrder": [["i", "-k", "j"], ["-i", "k", "-j"]],
              "axisProductsInDisplayedAndReverseOrder": [[-1, 1], [1, -1]],
              "windows": []}
    first, last = WHOLE_WINDOWS[0]**4, WHOLE_WINDOWS[-1]**5
    result["distinctShellStatesAcrossUnion"] = (
        1 + bisect_right(field.primes, last) - bisect_right(field.primes, first)
        + bisect_right(field.primes, last//2) - bisect_right(field.primes, first//2))
    for t in WHOLE_WINDOWS:
        a, b = t**4, t**5
        assert a//2 > 2**18
        row = walk(field, directions, a, b, left, right)
        row["t"] = t
        row["anchors"] = [audit_anchor(field, directions, a+(b-a)*k//ANCHOR_DIVISIONS,
                                       k in (0, ANCHOR_DIVISIONS))
                          for k in range(ANCHOR_DIVISIONS+1)]
        result["windows"].append(row)
        print("TRIPLET_WINDOW", t, row["shellStates"], row["anchors"][-1], flush=True)
    fixture = HERE/"triplet-gains.json"
    if args.check:
        assert json.loads(fixture.read_text()) == result
    else:
        put_json(fixture, result)
    print("TRIPLET_GAINS_OK")


if __name__ == "__main__":
    main()
