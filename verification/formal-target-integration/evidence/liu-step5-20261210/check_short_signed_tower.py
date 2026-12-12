"""Enclose the largest short signed integral of the restricted tower on the 48-window.

The short length is 1/2 in log coordinates. The upper bound covers every real
pair of endpoints. The lower bound uses one integer pair found by an event scan.
All bounds use outward-rounded integer arithmetic.
"""

import argparse
from bisect import bisect_left
from heapq import merge
import json
from pathlib import Path

from check_late_cylinder import (
    FINE, HERE, SCALE, ceil_div, fine_log_bounds, fine_reciprocal_sqrt_bounds,
    put_json, read_scan,
)


def enclose_short_integrals(field):
    start, stop = 48**4, 48**5
    witness_start, witness_stop = 108_896_642, 179_540_209
    step = 2048
    grid = [*range(start, stop, step), stop]
    assert start <= witness_start < witness_stop <= stop

    # This rational ratio covers exp(1/2). The witness itself has log length at most 1/2.
    numerator, denominator = 164_873, 100_000
    assert 2 * (fine_log_bounds(numerator)[0] - fine_log_bounds(denominator)[1]) > FINE
    assert 2 * (fine_log_bounds(witness_stop)[1] - fine_log_bounds(witness_start)[0]) <= FINE

    score_lo, score_hi = field.score(start)
    left = start
    left_lo, left_hi = fine_reciprocal_sqrt_bounds(left)
    total_lo = total_hi = witness_lo = 0
    prefix_hi = [0]
    crossed_cells = 0
    witness_min = None
    # Markers use the third component 0. -1 denotes a grid stop and -2 a witness endpoint.
    markers = merge(((x, -1, 0) for x in grid[1:]),
                    ((x, -2, 0) for x in (witness_start, witness_stop)))
    for right, index, sign in merge(field.events(start, stop), markers):
        if right > left:
            right_lo, right_hi = fine_reciprocal_sqrt_bounds(right)
            weight_lo = 2 * max(0, left_lo - right_hi)
            weight_hi = 2 * (left_hi - right_lo)
            total_lo += max(0, score_lo) * weight_lo // SCALE
            total_hi += ceil_div(max(0, score_hi) * weight_hi, SCALE)
            if witness_start <= left < witness_stop:
                assert right <= witness_stop
                witness_min = score_lo if witness_min is None else min(witness_min, score_lo)
                weight = weight_lo if score_lo >= 0 else weight_hi
                witness_lo += score_lo * weight // SCALE
            left, left_lo, left_hi = right, right_lo, right_hi
        if sign:
            # Remove the same two endpoints at departure that were added at entry.
            score_lo += sign * field.lows[index]
            score_hi += sign * field.highs[index]
            crossed_cells += 1
        elif index == -1:
            prefix_hi.append(total_hi)
    assert len(prefix_hi) == len(grid) and left == stop
    assert witness_min is not None

    # If a starts in grid bin i and log(b/a) <= 1/2, [a,b] is contained in
    # [grid[i],grid[j]]. The sum of the individual upper positive cell masses
    # in that cover is prefix_hi[j] - prefix_hi[i].
    upper = 0
    for i, bin_end in enumerate(grid[1:]):
        last = min(stop, ceil_div(numerator * bin_end, denominator))
        j = bisect_left(grid, last)
        upper = max(upper, prefix_hi[j] - prefix_hi[i])

    assert 0 < witness_lo <= upper <= total_hi
    assert upper**2 < 48 * FINE**2 < total_lo**2  # exp((log start)/8) = sqrt(48)
    return {
        "areaScale": FINE,
        "rawScoreScale": SCALE,
        "window": [start, stop],
        "logLengthLimit": "1/2",
        "gridStepInCutoff": step,
        "eventCells": crossed_cells + 1,
        "rationalUpperCutoffRatio": [numerator, denominator],
        "witnessCutoffs": [witness_start, witness_stop],
        "witnessMinRawScoreLowerScaled": witness_min,
        "maxShortSignedIntegralScaled": [witness_lo, upper],
        "wholePositiveAreaScaled": [total_lo, total_hi],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    _, field, _ = read_scan(args.scan, whole=True)
    result = enclose_short_integrals(field)
    fixture = HERE / "short-signed-tower.json"
    if args.check:
        assert result == json.loads(fixture.read_text(encoding="utf-8"))
    else:
        put_json(fixture, result)
    print("SHORT_SIGNED_TOWER_OK", result["maxShortSignedIntegralScaled"])


if __name__ == "__main__":
    main()
