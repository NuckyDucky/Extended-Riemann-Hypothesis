"""Certify forward and backward score envelopes on the existing late field windows.

Generate scan.tsv using the instructions in check_late_cylinder.py, then run
python check_late_envelopes.py scan.tsv --check.
"""
import argparse
import json
from dataclasses import dataclass
from pathlib import Path

from check_late_cylinder import FINE, SCALE, ceil_div, fine_reciprocal_sqrt_bounds, log_bounds, put_json, read_scan

HERE = Path(__file__).resolve().parent
WINDOWS = (36, 40, 48)
BLOCK_SIZES = (32, 64)
AREA_KEYS = ("actual", "forwardOnly", "backwardOnly", "twoSided")


@dataclass(frozen=True)
class Jump:
    cutoff: int
    sign: int
    weight_lo: int
    weight_hi: int

    @property
    def positive(self):
        if self.sign == 1 and self.weight_lo > 0:
            return self.weight_lo, self.weight_hi
        if self.sign == -1 and self.weight_hi < 0:
            return -self.weight_hi, -self.weight_lo
        return 0, 0

    @property
    def negative_magnitude(self):
        if self.sign == 1 and self.weight_hi < 0:
            return -self.weight_hi, -self.weight_lo
        if self.sign == -1 and self.weight_lo > 0:
            return self.weight_lo, self.weight_hi
        return 0, 0


def block_cells(start, score, jumps):
    """Yield each cell's exact-containment intervals for score and envelopes."""
    lo, hi = score
    backward_extra_lo = backward_extra_hi = 0
    for jump in jumps:
        lo += jump.sign*jump.weight_lo
        hi += jump.sign*jump.weight_hi
        abs_lo, abs_hi = jump.negative_magnitude
        backward_extra_lo += abs_lo
        backward_extra_hi += abs_hi
    forward_lo, forward_hi = score
    backward_lo = lo+backward_extra_lo
    backward_hi = hi+backward_extra_hi

    actual_lo, actual_hi = score
    x = start
    for jump in jumps:
        # Negative jumps at the right anchor still contribute to the backward
        # budget on the preceding cell. They leave only after that cell.
        assert x < jump.cutoff
        yield x, jump.cutoff, (
            (actual_lo, actual_hi),
            (forward_lo, forward_hi),
            (backward_lo, backward_hi),
            (min(forward_lo, backward_lo), min(forward_hi, backward_hi)),
        )
        actual_lo += jump.sign*jump.weight_lo
        actual_hi += jump.sign*jump.weight_hi
        p_lo, p_hi = jump.positive
        n_lo, n_hi = jump.negative_magnitude
        forward_lo += p_lo
        forward_hi += p_hi
        backward_lo -= n_lo
        backward_hi -= n_hi
        x = jump.cutoff
    assert (actual_lo, actual_hi) == (backward_lo, backward_hi) == (lo, hi)


def blocks(field, start, stop, size):
    jumps = []
    for x, index, sign in field.events(start, stop+1):
        w_lo, w_hi = field.lows[index], field.highs[index]
        assert w_lo > 0 or w_hi < 0
        jumps.append(Jump(x, sign, w_lo, w_hi))
        if len(jumps) == size or x == stop:
            yield jumps
            jumps = []
        start = x
    if start < stop:
        jumps.append(Jump(stop, 0, 0, 0))
        yield jumps


def check_partition(t, size, field, historical):
    start, stop = t**4, t**5
    score = field.score(start)
    left_sqrt = fine_reciprocal_sqrt_bounds(start)
    start_sqrt_hi = left_sqrt[1]
    total_lo = [0]*len(AREA_KEYS)
    total_hi = [0]*len(AREA_KEYS)
    cells = block_count = 0
    anchor_samples = []
    for jumps in blocks(field, start, stop, size):
        block_count += 1
        end = jumps[-1].cutoff
        if block_count <= 2 or end == stop:
            anchor_samples.append({"cutoff": start, "scoreScaled": score})
            assert score == field.score(start)
        for left, right, values in block_cells(start, score, jumps):
            sqrt_right = fine_reciprocal_sqrt_bounds(right)
            weight_lo = 2*max(0, left_sqrt[0]-sqrt_right[1])
            weight_hi = 2*(left_sqrt[1]-sqrt_right[0])
            actual, _, _, minimum = values
            assert actual[0] <= minimum[1]
            for k, (lo, hi) in enumerate(values):
                assert lo <= hi
                total_lo[k] += max(0, lo)*weight_lo//SCALE
                total_hi[k] += ceil_div(max(0, hi)*weight_hi, SCALE)
            left_sqrt = sqrt_right
            cells += 1
        score = (score[0]+sum(j.sign*j.weight_lo for j in jumps),
                 score[1]+sum(j.sign*j.weight_hi for j in jumps))
        start = end
    assert start == stop and score == field.score(stop)
    anchor_samples.append({"cutoff": stop, "scoreScaled": score})
    divisor = FINE//SCALE
    areas = {name: [lo//divisor, ceil_div(hi, divisor)]
             for name, lo, hi in zip(AREA_KEYS, total_lo, total_hi)}
    assert cells == historical["constantScoreIntervals"]
    assert areas["actual"] == historical["positiveAreaScaled"]
    assert areas["twoSided"][1] <= min(areas["forwardOnly"][1], areas["backwardOnly"][1])
    assert areas["actual"][0] <= areas["twoSided"][1]
    # E(x)-S(x)=min(loss before x,gain after x) <= 8*k*log(stop).
    # Taking positive parts is 1-Lipschitz, so integrate this constant excess.
    overhead_hi = ceil_div(16*size*log_bounds(stop)[1]*(start_sqrt_hi-left_sqrt[0]), FINE)
    assert areas["twoSided"][1]-areas["actual"][0] <= overhead_hi
    verdicts = {name: "below" if hi <= t*SCALE else "above" if lo > t*SCALE else "unresolved"
                for name, (lo, hi) in areas.items()}
    return {"eventsPerFullBlock": size, "blockCount": block_count, "cells": cells,
            "areasScaled": areas, "verdicts": verdicts, "anchorSamples": anchor_samples,
            "generalTwoSidedOverheadUpperScaled": overhead_hi}


def verify_endpoint_convention():
    # Expiring the last positive term makes a negative jump at the right endpoint,
    # score but belongs to the reverse budget throughout the preceding block.
    score = (1, 1)
    jumps = [Jump(12, 1, 3, 3), Jump(14, 1, -4, -4),
             Jump(15, -1, -2, -2), Jump(16, -1, 2, 2)]
    cases = list(block_cells(10, score, jumps))
    assert [[lo for lo, _ in bounds] for _, _, bounds in cases] == [
        [1, 1, 6, 1], [4, 4, 6, 4], [0, 4, 2, 2], [2, 6, 2, 2],
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    verify_endpoint_convention()
    _, field, scan = read_scan(args.scan, whole=True)
    previous = json.loads((HERE / "late-cylinder-areas.json").read_text(encoding="utf-8"))
    assert scan == previous["proofInputs"]
    historical = {row["t"]: row for row in previous["wholeWindows"]}
    windows = []
    for t in WINDOWS:
        partitions = []
        for size in BLOCK_SIZES:
            row = check_partition(t, size, field, historical[t])
            partitions.append(row)
            print(t, size, row["areasScaled"], row["verdicts"], flush=True)
        windows.append({"t": t, "cutoffStart": t**4, "cutoffEnd": t**5,
                        "allowance": t, "partitions": partitions})
    result = {
        "fixedPointScale": SCALE,
        "rounding": "inclusive bounds in units of 1/fixedPointScale",
        "anchorConvention": "right-limit score at both cutoffs, entries included and expirations excluded",
        "partition": "cut at every kth nonzero field event after the left cutoff and include the final window boundary",
        "forward": "S(a) + sum of positive jumps at a < m <= x",
        "backward": "S(b) + sum of absolute negative jumps at x < m <= b",
        "twoSided": "pointwise minimum of forward and backward envelopes",
        "area": "integral of the positive part against dx/x^(3/2)",
        "generalOverhead": {
            "scope": "excess of the two-sided positive area over actual positive area on [P,Q]",
            "hypotheses": [
                "0 < P <= Q and Q >= 1, with exact arithmetic right-limit anchors for each block",
                "at most k nonzero jumps in each (blockStart,blockEnd], including any right-anchor jump",
                "each counted jump has magnitude at most 16 log Q",
            ],
            "pointwiseExcess": "min(negative loss before x, positive gain after x) <= 8 k log Q",
            "areaUpperBound": "16 k log Q (P^(-1/2) - Q^(-1/2))",
        },
        "proofInputs": scan, "windows": windows,
    }
    output = HERE / "late-cylinder-envelopes.json"
    if args.check:
        assert json.loads(output.read_text(encoding="utf-8")) == json.loads(json.dumps(result))
    else:
        put_json(output, result)


if __name__ == "__main__":
    main()
