"""Enclose the positive restricted-tower budget across exact green cuts."""

import argparse
import json
from bisect import bisect_right
from pathlib import Path

from check_farther_windows import SAMPLES as ARCHIVED_FARTHER_SAMPLES
from check_restricted_area import SAMPLES as ARCHIVED_SAMPLES
from check_restricted_area import SCALE, area_piece, check, prime_events

HERE = Path(__file__).resolve().parent
SAMPLES = (4, 7, 16)
FARTHER_SAMPLES = tuple(t for t in ARCHIVED_SAMPLES if t not in SAMPLES) + ARCHIVED_FARTHER_SAMPLES
ZERO = (0, 0)


def add(*terms):
    return sum(lo for lo, _ in terms), sum(hi for _, hi in terms)


def subtract(a, b):
    return a[0] - b[1], a[1] - b[0]


def positive(a):
    return max(0, a[0]), max(0, a[1])


def smaller(a, b):
    return min(a[0], b[0]), min(a[1], b[1])


def window(t, support, events, boundaries, historical):
    left, right = t**4, t**5
    changes = boundaries[bisect_right(boundaries, left):bisect_right(boundaries, right - 1)]
    # Negative support weights are exactly the completely split primes of
    # this tower (-16 log p); only entries at those primes cut green blocks.
    green = {p for p in changes if p in support and support[p][1] < 0}

    # Track the two fixed endpoint sums. Removing a prime removes both of
    # its previously added endpoints, as in the historical area checker.
    score_lo, score_hi = add(*(w for p, w in support.items() if p <= left < 2 * p))
    p_total = n_total = short_inside = long_inside = ZERO
    positive_block_nets = negative_block_nets = ZERO
    p_block = n_block = ZERO
    block_start = start = left
    short_blocks = long_blocks = short_with_inside = long_with_inside = 0

    for end in [*changes, right]:
        assert score_lo <= score_hi
        p_block = add(p_block, area_piece(start, end, score_lo, score_hi))
        n_block = add(n_block, area_piece(start, end, -score_hi, -score_lo))
        if end in green or end == right:
            p_total = add(p_total, p_block)
            n_total = add(n_total, n_block)
            inside = smaller(p_block, n_block)
            positive_block_nets = add(positive_block_nets, positive(subtract(p_block, n_block)))
            negative_block_nets = add(negative_block_nets, positive(subtract(n_block, p_block)))
            # shortGap at the logs of integer cutoffs is equivalent to this.
            if (end - block_start)**2 <= 4 * block_start:
                short_inside = add(short_inside, inside)
                short_blocks += 1
                short_with_inside += inside[0] > 0
            else:
                long_inside = add(long_inside, inside)
                long_blocks += 1
                long_with_inside += inside[0] > 0
            p_block = n_block = ZERO
            block_start = end
        if end < right:
            change_lo, change_hi = events[end]
            score_lo += change_lo
            score_hi += change_hi
        start = end

    assert short_blocks + long_blocks == len(green) + 1
    net = subtract(p_total, n_total)
    positive_net = positive(net)
    inside_total = add(short_inside, long_inside)
    # joinCost is the smaller side of the positive and negative block nets.
    join = smaller(positive_block_nets, negative_block_nets)
    reconstructed = add(positive_net, inside_total, join)
    assert reconstructed[0] <= p_total[0] <= p_total[1] <= reconstructed[1]
    assert tuple(historical["positiveAreaScaled"]) == p_total
    assert check(t, support, events, boundaries) == historical
    return {
        "t": t, "cellStart": left, "cellStopExclusive": right, "allowance": t,
        "historicalVerdict": historical["verdict"], "internalGreenCuts": len(green),
        "shortBlocks": short_blocks, "longBlocks": long_blocks,
        "shortBlocksWithCertifiedPositiveInside": short_with_inside,
        "longBlocksWithCertifiedPositiveInside": long_with_inside,
        "P": p_total, "N": n_total, "net": net, "positiveNet": positive_net,
        "shortInside": short_inside, "longInside": long_inside, "inside": inside_total,
        "positiveBlockNets": positive_block_nets, "negativeBlockNets": negative_block_nets,
        "joinCost": join, "positiveNetPlusInsidePlusJoin": reconstructed,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--farther", action="store_true", help="verify the remaining archived windows through t=32")
    parser.add_argument("--check", action="store_true", help="verify the saved JSON without rewriting it")
    args = parser.parse_args()
    samples = FARTHER_SAMPLES if args.farther else SAMPLES
    archive_names = ["restricted-positive-areas.json"]
    if args.farther:
        archive_names.append("farther-positive-areas.json")
    rows = {}
    for name in archive_names:
        historical = json.loads(HERE.joinpath(name).read_text(encoding="utf-8"))
        assert historical["fixedPointScale"] == SCALE
        assert historical["delta"] == historical["eta"] == "1/4"
        rows.update((row["t"], row) for row in historical["windows"])
    support, events = prime_events(samples[-1]**5)
    assert all(lo > 0 or hi < 0 for lo, hi in support.values())
    boundaries = sorted(events)
    result = {
        "delta": "1/4", "eta": "1/4", "fixedPointScale": SCALE,
        "greenCut": "internal p congruent to 1 mod 12 that splits completely, at its -16 log p entry",
        "shortGap": "(right-left)^2 <= 4*left on integer cutoffs",
        "intervals": "inclusive integer endpoints divided by fixedPointScale",
        "windows": [window(t, support, events, boundaries, rows[t]) for t in samples],
    }
    payload = (json.dumps(result, indent=2) + "\n").encode("utf-8")
    destination = HERE.joinpath("green-budgets-farther.json" if args.farther else "green-budgets.json")
    if args.check:
        assert destination.read_bytes() == payload, f"{destination.name} differs from the certified intervals"
    else:
        destination.write_bytes(payload)
    for row in result["windows"]:
        print(row["t"], row["P"], row["historicalVerdict"],
              {piece: row[piece] for piece in ("positiveNet", "shortInside", "longInside", "joinCost")})


if __name__ == "__main__":
    main()
