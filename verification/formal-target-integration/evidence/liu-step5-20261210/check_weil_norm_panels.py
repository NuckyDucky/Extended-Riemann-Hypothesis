"""Compare the two-panel mixed-wheel count cap with the single-panel cap."""

import argparse
from bisect import bisect_right
from collections import deque
import json
from math import isqrt
from pathlib import Path

from check_late_cylinder import FINE, SCALE, ceil_div, ratio_log_bounds
from check_wheel_count_area import HERE, WINDOWS, log_bin, read_orientations

FIRST_LOG = ratio_log_bounds(3, 2)
SECOND_LOG = ratio_log_bounds(4, 3)
SQRT_NUMERATOR = 3 * FINE * FINE


def reciprocal_sqrt(three_x):
    lo = isqrt(SQRT_NUMERATOR // three_x)
    return lo, lo + (lo * lo * three_x != SQRT_NUMERATOR)


def signed_log(weight, log_lo, log_hi):
    a, b = (log_lo, log_hi) if weight >= 0 else (log_hi, log_lo)
    return weight * a, weight * b


def minima_at(primes, prefix, three_x):
    low = bisect_right(primes, three_x // 6)
    mid = bisect_right(primes, three_x // 4)
    high = bisect_right(primes, three_x // 3)
    base = prefix[low]
    return (prefix[high] - base,
            min(prefix[i] for i in range(low, mid + 1)) - base,
            min(prefix[i] for i in range(mid, high + 1)) - base)


def panel_window(primes, prefix, reference):
    t = reference["t"]
    left, right = t**4, t**5
    start, stop = 3 * left, 3 * right
    low = bisect_right(primes, start // 6)
    mid = bisect_right(primes, start // 4)
    high = bisect_right(primes, start // 3)
    first, second = deque(), deque()

    def admit(minimum, rank):
        while minimum and prefix[minimum[-1]] >= prefix[rank]:
            minimum.pop()
        minimum.append(rank)

    for rank in range(low, mid + 1):
        admit(first, rank)
    for rank in range(mid, high + 1):
        admit(second, rank)
    probes = deque((start, (start + stop) // 2, stop - 1))
    checks = []
    bin_end, log_lo, log_hi = log_bin(left, right)
    bin_end *= 3
    area_lo = area_hi = entries = exits = panel_moves = sections = 0
    previous_end = None
    while start < stop:
        entry = 3 * primes[high] if high < len(primes) else stop
        shift = 4 * primes[mid] if mid < len(primes) else stop
        exit_ = 6 * primes[low] if low < len(primes) else stop
        end = min(bin_end, entry, shift, exit_)
        base = prefix[low]
        total = prefix[high] - base
        floor_first = prefix[first[0]] - base
        floor_second = prefix[second[0]] - base
        if end <= start or floor_first > 0:
            raise ValueError(f"invalid panel state at 3x={start}")
        while probes and probes[0] < end:
            x = probes.popleft()
            actual = minima_at(primes, prefix, x)
            if actual != (total, floor_first, floor_second):
                raise ValueError(f"panel prefix minima mismatch at 3x={x}")
            checks.append({"threeCutoff": x, "netCount": total, "firstFloor": floor_first,
                           "secondFloor": floor_second})

        # Both floors refer to the original x/2 prefix. In the second panel
        # the floor can be positive, so its logarithm must retain the sign.
        net_lo, net_hi = signed_log(total, log_lo, log_hi)
        a_lo, a_hi = signed_log(-floor_first, *FIRST_LOG)
        b_lo, b_hi = signed_log(-floor_second, *SECOND_LOG)
        lo = 8 * max(0, net_lo + a_lo + b_lo)
        hi = 8 * max(0, net_hi + a_hi + b_hi)
        if hi:
            left_lo, left_hi = previous_root if previous_end == start else reciprocal_sqrt(start)
            right_lo, right_hi = reciprocal_sqrt(end)
            area_lo += 2 * lo * max(0, left_lo - right_hi)
            area_hi += 2 * hi * (left_hi - right_lo)
            previous_end, previous_root = end, (right_lo, right_hi)
        sections += 1
        start = end
        if end == stop:
            break
        if end == entry:
            high += 1
            admit(second, high)
            entries += 1
        if end == shift:
            mid += 1
            admit(first, mid)
            while second[0] < mid:
                second.popleft()
            panel_moves += 1
        if end == exit_:
            low += 1
            while first[0] < low:
                first.popleft()
            exits += 1
        if end == bin_end:
            bin_end, log_lo, log_hi = log_bin(end // 3, right)
            bin_end *= 3

    if probes or (entries, exits) != (reference["entries"], reference["exits"]):
        raise ValueError(f"wrong event coverage for t={t}")
    expected_shifts = (bisect_right(primes, (stop - 1) // 4)
                       - bisect_right(primes, (3 * left) // 4))
    if panel_moves != expected_shifts:
        raise ValueError(f"wrong panel crossing count for t={t}")
    divisor = FINE * FINE // SCALE
    two_panel = [area_lo // divisor, ceil_div(area_hi, divisor)]
    one_panel = reference["countEnvelopeAreaScaled"]
    archived = reference["actualAreaScaled"]
    if archived[1] > two_panel[1] or two_panel[1] >= one_panel[0]:
        raise ValueError(f"expected a strict improvement for t={t}")
    return {
        "t": t, "cutoffStart": left, "cutoffEnd": right,
        "actualAreaScaled": archived, "onePanelAreaScaled": one_panel,
        "twoPanelAreaScaled": two_panel,
        "strictImprovementByAtLeastScaled": one_panel[0] - two_panel[1],
        "threshold": t,
        "twoPanelUpperAtMostThreshold": two_panel[1] <= t * SCALE,
        "entries": entries, "exits": exits, "panelCrossings": panel_moves,
        "eventAndLogSections": sections, "directPrefixChecks": checks,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orientations", type=Path, help="field-orientations.tsv from the complete scan")
    parser.add_argument("--write", action="store_true", help="regenerate the checked-in receipt")
    args = parser.parse_args()
    primes, prefix, digest, _ = read_orientations(args.orientations)
    reference = json.loads((HERE / "wheel-count-area.json").read_text(encoding="utf-8"))
    if digest != reference["orientationsSha256NormalizedLineEndings"]:
        raise ValueError("orientation input differs from the one-panel reference")
    windows = {row["t"]: row for row in reference["windows"]}
    report = {
        "orientationsSha256NormalizedLineEndings": digest,
        "boundsScale": SCALE,
        "onePanelSource": "wheel-count-area.json",
        "countEnvelope": "8 * max(0, D_end*log(x) - m_first*log(3/2) - m_second*log(4/3))",
        "panelFloors": "Minima of the same shell prefix from x/2, sharing the 3x/4 boundary",
        "events": "Exact integer coordinates 3x, with entries 3p, panel crossings 4p, exits 6p",
        "enclosure": "Exact directed integer arithmetic on logarithms and reciprocal square roots",
        "windows": [panel_window(primes, prefix, windows[t]) for t in WINDOWS],
    }
    destination = HERE / "weil-norm-panels.json"
    formatted = json.dumps(report, indent=2) + "\n"
    if args.write:
        destination.write_text(formatted, encoding="utf-8", newline="\n")
    elif json.loads(destination.read_text(encoding="utf-8")) != report:
        raise SystemExit(f"two-panel receipt mismatch: {destination}")
    print(formatted, end="")


if __name__ == "__main__":
    main()
