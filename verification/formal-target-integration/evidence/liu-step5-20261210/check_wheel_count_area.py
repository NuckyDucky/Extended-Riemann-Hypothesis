"""Enclose the count-only mixed-wheel area from the prime orientation scan.

In (x/2,x], start D(y) at zero and give turns weight 1 and fixed primes
weight -2. Partial summation writes one eighth of the signed score as
D(x)*log(x) - integral D(y) dy/y. Bounding D(y) below by the minimum
prefix makes D(x)*log(x) - min(D)*log(2) an upper bound.
"""

import argparse
from array import array
from bisect import bisect_right
from collections import deque
from functools import cache
import hashlib
import json
from pathlib import Path

from check_late_cylinder import FINE, SCALE, ceil_div, fine_log_bounds, fine_reciprocal_sqrt_bounds

HERE = Path(__file__).resolve().parent
WINDOWS = (32, 36, 40, 48)
BIN_BITS = 8
STEPS = {b"+": 1, b"-": 1, b"f": -2}
LOG_TWO_LO, LOG_TWO_HI = fine_log_bounds(2)


def read_orientations(path):
    primes = array("I")
    prefix = array("i", [0])
    digest = hashlib.sha256()
    last = 0
    counts = dict.fromkeys(STEPS, 0)
    with path.open("rb") as source:
        for raw in source:
            line = raw.rstrip(b"\r\n")
            digest.update(line + b"\n")
            number, mark = line.split(b"\t")
            p = int(number)
            if not last < p or p % 12 != 1 or mark not in STEPS:
                raise ValueError(f"invalid eligible orientation at {p}")
            primes.append(p)
            prefix.append(prefix[-1] + STEPS[mark])
            counts[mark] += 1
            last = p
    if last != 254_803_921 or len(primes) != 1_737_381:
        raise ValueError(f"expected the full orientation input, got {len(primes)} rows ending at {last}")
    return primes, prefix, digest.hexdigest(), {k.decode(): v for k, v in counts.items()}


log_at = cache(fine_log_bounds)


def log_bin(start, stop):
    step = 1 << (start.bit_length() - 1 - BIN_BITS)
    end = min(stop, (start // step + 1) * step)
    return end, log_at(start)[0], log_at(end)[1]


def direct_shell(primes, prefix, x):
    lower = bisect_right(primes, x // 2)
    upper = bisect_right(primes, x)
    base = prefix[lower]
    return prefix[upper] - base, min(prefix[i] for i in range(lower, upper + 1)) - base


def check_window(primes, prefix, archived):
    t = archived["t"]
    left, right = t**4, t**5
    if (left, right) != (archived["cutoffStart"], archived["cutoffEnd"]):
        raise ValueError(f"wrong archived window for t={t}")
    low = bisect_right(primes, left // 2)
    high = bisect_right(primes, left)
    # Prefix ranks run from the point just before the first active prime (low)
    # to the last active prime (high). A deque gives their exact minimum.
    minimum = deque()

    def admit(rank):
        while minimum and prefix[minimum[-1]] >= prefix[rank]:
            minimum.pop()
        minimum.append(rank)

    for rank in range(low, high + 1):
        admit(rank)
    start = left
    bin_end, log_lo, log_hi = log_bin(start, right)
    area_lo = area_hi = entry_count = exit_count = sections = 0
    probes = deque((left, (left + right) // 2, right - 1))
    probe_rows = []
    previous_end = None
    while start < right:
        entry = primes[high] if high < len(primes) else right
        exit_ = 2 * primes[low] if low < len(primes) else right
        end = min(bin_end, entry, exit_)
        base = prefix[low]
        total = prefix[high] - base
        dip = base - prefix[minimum[0]]
        if end <= start or dip < 0:
            raise ValueError(f"invalid shell state at {start}")
        while probes and probes[0] < end:
            x = probes.popleft()
            if direct_shell(primes, prefix, x) != (total, -dip):
                raise ValueError(f"prefix minimum mismatch at {x}")
            probe_rows.append({"cutoff": x, "netCount": total, "minimumPrefix": -dip})

        # Monotone endpoint estimates for the signed total, then clip at zero.
        a, b = (log_lo, log_hi) if total >= 0 else (log_hi, log_lo)
        height_lo = max(0, 8 * (total * a + dip * LOG_TWO_LO))
        height_hi = max(0, 8 * (total * b + dip * LOG_TWO_HI))
        if height_hi:
            sqrt_l, sqrt_h = (previous_bounds if previous_end == start
                              else fine_reciprocal_sqrt_bounds(start))
            end_l, end_h = fine_reciprocal_sqrt_bounds(end)
            area_lo += 2 * height_lo * max(0, sqrt_l - end_h)
            area_hi += 2 * height_hi * (sqrt_h - end_l)
            previous_end, previous_bounds = end, (end_l, end_h)
        sections += 1
        start = end
        if end == right:
            break
        if end == entry:
            high += 1
            admit(high)
            entry_count += 1
        if end == exit_:
            low += 1
            while minimum[0] < low:
                minimum.popleft()
            exit_count += 1
        if end == bin_end:
            bin_end, log_lo, log_hi = log_bin(end, right)

    if probes or 1 + entry_count + exit_count != archived["constantScoreIntervals"]:
        raise ValueError(f"wrong event count for t={t}")
    divisor = FINE * FINE // SCALE
    bounds = [area_lo // divisor, ceil_div(area_hi, divisor)]
    actual = archived["positiveAreaScaled"]
    threshold = SCALE * t
    if actual[1] > bounds[1]:
        raise ValueError(f"cap is below the archived area at t={t}")
    return {
        "t": t,
        "cutoffStart": left,
        "cutoffEnd": right,
        "entries": entry_count,
        "exits": exit_count,
        "eventAndLogSections": sections,
        "actualAreaScaled": actual,
        "countEnvelopeAreaScaled": bounds,
        "actualAreaAtMostThreshold": actual[1] <= threshold,
        "countEnvelopeUpperAtMostThreshold": bounds[1] <= threshold,
        "countEnvelopeLowerAboveThreshold": bounds[0] > threshold,
        "threshold": t,
        "directPrefixChecks": probe_rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orientations", type=Path, help="field-orientations.tsv from the complete scan")
    parser.add_argument("--write", action="store_true", help="regenerate the checked-in receipt")
    args = parser.parse_args()
    primes, prefix, digest, counts = read_orientations(args.orientations)
    archive = json.loads((HERE / "late-cylinder-areas.json").read_text(encoding="utf-8"))
    windows = {row["t"]: row for row in archive["wholeWindows"]}
    rows = [check_window(primes, prefix, windows[t]) for t in WINDOWS]
    report = {
        "orientationsSha256NormalizedLineEndings": digest,
        "orientationCounts": counts,
        "boundsScale": SCALE,
        "countEnvelope": "8 * max(0, D_end*log(x) - min(0, all shell prefixes)*log(2))",
        "measure": "x^(-3/2) dx on each full interval [t^4,t^5]",
        "enclosure": "Exact integer log and reciprocal-sqrt bounds; 256 aligned log bins per octave",
        "actualAreaSource": "late-cylinder-areas.json wholeWindows[].positiveAreaScaled",
        "windows": rows,
    }
    dest = HERE / "wheel-count-area.json"
    formatted = json.dumps(report, indent=2) + "\n"
    if args.write:
        dest.write_text(formatted, encoding="utf-8", newline="\n")
    elif json.loads(dest.read_text(encoding="utf-8")) != report:
        raise SystemExit(f"wheel count area receipt mismatch: {dest}")
    print(formatted, end="")


if __name__ == "__main__":
    main()
