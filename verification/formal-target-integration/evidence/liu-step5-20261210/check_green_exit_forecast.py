"""Replay the fixed 64-cutoff forecast comparison on the full late cylinder scan."""

import argparse
import hashlib
import json
import math
from dataclasses import dataclass, field
from pathlib import Path

STARTS = [2**25, 2**26, 2**27, 240_000_000]
WIDTH = 16_384
HORIZON = 64
CROSSING_START, CROSSING_END = 1_000_000, 1_065_536
CROSSING_EXAMPLES = {1_017_026, 1_041_218}
SCORE_EPSILON = 1e-7
METHODS = ["persistence", "lastSlope", "lastCurvature", "scheduledExits"]
RECEIPT = Path(__file__).with_name("green-exit-forecast.json")


@dataclass
class Band:
    start: int
    width: int = WIDTH
    history: int = 2 * HORIZON
    initial_score: float = field(default=0, init=False)
    entry: list[float] = field(init=False)
    exit: list[float] = field(init=False)

    def __post_init__(self):
        self.entry = [0.0] * (self.width + self.history + 1)
        self.exit = [0.0] * (self.width + self.history + 1)

    def add_prime(self, prime, weight):
        oldest = self.start - self.history
        end = self.start + self.width
        if prime <= oldest < 2 * prime:
            self.initial_score += weight
        if oldest < prime <= end:
            self.entry[prime - oldest] = weight
        if oldest < 2 * prime <= end:
            self.exit[2 * prime - oldest] = -weight


def read_scan(scan):
    digest = hashlib.sha256()
    bands = [Band(start) for start in STARTS]
    crossings = Band(CROSSING_START, CROSSING_END - CROSSING_START, history=0)
    all_bands = [*bands, crossings]
    summary = None
    with scan.open("rb") as source:
        for raw in source:
            line = raw.rstrip(b"\r\n")
            digest.update(line + b"\n")
            if line.startswith(b"field\t"):
                _, p, coefficient = line.split(b"\t")
                prime = int(p)
                weight = int(coefficient) * math.log(prime)
                for band in all_bands:
                    band.add_prime(prime, weight)
            if line.startswith(b"end\t"):
                _, cutoff, count, slots = line.split(b"\t")
                summary = (int(cutoff), int(count), slots.decode("ascii"))
    if summary != (254_803_968, 13_927_652, "210"):
        raise ValueError(f"unexpected end of full late cylinder scan: {summary}")
    return bands, digest.hexdigest(), crossings


def sign(value):
    if abs(value) < SCORE_EPSILON:
        return 0
    return 1 if value > 0 else -1


def prefix_band(t, known_score):
    end = t + HORIZON
    candidate_count = (end - 1) // 12 - (t - 1) // 12
    # Each possible entry is 1 mod 12 and contributes -16, 0 or 8 times log p.
    allowance = candidate_count * math.log(end)
    return known_score - 16 * allowance, known_score + 8 * allowance


@dataclass
class Error:
    absolute: float = 0
    squared: float = 0
    direction_hits: int = 0
    final_sign_hits: int = 0
    true_flip_hits: int = 0
    false_flips: int = 0

    def record(self, guess, observed, start_score, final_score):
        error = abs(guess - observed)
        self.absolute += error
        self.squared += error**2
        self.direction_hits += sign(guess) == sign(observed)
        proposed_sign = sign(start_score + guess)
        self.final_sign_hits += proposed_sign == sign(final_score)
        if proposed_sign != sign(start_score):
            self.true_flip_hits += sign(final_score) != sign(start_score)
            self.false_flips += sign(final_score) == sign(start_score)

    def summarize(self, count):
        return {
            "mae": round(self.absolute / count, 8),
            "rmse": round(math.sqrt(self.squared / count), 8),
            "changeDirectionHits": self.direction_hits,
            "finalScoreSignHits": self.final_sign_hits,
            "trueFlipHits": self.true_flip_hits,
            "falseFlips": self.false_flips,
        }


def one_step_crossings(band):
    even_endpoints = even_exits = actual_flips = exact_exit_flips = 0
    examples = []
    before = band.initial_score
    for offset in range(1, band.width + 1):
        cutoff = band.start + offset
        entry, exit_ = band.entry[offset], band.exit[offset]
        prefix_forecast = before + exit_
        after = before + entry + exit_
        flip = sign(before) != sign(after)
        actual_flips += flip
        if cutoff % 2 == 0:
            even_endpoints += 1
            if entry != 0 or prefix_forecast != after:
                raise ValueError(f"even-endpoint forecast mismatch at {cutoff}")
            if exit_:
                even_exits += 1
                exact_exit_flips += flip
                if cutoff in CROSSING_EXAMPLES and flip:
                    examples.append({
                        "cutoff": cutoff,
                        "exitingPrime": cutoff // 2,
                        "before": round(before, 8),
                        "exitChange": round(exit_, 8),
                        "prefixForecast": round(prefix_forecast, 8),
                        "after": round(after, 8),
                    })
        before = after
    if {row["cutoff"] for row in examples} != CROSSING_EXAMPLES:
        raise ValueError("missing archived example of an exact exit sign flip")
    return {
        "status": "Known crossing neighborhood, separate from the fixed-64 comparison",
        "start": band.start,
        "end": band.start + band.width,
        "forecastCount": band.width,
        "cutoff": "At event k compare the half-integer scores at k-1/2 and k+1/2",
        "rule": "An even k above 2 has no incoming prime. Apply the previously known exit k/2.",
        "evenEndpointsWithExactForecast": even_endpoints,
        "evenEndpointsWithNonzeroExit": even_exits,
        "actualSignFlips": actual_flips,
        "exactForecastSignFlipsAtEvenExits": exact_exit_flips,
        "otherSignFlips": actual_flips - exact_exit_flips,
        "examples": examples,
    }


def compare(bands, source_hash, crossings):
    totals = {method: Error() for method in METHODS}
    by_band = []
    actual_flips = changed_scores = changed_exits = changed_entries = 0
    covered = separated_positive = separated_negative = 0
    minimum_band_slack = math.inf
    minimum_zero_separation = math.inf
    count_per_band = WIDTH // HORIZON

    for band in bands:
        current = {method: Error() for method in METHODS}
        scores = [band.initial_score]
        exits = [0.0]
        for add, remove in zip(band.entry[1:], band.exit[1:]):
            scores.append(scores[-1] + add + remove)
            exits.append(exits[-1] + remove)

        flips = band_positive = band_negative = 0
        for offset in range(2 * HORIZON, WIDTH + 2 * HORIZON, HORIZON):
            before, after = scores[offset], scores[offset + HORIZON]
            observed = after - before
            last = before - scores[offset - HORIZON]
            previous = scores[offset - HORIZON] - scores[offset - 2 * HORIZON]
            known_exits = exits[offset + HORIZON] - exits[offset]
            flips += sign(before) != sign(after)
            changed_scores += sign(observed) != 0
            changed_exits += sign(known_exits) != 0
            changed_entries += sign(observed - known_exits) != 0
            t = band.start + offset - 2 * HORIZON
            lo, hi = prefix_band(t, before + known_exits)
            minimum_band_slack = min(minimum_band_slack, after - lo, hi - after)
            covered += lo - SCORE_EPSILON <= after <= hi + SCORE_EPSILON
            band_positive += lo > SCORE_EPSILON
            band_negative += hi < -SCORE_EPSILON
            minimum_zero_separation = min(minimum_zero_separation, max(lo, -hi, 0))

            # At t+1/2, a scheduled exit 2p <= t+64 has p <= t. The
            # observed target combines this prefix information with unseen entries.
            forecasts = [0, last, 2 * last - previous, known_exits]
            for method, guess in zip(METHODS, forecasts):
                current[method].record(guess, observed, before, after)
                totals[method].record(guess, observed, before, after)
        actual_flips += flips
        separated_positive += band_positive
        separated_negative += band_negative
        by_band.append({
            "start": band.start,
            "end": band.start + WIDTH,
            "forecastCount": count_per_band,
            "actualSignFlips": flips,
            "prefixBandPositive": band_positive,
            "prefixBandNegative": band_negative,
            "mae": {m: current[m].summarize(count_per_band)["mae"] for m in METHODS},
        })

    count = count_per_band * len(bands)
    if covered != count:
        raise ValueError(f"prefix band covered only {covered} of {count} final scores")
    return {
        "scanSha256NormalizedLineEndings": source_hash,
        "protocol": {
            "cutoff": "Use half-integers t+1/2 and t+64+1/2, with p < x <= 2p",
            "target": "Signed restricted score change, without normalization by height",
            "horizon": HORIZON,
            "spacing": HORIZON,
            "persistence": "Zero score change",
            "lastSlope": "Previous 64-cutoff score change",
            "lastCurvature": "Twice the last change minus the preceding change",
            "scheduledExits": "Apply only the known exits from the prime prefix through t",
            "status": "Retrospective prefix-only comparison on all four archived geometry bands",
            "scoreEpsilon": SCORE_EPSILON,
        },
        "forecastCount": count,
        "actualSignFlips": actual_flips,
        "nonzeroScoreChanges": changed_scores,
        "nonzeroScheduledExitChanges": changed_exits,
        "nonzeroNewEntryChanges": changed_entries,
        "prefixBand": {
            "rule": "Known score plus [-16*N*log(t+64), 8*N*log(t+64)] for the N possible entries that are 1 mod 12",
            "measurement": "The band formula is deterministic; reported checks use floating-point scores",
            "covered": covered,
            "positive": separated_positive,
            "negative": separated_negative,
            "containsZero": count - separated_positive - separated_negative,
            "minimumObservedSlack": round(minimum_band_slack, 8),
            "minimumDistanceToZero": round(minimum_zero_separation, 8),
        },
        "metrics": {m: totals[m].summarize(count) for m in METHODS},
        "byBand": by_band,
        "oneStepCrossings": one_step_crossings(crossings),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan", type=Path, help="full TSV produced by scan_late_cylinder 254803968")
    parser.add_argument("--write", action="store_true", help="regenerate the checked-in receipt")
    args = parser.parse_args()
    report = compare(*read_scan(args.scan))
    formatted = json.dumps(report, indent=2) + "\n"
    if args.write:
        RECEIPT.write_text(formatted, encoding="utf-8", newline="\n")
    elif json.loads(RECEIPT.read_text(encoding="utf-8")) != report:
        raise SystemExit(f"forecast receipt mismatch: {RECEIPT}")
    print(formatted, end="")


if __name__ == "__main__":
    main()
