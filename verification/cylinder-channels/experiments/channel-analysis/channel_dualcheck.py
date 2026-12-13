"""Check the reciprocal-measure dual via direct Chebyshev-path integration."""
from pathlib import Path
from math import gcd, isqrt
import json

from channel_measure import (
    M, ONE, ZERO, SCORES, LABELS, UNIT, STANDARD_DELTA, add, divide, divint,
    event_bounds, intervals_overlap, log_nat, move, mul, primes, residues, scale,
    square, sub, total,
)

HOME = Path(__file__).resolve().parent
SAMPLES = (13**7, 127**5)
NAMES = LABELS + list(residues)


def exact_events(start, stop):
    higher = {}
    for p in range(5, isqrt(isqrt(stop))+1):
        if p**5 > stop:
            break
        if p == 23 or any(p % q == 0 for q in range(2, isqrt(p)+1)):
            continue
        n, exponent = p**5, 5
        while n <= stop:
            if start <= n and gcd(exponent, 6) == 1:
                assert n not in higher
                higher[n] = p, exponent
            exponent += 1
            n *= p
    initial = primes(start, stop)
    assert not set(initial).intersection(higher)
    return sorted(initial + list(higher)), higher


def reciprocal_integrals(t, log_rel, A):
    # Antiderivatives of 1/t², (t-A)/t² and (t-A)²/t².
    reciprocal = divide(ONE, t)
    scaled_reciprocal = mul(A, reciprocal)
    return (scale(reciprocal, -1),
            add(log_rel, scaled_reciprocal),
            sub(sub(t, scale(mul(A, log_rel), 2)), mul(A, scaled_reciprocal)))


class ChebyshevMoments:
    def __init__(self):
        self.prefix = [ZERO]*16
        self.integral = [ZERO]*16
        self.square_integral = [ZERO]*16

    def integrate(self, measure, linear, quadratic):
        for k, reading in enumerate(self.prefix):
            first = mul(reading, measure)
            second = mul(square(reading), measure)
            if k == 0:
                first = sub(first, linear)
                second = add(sub(second, scale(mul(reading, linear), 2)), quadratic)
            self.integral[k] = add(self.integral[k], first)
            self.square_integral[k] = add(self.square_integral[k], second)

    def jump(self, amplitude, row):
        for k, coeff in enumerate(row):
            self.prefix[k] = add(self.prefix[k], scale(amplitude, coeff))

    def optimum(self, measure):
        minima = [sub(y, divide(square(x), measure))
                  for x, y in zip(self.integral, self.square_integral)]
        assert all(lo >= 0 for lo, hi in minima)
        return minima, [divide(x, measure) for x in self.integral]


def run(window):
    A, B, log_A, log_rel_B, _ = event_bounds(window["X"], STANDARD_DELTA)
    assert A == tuple(window["A"]) and B == tuple(window["B_exp_endpoint"])
    timeline, powers = exact_events(A[0]//UNIT+1, B[0]//UNIT)
    assert len(timeline)-len(powers) == window["prime_count"]
    assert [(n, *pair) for n, pair in sorted(powers.items())] == [
        (v["n"], v["base"], v["exponent"]) for v in window["higher_pulses"]
    ]
    corrected = [ChebyshevMoments(), ChebyshevMoments()]
    uncorrected = [ChebyshevMoments(), ChebyshevMoments()]
    models = corrected + uncorrected
    start = reciprocal_integrals(A, ZERO, A)
    prev = start
    for n in timeline:
        p, exponent = powers.get(n, (n, 1))
        logp = log_nat(p)
        cursor = reciprocal_integrals(scale(ONE, n), sub(scale(logp, exponent), log_A), A)
        differences = tuple(sub(v, u) for u, v in zip(prev, cursor))
        assert differences[0][0] > 0
        for model in models:
            model.integrate(*differences)
        tag = move(p)
        index = 3*residues.index(p%12)+min(tag, 2)
        row = M[index] + SCORES[index]
        adjusted = divint(scale(logp, n-1), n)
        corrected[1].jump(adjusted, row)
        uncorrected[1].jump(logp, row)
        if exponent == 1:
            corrected[0].jump(adjusted, row)
            uncorrected[0].jump(logp, row)
        prev = cursor
    stop = reciprocal_integrals(B, log_rel_B, A)
    differences = tuple(sub(v, u) for u, v in zip(prev, stop))
    measure = sub(stop[0], start[0])
    assert differences[0][0] > 0 and measure[0] > 0
    for model in models:
        model.integrate(*differences)
    result = {"X": window["X"], "delta": window["delta"], "reciprocal_measure": measure}
    for i, name in enumerate(("raw", "sifted")):
        dual, offsets = corrected[i].optimum(measure)
        chebyshev, chebyshev_offsets = uncorrected[i].optimum(measure)
        primary = list(window[name]["channel_energies"].values()) + list(
            window[name]["residue_score_energies"].values())
        assert all(intervals_overlap(a, b) for a, b in zip(dual, primary))
        delta_ratio = divide(sub(total(chebyshev[:12]), total(dual[:12])), total(dual[:12]))
        result[name] = {
            "dual_energies": dict(zip(NAMES, dual)),
            "dual_minimizers": dict(zip(NAMES, offsets)),
            "dual_total": total(dual[:12]),
            "all_primary_and_dual_enclosures_intersect": True,
            "chebyshev_energies": dict(zip(NAMES, chebyshev)),
            "chebyshev_minimizers": dict(zip(NAMES, chebyshev_offsets)),
            "chebyshev_minus_dual": dict(zip(NAMES, [sub(a, b) for a, b in zip(chebyshev, dual)])),
            "chebyshev_total": total(chebyshev[:12]),
            "chebyshev_total_relative_change": delta_ratio,
        }
        print(window["X"], name, "dual", total(dual[:12])[0]/UNIT,
              "Chebyshev relative change", tuple(x/UNIT for x in delta_ratio), flush=True)
    return result


def main():
    primary = json.loads((HOME / "channel-measure.json").read_text(encoding="utf-8"))
    selected = [window for window in primary["windows"] if window["X"] in SAMPLES]
    assert {window["X"] for window in selected} == set(SAMPLES)
    report = {"unit": UNIT, "description": "Reciprocal measure is dt/t². Every interval [l,h] is in units 1/UNIT.",
              "windows": [run(w) for w in selected]}
    (HOME / "channel-dualcheck.json").write_text(json.dumps(report, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
