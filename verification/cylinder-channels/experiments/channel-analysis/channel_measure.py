"""Finite outward enclosures of the 12 optimally centered channel integrals."""
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
import argparse
import json
import sys

HOME = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HOME.parent / "prime-matrix"))
from order_probe import move
from radius_sweep import primes, residues

UNIT = 10**48
ZERO = (0, 0)
ONE = (UNIT, UNIT)
ELL = Fraction(1, 125000)
STANDARD_DELTA = Fraction(1, 2000)
SAMPLES = [13**7, 2**28, 2**31, 2**34, 127**5, 10**11]
QS = ((1, 1, 1, -1), (1, -1, 1, 1), (1, 1, -1, 1), (1, -1, -1, -1))
AS = ((1, 1, -2), (1, -1, 0), (1, 1, 1))
M = tuple(tuple(q * a for q in qr for a in ar) for qr in QS for ar in AS)
SCORES = tuple(tuple(8 * ar[2] * (row == residue) for residue in range(4))
               for row in range(4) for ar in AS)
LABELS = [f"({twist},{group})" for twist in range(4) for group in ("mass", "parity", "trace")]
assert all(sum(M[3*r+c][3*j+2]*2*QS[s][j] for j in range(4)) == SCORES[3*r+c][s]
           for r in range(4) for c in range(3) for s in range(4))


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def sub(x, y):
    return x[0] - y[1], x[1] - y[0]


def scale(x, n):
    return (n*x[0], n*x[1]) if n >= 0 else (n*x[1], n*x[0])


def divint(x, n):
    assert n > 0
    return x[0]//n, -(-x[1]//n)


def mul(x, y):
    v = (x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1])
    return min(v)//UNIT, -(-max(v)//UNIT)


def square(x):
    a, b = x
    low = 0 if a <= 0 <= b else min(a*a, b*b)
    return low//UNIT, -(-max(a*a, b*b)//UNIT)


def divide(x, y):
    assert y[0] > 0
    numerators = [x[0]*UNIT, x[1]*UNIT]
    return (min(n//d for n in numerators for d in y),
            max(-(-n//d) for n in numerators for d in y))


def rational(q):
    return q*UNIT//1, -(-q*UNIT//1)


def total(xs):
    low = high = 0
    for a, b in xs:
        low += a
        high += b
    return low, high


def twice_atanh(n, d):
    assert 0 <= 3*n <= d
    # Tail after power 99 is at most 2/(101*3**101)/(1-1/9).
    assert 4*101*3**101 > 9*UNIT
    r = n*UNIT//d, -(-n*UNIT//d)
    lo, hi = scale(r, 2)
    r2 = square(r)
    power = r
    for k in range(3, 100, 2):
        power = mul(power, r2)
        lower, upper = divint(scale(power, 2), k)
        lo += lower
        hi += upper
    return lo, hi+1


LOG2 = twice_atanh(1, 3)


def log_nat(n):
    exponent = n.bit_length()-1
    p = 2**exponent
    return add(scale(LOG2, exponent), twice_atanh(n-p, n+p))


def exp_positive(x):
    # For x <= 1/16, the tail after degree 28 is <= 2/(16**29 * 29!).
    from math import factorial
    assert 0 <= x[0] <= x[1] <= UNIT//16
    assert 16**29 * factorial(29) > 2*UNIT
    result = term = ONE
    for k in range(1, 29):
        term = divint(mul(term, x), k)
        result = add(result, term)
    return result[0], result[1]+1


def antiderivatives(t, log_relative):
    shifted = sub(log_relative, ONE)
    return mul(t, shifted), mul(t, add(square(shifted), ONE))


def event_bounds(x, delta):
    t = log_nat(x)
    beta = 2 * delta/1000 * (Fraction(1, 2)-delta)
    shift = mul(rational(beta), t)
    exp_shift = exp_positive(shift)
    left_log = sub(t, shift)
    right_relative = add(scale(shift, 2), rational(ELL))
    left = divide(scale(ONE, x), exp_shift)
    right = scale(mul(exp_shift, exp_positive(rational(ELL))), x)
    threshold = mul(rational(Fraction(3, 4)*ELL),
                    exp_positive(mul(rational(2*delta), t)))
    return left, right, left_log, right_relative, threshold


def intervals_overlap(x, y):
    return max(x[0], y[0]) <= min(x[1], y[1])


def energies(mom1, mom2, width):
    out = []
    for first, second in zip(mom1, mom2):
        lower, upper = sub(second, divide(square(first), width))
        assert upper >= 0
        out.append((max(0, lower), upper))
    return out


class Moments:
    def __init__(self):
        self.state = [ZERO]*16
        self.first = [ZERO]*16
        self.second = [ZERO]*16

    def accumulate(self, width, log_area, log_square_area):
        for j, reading in enumerate(self.state):
            first = mul(width, reading)
            second = mul(width, square(reading))
            if j == 0:
                first = sub(first, log_area)
                second = add(sub(second, scale(mul(reading, log_area), 2)), log_square_area)
            self.first[j] = add(self.first[j], first)
            self.second[j] = add(self.second[j], second)

    def pulse(self, reading, weight):
        self.state = [add(s, scale(weight, v)) for s, v in zip(self.state, reading)]


def kernel_check(events, a, b, width, endpoint_j, log_area, log_square_area, data):
    """Independent jump covariance kernel for finite small samples.

    For steps H_p=1[t >= p], use int H_p H_q = B-max(p,q).
    For central J(t)=log(t/A), use int H_p J = G(B)-G(p).
    """
    trace_states = [ZERO]*16
    log_step_covariances = [sub(sub(endpoint_j, g), mul(divide(bp, width), log_area))
                            for bp, g, _, _ in events]
    trace_states[0] = sub(log_square_area, divide(square(log_area), width))
    for i, (bp, _, wi, mi) in enumerate(events):
        trace_states[0] = sub(trace_states[0], scale(mul(wi, log_step_covariances[i]), 2))
        for j in range(i+1):
            bq, _, wj, mj = events[j]
            # Ordered on p, so bp <= bq.
            covariance = sub(bp, mul(divide(bp, width), bq))
            factor = mul(covariance, mul(wi, wj))
            if i != j:
                factor = scale(factor, 2)
            for c, (u, v) in enumerate(zip(mi, mj)):
                trace_states[c] = add(trace_states[c], scale(factor, u*v))
    assert all(intervals_overlap(d, alternative) for d, alternative in zip(data, trace_states))
    return trace_states


def report(data, moments, width, threshold, alternative):
    channels, scores = data[:12], data[12:]
    groups = [total(channels[k::3]) for k in range(3)]
    energy = total(groups)
    score_sum = total(scores)
    assert intervals_overlap(score_sum, scale(groups[2], 16))
    dominant_index = max(range(12), key=lambda j: channels[j][0])
    dominant = channels[dominant_index]
    assert all(channels[j][1] < dominant[0] for j in range(12) if j != dominant_index)
    result = ("pass" if energy[1] < threshold[0] else
              "fail" if energy[0] > threshold[1] else "undetermined")
    return {
        "channel_energies": dict(zip(LABELS, channels)),
        "channel_minimizers": dict(zip(LABELS, [divide(f, width) for f in moments.first[:12]])),
        "group_energies": dict(zip(("mass", "parity", "trace"), groups)),
        "group_shares": dict(zip(("mass", "parity", "trace"),
                                  [divide(g, energy) for g in groups])),
        "energy": energy, "ratio_to_threshold": divide(energy, threshold),
        "disposition": result, "dominant": LABELS[dominant_index],
        "dominant_share": divide(dominant, energy),
        "residue_score_energies": dict(zip(residues, scores)),
        "residue_score_sum": score_sum,
        "sixteen_times_trace": scale(groups[2], 16),
        "independent_kernel_intervals": (dict(zip(LABELS + list(residues), alternative))
                                         if alternative is not None else None),
    }


def run(x):
    delta = Fraction(9865098997914703, 10**19) if x == 10**11 else STANDARD_DELTA
    left, right, left_log, right_relative, threshold = event_bounds(x, delta)
    assert 0 < delta < Fraction(1, 1000)
    assert right_relative[0] >= rational(ELL)[1]
    assert left[0]//UNIT == left[1]//UNIT and right[0]//UNIT == right[1]//UNIT
    assert left[0] % UNIT != 0 and right[0] % UNIT != 0
    first, last = left[0]//UNIT+1, right[0]//UNIT
    raw_primes = primes(first, last)
    powers = {}
    p = 5
    while p**5 <= last:
        if p != 23 and all(p%d for d in range(2, isqrt(p)+1)):
            n, exponent = p**5, 5
            while n <= last:
                if n >= first and gcd(exponent, 6) == 1:
                    assert n not in powers
                    powers[n] = (p, exponent)
                exponent += 1
                n *= p
        p += 1
    print(f"X={x}: {len(raw_primes)} primes, {len(powers)} higher powers", flush=True)
    if powers:
        merged = sorted(raw_primes + list(powers))
    else:
        merged = raw_primes
    raw, sifted = Moments(), Moments()
    use_kernel = len(merged) <= 250
    validation = ([], [])
    endpoint_j, endpoint_k = antiderivatives(right, right_relative)
    initial_j, initial_k = antiderivatives(left, ZERO)
    last_t, last_j, last_k = left, initial_j, initial_k
    pulses = []
    for n in merged:
        p, exponent = powers.get(n, (n, 1))
        assert p not in (2, 3, 23)
        t = scale(ONE, n)
        logp = log_nat(p)
        j, k = antiderivatives(t, sub(scale(logp, exponent), left_log))
        width, log_area, log_square_area = sub(t, last_t), sub(j, last_j), sub(k, last_k)
        assert width[0] > 0
        tag = move(p)
        if exponent % 6 == 5 and tag >= 2:
            tag = 5-tag
        row = 3*residues.index(p%12)+min(tag, 2)
        weight = divint(scale(logp, n-1), n*n)
        reading = M[row] + SCORES[row]
        raw.accumulate(width, log_area, log_square_area)
        sifted.accumulate(width, log_area, log_square_area)
        if exponent == 1:
            raw.pulse(reading, weight)
        else:
            pulses.append({"base": p, "exponent": exponent, "n": n, "tag": tag, "weight": weight})
        sifted.pulse(reading, weight)
        if use_kernel:
            item = sub(right, t), j, weight, reading
            if exponent == 1:
                validation[0].append(item)
            validation[1].append(item)
        last_t, last_j, last_k = t, j, k
    full_width = sub(right, left)
    models = {}
    for index, (name, moments) in enumerate((("raw", raw), ("sifted", sifted))):
        moments.accumulate(sub(right, last_t), sub(endpoint_j, last_j), sub(endpoint_k, last_k))
        values = energies(moments.first, moments.second, full_width)
        alternative = (kernel_check(validation[index], left, right, full_width, endpoint_j,
                                    sub(endpoint_j, initial_j), sub(endpoint_k, initial_k), values)
                       if use_kernel else None)
        models[name] = report(values, moments, full_width, threshold, alternative)
        rec = models[name]
        print(name, rec["disposition"], "energy", rec["energy"][0]/UNIT,
              "ratio", rec["ratio_to_threshold"][0]/UNIT, "dominant", rec["dominant"], flush=True)
    return {"X": x, "delta": str(delta), "prime_count": len(raw_primes), "higher_pulses": pulses,
            "A": left, "B_exp_endpoint": right, "t_width": full_width, "threshold": threshold,
            **models}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("X", type=int, nargs="*", default=SAMPLES)
    args = parser.parse_args()
    results = {
        "unit": UNIT, "ell": str(ELL), "Bwidth": str(ELL),
        "description": "Each interval [l,h] means [l/UNIT,h/UNIT]. Scores are 2 times the Q row applied to the four trace coordinates. Energies are integrals, with no division by t width. For weighted variances, divide by t_width.",
        "windows": [],
    }
    output = HOME / "channel-measure.json"
    for x in args.X:
        results["windows"].append(run(x))
        output.write_text(json.dumps(results, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
