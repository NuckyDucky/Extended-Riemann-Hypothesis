"""Forward tests of two feedback rules and the cubic residue correction."""
from collections import Counter
from math import isqrt

from check_restricted_area import root_count
from check_weil_spire_labels import FROZEN, START, STOP, predict

WIDTH = STOP-START
STARTS = [STOP+i*WIDTH for i in range(4)] + [2**k for k in (30, 32, 34, 36)]


def sqrt_mod_prime(n, p):
    """Tonelli–Shanks for a nonzero square modulo the odd prime p."""
    q, k = p-1, 0
    while q % 2 == 0:
        q //= 2
        k += 1
    nonresidue = 2
    while pow(nonresidue, (p-1)//2, p) != p-1:
        nonresidue += 1
    c = pow(nonresidue, q, p)
    root = pow(n, (q+1)//2, p)
    power = pow(n, q, p)
    while power != 1:
        i, squared = 0, power
        while squared != 1 and i < k:
            squared = squared*squared % p
            i += 1
        if i == k:
            raise ValueError(f"{n} is not a nonzero square modulo {p}")
        b = pow(c, 2**(k-i-1), p)
        root = root*b % p
        c = b*b % p
        power = power*c % p
        k = i
    assert root*root % p == n % p
    return min(root, p-root)


def cubic_residue(p):
    r = sqrt_mod_prime(69, p)
    denominator = pow(18, -1, p)
    def symbol(t):
        return pow((9+t)*denominator % p, (p-1)//3, p)
    chi = symbol(r)
    assert pow(chi, 3, p) == 1 and chi*symbol(-r) % p == 1
    return chi


def fixed_norms(start, stop):
    """Values a²+23b² in the half-open interval [start, stop)."""
    norms = set()
    for b in range(isqrt((stop-1)//23)+1):
        shift = 23*b*b
        low = start-shift
        first = isqrt(low-1)+1 if low > 0 else 0
        last = isqrt(stop-1-shift)
        norms.update(a*a+shift for a in range(first, last+1))
    return norms


def true_fixed(p):
    roots = root_count(p)
    assert roots in (0, 3)
    return roots == 3


def fit_history():
    """Learn a class-balanced decision for current phase and previous raw error."""
    groups, totals = Counter(), Counter()
    previous = net = 0
    for line in FROZEN.read_text(encoding="ascii").splitlines():
        number, phase = line.split()
        fixed = true_fixed(int(number))
        phase_fixed = phase == "fixed"
        groups[previous, phase_fixed, fixed] += 1
        totals[fixed] += 1
        previous = int(phase_fixed)-int(fixed)
        net += previous
    lookup = {}
    for previous in (-1, 0, 1):
        for phase_fixed in (False, True):
            f = groups[previous, phase_fixed, True]*totals[False]
            t = groups[previous, phase_fixed, False]*totals[True]
            lookup[previous, phase_fixed] = phase_fixed if f == t else f > t
    return lookup, net, totals.total()


def balanced_accuracy(matrix):
    return 0.5*sum(matrix[actual, actual]/(matrix[False, actual]+matrix[True, actual])
                   for actual in (False, True))


def evaluate():
    lookup, training_drift, training_size = fit_history()
    assert (training_drift, training_size) == (-6, 1703)
    full_phase, full_history = Counter(), Counter()
    drift_wins = history_wins = n_total = residue_matches = 0
    abs_raw = abs_adjusted = 0.
    for start in STARTS:
        stop = start+WIDTH
        phases = predict(75, start, stop)
        norms = fixed_norms(start, stop)
        history, raw = Counter(), Counter()
        previous = net = correct_residue = 0
        for p, phase in phases:
            phase_fixed = phase == "fixed"
            history_fixed = lookup[previous, phase_fixed]
            residue_fixed = cubic_residue(p) == 1
            norm_fixed = p in norms
            # Compute every forecast before looking at this prime's cubic roots.
            actual = true_fixed(p)
            if actual != norm_fixed or actual != residue_fixed:
                raise ValueError(f"arithmetic control disagreement at {p}")
            correct_residue += 1
            raw[phase_fixed, actual] += 1
            history[history_fixed, actual] += 1
            previous = int(phase_fixed)-int(actual)
            net += previous
        n = len(phases)
        # Imbalance is turns - 2*fixed, so actual minus raw is 3*net.
        raw_error = 3*net
        adjusted_error = 3*(net - training_drift*n/training_size)
        abs_raw += abs(raw_error)
        abs_adjusted += abs(adjusted_error)
        drift_wins += abs(adjusted_error) < abs(raw_error)
        history_wins += balanced_accuracy(history) > balanced_accuracy(raw)
        n_total += n
        residue_matches += correct_residue
        full_phase.update(raw)
        full_history.update(history)
        print(f"{start} n={n} signed_label_difference={net} "
              f"count_error={raw_error} after_bias={adjusted_error:.3f} "
              f"balanced_accuracy={balanced_accuracy(raw):.4f}/{balanced_accuracy(history):.4f}")
    for name, m in (("phase", full_phase), ("history", full_history)):
        print(f"{name} correct={m[False,False]+m[True,True]}/{n_total} "
              f"balanced_accuracy={balanced_accuracy(m):.6f} confusion={dict(m)}")
    print(f"bias_improves={drift_wins}/{len(STARTS)} mean_absolute_count_errors="
          f"{abs_raw/len(STARTS):.3f}/{abs_adjusted/len(STARTS):.3f}")
    print(f"history_improves_balanced_accuracy={history_wins}/{len(STARTS)}")
    print(f"residue_and_norm_correct={residue_matches}/{n_total}")


if __name__ == "__main__":
    evaluate()
