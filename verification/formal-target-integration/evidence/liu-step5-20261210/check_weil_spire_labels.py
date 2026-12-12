"""Freeze Dottie phase labels, then compare with cubic Frobenius on a new range."""
import argparse
from collections import Counter
from decimal import Decimal, localcontext
from hashlib import sha256
from math import isqrt
from pathlib import Path

from check_weil_dottie_repaint import PI, dottie_spectral_height

START = 2**28
STOP = START + 2**18
FROZEN = Path(__file__).with_name("weil-spire-labels.tsv")


def eligible_primes(start=START, stop=STOP):
    """Segmented prime sieve and known support of the restricted score."""
    limit = isqrt(stop - 1)
    small = bytearray([1]) * (limit + 1)
    segment = bytearray([1]) * (stop - start)
    for p in range(2, limit + 1):
        if not small[p]:
            continue
        if p*p <= limit:
            small[p*p::p] = bytes((limit-p*p)//p + 1)
        offset = max(p*p, start + (-start) % p) - start
        if offset < len(segment):
            segment[offset::p] = bytes((len(segment)-1-offset)//p + 1)
    for p in range(max(13, start + (1-start) % 12), stop, 12):
        if segment[p-start] and pow(-23, (p-1)//2, p) == 1:
            yield p


def predict(precision, start=START, stop=STOP):
    """Nearest cube root to p^(-it), merging the two possible turns."""
    with localcontext() as context:
        context.prec = precision
        cycles = dottie_spectral_height()/(2*PI)
        rows = []
        for p in eligible_primes(start, stop):
            phase = (cycles*Decimal(p).ln()) % 1
            label = "fixed" if 6*min(phase, 1-phase) <= 1 else "turn"
            rows.append((p, label))
        return rows


def principal_norms():
    """Enumerate p = u²+uv+6v² via 4p = a²+23v², a and v of equal parity."""
    norms = set()
    for v in range(isqrt(4*(STOP-1)//23) + 1):
        lower = 4*START-23*v*v
        amin = isqrt(lower-1)+1 if lower > 0 else 0
        amax = isqrt(4*(STOP-1)-23*v*v)
        for a in range(amin+(v-amin)%2, amax+1, 2):
            norms.add((a*a+23*v*v)//4)
    return norms


def compare(rows):
    from check_restricted_area import root_count

    norms = principal_norms()
    counts = Counter()
    first = {}
    for p, predicted in rows:
        roots = root_count(p)
        assert roots in (0, 3)
        actual = "fixed" if roots == 3 else "turn"
        norm_label = "fixed" if p in norms else "turn"
        if norm_label != actual:
            raise ValueError(f"quadratic-form and cubic labels disagree at {p}")
        counts[predicted, actual] += 1
        first.setdefault((predicted, actual), p)
    actual_turns = sum(n for (_, actual), n in counts.items() if actual == "turn")
    pred_turns = sum(n for (pred, _), n in counts.items() if pred == "turn")
    misses = counts["turn", "fixed"] + counts["fixed", "turn"]
    size = len(rows)
    print("predicted / actual / count / first prime")
    for pair, n in sorted(counts.items()):
        print(*pair, n, first[pair])
    actual_net = actual_turns-2*(size-actual_turns)
    pred_net = pred_turns-2*(size-pred_turns)
    assert actual_net-pred_net == 3*(counts["fixed", "turn"]-counts["turn", "fixed"])
    print(f"eligible {size}, correct {size-misses}, mismatches {misses}, always-turn correct {actual_turns}, norm correct {size}")
    print(f"count imbalance: actual {actual_net}, predicted {pred_net}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--freeze", action="store_true", help="write a new prediction file and exit before scoring")
    args = parser.parse_args()
    predictions = predict(75)
    assert predict(60) == predictions
    canonical = "".join(f"{p}\t{label}\n" for p, label in predictions)
    if args.freeze:
        with FROZEN.open("x", encoding="ascii", newline="\n") as stream:
            stream.write(canonical)
    else:
        if FROZEN.read_text(encoding="ascii") != canonical:
            raise ValueError("regenerated labels differ from frozen predictions")
    print(f"frozen {len(predictions)} rows, sha256 {sha256(canonical.encode('ascii')).hexdigest()}")
    if not args.freeze:
        compare(predictions)
