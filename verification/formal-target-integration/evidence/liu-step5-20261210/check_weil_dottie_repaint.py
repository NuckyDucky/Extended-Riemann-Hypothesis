"""Repaint one actual turn. Compare the Euler response and positive cell area."""
import argparse
from bisect import bisect_left, bisect_right
from decimal import Decimal, localcontext
from math import cos, exp, fsum, isclose, log, sin, sqrt
from pathlib import Path

from check_wheel_count_area import read_orientations

PRIME = 133_975_921
RIGHT = 254_803_968
PI = Decimal("3.141592653589793238462643383279502884197169399375105820974944592307816406")
ARCHIVED_MID = Decimal("0.509892982511772")


def dottie_spectral_height():
    """Archived flank calibration. Call inside a high-precision decimal context."""
    flank = Decimal("0.00000004749479070945369")
    return 2*PI / (160*(1+(flank/ARCHIVED_MID)**2).ln()) - Decimal(1)/512


def phase_at_spire(p):
    # The archived flank and imaginary coordinate in DottieHeightCalibration.lean.
    # Reduce the phase before conversion to binary64 at this very large height.
    with localcontext() as context:
        context.prec = 75
        t = dottie_spectral_height()
        log_p = Decimal(p).ln()
        phase = float((t*log_p) % (2*PI))
        period = float(2*PI/log_p)
        next_real = t + (2*PI - (t*log_p) % (2*PI))/log_p
        inverse_flank = ARCHIVED_MID*((2*PI/(160*(next_real+Decimal(1)/512))).exp()-1).sqrt()
        print(f"Dottie spectral height {t:.15f}, next positive-real phase {next_real:.15f}, flank {inverse_flank:.24E}")
    z = exp(-33/64*log(p)) * complex(cos(phase), -sin(phase))
    # Difference of log derivatives for fixed versus turn. The base cancels.
    change = -24*log(p)*(z/(1-z) - z**3/(1-z**3))
    series = -24*log(p)*sum(z**k for k in range(1, 14) if k % 3)
    assert abs(change-series) < 1e-14
    print(f"phase period {period:.12g}, change in relative log derivative {change:.12g}")


def positive_areas(path):
    primes, counts, _, _ = read_orientations(path)
    index = bisect_left(primes, PRIME)
    assert primes[index] == PRIME and counts[index+1]-counts[index] == 1
    lo, hi = bisect_right(primes, PRIME//2), index+1

    def weight(i):
        return 8*(counts[i+1]-counts[i])*log(primes[i])

    score = fsum(weight(i) for i in range(lo, hi))
    repaint = -24*log(PRIME)
    # Both windows begin immediately after the entry. The changed prime is
    # active up to RIGHT, which is below its exit 2*PRIME.
    assert PRIME < RIGHT < 2*PRIME
    offsets = (0, repaint)
    initial = [max(score+v, 0)/sqrt(PRIME) for v in offsets]
    areas, jumps = [0., 0.], [0., 0.]
    upward, downward = [], []
    previous = PRIME
    while previous < RIGHT:
        entry = primes[hi] if hi < len(primes) else RIGHT
        leave = 2*primes[lo]
        end = min(entry, leave, RIGHT)
        # Stable evaluation of 2*(1/sqrt(previous) - 1/sqrt(end)).
        a, b = sqrt(previous), sqrt(end)
        width = 2*(end-previous)/(a*b*(a+b))
        for j, offset in enumerate(offsets):
            areas[j] += max(score+offset, 0)*width
        if end == RIGHT:
            break
        delta = 0.
        if end == entry:
            delta += weight(hi)
            hi += 1
        if end == leave:
            delta -= weight(lo)
            lo += 1
        for j, offset in enumerate(offsets):
            step = (max(score+offset+delta, 0)-max(score+offset, 0))/b
            jumps[j] += step
            if j == 0 and step:
                (upward if step > 0 else downward).append(step)
        score += delta
        previous = end
    for j, offset in enumerate(offsets):
        from_motion = 2*(initial[j]-max(score+offset, 0)/sqrt(RIGHT)+jumps[j])
        assert isclose(areas[j], from_motion, rel_tol=1e-8, abs_tol=1e-9)
    cap = -2*repaint*(1/sqrt(PRIME)-1/sqrt(RIGHT))
    assert 0 < areas[0]-areas[1] <= cap+1e-9
    print(f"natural positive jumps {fsum(upward):.9f}, negative jumps {fsum(downward):.9f}, net {fsum([*upward,*downward]):.9f}")
    print(f"natural positive endpoint heights {initial[0]:.9f}, {max(score,0)/sqrt(RIGHT):.9f}")
    print(f"positive areas {areas[0]:.10f}, {areas[1]:.10f}; reduction {areas[0]-areas[1]:.10f}, cap {cap:.10f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orientations", type=Path)
    args = parser.parse_args()
    phase_at_spire(PRIME)
    positive_areas(args.orientations)
