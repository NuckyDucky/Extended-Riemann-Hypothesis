"""Estimate the Dottie number from shuffled, scaled nonreal squared roots.

The ideal input contains both entries of every nonreal level, each multiplied
by the same unknown nonzero complex factor. The real squared root is absent.
This floating-point demonstration returns finite-prefix estimates.
Place beside half_example.py to generate the example data.
"""
from argparse import ArgumentParser
from math import fsum, isfinite, sqrt
from random import Random


def complex_sum(values):
    return complex(fsum(v.real for v in values), fsum(v.imag for v in values))


def recover_both(entries):
    """Return R, its imaginary residual, d and the multiplier using entries alone."""
    data = list(entries)
    if not data or not all(0 < abs(w) < float("inf") for w in data):
        raise ValueError("expected finite nonzero entries")
    # A common numerical scale keeps reciprocal squares in floating-point range.
    # It cancels from B/A^2. There is no search for conjugates or level indices.
    unit = min(map(abs, data))
    inv = [unit/w for w in data]
    A = complex_sum(inv)
    B = complex_sum([v*v for v in inv])
    if A*A == 0:
        raise ValueError("zero first reciprocal sum")
    ratio = B/(A*A)
    if not (isfinite(ratio.real) and isfinite(ratio.imag) and ratio.real <= 5):
        raise ValueError("invalid ratio for the real recovery formula")
    # The complete canonical first sum lies in (0, 1/3), fixing the plus branch.
    a = 1/(3 + sqrt(1.5*(5-ratio.real)))
    return ratio.real, ratio.imag, 1/sqrt(2-a), (unit*a)/A


def recover(entries):
    return recover_both(entries)[:3]


def generate(n, scale, seed, omit=None):
    """Only the data generator knows the scale, ordering and original pairs."""
    from half_example import Q, root_box
    data = []
    for k in range(1, n+1):
        if k == omit:
            continue
        xl, xh, tl, th = root_box(k)
        u = complex((xl+xh)/(2*Q), (tl+th)/(2*Q))
        z = u*u
        data.extend((scale*z, scale*z.conjugate()))
    Random(seed).shuffle(data)
    return data


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("N", type=int, nargs="?", default=2048)
    parser.add_argument("--scale", type=complex, default=2+3j, help="e.g. 1, 1j, 2+3j")
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--omit", type=int, help="drop both entries of this level")
    args = parser.parse_args()
    if not 2 <= args.N <= 500_000:
        parser.error("choose 2 <= N <= 500000")
    if not 0 < abs(args.scale) < float("inf"):
        parser.error("choose a finite nonzero complex scale")
    if args.omit is not None and not 1 <= args.omit <= args.N:
        parser.error("omitted level must be in 1..N")
    data = generate(args.N, args.scale, args.seed, args.omit)
    try:
        R, imag, estimate, factor = recover_both(data)
    except ValueError as exc:
        parser.error(str(exc))
    print(f"N = {args.N}    entries = {len(data)}    scale = {args.scale}    seed = {args.seed}")
    if args.omit is not None:
        print(f"Missing level {args.omit}. The complete-spectrum assumption fails.")
    print(f"Re(B/A^2) = {R:.15g}    Im(B/A^2) = {imag:.3g}")
    print(f"Finite-input estimate of d = {estimate:.15f}")
    print(f"Estimated complex multiplier = {factor:.12g}")


if __name__ == "__main__":
    main()
