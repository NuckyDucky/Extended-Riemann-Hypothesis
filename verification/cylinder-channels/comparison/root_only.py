"""Estimate the Dottie number from two disjoint blocks of nonreal roots.

Place beside half_example.py and integer_example.py. The CLI uses pi to
generate the boxes. The estimator uses just those boxes and integers.
The inequality for log(S_N/d) is a mathematical input to the enclosure.
"""
from argparse import ArgumentParser
from fractions import Fraction as F

from half_example import Q, exp_point, fixed, require, up
from integer_example import log_upper


def checked(boxes, n):
    """Check shape and order. The caller supplies the correct consecutive roots."""
    last = count = 0
    for count, box in enumerate(boxes, 1):
        xl, xh, tl, th = box
        require(all(isinstance(v, int) for v in (xl, xh, tl, th)), "integer boxes")
        require(count <= n and last < xl <= xh and 0 < tl <= th, "ordered boxes")
        last = xh
        yield count, xl, xh, tl, th
    require(count == n, "wrong block length")


def enclose(n, prefix, band, *, unknown_scale=False):
    """Use levels 1..N and N+1..2N, each box (xl,xh,tl,th) scaled by Q.

    Each interval must contain the specified root in the specified order.
    With unknown_scale=True, the input may use any one common positive
    scale. The estimator does not check that the indices or scale are valid.
    Both inputs can be iterators. The band is read first. All outputs are
    scaled by Q, including the upper bound on the logarithmic error.
    """
    require(isinstance(n, int) and n >= 4, "at least four levels per block")
    bl = bh = wl = wh = 0
    for j, xl, xh, tl, th in checked(band, n):
        if j == 1:
            first_band = xl
        k = n+j
        bl += 2*xl*Q**2 // (xh*xh + th*th)
        bh += up(2*xh*Q**2, xl*xl + tl*tl)
        wl += 2*Q//k
        wh += up(2*Q, k)
    require(bl > 0 and wl > 0, "positive band and weight")
    ql, qh = bl*Q//wh, up(bh*Q, wl)
    require(ql > 0, "positive scale")

    sl = sh = Q
    for k, xl, xh, tl, th in checked(prefix, n):
        require(xh < first_band, "disjoint blocks")
        # Each factor is k^2 / (q_N^2 * (x_k^2 + t_k^2)).
        numer = k*k*Q**4
        sl = sl*numer // (qh*qh*(xh*xh + th*th))
        sh = up(sh*numer, ql*ql*(xl*xl + tl*tl))
    require(0 < sl <= sh, "positive product")

    L = log_upper(21*n)
    # 1/8 bounds the *canonical* band mass below even when only the
    # rescaled coordinates are available. The product is scale invariant.
    floor = F(1, 8) if unknown_scale else F(bl, Q)
    bound = (L*L + 2*L + 2)/(9*n) + log_upper(42*n)**2/(18*n*floor)
    tail = up(bound.numerator*Q, bound.denominator)
    lower = sl*Q // exp_point(tail)[1]
    return (bl, bh), (wl, wh), (ql, qh), (sl, sh), tail, (lower, sh)


def main():
    from half_example import root_box

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("N", nargs="?", type=int, default=2048)
    parser.add_argument("--scale", type=int, default=None,
                        help="rescale all coordinates and use the scale-independent error")
    args = parser.parse_args()
    n = args.N
    if args.scale is not None and not 1 <= args.scale <= 10**6:
        parser.error("choose a common integer scale between 1 and 1000000")
    if not 4 <= n <= 500_000:
        parser.error("choose N between 4 and 500000")
    print(f"N = {n}    generating {2*n} nonreal root boxes using pi")
    def boxes(start, end):
        scale = args.scale or 1
        for k in range(start, end):
            yield tuple(scale*x for x in root_box(k))

    if args.scale is not None:
        print(f"Generator scale = {args.scale}. Estimator receives only the scaled boxes.")
    b, w, q, s, tail, d = enclose(n, boxes(1, n+1), boxes(n+1, 2*n+1),
                                 unknown_scale=args.scale is not None)
    for label, (lo, hi) in zip(("B_N", "w_N", "q_N", "S_N"), (b, w, q, s)):
        print(f"{label} in [{fixed(lo)}, {fixed(hi, True)}]")
    print(f"0 <= log(S_N/d) <= {fixed(tail, True)}")
    print(f"Dottie number d in [{fixed(d[0])}, {fixed(d[1], True)}]")


if __name__ == "__main__":
    main()
