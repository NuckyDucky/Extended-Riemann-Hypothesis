"""Exact finite checks for the -23 slots and Gaussian branch counts.

Run python -B Check.py with assertions enabled. No files or packages needed.
Sources: work/hex-final31/Fibers.md and
L37/revision-work/stable-ports/lean/SuperZeta/FieldWeights.lean.
"""
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O")

SLOPES = dict(zip("abcozk", (8, 2, 14, 6, 12, 0)))
DISC_NORM = 5045155**2 + 1027708**2
# Each row uses h=2. The columns are ordered by the unordered Gaussian signs.
ROWS = {
    "a": (25, -11, -83),
    "b": (-131, -5, 13),
    "c": (-53, 19, -35),
    "o": (21, -15, -69),
    "z": (-3, 123, -39),
    "k": (-117, 45, -9),
}


def forms(n, c):
    # (2 c h + d)^2 + 23 d^2 = 4 c n for Q0 (c=1) and Q1 (c=2).
    bound = isqrt(4*c*n//23)
    pairs = set()
    for d in range(-bound, bound+1):
        u = 4*c*n-23*d*d
        t = isqrt(u)
        if t*t == u:
            for x in {t, -t}:
                if (x-d) % (2*c) == 0:
                    pairs.add(((x-d)//(2*c), d))
    return pairs


def check_prime(p):
    assert p > 23 and all(p % k for k in range(2, isqrt(p)+1))


def check_turn(p, h, d, slot):
    check_prime(p)
    assert not forms(p, 1) and forms(p, 2) == {(h,d), (-h,-d)}
    assert [s for s, r in SLOPES.items() if (r*h-d) % 9 == 0] == [slot]
    assert all((x**3-x-1) % p for x in range(p))


def branches(p, *, allow_zero=False):
    roots_i = [r for r in range(p) if (r*r+1) % p == 0]
    assert len(roots_i) == 2
    signs = []
    for r in roots_i:
        a, b, c = 310+930*r, -579-366*r, 277-1318*r
        disc = (b*b-4*a*c) % p
        assert a % p and (disc or allow_zero) and disc == (-5045155+1027708*r) % p
        count = sum((a*x*x+b*x+c) % p == 0 for x in range(p))
        assert count in (0, 2) or (count == 1 and allow_zero and not disc)
        assert pow(disc, (p-1)//2, p) == (count-1) % p
        signs.append(count-1)
    assert (signs[0]*signs[1]) % p == pow(DISC_NORM,(p-1)//2,p)
    return roots_i, "".join("-0+"[s+1] for s in signs)


def main():
    assert DISC_NORM == 26509772707289 == 41*457*1414835497
    check_turn(41, 2, 3, "o")
    assert branches(41, allow_zero=True) == ([9,32], "+0")
    assert branches(457, allow_zero=True) == ([109,348], "0-")
    assert 310 % 31 == 930 % 31 == 0
    check_prime(37)
    assert not forms(37,1) and not forms(37,2)
    assert [x for x in range(37) if (x**3-x-1) % 37 == 0] == [13]
    assert branches(37) == ([6,31], "++")
    assert branches(73) == ([27,46], "-+")
    for args in [(127,4,5,"a"), (73,2,-5,"b"), (6949,38,31,"b")]:
        check_turn(*args)
    assert branches(6949) == ([932,6017], "--")
    assert (5,2) in forms(59,1) and not forms(59,2)
    print("slot slope d%18 p%36   --    mixed    ++")
    for slot, ds in ROWS.items():
        ps = [8+2*d+3*d*d for d in ds]
        assert len({d % 18 for d in ds}) == len({p % 36 for p in ps}) == 1
        for d, p, plus in zip(ds, ps, range(3)):
            check_turn(p, 2, d, slot)
            assert DISC_NORM % p and (310**2+930**2) % p
            assert branches(p)[1].count("+") == plus
        print(f"{slot:>3} {SLOPES[slot]:>5} {ds[0]%18:>4} {ps[0]%36:>4}", *(f"{p:>7}" for p in ps))
    print("PASS: 18 witnesses and controls. No frequency or cancellation estimate.")


if __name__ == "__main__":
    main()
