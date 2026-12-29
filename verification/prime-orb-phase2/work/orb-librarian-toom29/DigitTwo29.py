"""Exact affine minimax check. Python 3.9+ with assertions enabled."""
from time import perf_counter


def predicted(x, B):
    q, r = divmod(abs(x), B)
    return 2*q + min(r, B+2-r)


def minimum(x, B):
    # Explicit trial via truncation gives a feasible cap, without the minimax rule.
    t = x//B
    cap = max(abs(x+(z-B)*t) for z in (-2, 2))
    # Any equally good or better lift has |P(0)| <= cap, so enumerate ALL
    # feasible slopes from ceil((x-cap)/B) through floor((x+cap)/B).
    lo, hi = -((cap-x)//B), (x+cap)//B
    best = cap
    for k in range(lo, hi+1):
        b = x-B*k
        height = max(abs(b+k*z) for z in range(-2,3))
        assert height == max(abs(b-2*k),abs(b+2*k))
        best = min(best, height)
    return best, hi-lo+1


def main():
    if not __debug__:
        raise RuntimeError("Omit -O to run assertions.")
    start = perf_counter()
    total = trials = 0
    print("s B worst maximizing_abs_x endpoint ordinary_digits dyadic")
    for s in range(17):
        X, B = 1 << s, 1 << (s//2+1)
        worst, ordinary, hits = -1, 0, []
        for x in range(-X,X+1):
            value, count = minimum(x,B)
            total += 1
            trials += count
            assert value == predicted(x,B)
            if value > worst:
                worst, hits = value, []
            if value == worst:
                hits.append(x)
            q, r = divmod(abs(x),B)
            ordinary = max(ordinary, r+2*q)
        if s < 2:
            target, peak, end, raw = X,X,X,X
        else:
            U = X//B
            target, peak = 2*U+B//2-1, X-B//2+1
            end, raw = 2*U, 2*U+B-3
            assert target == (3*B//2-1 if s%2 else B-1)
            assert minimum(X-1,B)[0] == end+1
        assert worst == target and hits == [-peak,peak]
        assert ordinary == raw and minimum(X,B)[0] == end
        dyadic = 1 << (worst-1).bit_length()
        assert dyadic == (X if s<2 else B << (s%2))
        print(s,B,worst,peak,end,ordinary,dyadic)
    print(f"PASS {total} signed inputs, {trials} slope checks, {perf_counter()-start:.3f} wall seconds")


if __name__ == "__main__":
    main()
