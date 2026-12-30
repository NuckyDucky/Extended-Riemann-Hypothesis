"""Independent centered-node tests. Run python -I -B CenteredChecks29.py."""
from pathlib import Path
from runpy import run_path
from time import perf_counter

# Reuse only the scalar routines; the script's __main__ block is not run.
old = run_path(str(Path(__file__).with_name("DigitChecks.py")))


def bits(x, m, d):
    return [(-1 if x < 0 else 1)*((abs(x) >> (i*m)) & ((1 << m)-1))
            for i in range(d)]


def cases(s, B):
    L = 1 << s
    if s <= 6:
        return range(-L, L+1)
    return sorted({sign*z for sign in (-1,1)
                   for z in (0,1,B-1,B,B+1,L//3,L//2,L-1,L) if z <= L})


def main():
    if not __debug__:
        raise RuntimeError("Assertions required, omit -O.")
    start = perf_counter()
    totals = [0]*5
    print("d inputs nodes signed_endpoints divisible_endpoints strict_overflows")
    for a in range(1,7):
        d = 1 << a
        k, R = d-1, 2*d-2
        assert R+1 <= 1 << (a+1)
        counts = [0]*5
        for s in sorted(set(range(9)) | {d-1,d,d+1,2*d-1,2*d,2*d+1,5*d,127,257}):
            q, rem = divmod(s,d)
            m = (s+d)//d
            B = 1 << m
            H = 1 << (q+1+(a+1)*k)
            assert m == q+1 and (1 << s) <= B**d//2
            # For the optional smaller radix at divisible s, allow top digit B0.
            m0 = (s+d-1)//d
            B0 = 1 << m0
            H0 = 1 << (m0+(a+1)*k)
            for x in cases(s,B):
                coeff = bits(x,m,d)
                assert coeff == old["digits"](x,d,B)
                assert len(coeff) == d and abs(coeff[-1]) <= B//2
                assert sum(c*B**i for i,c in enumerate(coeff)) == x
                endpoint = abs(x) == 1 << s
                overflow = abs(x) >= (1 << q)**d
                assert not endpoint or overflow
                if not rem and endpoint:
                    alt = [0]*k + [B0 if x>0 else -B0]
                else:
                    alt = bits(x,m0,d)
                assert old["horner"](alt,B0) == x
                counts[0] += 1
                counts[2] += endpoint
                counts[3] += endpoint and not rem
                counts[4] += overflow
                for z in range(-R,R+1):
                    counts[1] += 1
                    y = old["horner"](coeff,z)
                    assert y == sum(v*z**i for i,v in enumerate(coeff) if v)
                    assert abs(y) <= H//2 <= H
                    assert abs(old["horner"](alt,z)) <= H0
        print(d,*counts)
        totals = [x+y for x,y in zip(totals,counts)]
    # Degree one: all potential slopes satisfying the two-bit improvement.
    B,x = 4,7
    assert min(abs(x-B*b)+2*abs(b) for b in range(-B//2,B//2+1)) == 5
    print("Total",*totals)
    print(f"PASS {perf_counter()-start:.3f} wall seconds")


if __name__ == "__main__":
    main()
