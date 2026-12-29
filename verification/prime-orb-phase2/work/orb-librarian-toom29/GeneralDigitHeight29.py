"""Exact tests of centered scalar heights. Python 3.9+, standard library only."""
from time import perf_counter


def mixed(x, B):
    q, e = divmod(abs(x), B)
    q2 = (q+B-1)//B
    c = q-B*q2
    A = (q2+B//2)//B
    b = q2-B*A
    assert 0 <= e < B and -B < c <= 0 and -B//2 <= b < B//2 and 0 <= A <= B//2
    return [t if x >= 0 else -t for t in (e,c,b,A)]


def ordinary(x,d,B):
    return [(1 if x>=0 else -1)*((abs(x)//B**j)%B) for j in range(d)]


def value(co,z):
    y = 0
    for t in reversed(co):
        y = y*z+t
    return y


def main():
    if not __debug__:
        raise RuntimeError("Omit -O.")
    start = perf_counter()
    cases = nodes = 0
    for d in (4,8,16,32,64):
        R,k = 2*d-2,d-1
        for q in range(7):
            B = 2 << q
            bound = B*(2*d)**k//4
            for r in range(d):
                X = 1 << (q*d+r)
                if d==4 and B<=16:
                    xs = range(-X,X+1)
                else:
                    vals = (0,1,X//3,X//2,X-1,X,B**k-1,B**k,B**k+1)
                    xs = sorted({j*t for j in (-1,1) for t in vals if t<=X})
                for x in xs:
                    c = mixed(x,B) if d==4 else ordinary(x,d,B)
                    assert value(c,B)==x
                    cases += 1
                    if d==4:
                        for z in range(-R,R+1):
                            assert abs(value(c,z)) < bound
                            nodes += 1
                    else:
                        # Same-sign coefficients make +R a maximum.
                        assert abs(value(c,-R)) <= abs(value(c,R)) < bound
                        nodes += 2
    print(cases,"inputs,",nodes,"node evaluations")
    for B in (2,4,8,16,32,64,128):
        X = B**4//2
        bad = max(value(ordinary(x,4,B),6) for x in (X,X-1))
        assert (bad>128*B)==(B>=16)
        if B>=32:
            h=B//2
            c=[1-h,h-1,1-h,h]
            x=value(c,B)
            assert 0 <= x <= X and abs(value(c,-6)) > 128*B
            q=x
            for digit in c[:3]:
                assert [i for i in range(-h,h+1) if (q-i)%B==0]==[digit]
                q=(q-digit)//B
            assert q==h
            print("B, x, symmetric, target, mixed:",B,x,abs(value(c,-6)),128*B,
                  max(abs(value(mixed(x,B),z)) for z in range(-6,7)))
    print(f"PASS {perf_counter()-start:.3f} wall seconds")


if __name__=="__main__":
    main()
