"""Independent 55-digit checks of signed differences and partial cells."""
from decimal import Decimal as D, localcontext
from functools import cache
from bounds import primes, require


@cache
def log(x):
    return x.ln()


def verify(s, M, ps):
    r = D(15) / 16
    n = 8*M
    A = D(2)**(s/2)

    @cache
    def knot(q):
        return D(q)**s

    def horizontal(L, H):
        return 2*(H.sqrt()-L.sqrt())

    # Integrate the two pieces of the prime tent independently in X.
    def actual(L, H):
        ans = D(0)
        for p in ps:
            if p*r >= H:
                break
            if p <= r*L:
                continue
            a, b = max(L, r*p), min(p, H)
            if a < b:
                x, y = a.sqrt(), b.sqrt()
                ans += 2*log(p)*((y-x)/p+r*(1/y-1/x))
            a, b = max(L, p), min(p/r, H)
            if a < b:
                x, y = a.sqrt(), b.sqrt()
                ans += 2*log(p)*(1/x-1/y+r*(x-y)/p)
        return ans

    readings = {m:actual(knot(m), knot(m+1)) for m in range(M, n)}
    values = {m:v/horizontal(knot(m), knot(m+1)) for m,v in readings.items()}

    def proxy(L, H):
        ans = D(0)
        for m in readings:
            a, b = max(L, knot(m)), min(H, knot(m+1))
            if a < b:
                ans += values[m]*horizontal(a,b)
        return ans

    for m,v in readings.items():
        require(abs(proxy(knot(m), knot(m+1))-v) < D("1e-44"))
    differences = []
    for m in range(M, 2*M):
        for offset in (D(0), D(1)/3, D(1)/7):
            L, P, H = (knot(k*(D(m)+offset)) for k in (1,2,4))
            require(abs(horizontal(P,H)-A*horizontal(L,P)) < D("1e-44"))
            B = actual(P,H)-A*actual(L,P)
            Bstar = proxy(P,H)-A*proxy(L,P)
            if not offset:
                cell_sum = (sum(readings[k] for k in range(2*m,4*m))
                            - A*sum(readings[k] for k in range(m,2*m)))
                require(max(abs(B-Bstar), abs(B-cell_sum)) < D("1e-44"))
            else:
                differences.append(abs(B-Bstar))
    print(f"s={s}, M={M}, {n-M} whole cells, {M} knots, {2*M} cuts, "
          f"largest |B-Bstar| at cuts {max(differences):.8E}")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 55
        ps = list(map(D, primes(16*8**6//15)))
        for s,M in (("1",8), ("2.5",8), ("3",8), ("4",2), ("6",1)):
            verify(D(s), M, ps)
        print("Cell integrals, cancellation of common slopes and knot identities passed.")
