"""Integer-only tests of the signed even-row inverse. No external libraries."""
from collections import Counter
from math import comb, isqrt


def mu_sieve(n):
    a = [0] * (n+1)
    a[1] = 1
    for k in range(1, n+1):
        if a[k]:
            for i in range(k*2, n+1, k):
                a[i] -= a[k]
    return a


def sparse(L, U):
    """Odd lower endpoint L >= 3. Read a prefix through U >= L."""
    K = U//L
    mu = mu_sieve(K)
    w = Counter()
    for u in range(1, K+1, 2):
        if not mu[u]:
            continue
        M = (U//u+1)//2
        w[M] += mu[u]
        s = 1
        while M > (L-1)*s:
            q, r = divmod(M, s)
            if q >= L:
                w[(q+1)//2] += mu[u]*(s-r)
            if r:
                w[(q+2)//2] += mu[u]*r
            s *= 2
    return {n:a for n,a in w.items() if a}


def triangular(L,U):
    """Independent dense backwards elimination, one test per odd integer."""
    w = {}
    for d in reversed(range(L,U+1,2)):
        a = 1 - sum(b for n,b in w.items() if 2*n//d % 2)
        if a:
            w[(d+1)//2] = a
    return w


def total(K):
    mu = mu_sieve(K)
    c = 0
    for k in range(1, K+1):
        s = k & -k
        c += max(1, s//2)*abs(mu[k//s])
    return c


def verify(L,U,dense=True):
    w = sparse(L,U)
    if dense:
        assert w == triangular(L,U), (L,U,w,triangular(L,U))
    K,R = U//L, (U-1)//(L-1)
    m = sum(map(abs,w.values()))
    assert m <= total(R) and 2*len(w) <= 3*R
    assert min(w) >= (L+1)//2 and max(w) <= (U+1)//2
    if 4*U < L*L:
        assert total(K) <= m and K <= 4*len(w)
    return w


def valuation(n,p):
    x = 0
    while n % p == 0:
        x += 1
        n //= p
    return x


if __name__ == "__main__":
    count = 0
    for U in range(3,257):
        for L in range(3,U+1,2):
            verify(L,U)
            count += 1
    print("Exact match to independent triangular solve for",count,"prefixes through U=256")
    L,U = 31,209
    w = verify(L,U)
    print("L,U =",L,U,"weights by row =",dict(sorted(w.items(),reverse=True)))
    primes = [p for p in range(L,U+1) if all(p%d for d in range(2,isqrt(p)+1))]
    assert all(sum(z*valuation(comb(2*n,n),p) for n,z in w.items()) == 1 for p in primes)
    print("Integer factorial valuations on",len(primes),"primes passed")
    for L,U in ((101,2500),(1009,251111),(1000003,2**35)):
        w = verify(L,U,dense=False)
        for d in range(L,min(U+1,L+54),2):
            assert sum(z*((2*n//d)%2) for n,z in w.items()) == 1
        print("Sampled odd marks",L,U,"K,R,rows,norm =",U//L,(U-1)//(L-1),len(w),sum(map(abs,w.values())))
    checks = 0
    for U in range(3,385):
        L = 3
        mu = mu_sieve(U.bit_length())
        z = Counter()
        for m in range(1,U.bit_length()+1):
            if L**m > U:
                break
            if mu[m]:
                V = max(i for i in range(L,U+1) if i**m <= U)
                for n, a in sparse(L,V).items():
                    z[n] += mu[m]*a
        for p in range(L,U+1,2):
            if all(p%d for d in range(2,isqrt(p)+1)):
                assert sum(a*valuation(comb(2*n,n),p) for n,a in z.items()) == 1
                checks += 1
    print("Second inversion with actual binomial valuations, L=3 through U=384,",checks,"prime/endpoint checks passed")
