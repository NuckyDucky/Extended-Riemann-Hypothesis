"""Certified finite checks for the split-prime tent. Python 3.10+, standard library.

Run python -B check_fourth_gaps.py. No external data or Lean build is used.
Every numeric comparison uses integers or outward rational interval endpoints.
"""
from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from functools import cache
from math import isqrt


def require(ok, message="certificate failed"):
    if not ok:
        raise ArithmeticError(message)


SCALE = 10**36


def ceildiv(a, b):
    return -(-a // b)


@dataclass(frozen=True, slots=True)
class Box:
    lo: int
    hi: int

    def __post_init__(self):
        require(self.lo <= self.hi)

    def __add__(self, b):
        return Box(self.lo + b.lo, self.hi + b.hi)

    def __sub__(self, b):
        return Box(self.lo - b.hi, self.hi - b.lo)

    def __abs__(self):
        return Box(max(0, self.lo, -self.hi), max(-self.lo, self.hi))

    def __mul__(self, b):
        p = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return Box(min(p) // SCALE, ceildiv(max(p), SCALE))

    def by(self, a, b=1):
        require(a >= 0 and b > 0)
        return Box(self.lo*a // b, ceildiv(self.hi*a, b))

    def square(self):
        x = abs(self)
        return x*x

    def show(self, places=7):
        unit = 10**places
        def fmt(n):
            return ("-" if n < 0 else "") + f"{abs(n)//unit}.{abs(n)%unit:0{places}d}"
        return f"[{fmt(self.lo*unit//SCALE)}, {fmt(ceildiv(self.hi*unit,SCALE))}]"


ZERO = Box(0, 0)


def same(a, b):
    require(max(a.lo, b.lo) <= min(a.hi, b.hi), "disjoint enclosures")


def log_small(a, b):
    # 1 <= a/b <= 2. 2 atanh(z) with z=(a-b)/(a+b) in [0, 1/3].
    require(b <= a <= 2*b)
    lo = (a-b)*SCALE // (a+b)
    hi = ceildiv((a-b)*SCALE, a+b)
    l2, h2 = lo*lo//SCALE, ceildiv(hi*hi, SCALE)
    s, t = 0, 0
    for j in range(1, 81, 2):
        s += 2*lo//j
        t += ceildiv(2*hi, j)
        lo, hi = lo*l2//SCALE, ceildiv(hi*h2, SCALE)
    # The total tail is <= 2/(81*3^81*(1-1/9)), below one unit.
    require(18*SCALE < 8*81*3**81)
    return Box(s, t+1)


LOG2 = log_small(2, 1)
CENTER = log_small(16, 15).by(1, 96)


@cache
def log_int(n):
    k = n.bit_length()-1
    return LOG2.by(k) + log_small(n, 1 << k)


def split(p):
    # A separable monic cubic splits iff it divides T^p-T in F_p[T].
    # Square then optionally multiply by T, reducing by T^3=T+1.
    a, b, c = 1, 0, 0
    for bit in bin(p)[2:]:
        bc, cc = 2*b*c, c*c
        a, b, c = (a*a+bc)%p, (2*a*b+bc+cc)%p, (b*b+2*a*c+cc)%p
        if bit == "1":
            a, b, c = c, (a+c)%p, b
    return (a, b, c) == (0, 1, 0)


def primes(cap):
    sieve = bytearray([1])*(cap+1)
    for p in range(2, isqrt(cap)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((cap-p*p)//p+1)
    result = []
    for p in range(24, cap+1):
        if not sieve[p]:
            continue
        ok = split(p)
        if p < 1000:
            require(ok == (sum((x**3-x-1)%p == 0 for x in range(p)) == 3))
        if ok:
            result.append(p)
    return result


@cache
def end(M):
    # floor(M log(M)^(4/3)), with both inequalities checked after cubing.
    g = log_int(M).square().square().by(M**3)
    u = M
    while (u+1)**3*SCALE <= g.lo:
        u += 1
    require(u**3*SCALE <= g.lo and g.hi < (u+1)**3*SCALE)
    return u


def row(M, d):
    return tuple(m for m in range(M, end(M)+1) if (m-1)%d == 0)


@cache
def z(m):
    X = m**3
    require(16*X//15 <= CAP)
    first = bisect_right(PS, 15*X//16)
    last = bisect_right(PS, (16*X-1)//15)
    return sum((log_int(p).by(min(16*X-15*p, 16*p-15*X), 16*p*X)
                for p in PS[first:last]), ZERO)


def loss(S, b):
    return sum(((z(m)-b).square().by(m*m) for m in S), ZERO)


@cache
def fit(S):
    H = sum(m*m for m in S)
    require(H > 0)
    b = sum((z(m).by(m*m) for m in S), ZERO).by(1, H)
    return H, b, loss(S, b)


def fourth(S, b):
    # Accumulate the i component divided by sqrt(3), in the given order.
    F = L = I = ZERO
    for m in S:
        f = (z(m)-b).by(m*m)
        I = I + F*abs(f) - L*f
        F, L = F+f, L+abs(f)
    return I


def swap(A, B, b):
    # AB minus BA, divided by sqrt(3) H_A H_B.
    return (fourth(A+B, b)-fourth(B+A, b)).by(1, fit(A)[0]*fit(B)[0])


def compare_blocks(A, B):
    HA, a, VA = fit(A)
    HB, b, VB = fit(B)
    mid = (a+b).by(1, 2)
    diff = a-b
    K = swap(A, B, mid)
    def rho(S, H):
        return sum((abs(z(m)-mid).by(m*m) for m in S), ZERO).by(1,H)
    same(K, diff*(rho(A, HA)+rho(B, HB)))
    E = diff.square().by(HA*HB, HA+HB)
    J = abs(K).by(HA*HB, HA+HB)
    same(fit(A+B)[2], VA+VB+E)
    # Also check the pooled-fit sign identity.
    t = fit(A+B)[1]
    F = diff.by(HA*HB, HA+HB)
    L = sum((abs(z(m)-t).by(m*m) for m in A+B), ZERO)
    same(swap(A, B, t), (F*L).by(2, HA*HB))
    return E, J


def tree(S):
    if len(S) == 1:
        return ZERO, ZERO, 0
    n = len(S)//2
    a, b = S[:n], S[n:]
    ea, ja, da = tree(a)
    eb, jb, db = tree(b)
    e, j = compare_blocks(a, b)
    return e+ea+eb, j+ja+jb, 1+max(da, db)


def extrapolation(M, N, d):
    old, new = row(M, d), row(N, d)
    H, b, V = fit(old)
    added = tuple(m for m in new if m not in old)
    if not added:
        require(fit(new)[2].lo <= V.hi)
        return
    right = N > M
    edge = end(M) if right else M
    width = max(d, end(N)-edge if right else M-N)
    total = check_added(old, added, edge, width, right)
    require(fit(new)[2].hi < (V+total).lo)


def check_added(old, added, edge, width, right):
    b = fit(old)[1]
    groups = [tuple(m for m in old if j*width <= abs(edge-m) < (j+1)*width)
              for j in (0, 2)]
    require(all(groups))
    i, j = (min(G, key=lambda m: abs(z(m)-b).hi) for G in groups)
    total = ZERO
    for m in added:
        # lambda = (t_m-t_i)/(t_i-t_j), with t_m = m^(-3).
        require((m > i > j) if right else (m < i < j))
        num, den = abs(i**3-m**3)*j**3, abs(j**3-i**3)*m**3
        # Enclose sum log(p) over all split primes whose tent bends in [j,m].
        x, y = sorted((j**3, m**3))
        bends = set()
        for a, g in ((15, 16), (1, 1), (16, 15)):
            bends.update(PS[bisect_left(PS, ceildiv(a*x, g)):bisect_right(PS, a*y//g)])
        weight = sum((log_int(p) for p in bends), ZERO)
        err = weight.by(2*abs(i**3-m**3), i**3*m**3)
        interp = abs(z(i)-b).by(den+num,den) + abs(z(j)-b).by(num,den)
        bound = interp+err
        require(abs(z(m)-b).hi < bound.lo)
        total = total + bound.square().by(m*m)
    require(loss(added,b).hi < total.lo)
    return total


def gap():
    M, N = 8, 24
    Y = end(M)
    require(Y == 21 and (N-Y)**5 <= Y**2)
    first, last = row(M,1), row(N,1)
    missing = tuple(range(Y+1, N))
    check_added(first,missing,Y,N-Y,True)
    HA, a, VA = fit(first)
    HB, b, VB = fit(last)
    K = swap(first,last,(a+b).by(1,2))
    require((a-b).square().hi < abs(K).lo)
    pooled = (a.by(HA)+b.by(HB)).by(1,HA+HB)
    cost = abs(K).by(HA*HB,HA+HB)
    exact_gap = loss(missing,pooled)
    baseline = VA + VB + loss(missing,a) + abs(K).by(HB)
    upper = VA + VB + exact_gap + cost
    require(upper.hi < baseline.lo)
    rows = [(n,fit(row(n,1))[2]) for n in range(M,N+1)]
    k, peak = max(rows, key=lambda pair: pair[1].lo)
    require(all(v.hi < peak.lo for n,v in rows if n != k))
    require(peak.hi < upper.lo)
    print(f"Disjoint S_{M} and S_{N}, uncovered m={missing}")
    print(f"  1e6 gap loss at pooled fit={exact_gap.by(10**6).show()}  1e6 J={cost.by(10**6).show()}")
    print(f"  1e6 bound at first slope={baseline.by(10**6).show()}")
    print(f"  1e6 bound (10)={upper.by(10**6).show()}  max 1e6 V_R={peak.by(10**6).show()} at R={k}")


def demo(M, d):
    S = row(M, d)
    H, b, V = fit(S)
    E, J, depth = tree(S)
    same(V, E)
    require(0 < V.lo <= V.hi < J.lo and J.square().hi < V.square().by(2*depth-1).lo)
    t = (b+CENTER).by(1,2)
    delta = abs(b-CENTER)
    P = delta.square().by(H)
    L = sum((abs(z(m)-t).by(m*m) for m in S), ZERO)
    W = delta*(L+delta.by(H,2))
    exact = loss(S,CENTER)
    same(V+P, exact)
    require(P.hi < W.lo and (W-P).square().hi < (P*V).lo)
    require(exact.hi < (V+W).lo and (V+W).hi < exact.by(3,2).lo)
    radius = next(n for n in range(M+1) if (n+1)**5 > M**2)
    changes = []
    for N in range(M-radius,M+radius+1):
        extrapolation(M, N, d)
        changes.append((N,fit(row(N, d))[2]))
    k, peak = max(changes, key=lambda pair: pair[1].lo)
    require(all(val.hi < peak.lo for n,val in changes if n != k))
    print(f"M={M}, d={d}, m={S[0]}..{S[-1]}, n={len(S)}, H={H}, depth={depth}")
    print(f"  1e6 V={V.by(10**6).show()}  1e6 T={J.by(10**6).show()}")
    print(f"  1e6 loss(c)={exact.by(10**6).show()}  1e6 (V+W)={(V+W).by(10**6).show()}")
    print(f"  N={M-radius}..{M+radius}: max 1e6 V_N={peak.by(10**6).show()} at N={k}")


if __name__ == "__main__":
    CAP = 16*end(27)**3//15
    PS = primes(CAP)
    print(f"{len(PS)} completely split primes in (23,{CAP}].")
    for M, d in ((12, 1), (24, 1), (24, 3)):
        demo(M, d)
    gap()
    for m in range(24, end(24)):
        if (z(m)-CENTER).lo > 0 and (z(m+1)-CENTER).lo > 0:
            A, B = (m,), (m+1,)
            K = swap(A,B,(z(m)+z(m+1)).by(1,2))
            require(abs(K).lo > 0)
            same(swap(A,B,CENTER),ZERO)
            print(f"m={m},{m+1} both above c, K(c)=0, 1e12 K(mid)={K.by(10**12).show()}")
            break
    else:
        raise ArithmeticError("no same-sign pair found")
    print("All interval checks passed.")
