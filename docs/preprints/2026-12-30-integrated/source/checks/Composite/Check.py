"""Finite checks for the composite sum. Run Python 3 with assertions enabled."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import isqrt

if not __debug__:
    raise RuntimeError("Checks require Python assertions.")
N = 20000

def count(a):
    # 4 a Q_a(x,y) = (2 a x + y)^2 + 23 y^2.
    out = [0] * (N + 1)
    Y = isqrt(4*a*N//23)
    for y in range(-Y, Y+1):
        U = isqrt(4*a*N-23*y*y)
        for u in range(-U, U+1):
            if (u-y) % (2*a) == 0:
                out[(u*u+23*y*y)//(4*a)] += 1
    assert out[0] == 1 and all(x % 2 == 0 for x in out[1:])
    return out

r, s = count(1), count(2)
A = [i//2+j for i,j in zip(r,s)]
C = [(i-j)//2 for i,j in zip(r,s)]
assert (r[1],s[1],A[1],C[1]) == (2,0,1,1)
assert all(3*r[n] == 2*A[n]+4*C[n] for n in range(1,N+1))

P = [True]*(N+1)
P[0] = P[1] = False
for p in range(2,isqrt(N)+1):
    if P[p]:
        for n in range(p*p,N+1,p):
            P[n] = False
primes = [p for p in range(2,N+1) if P[p]]
res = {i*i % 23 for i in range(1,23)}
def chi(p):
    return 0 if p % 23 == 0 else (1 if p % 23 in res else -1)

# Recover the character of each prime power. Use roots for small p and
# actual form counts for larger p. Check multiplicativity and EACH log p.
def power(p,j):
    if p == 23:
        return 1,1
    tau = C[p]
    if tau == 2:
        return 2,2
    if tau == -1:
        return 2,2 if j%3 == 0 else -1
    assert tau == 0 and A[p] == 0
    return (0,0) if j%2 else (2,2)

counts = Counter()
trace_pairs = 0
S = 0
L = 0
for p in primes:
    assert A[p] == 1+chi(p)
    if p == 23:
        assert A[p] == C[p] == 1
    elif p <= 500:
        rhs = [(x**3-x-1) % p for x in range(p)]
        roots = rhs.count(0)
        expected = {3:(2,2),1:(0,0),0:(2,-1)}[roots]
        assert (A[p],C[p]) == expected
        if p != 2:
            ordinates = Counter(y*y % p for y in range(p))
            cardinality = 1+sum(ordinates[z] for z in rhs)
            omega = (-1)**((p+1-cardinality)%2)
            assert omega == 1-2*(roots == 0)
            counts[roots] += 1
            for k in range(1,min(p-1,N//p)+1):
                assert r[p*k] == s[k]+r[k]*chi(p)+(r[k]-s[k])*omega
                trace_pairs += 1
    if p*p <= N:
        a,c = power(p,2)
        assert 3*r[p*p] == 2*a+4*c+6*chi(p)
        if p != 23:
            assert c == C[p]+1-chi(p)
            assert r[p*p] == 2+4*(C[p] == 2)
        S += 1
    for n in range(p,N+1,p):
        k, j, a_sum, c_sum = n,0,0,0
        while k%p == 0:
            j += 1
            k //= p
            a,c = power(p,j)
            a_sum += a*A[k]
            c_sum += c*C[k]
        assert (a_sum,c_sum) == (j*A[n],j*C[n])
        if j == 1:
            assert (A[n],C[n]) == (A[p]*A[k],C[p]*C[k])
        # Proper divisors exclude k=1. Compare coefficients of
        # -delta/12 at log p, i.e. A and C enter with 2 and 4.
        proper = 2*a_sum+4*c_sum-(2*a+4*c if k == 1 else 0)
        full = 3*j*r[n]
        assert proper == full-(2*a+4*c if k == 1 else 0)
        if n == p:
            assert proper == 0
        if n == p*p:
            assert proper - 6*chi(p) == 3*r[n]
        L += 1
print(f"Forms through {N}, {len(primes)} primes, {S} prime squares including 23^2.")
print(f"Logarithmic convolution and proper terms at {L} pairs (n,p) with p|n.")
print(f"Odd good primes through 500 by 3,1,0 roots: {[counts[k] for k in (3,1,0)]}.")
print(f"Trace identities on {trace_pairs} pairs (p,k) with k<p and pk<={N}.")

# Formal S3 x C2 unramified splitting. Enumerate cosets of the cyclic
# decomposition group and form all local Frobenius powers.
G = list(product(permutations(range(3)), range(2)))
I = G[0]
def mul(x,y):
    return tuple(x[0][j] for j in y[0]), x[1]^y[1]
def inv(x):
    return tuple(x[0].index(j) for j in range(3)), x[1]
def pw(x,j):
    y = I
    for _ in range(j):
        y = mul(y,x)
    return y
assert sum(g[0] == I[0] for g in G) == 2
for g in G:
    f = next(j for j in range(1,13) if pw(g,j)==I)
    representatives = []
    seen = set()
    for v in G:
        if v not in seen:
            representatives.append(v)
            seen.update(mul(v,pw(g,j)) for j in range(f))
    assert len(representatives)*f == 12
    for j in range(1,13):
        E = Counter()
        for v in representatives:
            e = mul(mul(v,pw(g,j)),inv(v))
            E[e] += f
        assert sum(E.values()) == 12
        assert sum(E[e] for e in G if e[0] == I[0]) == 12*(pw(g,j)[0] == I[0])
print("All 144 unramified group/power cases give the claimed weighted coefficient.")

# Strict cutoffs, tested independently of asymptotics.
q, cutoff = 2,17
assert cutoff >= (2*q)**2
def window(p,j,X):
    return Q(1,2*q) < Q(p**j,X) < 2*q
assert window(17,2,289) and 17**2 > cutoff and not 17 > cutoff
assert window(19,1,19) and 19 > cutoff
for p in primes:
    for j in range(1,6):
        if window(p,j,2*q):
            assert p <= cutoff
# Exact model of the two untruncated endpoints at the switch.
R = Q(16,15)**8
E = Q(103,100)
H = Q(11,10)
assert R*E*H < 2
X, Y0 = 1009*40, 40
assert P[X//Y0]
assert Q(X,1009) == Y0 and Q(X,1009)*H > Y0
switch = [p for p in primes if X < p*Y0 <= X*H]
assert switch and all(Q(X,p)<Y0<=Q(X,p)*H for p in switch)
pairs = [(p,k) for p in range(X//Y0+1,int(R*E*H*X/2)+1) if all(p%d for d in range(2,isqrt(p)+1)) for k in range(2,2*Y0)
         if X < p*k < R*E*H*X]
assert pairs and all(k<p<X for p,k in pairs)
assert len(pairs) == len({p*k for p,k in pairs})
print(f"Exact rationals with X={X}, Y0={Y0} give {len(switch)} switching primes and {len(pairs)} distinct products.")
print("All finite checks passed.")

