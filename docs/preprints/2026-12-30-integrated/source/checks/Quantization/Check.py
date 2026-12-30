"""Exact local clock comparison. Requires python-flint 0.9.0 and Reference.json."""
import ast
import json
from math import factorial, gcd
from pathlib import Path
from flint import fmpq as Q, fmpq_poly as P

if not __debug__:
    raise RuntimeError("Enable assertions")

s, one = P([0, 1]), P([1])
a = 1 + s
M = 20
N = 2*M + 2


def read_pair(text, r=1):
    """Parse the archived arithmetic as a pair of polynomials over Q."""
    def rec(x):
        if isinstance(x, ast.Name):
            return {"s": s, "r": P([r])}[x.id], one
        if isinstance(x, ast.Constant) and type(x.value) is int:
            return P([x.value]), one
        if isinstance(x, ast.UnaryOp) and isinstance(x.op, ast.USub):
            p, q = rec(x.operand)
            return -p, q
        if not isinstance(x, ast.BinOp):
            raise ValueError(text)
        p, q = rec(x.left)
        if isinstance(x.op, ast.Pow):
            assert isinstance(x.right, ast.Constant) and 0 <= x.right.value <= 100
            return p**x.right.value, q**x.right.value
        u, v = rec(x.right)
        if isinstance(x.op, ast.Add):
            return p*v+q*u, q*v
        if isinstance(x.op, ast.Sub):
            return p*v-q*u, q*v
        if isinstance(x.op, ast.Mult):
            return p*u, q*v
        if isinstance(x.op, ast.Div):
            assert u
            return p*v, q*u
        raise ValueError(text)
    return rec(ast.parse(text, mode="eval").body)


def power_coefficient(f, exponent, n):
    """Use f h' = exponent f' h, h=f^exponent, f(0)=1."""
    assert f[0] == 1
    h = [one]
    for k in range(1,n+1):
        h.append(sum(((exponent+1)*j-k)*f[j]*h[k-j] for j in range(1,k+1))/k)
    return h[n]


def v2(x):
    x = int(x)
    assert x > 0
    return (x & -x).bit_length()-1


# Ordinary coefficients from (1+z+T)T' and F'=T'(1-aF).
T = [P(),P()]
F = [P(),P()]
for k in range(1,N):
    source = 2**k * a**(k-1) / factorial(k)
    term = sum(j*T[j]*T[k+1-j] for j in range(2,k))
    T.append((source-k*T[k]-term)/(k+1))
    term = sum(j*T[j]*F[k+1-j] for j in range(2,k))
    F.append(T[k+1]-a*term/(k+1))
    assert T[k+1](1) == Q(2**k,factorial(k+1))
phi = F[2:]
assert phi[0] == 1
for j, f in enumerate(phi[1:],1):
    # The weighted condition for phi(2z).
    val = j + v2(abs(int(f.numer().content()))) - v2(f.denom())
    assert val >= j//2+1+j%2

# Lagrange inversion for 1/g. The odd powers give the clock.
gamma = [P([2])]
for m in range(1,M+1):
    h = power_coefficient(phi, Q(1-2*m,2), 2*m)
    gamma.append(2*(-1)**m*h/(1-2*m))
# Scaled q coefficients from 4/Gamma^2.
c = [power_coefficient([f/2 for f in gamma],Q(-2),j) for j in range(M+1)]
assert c[1] == -(s+2)/3

# Compute the classical fold independently from L=mu exp(-mu),
# mu=exp(2z). Its series is (1-exp(2z-exp(2z)+1))/2.
ex = [one]
for k in range(1,N+1):
    ex.append(-sum((Q(2**j,factorial(j-1))*ex[k-j] for j in range(2,k+1)),P())/k)
tower_phi = [-p/2 for p in ex[2:]]
assert all(p(1) == q(0) for p,q in zip(phi,tower_phi,strict=True))
ref = json.loads(Path(__file__).with_name("Reference.json").read_bytes())
assert len(ref["dottie"])==8 and len(ref["tower"])==12 and len(ref["dottie_q"])==9
for row in ref["dottie_q"]:
    n = row["n"]
    for r in range(1,12):
        p,q = read_pair(row["q_n"],r)
        assert p*a**(2*n-2) == q*c[n-1]*(a*r)**n

print("m D_m tower_denominator quotient v2")
for m in range(1,M+1):
    f = gamma[m]
    assert sum((2*m-j)*c[j]*gamma[m-j] for j in range(m+1)) == 0
    assert v2(c[m].denom()) <= m-1
    D = int(f.denom())
    num = f.numer()
    assert [k for k,b in enumerate(num.coeffs()) if int(b)%2] == [m]
    h = power_coefficient(tower_phi,Q(1-2*m,2),2*m)
    tower = (2*(-1)**m*h/(1-2*m))(0)
    assert f(1) == tower
    d = int(tower.denominator)
    assert v2(D) == v2(d) == 2*m-1-m.bit_count()
    assert d*gcd(D,int(num(1))) == D
    if m <= 8:
        row = ref["dottie"][m-1]
        assert row["m"]==m and row["content_denominator"]==D and row["quotient"]==D//d
        for key, poly in [("primitive_numerator", f*D), ("a_m",c[m]), ("beta_m",f)]:
            p,q = read_pair(row[key])
            assert p*(1 if key=="primitive_numerator" else a**(2*m))==q*poly
    if m <= 12:
        row = ref["tower"][m-1]
        p,q = read_pair(row["beta_m"])
        assert row["m"]==m and row["reduced_denominator"]==d and p==q*tower
    print(m, D,d,D//d,v2(d))

# The even reciprocal terms give a b(E), written first in X.
b = [phi[1]/2]
for k in range(1,4):
    b.append((-1)**(k+1)*power_coefficient(phi,-k,2*k+1)/(2*k))
# E/a^2=X+c1 X^2+c2 X^3+...
b[3] -= 2*c[1]*b[2]+(c[2]-2*c[1]**2)*b[1]
b[2] -= c[1]*b[1]
assert b[0]==s/3
assert b[1]==(s**3+6*s**2+12*s-18)/135
assert b[2]==-(2*s**5+4*s**4+4*s**3-10*s**2-145*s+147)/1890
for k, p in enumerate(b):
    print("a^"+str(2*k+1),"b_"+str(k),"=",p)
print("Exact clock comparison passed.")

# For the displayed decimals, enclose the real root by signs at rational endpoints.
from flint import arb, ctx
ctx.prec = 512
den = 10**45
left = 739085133215160641655312087673873404013411758
d0, d1 = arb(Q(left,den)), arb(Q(left+1,den))
assert d0.cos() > d0 and d1.cos() < d1
d = d0.union(d1)
S = d.sin()
A = S+1
def value(P):
    y = arb(0)
    for f in reversed(P.coeffs()):
        y = y*S+arb(f)
    return y
print("d",d.str(24),"s",S.str(24),"y*",(-S).exp().str(24))
print("C*", (4*arb.pi()**2/A*(-S).exp()).str(24))
for m in range(1,9):
    print("B",2*m-1,(arb.pi()*value(gamma[m])/A**(2*m)).str(24))
for k in range(4):
    print("b",k,(value(b[k])/A**(2*k+1)).str(24))

