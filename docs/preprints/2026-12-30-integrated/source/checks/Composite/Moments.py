"""Independent normalizations, evaluated numerically. Requires mpmath."""
import mpmath as mp
from itertools import combinations
from math import isqrt

mp.mp.dps = 60
h = mp.mpf("0.5")
rho = mp.mpf(16)/15
beta = mp.log(rho)
D = [-1,-1,0,1,2,3]
# Invert prod 1/(s+a) by partial fractions. The pole at 1 has order 2.
c = {a: 1/mp.fprod(b-a for b in D if b!=a) for a in range(4)}
u = 1/mp.fprod(1+a for a in range(4))
v = -u*mp.fsum(1/mp.mpf(1+a) for a in range(4))
coeff = [24*(-1)**k*mp.fsum(rho**(sum(D)-sum(sub)) for sub in combinations(D,k))
         for k in range(7)]
def basis(t):
    return (v+u*t)*mp.exp(t)+mp.fsum(c[a]*mp.exp(-a*t) for a in c)
coeff += [0,0]
coef = [coeff[i] - (2*coeff[i-1] if i else 0) + (coeff[i-2] if i>1 else 0)
        for i in range(9)]
def J(t):
    return mp.fsum(coef[k]*basis(t-k*beta) for k in range(9) if k*beta<t)
def transform(s):
    z = s-1
    return 24*(mp.exp(z*beta)-1)**2*mp.fprod(
        (mp.exp(z*beta)-rho**a)/(z-a) if z!=a else beta*rho**a for a in D)
# Integrate separately between knots with a fixed Gauss rule.
nodes, weights = mp.gauss_quadrature(24,"legendre")
quad = []
for j in range(8):
    for x,w in zip(nodes, weights):
        t = (j+(1+x)*h)*beta
        quad.append((t,w*h*beta*J(t)))
def integrate(f):
    return mp.fsum(w*f(t) for t,w in quad)
errors = []
for s in (0,h,1,2,3,4,mp.mpc("0.7","9")):
    errors.append(abs(integrate(lambda t: mp.exp((s-1)*t))-transform(s)))
errors.extend([abs(integrate(lambda t:t)), abs(J(9*beta))])
assert max(errors)<mp.mpf("1e-47")
print("J moments including removable values. Largest absolute error",mp.nstr(max(errors),6))
print("Gamma_J",mp.nstr(transform(h),19),"R",mp.nstr(rho**8,17))
# Integrate the two elementary windows in opposite orders, using all knots.
for q in [mp.mpf("1.25"),mp.mpf(2),mp.mpf(3)]:
    knots = sorted(set([1,2,q,2*q]))
    phi = lambda t: 2*max(0,min(1,q/t)-max(h,1/t))
    m0 = mp.quad(lambda x:phi(x)/x,knots)
    m1 = mp.quad(phi,knots)
    assert abs(m0*m1-2*(q-1)*mp.log(2)*mp.log(q))<mp.mpf("1e-51")
print("W0(1) matched ordinary-measure autocorrelation at q=1.25,2,3.")
# Compute central values by the two halves of the theta integrals.
N = 100
def counts(a):
    return [sum(a*x*x+x*y+(6//a)*y*y==n for x in range(-13,14)
                for y in range(-8,9)) for n in range(N+1)]
A,B = counts(1), counts(2)
res = {x*x % 23 for x in range(1,23)}
chi = lambda n: (0 if n%23==0 else 1 if n%23 in res else -1)
Z = mp.zeta(h)
L = 2*mp.fsum(chi(n)*mp.gammainc(3*h/2,mp.pi*n*n/23,mp.inf)/mp.sqrt(n)
              for n in range(1,N+1))/mp.gamma(3*h/2)
C = mp.fsum((A[n]-B[n])*mp.gammainc(h,2*mp.pi*n/mp.sqrt(23),mp.inf)/mp.sqrt(n)
            for n in range(1,N+1))/mp.gamma(h)
delta = mp.findroot(lambda x:x-mp.cos(x), h)
kappa = (Z-1-delta*(Z*L-1+C-1)/3)/2
assert abs(L-mp.dirichlet(h,[chi(j) for j in range(23)]))<mp.mpf("1e-45")
assert kappa < -h/2
print("Theta series truncated after 100 terms")
for k,z in [("L(1/2,chi)",L),("D_C(1/2)",C),("kappa_*",kappa)]:
    print(k,mp.nstr(z,17))
print("Numerical checks only. No bound on omitted terms is asserted.")

