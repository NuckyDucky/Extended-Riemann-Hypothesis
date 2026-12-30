"""Separate finite spot checks for the revised edition. Standard library only."""
from collections import Counter
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")
getcontext().prec = 55

# Classify by quadratic character and, when even, test whether X^p=X
# in the cubic residue algebra. No tau table, gcd or B recurrence is used.
def mark(p):
    if p != 2 and pow(-23, (p-1)//2, p) != 1:
        return 0
    def multiply(a, b):
        x,y,z = a
        u,v,w = b
        m = y*w+z*v
        n = z*w
        return ((x*u+m)%p,(x*v+y*u+m+n)%p,(z*u+y*v+x*w+n)%p)
    r = 1,0,0
    a = 0,1,0
    for digit in bin(p)[2:]:
        r = multiply(r,r)
        if digit == "1":
            r = multiply(r,a)
    return -2 if r==a else 1

bound = 2**20
sieve = bytearray([1])*(bound+1)
for p in range(2,isqrt(bound)+1):
    if sieve[p]:
        sieve[p*p::p] = bytes((bound-p*p)//p+1)
primes = [p for p in range(2,bound+1) if sieve[p]]
lower,upper = D('4.5').exp(),D('13.5').exp()
window = [p for p in primes if lower <= p <= upper]
assert (len(window),window[-1])==(58718,729413)
values = [(p,mark(p)) for p in primes if p != 23]
assert Counter(v for _,v in values)=={1:27316,0:41090,-2:13618}
print("Unramified prime counts and N=9 support verified.")

# Compute the integral on each gap, then charge the isolated terminal
# prefix to infinity. Decimal values are cross-checks, not intervals.
def costs(letters):
    v = 0
    z = W = E = D(0)
    for i,(p,s) in enumerate(letters):
        p = D(p)
        v += s
        z += s*p.sqrt()*p.ln()
        last = i+1==len(letters)
        q = D(10**6 if last else letters[i+1][0])
        W += 2*abs(v)*(1/p.sqrt()-1/q.sqrt())
        E += z*z*(1/(p*p)-(0 if last else 1/(q*q)))
    return W,E,z

for lo,hi,n,h,W,E in [
    (481207,481379,6,3,'99.9845','99.9746'),
    (995573,996631,48,14,'96.0013','99.8451'),
    (972533,994337,768,42,'95.8423','98.0286'),
    (633497,777137,5280,102,'99.4044','88.0960'),
    (168269,484361,12471,137,'99.2759','59.6344')]:
    letters = [(p,s) for p,s in values if s and lo<=p<=hi]
    assert len(letters)==n
    pref = []
    v = 0
    for _,s in letters:
        v += s
        pref.append(abs(v))
    assert max(pref)==h and min(pref[:-1])>0 and pref[-1]==0
    w,e,z = costs(letters)
    cuts = [0]+[i for i in range(1,n) if i%3]+[n]
    separated = [costs(letters[i:j]) for i,j in zip(cuts,cuts[1:])]
    saved = [round(100*(1-a/sum(x[k] for x in separated)),4) for k,a in enumerate((w,e))]
    assert saved == [D(W),D(E)] and abs(z)>1
    print(lo,hi,len(separated),round(z,8),*saved)

def valid(x,y,w,m):
    for i,c in enumerate(w):
        x += {'C':1,'S':-2,'T':0}[c]
        if not (int(i<len(w)-1)<=x<=m):
            return False
    return x==y
def library(m,words):
    for x,y in product(range(m+1),repeat=2):
        if x or y:
            assert any(valid(x,y,a+b,m) for a,b in product(words,repeat=2))
library(12,"T C CCC CCCCC CCCCCC SS SSCS SSSCS".split())
for m in range(5,50):
    H = (m+1)//2
    a = isqrt(H-1)+1
    b = (H+a-1)//a
    S = set(range(0,H,a)) | set(range(H-a+1,H+1))
    assert 1 not in S
    words = ["T"]+["C"*x for x in S if x]+["S"*(x//2)+"CS"*(x%2) for x in S if x]
    assert max(map(len,words))==H and len(words)<=2*a+2*b-1
    library(m,words)
print("Verified the eight-piece library and the general construction for 5 through 49.")

def conv(a):
    b = [0]*(2*len(a)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(a):
            b[i+j] += x*y
    return b
def energy(a):
    # Direct triangular pass, using a denominator doubled at each step.
    e = t = 0
    for j,x in enumerate(a):
        e = 2*e + (x*x<<j) + 2*x*t
        t += x<<j
    return F(e,1<<(len(a)-1))
def show(x):
    return D(x.numerator)/D(x.denominator)
P=Q=[1]
for n in range(1,12):
    P,Q=P+Q,P+[-x for x in Q]
    if n not in (3,11):
        continue
    B=[1,-1]*(2**(n-1))
    if n==3:
        assert [energy(a) for a in (Q,B,conv(Q),conv(B))]==[F(523,64),F(199,64),F(755321,8192),F(951473,8192)]
    A=[1]+Q
    C=[1]+B
    ratios=show(energy(A)/energy(C)),show(energy(conv(A))/energy(conv(C)))
    if n==3:
        assert round(ratios[1],8)==D("1.65442756")
    else:
        assert [round(x,10) for x in ratios]==[D("2.9969409766"),D("0.0029460384")]
    print(len(A),*[round(x,12) for x in ratios])

def B(k):
    return F(comb(2*k,k),4**k)
for M in (1,2,4,9,16,100,121,225):
    pole=sum((B(i)*B(i+4)/(i+5) for i in range(M)),F(0))
    assert 9*pole==4*M*B(M)*B(M+4)
    assert 3*pole/(2*B(4)) <= F(256,315)<F(5,6)
assert 3**3*F(15,16)**2*F(69,100)/936 > F(1,4)**3
assert F(1,11)-F(1,12)==F(1,132)>F(1,144)
w=[F(v,400) for v in (2,2,2,9,9,9,9,8) for _ in range(8)]
assert sum(w)==1 and sum(t*t for t in w)==F(1,50)
assert [3*(F(1,50)+F(49,50)*F(1,50)**j) for j in range(3)]==[3,F(297,2500),F(7647,125000)]
print("Exact checks of the pole coefficient, exponent saving and recursive prices passed.")
