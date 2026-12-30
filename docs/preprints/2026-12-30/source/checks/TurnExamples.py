"""Finite examples for The Prime Orb. Standard library, Python 3.10+."""
from fractions import Fraction as Q
from itertools import permutations
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

def mul(g,h):
    return tuple(g[j] for j in h)

def moved(g):
    return sum(i!=j for i,j in enumerate(g))

def energy(g):
    # Compare the permutation matrices column by column.
    return sum(2*sum(x!=y for x,y in zip(mul(g,h),mul(h,g))) for h in swaps)

group = list(permutations(range(3)))
swaps = [h for h in group if moved(h)==2]
for g in group:
    n = moved(g)
    assert energy(g) == 6*n
    assert moved(mul(g,g)) == n*(n-2) == 3*max(n-2,0)
    assert Q(energy(mul(g,g)),36) == (Q(1,2) if n==3 else 0)
print("All six permutations. Squared energy divided by 36 gives 0, 0, 1/2.")

def roots(p):
    return [x for x in range(p) if (x**3-x-1)%p==0]

def count(p,t):
    # For t = 1, 2 solve 4tp = (2tx+y)^2 + 23y^2.
    cap = isqrt(4*t*p//23)
    ans = []
    for y in range(-cap,cap+1):
        d = 4*t*p-23*y*y
        r = isqrt(d)
        if r*r == d:
            for z in {r,-r}:
                if (z-y)%(2*t)==0:
                    ans.append(((z-y)//(2*t),y))
    return ans

def twice(u,v):
    return 2*u*u+3*u*v+4*v*v

primes = [p for p in range(2,1001) if all(p%a for a in range(2,isqrt(p)+1))]
turns = []
for p in primes:
    if p==23:
        continue
    n = len(roots(p))
    if n==0:
        turns.append(p)
    if p<=23:
        continue
    A,B = count(p,1),count(p,2)
    assert (len(A),len(B)) == {3:(4,0),1:(0,0),0:(0,2)}[n]
    assert Q(3*len(B),2) == 3*int(n==0)
    for a,b in B:
        u,v = -2*b,a+b
        assert u%2==0 and twice(u,v)==2*p and (v+u//2,-u//2)==(a,b)
    residues = [{k%p for k in row} for row in [(0,),(-5,-3,3,5),(-10,-6,6,10)]]
    assert len(set.union(*residues))==9
assert roots(5)==[2] and not roots(13) and roots(59)==[4,13,42]
assert twice(3,4)==118 and not count(59,2) and (5,2) in count(59,1)
assert twice(-6,1)==58 and (-2,3) in count(29,2)
print("Cubic roots, both representation counts and residue sets at",len([p for p in primes if p>23]),"primes above 23 through 1000.")
print("29 has even first coordinate. 59 splits despite the odd representation (3,4).")

partial = [0]
for n in range(1,24):
    a = pow(n,11,23)
    partial.append(partial[-1]+({0:0,1:1,22:-1}[a]))
assert min(partial)==0 and max(partial)==5 and partial[-1]==0 and partial[1]==1
terms = []
for p in turns:
    j,n = 1,p
    while n<=47:
        if j%3:
            terms.append(p)
        n *= p
        j += 1
assert terms==[2,2,2,2,3,3,13,29,31,41,47]

def reduced(n,d):
    # Logarithm of n/d for 1 <= n/d <= 2, with a geometric upper tail.
    x = Q(n-d,n+d)
    assert 0<=x<=Q(1,3)
    k=14
    lower=sum(2*x**(2*j+1)/(2*j+1) for j in range(k))
    return lower,lower+2*x**(2*k+1)/((2*k+1)*(1-x*x))

def logarithm(n):
    k=n.bit_length()-1
    return tuple(k*a+b for a,b in zip(reduced(2,1),reduced(n,2**k)))

assert 3*logarithm(prod(terms))[0] > Q(6569,100)
assert Q(6569,100)-Q(15,2)-47-logarithm(48)[1] > 7
assert 7**2>48 and reduced(48,47)[0]>Q(1,250)
print("All 23 character sums. The prime power sum through 47 exceeds 65.69.")
print("After the subtractions the lower bound exceeds 7. The interval is longer than 1/250.")
