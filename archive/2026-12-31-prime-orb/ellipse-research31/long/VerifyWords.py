"""Exact C3 label, rational word and logarithmic-derivative comparison."""
import hashlib,json,pathlib
from math import factorial
from fractions import Fraction
from collections import defaultdict
from Verify import ellipse
from VerifyDelay import sieve

H=32
N=50000
a,m=ellipse(2*H)
fact=sieve(N)
omega=[sum(f.values()) for f in fact]
cards={}
for n in range(2,2*H):
    e=fact[n].get(5,0)
    t=n//(5**e)
    # Recover Q0/2 and Q1/2, independent of the colored word multiplication.
    x=(m[t]+2*a[t])//3
    y=(m[t]-a[t])//3
    assert x>=0 and y>=0
    mult=5**(e%2)
    assert (-1)**e*mult*(x+2*y)==m[n]-(5*m[n//5] if n%5==0 else 0)
    assert (-1)**e*mult*(x-y)==a[n]-(5*a[n//5] if n%5==0 else 0)
    if x+y:cards[n]=(mult*x,mult*y)
# A hard cutoff below 2H is used only for the finite formal identity.
def derivative(row):
    b=[0]*(N+1)
    for n in range(1,2*H):
        b[n]=row[n]-(5*row[n//5] if n%5==0 else 0)
    ell=[b[i]*omega[i] for i in range(N+1)]
    for i in range(1,N+1):
        if ell[i]:
            for j in range(2,min(2*H,1+N//i)):
                ell[i*j]-=ell[i]*b[j]
    return ell
e0,e1=derivative(m),derivative(a)
word={1:(1,0)}
sums=defaultdict(Fraction)
layers=[]
for r in range(1,N.bit_length()+1):
    nxt={}
    for n,(x,y) in cards.items():
        for d,(u,v) in word.items():
            if d*n>N:continue
            k=d*n
            c,e=nxt.get(k,(0,0))
            nxt[k]=(c+x*u+2*y*v,e+x*v+y*u+y*v)
    for k,(u,v) in nxt.items():
        sums[k]+=Fraction((-1)**(r+1+fact[k].get(5,0))*3*v*omega[k],r)
    if not nxt:break
    layers.append(len(nxt))
    word=nxt
for k in range(1,N+1):assert e0[k]-e1[k]==sums.get(k,0)
print(json.dumps(dict(sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
  input_form_bound=2*H-1,integer_cutoff=N,active_slots=len(cards),distinct_products_by_length=layers,
  nonzero_count=sum(x!=y for x,y in zip(e0,e1)),scope='Hard cutoff H=32 with slots <64, exact labels. Omega replaces log as a completely additive derivation. Formal identities only.'),indent=2))
