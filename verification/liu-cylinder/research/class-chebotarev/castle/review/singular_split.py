"""Reviewer check: F^2 decouples, F^2(P,Q) = (G(P), H(Q)) with G(P) = exp(L exp(-L P)), H conjugate to G by
phi(P) = exp(-L P).  From (1,1): the even P-chain is the G-orbit of 1, the odd P-chain is the G-orbit of
exp(L) = G(0).  1 and 0 are the two singular (asymptotic) values of G.  So an F-cycle is a PAIR of G-cycles,
one per singular value, and eps = (-1)^{N_-} over one F-period is the product of the two per-G-cycle parities,
each raised to the number of times that G-cycle is traversed in one F-period.
Test: on castle_map pixels with F-period 4, compare the G-cycles of the two singular orbits."""
import numpy as np, cmath, math, collections, json
d=np.load('../castle_map.npz'); per=d['period']; nn=d['nneg']; x0,x1,y0,y1=d['extent']; H,W=per.shape
xs=np.linspace(x0,x1,W); ys=np.linspace(y1,y0,H)
def G(L,P): return cmath.exp(L*cmath.exp(-L*P))
def cyc(L,P,n=6000):
  try:
    for _ in range(n): P=G(L,P)
    orb=[P]
    for k in range(1,300):
        P=G(L,P)
        if abs(P-orb[0])<1e-9*(1+abs(orb[0])): return orb
        orb.append(P)
    return None
  except OverflowError: return None
def eps_of(L,orb):
    N=0
    for P in orb:
        for z in (-L*P, L*cmath.exp(-L*P)):
            y=z.imag
            if y!=0 and math.sin(y)/y<0: N+=1
    return N
rng=np.random.default_rng(0); out=collections.Counter(); ex=[]
for p,parity in ((4,1),(4,0),(6,1),(6,0)):
    idx=np.argwhere((per==p)&(nn%2==parity)); idx=idx[rng.choice(len(idx),min(150,len(idx)),replace=False)]
    for (r,c) in idx:
        L=complex(xs[c],ys[r]); A=cyc(L,1+0j); B=cyc(L,cmath.exp(L))
        if A is None or B is None: out[(p,parity,'unresolved')]+=1; continue
        same=min(abs(B[0]-a) for a in A)<1e-7
        out[(p,parity,'same G-cycle' if same else 'different G-cycles', len(A), len(B))]+=1
        if len(ex)<6 and not same: ex.append(dict(L=[L.real,L.imag],mA=len(A),mB=len(B),NA=eps_of(L,A),NB=eps_of(L,B)))
for k,v in sorted(out.items(),key=lambda kv:str(kv[0])): print(k,v)
print(ex)
json.dump({str(k):v for k,v in out.items()},open('singular_split.json','w'),indent=1)
