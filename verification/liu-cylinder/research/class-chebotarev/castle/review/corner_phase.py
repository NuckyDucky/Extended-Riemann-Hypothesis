"""Reviewer check: where do the Q8 corners land?  Start (g, 1) for g in {1, i, -1, -i, j, -j, k, -k}, L in C_i.
Predictions: (a) +-j, +-k land on exactly the same slice state (they are U(1)-turns of each other and the turn
fixes the slice pointwise) -> any four-point test using two of them has gap <= 0 (zero_pair_gap).
(b) The slice corners 1, i, -1, -i can lock onto DIFFERENT phases of one attracting p-cycle; then the four limit
states are four vertices of the cycle and the gap is a property of the cycle geometry + phase offsets."""
import numpy as np, math, cmath, json
def qmul(a,b):
    a0,a1,a2,a3=a; b0,b1,b2,b3=b
    return np.array([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0])
def qexp(q):
    a=q[0]; v=q[1:]; r=float(np.linalg.norm(v))
    if not math.isfinite(r) or not math.isfinite(a): return np.full(4,np.nan)
    s=1.0 if r==0 else math.sin(r)/r
    return math.exp(min(a,700))*np.concatenate([[math.cos(r)],s*v])
def run(L,P,Q,n):
    Lq=np.array([L.real,L.imag,0,0.])
    for _ in range(n):
        P,Q=qexp(qmul(Lq,Q)),qexp(qmul(-Lq,P))
        if not (np.all(np.isfinite(P)) and np.all(np.isfinite(Q))): break
    return P,Q
def gap(X):
    d=lambda u,v: np.linalg.norm(X[u]-X[v])
    return d(0,2)+d(1,3)-max(d(0,1)+d(2,3), d(0,3)+d(1,2)), d(0,2)+d(1,3)
E=lambda v: np.array(v,float)
corn={'1':E([1,0,0,0]),'i':E([0,1,0,0]),'-1':E([-1,0,0,0]),'-i':E([0,-1,0,0]),'j':E([0,0,1,0]),'-j':E([0,0,-1,0]),'k':E([0,0,0,1]),'-k':E([0,0,0,-1])}
rng=np.random.default_rng(2); rows=[]; jk_max=0
for t in range(300):
    L=complex(rng.uniform(-1.2,1.2),rng.uniform(0.05,1.3))
    fin={g:run(L,c.copy(),E([1,0,0,0]),3000) for g,c in corn.items()}
    if not all(np.all(np.isfinite(np.concatenate(v))) for v in fin.values()): continue
    S={g:np.concatenate(v) for g,v in fin.items()}
    jk=max(np.linalg.norm(S[a]-S['j']) for a in ('-j','k','-k')); jk_max=max(jk_max,jk)
    # period of the slice cycle reached from (1,1)
    P,Q=run(L,E([1,0,0,0]),E([1,0,0,0]),3000); X0=np.concatenate([P,Q]); p=0
    for m in range(1,257):
        P,Q=run(L,P,Q,1)
        if np.linalg.norm(np.concatenate([P,Q])-X0)<1e-8: p=m;break
    g4,s=gap([S['1'],S['i'],S['-1'],S['-i']])
    distinct=len({tuple(np.round(S[g],6)) for g in ('1','i','-1','-i')})
    rows.append(dict(L=[L.real,L.imag],period=p,distinct_slice_limits=distinct,gap_1_i_m1_mi=g4,norm_gap=g4/s if s>0 else 0))
print("max distance among limits of j,-j,k,-k:",jk_max)
import collections
print("cases:",len(rows),"  distinct limits among {1,i,-1,-i}:",collections.Counter(r['distinct_slice_limits'] for r in rows))
pos=[r for r in rows if r['norm_gap']>1e-9]
print("cases with strict gap among slice corners:",len(pos),"; max normalized gap %.4f"%max([r['norm_gap'] for r in rows]+[0]))
for r in sorted(rows,key=lambda r:-r['norm_gap'])[:5]: print("  ",r)
json.dump(dict(jk_max=jk_max,rows=rows),open('corner_phase.json','w'),indent=1)
