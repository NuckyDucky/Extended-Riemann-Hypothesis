"""Interval certificates for the first positive cancellations of the two paints.
Run python -B Threshold.py with python-flint 0.9.0, assertions on.
By default rechecks the saved output. --write creates the local record.
The solver uses actual limiting quartet coordinates, not finite-height readings.
"""
from flint import arb,acb,ctx
from itertools import permutations
from pathlib import Path
import json,sys
if not __debug__:raise RuntimeError("Use assertions")
def level(t):
    a=(-t/t.sinh()).acos()
    x=t.cosh()*a.sin()
    return 2*(a+x)-arb.pi(),x
def root(n,K):
    lo,hi=arb(1),arb(10)
    g=2*arb.pi()*(n+1)
    assert level(lo)[0]<g<level(hi)[0]
    for k in range(K):
        x=(lo+hi)/2
        y=level(x)[0]
        if y<g:lo=x
        else:
            assert y>g
            hi=x
    assert level(lo)[0]<g<level(hi)[0]
    t=lo.union(hi)
    z=acb(level(t)[1],t)
    assert z.real>0 and z.imag>0
    assert arb.pi()*(n+1)-1<abs(z)<arb.pi()*(n+1)+1
    return z
def vec(z,raw):
    out=[]
    t=-2*abs(z).log()
    for a in (1/arb.pi(),1/arb(1).exp()):
        s=(2*(1+a)*z.arg()).exp() if raw else arb(1)
        out.extend([s*t.sin()*(a*t).cos(),s*t.cos()*(a*t).sin()])
    return out
def det(cols):
    # Exact permutation formula with an enclosing ball for each operation.
    n=len(cols)
    d=arb(0)
    for perm in permutations(range(n)):
        x=arb(1)
        for i,j in enumerate(perm):
            x*=cols[i][j]
            for k in range(i):
                if perm[k]>j:x=-x
        d+=x
    return d
def certificate(rows,direction,num,den,basis,n):
    scores=[sum(a*b for a,b in zip(direction,row)) for row in rows[:n]]
    assert len(scores)==n and all(x>arb(num)/den for x in scores)
    assert max(basis)==n and len(basis)==len(direction)+1==len(set(basis))
    mat=[rows[j]+[arb(1)] for j in basis]
    d=det(mat)
    assert abs(d)>0
    weights=[]
    for j in range(len(mat)):
        unit=[arb(0)]*len(direction)+[arb(1)]
        w=det(mat[:j]+[unit]+mat[j+1:])/d
        assert 0<w<1
        weights.append(w)
    for k in range(len(direction)+1):
        assert sum(mat[j][k]*w for j,w in enumerate(weights)).contains(int(k==len(direction)))
    return dict(separated_prefix=n,first_cancellation=n+1,direction=direction,
        strict_lower=f"{num}/{den}",squared_norm=sum(x*x for x in direction),
        dot_products=list(map(str,scores)),basis=basis,determinant=str(d),weights=list(map(str,weights)))
def run(digits,steps):
    ctx.dps=digits
    roots=[root(i,steps) for i in range(20)]
    for z,w in zip(roots,roots[1:]):assert abs(z)<abs(w)
    unit=[vec(z,False) for z in roots]
    raw=[vec(z,True) for z in roots]
    cases=dict(
        pi=certificate([v[:2] for v in unit],[1,4],89,100,[0,2,3],3),
        e=certificate([v[2:] for v in unit],[-85,17],465,100,[1,2,6],6),
        joint=certificate(unit,[147,-539,-77,591],492,100,[0,3,4,5,18],18),
        joint_raw=certificate(raw,[321,-823,-164,891],951,100,[0,4,5,18,19],19))
    for label,k in [('pi',0),('e',2)]:
        c=cases[label]
        d=c['direction']
        s=c['separated_prefix']
        c2=certificate([v[k:k+2] for v in raw],d,0,1,c['basis'],s)
        cases[label+'_raw']=c2
    return dict(decimal_precision=digits,bisection_steps=steps,upper=list(map(str,roots)),cases=cases)
def main():
    p=Path(__file__).with_suffix('.json')
    trials=[run(70,128),run(115,216)]
    for label,A in trials[0]['cases'].items():
        B=trials[1]['cases'][label]
        for key in ('weights','dot_products'):
            assert all(arb(a).overlaps(arb(b)) for a,b in zip(A[key],B[key]))
        assert arb(A['determinant']).overlaps(arb(B['determinant']))
        print(label,A['first_cancellation'],A['basis'],[round(float(arb(a)),8) for a in B['weights']])
    doc=json.dumps(trials,indent=2)+'\n'
    if '--write' in sys.argv:
        if p.exists() and p.stat().st_nlink!=1:raise RuntimeError(p)
        p.write_text(doc,'utf-8',newline='\n')
    assert p.read_bytes()==doc.encode()
    print("All six separators and all six positive certificates verified at two precisions.")
if __name__=='__main__':main()
