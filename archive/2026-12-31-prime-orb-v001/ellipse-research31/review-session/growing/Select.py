"""Dyadic search for radii using the eigenvalue test. Uses no root brackets for selection or fitting."""
from Causal import F,adj,acb,arb,acb_mat,acb_poly,ctx,base,sha,data,json,sys,prep,I
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
assert __debug__
def assess(M,j=1,dmax=10):
    threshold=arb(M+1).sqrt()
    @lru_cache(None)
    def passes(d,r):
        # Positive definite iff every leading principal minor is positive.
        R=arb(r.numerator)/r.denominator
        W=[(R*R)**k for k in range(M+1)]
        C=[[acb(0) for a in range(d+1)] for b in range(d+1)]
        for b in range(d+1):
            C[0][b]=sum((F[k].conjugate()*F[k-b]*W[k] for k in range(b,M+1)),acb(0))
        for a in range(d+1):
            if a:
                for b in range(a,d+1):
                    C[a][b]=R*R*(C[a-1][b-1]-W[-1]*F[M+1-a].conjugate()*F[M+1-b])
            for b in range(a):C[a][b]=C[b][a].conjugate()
        for a in range(d+1):C[a][a]-=threshold
        for n in range(1,d+2):
            det=acb_mat([row[:n] for row in C[:n]]).det()
            assert det.imag.contains(0)
            if det.real<0:return True
            if not det.real>0:raise ArithmeticError(("undecided",M,d,r,n))
        return False
    def slots(d,m):
        def last(e):
            if e<0:return 0
            L=0;U=m
            while U-L>1:
                k=(U+L)//2
                if passes(e,Fraction(k,m)):L=k
                else: U=k
            return L
        l,h=last(d-1),last(d)
        assert h>=l
        return [Fraction(k,m) for k in range(l+1,h+1)]
    def pair(d):
        for s in range(2,min(12,M.bit_length()+2)+1):
            row=slots(d,2**s)
            if len(row)>=2:return row[0],row[1]
        return None
    inner=pair(j);outer=pair(j+1)
    if not inner or not outer:return dict(M=M,status='abstain')
    a,b=inner;c,d=outer
    assert a<b<c<d
    def fit(r,R):
        v=arb(R.numerator)/R.denominator
        scale=[v**k for k in range(M+1)]
        A=acb_mat([[s*F[k-r+l] if k-r+l>=0 else acb(0) for l in range(r)] for k,s in enumerate(scale)])
        rhs=acb_mat([[-s*x] for s,x in zip(scale,F)])
        T,u,eye=prep(A,rhs)
        X=A*T
        t=A*u-rhs
        B=adj(X)*X
        assert max(sum(abs(z) for z in row).abs_upper() for row in (B-eye).tolist())<arb('.001')
        corr=B.solve(-adj(X)*t,algorithm='precond')
        Q=acb_poly(([*(u+T*corr).entries(),acb(1)])[::-1])
        P=acb_poly([z/s for z,s in zip((t+X*corr).entries(),scale)])
        roots=Q.roots(tol=arb(10)**-144,maxprec=ctx.prec*2)
        assert len(roots)==r
        lo=arb(b.numerator)/b.denominator
        hi=arb(d.numerator)/d.denominator
        assert all(abs(z)<lo or lo<abs(z)<hi or hi<abs(z) for z in roots)
        assert sum(int(abs(z)<lo) for z in roots)==j
        captured=[z for z in roots if lo<abs(z)<hi]
        assert len(captured)==1
        z=captured[0]
        amp=-P(z)/(z*Q.derivative()(z))
        J=1/amp**2
        C=2*I*(arb.pi()*(j+1)).log()
        y=C.exp()/z
        assert y.real>0 and (J/abs(J)).real>0
        phase=((y.log(analytic=True)-C)/(-2*I)).exp()
        assert (J/phase).real>0
        U=phase*(-I*(J/phase).log(analytic=True)/(4*M-I)).exp()
        return dict(degree=r,R=str(R),coordinate=[U.real.str(115),U.imag.str(115)],_fit=(J,phase,U))
    ans=[fit(j+1,d)]
    higher=pair(dmax)
    if dmax>j+1 and higher is not None:
        x,y=higher
        assert d<x<y
        ans.append(fit(dmax,y))
    return dict(M=M,requested_index=j,estimated_bands=[str(z) for z in (a,b,c,d)],
        higher=[str(z) for z in higher] if higher else [],count_tests=passes.cache_info().currsize,rows=ans)
if __name__=="__main__":
    results=[assess(M) for M in (100,153,203,240,320)]
    ref=base.parent/'quadrature'/'Errors.json'
    target=acb(*next(x['reference'] for x in json.loads(ref.read_text()) if x['index']==1))
    for entry in results:
        for x in entry.get('rows',[]):
            A,P,Y=x.pop('_fit')
            x.update(jump_error=abs(A-target).str(12),phase_error=abs(P-target).str(12),
                     combined_error=abs(Y-target).str(12))
    print(json.dumps(dict(script=sha(Path(__file__)),dependency=sha(base/'Causal.py'),
        data=sha(data),scoring=sha(ref),dps=ctx.dps,results=results),indent=2))
