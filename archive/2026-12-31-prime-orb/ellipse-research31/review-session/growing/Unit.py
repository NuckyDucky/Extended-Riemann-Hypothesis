"""Complete unweighted prefix. No selection or threshold data supplied to the decoder."""
from Causal import F,adj,acb,arb,acb_mat,acb_poly,ctx,base,sha,data,json,sys,prep,I
from pathlib import Path
assert __debug__
def estimate(M,r):
    # Fits the whole prefix with equal row weights. Negative indices are zero.
    X=acb_mat([[F[k-r+j] if k-r+j>=0 else acb(0) for j in range(r)] for k in range(M+1)])
    v=acb_mat([[-z] for z in F[:M+1]])
    T,b,I0=prep(X,v)
    Y=X*T
    W=adj(Y)*Y
    defect=max(sum(abs(x) for x in row).abs_upper() for row in (W-I0).tolist())
    assert defect<arb('.001')
    p=X*b-v
    y=W.solve(-adj(Y)*p,algorithm='precond')
    co=(b+T*y).entries()
    Q=acb_poly([acb(1)]+co[::-1])
    P=acb_poly((p+Y*y).entries())
    assert all((Q*acb_poly(F[:M+1]))[k].overlaps(P[k]) for k in range(min(4,M+1)))
    nodes=sorted(Q.roots(tol=arb(10)**-156,maxprec=ctx.prec*2),key=lambda t:float(abs(t)))
    assert len(nodes)==r and all(abs(t)<abs(s) for t,s in zip(nodes,nodes[1:]))
    results=[]
    for j,t in enumerate(nodes):
        c=-P(t)/(t*Q.derivative()(t))
        A=1/c**2
        D=2*I*(arb.pi()*(j+1)).log()
        w=D.exp()/t
        assert abs(w.imag)>0 or w.real>0
        B=((w.log(analytic=True)-D)/(-2*I)).exp()
        h=A/B
        assert abs(h.imag)>0 or h.real>0
        C=B*(-I*h.log(analytic=True)/(4*M-I)).exp()
        results.append(dict(j=j,phase=[B.real.str(110),B.imag.str(110)],
            combined=[C.real.str(110),C.imag.str(110)],_raw=(A,B,C)))
    return dict(height=M,degree=r,gram_defect=defect.str(7),modes=results)
def bracket(j):
    lo,hi=arb(1),arb(6)
    def a(t):return t/t.sinh()
    def x(t):return t.cosh()*(1-a(t)**2).sqrt()
    def v(t):return x(t)+a(t).asin()-arb.pi()*(j+1)
    for _ in range(1120):
        m=(lo+hi)/2
        if v(m)<0:lo=m
        elif v(m)>0:hi=m
        else:raise ArithmeticError
    assert v(lo)<0<v(hi)
    t=lo.union(hi)
    u=acb(x(t),t)
    assert (u.cos()-(-1)**(j+1)*u).contains(0)
    return u
if __name__=='__main__':
    trials=[estimate(M,r) for M in [100,153,203,240,320] for r in [2,10]]
    U=[bracket(j) for j in range(10)]
    for row in trials:
        for v in row['modes']:
            a,b,c=v.pop('_raw')
            u=U[v['j']]
            v.update(jump_error=abs(a-u).str(13),phase_error=abs(b-u).str(13),
                     combined_error=abs(c-u).str(13),phase_to_combined=(abs(b-u)/abs(c-u)).str(12))
    print(json.dumps(dict(script=sha(Path(__file__)),data=sha(data),dependency=sha(base/'Causal.py'),
        dps=ctx.dps,trials=trials),indent=2))
