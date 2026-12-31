"""Uniform all-future prefix certificate. The decoder is fitted before any reference is loaded.
The proof for as-yet-unseen higher rows DOES use analytic peeling and bracketed comparison modes.
"""
from Prefix import (arb,acb,acb_poly,ctx,matvec,point,dot,norm,rouche,orthogonalize,up,
                    Path,eps,sha,source,F,refs,json,I)
def root(n):
    def x(t):return t.cosh()*(1-(t/t.sinh())**2).sqrt()
    def test(t):return x(t)+(t/t.sinh()).asin()-arb.pi()*(n+1)
    lo,hi=arb(1),arb(5)
    assert test(lo)<0<test(hi)
    for _ in range(600):
        m=(lo+hi)/2
        if test(m)<0:lo=m
        elif test(m)>0:hi=m
        else:raise ArithmeticError
    assert test(lo)<0<test(hi)
    t=lo.union(hi)
    return acb(x(t),t)
def prove(r,tau):
    growth=arb('1.30')
    H=153; m=H-r+1
    scales=[(arb(tau)*k).exp()+eps*(growth*(k+r)).exp() for k in range(m)]
    A=[[F[k+i]/d for i in range(r)] for k,d in enumerate(scales)]
    b=[-F[k+r]/d for k,d in enumerate(scales)]
    T,c=orthogonalize([point(row) for row in A],point(b),r)
    Q=[matvec(A,t) for t in T]
    gamma=norm(dot(q,p)-int(i==j) for i,q in enumerate(Q) for j,p in enumerate(Q))
    assert gamma<1
    sig=(1-gamma).sqrt()
    residual=[x-y for x,y in zip(b,matvec(A,c))]
    dual=norm(dot(q,residual) for q in Q)
    nu=norm(residual)
    eta=eps*norm(sum(abs(x)*abs(y) for x,y in zip(row,t)) for row in A for t in T)
    beta=eps*norm(abs(b0)+sum(abs(x)*abs(y) for x,y in zip(row,c)) for row,b0 in zip(A,b))
    P=[*c,acb(1)]
    nodes=sorted((z.mid() for z in acb_poly(P).roots(tol=arb(10)**(-125))),key=lambda z:-float(abs(z)))
    assert len(nodes)==r
    z=nodes[1]
    C=2*I*(2*arb.pi()).log()
    arg=z*C.exp()
    assert arg.real>0
    Y=((arg.log(analytic=True)-C)/(-2*I)).exp()
    # The remaining proof is for the displayed center AND the effects of arbitrary future rows.
    U=[root(j) for j in range(4)]
    w=[2*u.arg() for u in U]
    assert w[0]<arb('1.26') and w[1]<arb('0.82') and w[2]<arb('0.63') and w[3]<arb('0.52')
    assert m>=140 and all(abs(u)>1 for u in U)
    for n,g in [(0,arb('0.44')),(2,arb('0.11'))]:
        # Bounds 103(k+2)e^(-.44k),109(k+2)e^(-.11k) <= 1 for k>=m.
        assert (100+3*(n+1))*(m+2)*(-g*m).exp()<1
        assert (arb(m+3)/(m+2))*(-g).exp()<1
    Z=[(-2*I*u.log()).exp() for u in U[:2]]
    amp=[1/abs(u).sqrt() for u in U[:2]]
    def geom(t):
        assert t<growth
        return ((t-growth)*m).exp()/(1-(2*(t-growth)).exp()).sqrt()
    pref=(-growth*r).exp()
    def shift_norm(q,lam):
        return sum(abs(x)*(lam*i).exp() for i,x in enumerate(q))
    def clean(q):
        modes=sum(amp[j]*abs(acb_poly(q)(Z[j]))*geom(w[j]) for j in range(2))
        return pref*(modes+2*geom(arb('0.63'))*shift_norm(q,arb('0.63')))/eps
    def noise(q):
        return pref*2*geom(arb('1.26'))*shift_norm(q,arb('1.26'))
    X=norm(clean(t) for t in T)
    Ytail=clean(P)
    dX=norm(noise(t) for t in T)
    dY=noise(P)
    etaall=norm([eta,dX])
    betaall=norm([beta,dY])
    nuall=norm([nu,Ytail])
    all_dual=dual+X*Ytail
    assert etaall<sig
    delta=(all_dual+etaall*nuall)/(sig-etaall)**2+betaall/(sig-etaall)
    radii=[rouche(c,T,node,delta) for node in nodes]
    assert all(abs(nodes[j])-radii[j]>abs(nodes[j+1])+radii[j+1] for j in range(r-1))
    h=radii[1]/abs(z)
    assert h<1 and abs(arg.arg())+h.asin()<arb.pi()
    spread=abs(Y)*((-(-h).log1p()/2).expm1())
    bias=abs(Y-U[1])
    return dict(r=r,rate=tau,growth='1.30',K=0,Hmin=H,m=m,gram=up(gamma),tail_Q=up(X),
                tail_residual=up(Ytail),tail_noisy_Q=up(dX),tail_noisy_residual=up(dY),
                total_noisy_Q=up(etaall),total_noisy_residual=up(betaall),total_least_squares_change=up(delta),
                center=[Y.real.str(38),Y.imag.str(38)],center_bias=up(bias),node_change=up(radii[1]),
                root_change=up(spread),error_all_future=up(bias+spread),ordered=True,
                first_four_log_rates=[t.str(18) for t in w])
if __name__=='__main__':
    rows=[prove(r,tau) for r,tau in [(6,'0.30'),(8,'0.25'),(9,'0.225'),(10,'0.2')]]
    print(json.dumps(dict(dps=ctx.dps,script=sha(Path(__file__)),forward=sha(Path(__file__).with_name('Prefix.py')),
                          source=sha(source),relative_budget='1e-40',rows=rows),indent=2))
