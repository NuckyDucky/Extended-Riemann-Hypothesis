"""Blind fit. Does not import data, fixture, target or scorer modules."""
from flint import acb, arb, acb_poly, acb_mat, ctx
assert __debug__
I = acb(0,1)

def adj(A):
    return A.transpose().conjugate()

def precondition(A,b):
    # Midpoints only supply a basis and starting point. The certified solve follows.
    r=A.ncols()
    H=(adj(A.mid())*A.mid()).mid()
    rhs=(adj(A.mid())*b.mid()).mid()
    c=H.solve(rhs,algorithm="approx").mid()
    D=[[acb(0)]*r for _ in range(r)]
    for j in range(r):
        for k in range(j+1):
            v=(H[j,k]-sum((D[j][m]*D[k][m].conjugate() for m in range(k)),acb(0))).mid()
            if j==k:
                assert v.real>0
                D[j][j]=acb(v.real.sqrt().mid())
            else:
                D[j][k]=(v/D[k][k]).mid()
    eye=acb_mat([[int(i==j) for i in range(r)] for j in range(r)])
    T=adj(acb_mat(D)).solve(eye,algorithm="approx").mid()
    return T,c,eye

def fit(values):
    # Full prefix k=0,...,M, equal weights, degree 10.
    M,r=len(values)-1,10
    X=acb_mat([[values[k-r+j] if k-r+j>=0 else acb(0)
               for j in range(r)] for k in range(M+1)])
    target=acb_mat([[-x] for x in values])
    T,c,eye=precondition(X,target)
    V=X*T
    W=adj(V)*V
    defect=max(sum(abs(v) for v in row).abs_upper() for row in (W-eye).tolist())
    assert defect<arb("0.001")
    p=X*c-target
    y=W.solve(-adj(V)*p,algorithm="precond")
    Q=acb_poly([1]+(c+T*y).entries()[::-1])
    P=acb_poly((p+V*y).entries())
    direct=Q*acb_poly(values)
    assert all(P[k].overlaps(direct[k]) for k in range(M+1))
    assert abs(Q[r])>0
    # Trial roots need no trust. Check a disjoint disk for every denominator root.
    trial=acb_poly([v.mid() for v in Q.coeffs()]).roots(
        tol=arb("1e-192"),maxprec=ctx.prec*2)
    assert len(trial)==r
    rad=arb("1e-152")
    Q1,Q2=Q.derivative(),Q.derivative().derivative()
    nodes=[]
    for x in sorted([z.mid() for z in trial],key=lambda z:float(abs(z))):
        disk=x+acb(arb(0,rad),arb(0,rad))
        assert abs(Q(x))+abs(Q2(disk))*rad**2/2 < abs(Q1(x))*rad
        nodes.append(disk)
    assert all(abs(t)<abs(u) for t,u in zip(nodes,nodes[1:]))
    return P,Q,nodes,defect

def radial(q):
    # No supplied site number. The interval for the monotone inverse is fixed.
    phi=-abs(q).log()/2
    pi=arb.pi()
    assert 0<phi<pi/2
    cot=phi.cos()/phi.sin()
    def g(y):
        return y.cosh()/y*(1-(y/y.sinh())**2).sqrt()
    lo,hi=arb("1.8"),arb(10)
    assert g(lo)<cot<g(hi)
    for _ in range(470):
        middle=(lo+hi)/2
        u=g(middle)
        if u<cot: lo=middle
        elif u>cot: hi=middle
        else: break
    assert g(lo)<cot<g(hi) and hi-lo < arb("1e-130")
    y=lo.union(hi)
    x=y*cot
    label=int((x/pi).floor().unique_fmpz())
    assert (label+arb(1)/2)*pi<x<(label+1)*pi
    return acb(x,y),label

def pair(z):
    p=[z.real.str(145,more=True),z.imag.str(145,more=True)]
    assert acb(*p).contains(z)
    return p

def estimate(values):
    """The only argument is the observed stream prefix. Returns an affine-zero candidate."""
    P,Q,nodes,defect=fit(values)
    taps=[]
    fitted=[]
    for t in nodes[:2]:
        root,label=radial(t)
        amp=-P(t)/(t*Q.derivative()(t))
        assert abs(amp)>0
        H=amp*root.sqrt(analytic=True)
        taps.append(H)
        fitted.append(dict(pole=pair(t),amplitude=pair(amp),root=pair(root),label=label))
    slope=(taps[1]-taps[0])/(nodes[1]-nodes[0])
    gain=taps[0]-slope*nodes[0]
    assert abs(slope)>0
    zero=-gain/slope
    z,j=radial(zero)
    return dict(M=len(values)-1,gram_defect=defect.str(12),
                leading=fitted,gain=pair(gain),slope=pair(slope),
                zero=pair(zero),candidate=pair(z),label=j)

