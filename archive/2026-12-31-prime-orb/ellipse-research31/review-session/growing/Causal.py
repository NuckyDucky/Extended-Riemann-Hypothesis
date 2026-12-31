"""Causal approximation of the radial jump with raw Mellin samples.
Use the complete prefix, retaining the startup coefficients. Independent of Rays.py.
"""
from pathlib import Path
from flint import acb,arb,acb_mat,acb_poly,ctx
import sys,json,hashlib
assert __debug__
ctx.dps=int(sys.argv[1]) if len(sys.argv)>1 else 540
base=Path(__file__).resolve().parent
data=base/'data'/'All.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
src=json.loads(data.read_text(encoding='utf-8-sig'))
assert sha(data.with_suffix('.py'))==src['source']
assert [x['T'] for x in src['readings']]==list(range(321))
F=[acb(*x['value']) for x in src['readings']]
I=acb(0,1)
def adj(A):return A.transpose().conjugate()
def prep(A,b):
    """Approximate preconditioner and trial. No trust in this step."""
    r=A.ncols()
    H=(adj(A.mid())*A.mid()).mid()
    rhs=(adj(A.mid())*b.mid()).mid()
    c=H.solve(rhs,algorithm='approx').mid()
    D=[[acb(0)]*r for _ in range(r)]
    for j in range(r):
        for k in range(j+1):
            v=(H[j,k]-sum((D[j][m]*D[k][m].conjugate() for m in range(k)),acb(0))).mid()
            if k==j:
                assert v.real>0
                D[j][j]=acb(v.real.sqrt().mid())
            else:D[j][k]=(v/D[k][k]).mid()
    tri=adj(acb_mat(D))
    eye=acb_mat([[int(i==j) for i in range(r)] for j in range(r)])
    C=tri.solve(eye,algorithm='approx').mid()
    return C,c,eye
def run(M,r,rho,damage=0):
    R=arb(rho)
    f=F[:M+1]
    if damage:
        # Deterministic supported addition. Its first sample is left unchanged.
        for j in (1,5,11):
            f[j]+=damage*acb(j,1-j)
    scale=[R**k for k in range(M+1)]
    A=acb_mat([[s*f[k-r+j] if k-r+j>=0 else acb(0) for j in range(r)] for k,s in enumerate(scale)])
    b=acb_mat([[-s*x] for s,x in zip(scale,f)])
    T,c,eye=prep(A,b)
    # Exact ball certificate for the unique minimizer and all causal numerator coefficients.
    V=A*T
    p=A*c-b
    G=adj(V)*V
    defect=max(sum(abs(t) for t in row).abs_upper() for row in (G-eye).tolist())
    assert defect<arb('0.001')
    y=G.solve(-adj(V)*p,algorithm='precond')
    P=acb_poly((c+T*y).entries()+[acb(1)])
    Q=acb_poly(P.coeffs()[::-1])
    numScaled=(p+V*y).entries()
    num=acb_poly([z/s for z,s in zip(numScaled,scale)])
    # Prefix division identity at every coefficient through M.
    verify=(acb_poly(f)*Q).truncate(M+1)
    assert all(num[k].overlaps(verify[k]) for k in range(M+1))
    roots=sorted(P.roots(tol=arb(10)**(-min(159,ctx.dps//3)),maxprec=ctx.prec*2),
        key=lambda z:-float(abs(z)))
    assert len(roots)==r and all(abs(v)>abs(w) for v,w in zip(roots,roots[1:]))
    points=[1/z for z in roots]
    assert abs(points[0])<arb('.4')<abs(points[1])<arb('.5')
    assert r==2 or abs(points[2])>arb('.5')
    values=[-num(q)/(q*Q.derivative()(q)) for q in points[:2]]
    D0=values[0];D1=D0+values[1]
    root=1/(D1-D0)**2
    C=2*I*(2*arb.pi()).log()
    h=C.exp()/points[1]
    assert h.real>0
    angle=((h.log(analytic=True)-C)/(-2*I)).exp()
    E=sum(abs(x)**2 for x in numScaled)
    return dict(M=M,r=r,rho=rho,edit=damage,energy=E.str(13),defect=defect.str(5),
        recovered=[root.real.str(80),root.imag.str(80)],rad=root.rad().str(7),_raw=(root,angle))
def score(result,target):
    root,angle=result.pop('_raw')
    er=abs(root-target)
    ea=abs(angle-target)
    assert er>0 and ea>0
    result.update(jump_error=er.str(14),phase_error=ea.str(14))
    return result
if __name__=='__main__':
    jobs=[(M,2,'.5',0) for M in (60,100,153,203,240,320)]
    jobs+=[(M,10,'.775',d) for d in [0,1000000] for M in (100,153,203,240,320)]
    jobs+=[(M,6,'.69',0) for M in (100,153,203,240,320)]
    if 'one' in sys.argv:jobs=[(203,10,'.775',0)]
    fits=[]
    for job in jobs:
        print(job,file=sys.stderr,flush=True)
        fits.append(run(*job))
    ref=base.parent/'quadrature'/'Errors.json'
    target=acb(*next(x['reference'] for x in json.loads(ref.read_text()) if x['index']==1))
    print(json.dumps(dict(source=sha(Path(__file__)),samples=sha(data),scoring=sha(ref),
        dps=ctx.dps,observations=[score(x,target) for x in fits]),indent=2))
