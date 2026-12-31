"""All-height recurrence fit and verified sensitivity. Input samples are independent quadrature balls."""
from flint import acb,acb_poly,arb,ctx
from math import comb
from pathlib import Path
import hashlib,json,sys
if not __debug__: raise RuntimeError("Use Python without -O")
ctx.dps=int(sys.argv[1]) if len(sys.argv)>1 else 260
here=Path(__file__).resolve().parent
base=here.parent.parent
source=base/'recheck'/'Direct.json'
refs=base/'quadrature'/'Errors.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
inp=json.loads(source.read_text(encoding='utf-8-sig'))
assert sha(source.with_name("Direct.py"))==inp["source"]
assert [x['T'] for x in inp['readings']]==list(range(154))
F=[acb(*x['value']) for x in inp['readings']]
I=acb(0,1)
eps=arb(10)**-40
def mag2(v):return sum((abs(z)**2 for z in v),arb(0))
def norm(v):return mag2(v).nonnegative_part().sqrt()
def dot(v,w):return sum((x.conjugate()*y for x,y in zip(v,w)),acb(0))
def matvec(A,x):return [sum((a*t for a,t in zip(row,x)),acb(0)) for row in A]
def point(v):return [z.mid() for z in v]
def orthogonalize(A,b,r):
    # Midpoint trial solutions only. The independent certificate below checks all defects.
    T=[]; Q=[]
    for j in range(r):
        t=[acb(int(i==j)) for i in range(r)]
        for repeat in range(2):
            v=point(matvec(A,t))
            for prev,q in zip(T,Q):
                a=dot(q,v).mid()
                t=point(x-a*y for x,y in zip(t,prev))
        d=norm(matvec(A,t)).mid()
        assert d>0
        t=point(x/d for x in t)
        T.append(t)
        Q.append(point(matvec(A,t)))
    c=[acb(0)]*r
    for _ in range(3):
        residual=point(b0-a for b0,a in zip(b,matvec(A,c)))
        for t,q in zip(T,Q):
            a=dot(q,residual).mid()
            c=point(x+a*y for x,y in zip(c,t))
    return T,c
def shift(v,z):
    return [sum((comb(i,j)*v[i]*z**(i-j) for i in range(j,len(v))),acb(0)) for j in range(len(v))]
def rouche(c,T,z,d):
    coeff=shift([*c,acb(1)],z)
    r=len(c)
    norms=[norm(col) for col in zip(*(shift(t,z) for t in T))]
    assert abs(coeff[1])>0
    rad=((abs(coeff[0])+norms[0]*d)*arb('1.05')/abs(coeff[1])).abs_upper()
    for dec in range(10):
        err=sum(abs(coeff[i])*rad**i for i in range(r+1) if i!=1)
        err+=d*sum(a*rad**i for i,a in enumerate(norms))
        if err<abs(coeff[1])*rad:return rad
        rad*=2
    raise ArithmeticError("Rouche disk inconclusive")
def show(z):return z.str(14)
def up(z):return z.abs_upper().str(14)
def run(H,r,tau,cap,stress=True,K=0,growth='1.25'):
    # All k = K,...,H-r enter with fixed positive weights. No pilot estimate or target.
    scales=[(arb(tau)*k).exp()+arb(cap)*(arb(growth)*(k+r)).exp() for k in range(K,H-r+1)]
    A=[[F[k+i]/d for i in range(r)] for k,d in enumerate(scales,K)]
    b=[-F[k+r]/d for k,d in enumerate(scales,K)]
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
    nodes=sorted((z.mid() for z in acb_poly([*c,acb(1)]).roots(tol=arb(10)**(-125))),key=lambda z:-float(abs(z)))
    report=dict(H=H,K=K,degree=r,exp=tau,cap=cap,growth=growth,rows=len(A),gram_defect=up(gamma),
                eps_matrix_change=up(eta),eps_residual_change=up(beta))
    assert len(nodes)==r
    for label in ['clean','stress'] if stress else ['clean']:
        delta=dual/sig**2
        if label=='stress':
            if not eta<sig:
                report[label]={'inconclusive':'rank'}
                continue
            delta=(dual+eta*nu)/(sig-eta)**2+beta/(sig-eta)
        try:
            radii=[rouche(c,T,z,delta) for z in nodes]
        except ArithmeticError:
            report[label]={'inconclusive':'Rouche'}
            continue
        if not all(abs(nodes[j])-radii[j]>abs(nodes[j+1])+radii[j+1] for j in range(r-1)):
            report[label]={'inconclusive':'modulus order'}
            continue
        z=nodes[1]
        h=radii[1]/abs(z)
        C=2*I*(2*arb.pi()).log()
        arg=z*C.exp()
        assert h<1 and abs(arg.arg())+h.asin()<arb.pi()
        Y=((arg.log(analytic=True)-C)/(-2*I)).exp()
        spread=abs(Y)*((-(-h).log1p()/2).expm1())
        # Only now consult the independent second cosine root to score the result.
        target=acb(*next(row['reference'] for row in json.loads(refs.read_text()) if row['index']==1))
        bias=abs(Y-target)
        report[label]=dict(center=[Y.real.str(45),Y.imag.str(45)],root_bias=show(bias),
                           node_perturbation=up(radii[1]),root_perturbation=up(spread),
                           total_error=up(bias+spread),all_ordered=True)
    return report
if __name__=='__main__':
    specs=[(2,'0.625'),(3,'0.5'),(4,'0.4'),(5,'0.35'),(6,'0.30')]
    rows=[]
    for r,tau in specs:
        for h in (30,60,90,110,125,140,153):
            rows.append(run(h,r,tau,'1e-40'))
        rows.append(run(153,r,'0','0'))
    for r,tau in specs:
        rows.append(run(153,r,tau,'1e-40',K=100))
    for r,tau in [*specs,(7,'0.275'),(8,'0.25'),(9,'0.225'),(10,'0.2'),(11,'0.18'),(12,'0.16')]:
        rows.append(run(153,r,tau,'1e-40',growth='1.30'))
    print(json.dumps(dict(dps=ctx.dps,script=sha(Path(__file__)),observations=sha(source),
          refs_used_only_for_scoring=sha(refs),relative_budget="1e-40",rows=rows),indent=2))
