"""Independent normal-equation residual certificate. Uses ascending q, no reciprocal polynomial.
Rebuilds a basis from midpoint guesses and certifies it by a left-inverse norm test.
"""
import sys,json,hashlib
from pathlib import Path
from math import prod
root=Path(__file__).resolve().parent
base=root.parent
sys.path.insert(0,str(root.parents[3]/'orb-integrated30/oldpy'))
from flint import acb_mat,arb,acb,acb_poly,ctx
assert __debug__
ctx.dps=640
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):return json.loads(p.read_text(encoding='utf-8-sig'))
data=base/'data'/'All.json'
source=load(data)
results=load(base/'Causal540.json')
scoring=base.parent/'quadrature'/'Errors.json'
assert sha(data)==results['samples'] and sha(scoring)==results['scoring'] and sha(base/'Causal.py')==results['source']
assert sha(data.with_suffix('.py'))==source['source']
def nm(H):return max(sum(abs(z) for z in row).abs_upper() for row in H.tolist())
def adj(H):return H.conjugate().transpose()
def check(case):
    m,r,d=case['M'],case['r'],case['edit']
    R=arb(case['rho'])
    f=[acb(*row['value']) for row in source['readings'][:m+1]]
    for k in [1,5,11]:f[k]+=acb(k,1-k)*d
    # q^j multiplies f_{k-j}, with unit constant moved to the RHS.
    A=acb_mat([[R**k*f[k-j] if k>=j else acb(0) for j in range(1,r+1)] for k in range(m+1)])
    b=acb_mat([[-R**k*f[k]] for k in range(m+1)])
    eye=acb_mat([[int(k==j) for k in range(r)] for j in range(r)])
    U=A.mid()
    c=(adj(U)*U).mid().solve((adj(U)*b.mid()).mid(),algorithm='approx').mid()
    trial=acb_poly([1]+c.entries())
    t=sorted([v.mid() for v in trial.roots(tol=arb('1e-240'),maxprec=ctx.prec*2)],key=lambda x:float(abs(x)))
    # Distinct cardinal directions built from the trial *denominator*. No reference roots.
    dirs=[prod((acb_poly([1,-1/z]) for j,z in enumerate(t) if i!=j),start=acb_poly([1])) for i in range(r)]
    B=acb_mat([[f[i] for f in dirs] for i in range(r)]).mid()
    scale=[max(abs(z).abs_upper() for z in ((A*B).transpose()).tolist()[i]) for i in range(r)]
    B=acb_mat([[B[i,j]/scale[j] for j in range(r)] for i in range(r)]).mid()
    V=A*B
    H=adj(V)*V
    W=H.mid().solve(eye,algorithm='approx').mid()
    eta=nm(eye-W*H)
    assert eta<arb('.01')
    # Exact normal equations for the correction y, with c + B y the true solution.
    grad=adj(V)*(A*c-b)
    radius=(nm(W*grad)/(1-eta)).abs_upper()
    err=arb(0,radius)
    y=acb_mat([[acb(err,err)] for _ in range(r)])
    sol=c+B*y
    Q=acb_poly([1]+sol.entries())
    residual=A*c-b+V*y
    N=acb_poly([z/R**k for k,z in enumerate(residual.entries())])
    # Direct Rouche test around each trial pole for every admissible Q.
    rad=arb('1e-130')
    enclosures=[]
    for z in t:
        ball=z+acb(arb(0,rad),arb(0,rad))
        assert abs(Q(z))+abs(Q.derivative().derivative()(ball))*rad**2/2 < abs(Q.derivative()(z))*rad
        enclosures.append(ball)
    assert all(abs(a)<abs(b) for a,b in zip(enclosures,enclosures[1:]))
    assert abs(enclosures[0])<arb('.4')<abs(enclosures[1])<arb('.5')
    assert r==2 or abs(enclosures[2])>arb('.5')
    q=enclosures[1]
    jump=(q*Q.derivative()(q)/N(q))**2
    shift=acb(0,2*(2*arb.pi()).log())
    assert (shift.exp()/q).real>0
    phase=(((shift.exp()/q).log()-shift)/acb(0,-2)).exp()
    target=acb(*next(row['reference'] for row in load(scoring) if row['index']==1))
    je,pe=abs(jump-target),abs(phase-target)
    assert je.overlaps(arb(case['jump_error'])) and pe.overlaps(arb(case['phase_error']))
    assert jump.overlaps(acb(*case['recovered']))
    energy=sum(abs(z)**2 for z in residual.entries())
    assert energy.overlaps(arb(case['energy']))
    return dict(M=m,r=r,edit=d,defect=eta.str(5),correction=radius.str(5),jump=je.str(16),phase=pe.str(16),energy=energy.str(16))
out=[]
for row in results['observations']:
    print(row['M'],row['r'],row['edit'],file=sys.stderr,flush=True)
    out.append(check(row))
print(json.dumps(dict(input=sha(base/'Causal540.json'),tests=out),indent=2))
