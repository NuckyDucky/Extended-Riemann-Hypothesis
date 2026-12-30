"""Recover the phase of actual zeros from independently sampled translates.
The certified zeros are local Dottie zeros, with no seed assignments.
"""
from DottiePair import PI,H,arb,acb,ctx,modes,samples
from RouteTest import root,sha
import json
A=arb
def tail(d,B,sigma,T):
    X=A(len(B))+A(1)/2
    assert sigma>1 and T>0
    return 2*(T*B[-1].imag).exp()*(d/(PI*X))**(2*sigma)*(1+X/(2*sigma-1))

def isolate(d,B,j):
    # Rectangle in z=B2*s-2πij. Compare to 1+exp(-z) on its boundary.
    b=B[1]
    I=acb(0,2*PI*j)
    R=[z/b for z in B]+[z.conjugate()/b for z in B]
    rest=R[2:]
    primary=R[0]
    h=primary.real
    assert 0<h<1
    tau=2*PI*(j+1)*abs(primary.imag)
    ent=-h*h.log()-(1-h)*(1-h).log()
    m0=(tau-ent).exp()
    m1=(tau-4*h).exp()/(1-A(-4).exp())
    m2=(tau-4*(1-h)).exp()/(1-A(-4).exp())
    sectors=[(acb(x,y)+I)/b for x in (-4,4) for y in [0,2*PI]]
    assert all(s.imag>0 for s in sectors)
    rem=tail(d,B,min(s.real for s in sectors),max(s.imag for s in sectors))
    for r in rest:
        assert r.imag<0 and r.real>0
        rem+=(2*PI*j*r.imag+4*max(A(0),r.real-1)).exp()
    budget=max(m0,m1,m2)+rem/(1-A(-4).exp())
    assert budget<1
    # Follow the homotopy for a starting guess. Only the disk check is used as proof.
    z=acb(0,PI)
    for k in range(1,11):
        for step in range(8):
            a=(-primary*(z+I)).exp()*k/10
            b0=(-z).exp()
            z=(z+(1+a+b0)/(primary*a+b0)).mid()
    for step in range(9):
        terms=[(-r*(z+I)).exp() for r in R]
        D=-sum(r*t for r,t in zip(R,terms))
        z=(z-(1+sum(terms))/D).mid()
    terms=[(-r*(z+I)).exp() for r in R]
    f=1+sum(terms)
    D=-sum(r*t for r,t in zip(R,terms))
    center=(z+I)/b
    for order in [90,60,40,32,24,18,15,12,10]:
        rad=A(10)**(-order)
        err=tail(d,B,center.real-rad/abs(b),center.imag+rad/abs(b))
        second=sum(abs(t)*abs(r)**2*(abs(r)*rad).exp() for r,t in zip(R,terms))
        cost=abs(f)+err+rad**2*second/2
        if cost<abs(D)*rad:break
    assert cost<abs(D)*rad and abs(z.real)+rad<4 and rad<z.imag<2*PI-rad
    w=A(0,rad.upper())
    small=(z+acb(w,w)+I)/b
    return small,dict(rectangleBound=budget.str(16),center=str(z),radius=str(rad),
                      diskCost=cost.str(13),linear=(abs(D)*rad).str(13),tail=err.str(12))

def decoder(a,b,r,M):
    # Branch log(b) with imaginary part in (-2pi,0).
    assert b.real<0
    phase=((a*(-r*((-b).log()-acb(0,PI))).exp()).arg())/(2*PI)
    u=r.real
    p0,p1,q0,q1=0,1,1,0
    x=u
    while q1<=M:
        k=int(x.floor().unique_fmpz())
        p0,p1=p1,k*p1+p0
        q0,q1=q1,k*q1+q0
        x=1/(x-k)
    assert 0<q0<=M<q1 and abs(p0*q1-p1*q0)==1
    assert (q0*u-p0)*(q1*u-p1)<0
    gap=abs(q0*u-p0)
    assert gap>0 and q1*gap<1 and M*abs(q1*u-p1)<1
    base=int((-q1*phase).floor().unique_fmpz())
    hits=[]
    for c in range(base-2,base+4):
        # Solve the finite congruence on ordinary integer labels.
        j=(c*pow(p1,-1,q1))%q1
        if j>M:continue
        y=j*u+phase
        dist=abs(y-int((y+A(1)/2).floor().unique_fmpz()))
        if 2*dist<gap:hits.append((j,dist))
    assert len(hits)<=1
    return dict(M=M,gap=gap.str(14),neighbours=[p0,q0,p1,q1],phase=phase.str(17),
                answer=hits[0][0] if hits else None,err=hits[0][1].str(10) if hits else None)

def test(j,off,qstar):
    q=qstar+A(off)/j
    d,B=modes(q,32,183)
    s,check=isolate(d,B,j)
    m,unused=samples(d,B,s)
    r=B[0]/B[1]
    assert abs(r.imag)>0 or off=='0'
    def phase(count):
        nodes=[(-H*g).exp() for g in B[:count]]
        def amplitude(i):
            v=m[:count]
            for l,w in enumerate(nodes):
                if l!=i:
                    v=[(b-w*a)/(nodes[i]-w) for a,b in zip(v,v[1:])]
            return v[0]
        return amplitude(0),amplitude(1)
    actual=(s*B[1]).imag/(2*PI)
    def magnitude(a,b):
        return (abs(a).log()-r.real*abs(b).log())/(2*PI*r.imag) if off!='0' else None
    two=magnitude(*phase(2))
    a,b=phase(4)
    four=magnitude(a,b)
    dec=[decoder(a,b,r,M) for M in (10000,1000000)]
    assert j<actual<j+1
    print(j,off,[(d['answer'],d['err'],d['gap']) for d in dec], flush=True)
    return dict(j=j,offset=off,q=q.str(40),s=s.str(28),check=check,actual=actual.str(20),
                phaseDecoding=dec,two=two.str(20) if two is not None else None,four=four.str(20) if four is not None else None,
                twoSuccess=(j<two<j+1) if two is not None else None,fourSuccess=(j<four<j+1) if four is not None else None,
                absoluteError=abs(four-actual).str(12) if four is not None else None)

if __name__=='__main__':
    assert __debug__
    qstar=A(json.loads((root/'DottiePair.json').read_text())['q_star'])
    items=[test(j,off,qstar) for j in [20,50,100] for off in ['-0.001','0.001','-0.0001','0.0001','0']]
    print('correct',sum(x['twoSuccess']==True for x in items),sum(x['fourSuccess']==True for x in items),[sum(x['phaseDecoding'][k]['answer']==x['j'] for x in items) for k in [0,1]])
    out=dict(precision=ctx.prec,items=items,hashes={p:sha(p) for p in ['RouteTest.py','DottiePair.py','DottiePair.json','PhaseTest.py']})
    (root/'PhaseTest.json').write_text(json.dumps(out,indent=2)+'\n')
