"""The phase coordinate near the Dottie crossing and two rounding laws.
Local ball calculations. The entropy correction uses three leading terms only.
"""
from DottiePair import PI,H,arb,acb,ctx,modes,bracket
from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
def sha(n):
    return hashlib.sha256((root/n).read_bytes()).hexdigest()

def ratio(q,steps):
    d,(x,y)=modes(q,2,steps)
    a=q.sqrt()
    def logder(z,e):return -e/(2*a*(z.sin()+e*a))
    def deriv(u,e):return 2*(logder(d*(u/2).exp(),e)-logder(d,1))
    return x/y,(deriv(x,-1)*y-deriv(y,1)*x)/(y*y)

def entropy(w):
    return -w*w.log()-(1-w)*(1-w).log()

def phase(row):
    # Use the saved full-sum balls, including the remainder. The saved
    # high-precision values of B were rounded to 75 decimal digits.
    def z(pair):return acb(arb(pair[0]),arb(pair[1]))
    def witherr(a):
        eps=arb(0,arb('1e-70'))
        return z(row[a])+acb(eps,eps)
    x,y=witherr('B1'),witherr('B2')
    v,w=[z(f) for f in row['m'][:2]]
    rx,ry=(-H*x).exp(),(-H*y).exp()
    a=(w-ry*v)/(rx-ry)
    b=v-a
    def recover(a,b,r):
        assert abs(r.imag)>0
        return (abs(a).log()-r.real*abs(b).log())/(2*PI*r.imag)
    ideal=recover(witherr('a'),witherr('b'),x/y)
    calibrated=recover(a,b,x/y)
    # Keep the two wanted nodes and suppress the next two on the same
    # four measured values. No evaluation of the hidden s enters the filter.
    _,B=modes(arb(row['q'])+arb(0,arb('1e-70')),4,130)
    assert B[0].overlaps(x) and B[1].overlaps(y)
    nodes=[(-H*g).exp() for g in B]
    m=list(map(z,row['m'][:4]))
    def amplitude(i):
        v=m[:]
        for l,w in enumerate(nodes):
            if l!=i:
                v=[(b-w*a)/(nodes[i]-w) for a,b in zip(v,v[1:])]
        return v[0]
    cleaned=recover(amplitude(0),amplitude(1),x/y)
    f=row['fit_from_m0_to_m3']
    fitted=recover(z(f['a']),z(f['b']),z(f['B1'])/z(f['B2']))
    j=row['j']
    assert ideal.contains(arb(j)+arb(1)/2)
    print(j,row['offset'],calibrated.str(14),fitted.str(14),cleaned.str(14),flush=True)
    return dict(j=j,offset=row['offset'],knownModes=calibrated.str(22),estimatedModes=fitted.str(22),
                fourKnown=cleaned.str(22),fourCorrect=j<cleaned<j+1,
                exactPhase=ideal.str(22),knownCorrect=j<calibrated<j+1,estimatedCorrect=j<fitted<j+1)

def run():
    assert __debug__
    data=json.loads((root/'DottiePair.json').read_text())
    tests=[phase(row) for row in data['phase_inputs']]
    q=arb(data['q_star'])
    r,dr=ratio(q,165)
    assert r.imag.contains(0) and dr.imag>0
    alpha=r.real
    delta=dr.real/dr.imag*entropy(alpha)/(2*PI)
    print(alpha.str(30),delta.str(30))
    items=[]
    for k in (53,65,140084,140085,140086):
        def diff(t):
            r,_=ratio(t,143)
            return 2*PI*k*r.imag-entropy(r).real
        qk=bracket(diff,'0.12748073','0.13',116)
        z,dz=ratio(qk,87)
        assert (2*PI*k*z.imag-entropy(z).real).contains(0)
        assert 2*PI*k*dz.imag-(((1-z)/z).log()*dz).real>0
        x=k*alpha+delta
        y=k*z.real+entropy(z).imag/(2*PI)
        def label(w):
            return int((w+arb(1)/2).floor().unique_fmpz())
        print(k,x.str(18),y.str(18),label(x),label(y),flush=True)
        items.append(dict(k=k,qk=str(qk),linear=str(x),entropy=str(y),linearFloor=label(x),entropyFloor=label(y)))
    assert items[-2]['linearFloor']+1==items[-2]['entropyFloor']
    out=dict(precision=ctx.prec,alpha=str(alpha),delta=str(delta),tests=tests,comparisons=items,
             hashes={p:sha(p) for p in ['RouteTest.py','DottiePair.py','DottiePair.json']})
    (root/'RouteTest.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run()
