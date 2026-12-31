"""Signed measurements and the price calculation on all 31 represented primes.
Run python -B PrimeExample.py under python-flint 0.9.0. All arithmetic tests
run at both precisions. Use --write to regenerate the adjacent JSON.
"""
from flint import arb,acb,acb_mat,ctx
from pathlib import Path
from fractions import Fraction as F
from math import isqrt,comb
from collections import defaultdict
import json,sys,hashlib
if not __debug__:raise RuntimeError("Assertions must be on")
NORM=5045155**2+1027708**2
assert NORM==26509772707289==41*457*1414835497
SLOTS='abcozk'
def chi(p,a):
    return {0:0,1:1,p-1:-1}[pow(a,(p-1)//2,p)]
def primes():
    info={}
    for p in range(24,501):
        if any(p%a==0 for a in range(2,isqrt(p)+1)):continue
        sol=[]
        for d in range(1,isqrt(8*p//23)+1):
            u=8*p-23*d*d
            for v in {isqrt(u),-isqrt(u)}:
                if v*v==u and (v-d)%4==0:sol.append(((v-d)//4,d))
        cubic=[x for x in range(p) if (x**3-x-1)%p==0]
        assert bool(sol)==(not cubic)
        if not sol:continue
        (a,d),=sol
        assert 2*a*a+a*d+3*d*d==p and d>0
        tag=(5*a+d)*pow(7*a+3*d,-1,9)%9
        slot=[1,4,7,8,5,2].index(tag)
        assert d*pow(a,-1,9)%9==[8,2,5,6,3,0][slot] and (p%3==1)==(slot<3)
        roots=[x for x in range(p) if (x*x+1)%p==0]
        if roots:
            assert len(roots)==2 and p%4==1
            signs=[chi(p,-5045155+1027708*r) for r in roots]
            assert signs[0]*signs[1]==chi(p,NORM)
            for r,s in zip(roots,signs):
                assert (310+930*r)%p
                k=sum(((310+930*r)*x*x+(-579-366*r)*x+(277-1318*r))%p==0 for x in range(p))
                assert k-1==s
        else:
            assert p%4==3
            signs=[chi(p,NORM)]*2
            # Independent Euler calculation in F_p[i]. No reference to a
            # prime-field image of i when the Gaussian prime is inert.
            def mul(A,B):
                x,y=A;z,w=B
                return ((x*z-y*w)%p,(x*w+y*z)%p)
            for sign,orient in zip(signs,(1,-1)):
                r=(-5045155%p,orient*1027708%p)
                t=(1,0);m=(p*p-1)//2
                while m:
                    if m%2:t=mul(t,r)
                    m//=2;r=mul(r,r)
                assert t==(sign%p,0)
        assert (p!=31)==bool((310*310+930*930)%p)
        v,w=signs
        info[p]=dict(slot=SLOTS[slot],form=[a,d],signs=signs,r=roots,
                   twice=[v+w,v-w],gaussian='split' if roots else 'inert')
    assert len(info)==31 and info[73]['twice']==[0,-2]
    assert info[31]['signs']==[1,1] and info[41]['signs']==[1,0]
    return info
def coefs(N):
    # Full Laurent coefficients of T_N(3-2(z+z^-1)).
    A,B={0:1},{0:3,-1:-2,1:-2}
    for j in range(2,N+1):
        A,B=B,{k:6*B.get(k,0)-4*(B.get(k-1,0)+B.get(k+1,0))-A.get(k,0)
               for k in range(-j,j+1)}
    assert B[0]>1
    assert all(B[k]==B[-k] and (-1)**k*B[k]>0 for k in range(N+1))
    assert all(abs(B[k-1])>=abs(B[k]) for k in range(1,N+1))
    return [B[k] for k in range(N+1)]
def weight(j):
    return arb(j).log()/(2*(j-1))
def legs(info,p,r):
    return arb(info[p]['twice'][r])/2
def partitions(info,blockwise):
    out=defaultdict(list)
    for p,b in info.items():
        key=b['slot']
        if blockwise:
            A=max(k for k in (F(24),F(125,4),F(125,2),F(125),F(250)) if k<=p)
            assert A<=p<=2*A and 2*A<=500
            key=(key,str(A),p%4)
        out[key].append(p)
    return out
def powers(zs):
    p=[acb(1)]
    for z in zs:
        p=[(p[j-1] if j else acb(0))-(z*p[j] if j<len(p) else acb(0)) for j in range(len(p)+1)]
    return p
def measurements(info,blocks,theta,c):
    # Return labelled complex readings at k=1,2,3 only.
    return {(e,r,k):sum((legs(info,p,r)*c[p]*acb(0,theta[p]*k).exp() for p in nodes),acb(0))
            for e,nodes in blocks.items() for r in (0,1) for k in (1,2,3)}
def decode(info,blocks,theta,data):
    # c itself is deliberately absent from the decoder.
    out=defaultdict(lambda:arb(0))
    norm=defaultdict(lambda:arb(0))
    groups={}
    for e,nodes in blocks.items():
        for r in (0,1):
            pts=[p for p in nodes if info[p]['twice'][r]]
            if not pts:continue
            d=(len(pts)+1)//2
            assert 1<=d<=3
            z=[acb(0,theta[p]).exp() for p in pts]
            poly=powers(z+[z[0]]*(2*d-len(pts)))
            assert abs(poly[d])>arb(comb(2*d,d))/(2**d)
            m={l:data[e,r,l] for l in range(1,d+1)}
            m.update({-l:m[l].conjugate() for l in range(1,d+1)})
            m[0]=-sum(poly[l+d]*m[l] for l in m)/poly[d]
            assert m[0].imag.contains(0)
            ids=list(range(-d,-d+len(z)))
            V=acb_mat([[v**j for v in z] for j in ids])
            solution=V.solve(acb_mat([[m[j]] for j in ids]))
            for i,p in enumerate(pts):
                y=solution[i,0]
                assert y.imag.contains(0)
                h=legs(info,p,r)
                out[p]+=h*y.real
                norm[p]+=h*h
            groups[str(e)+'/'+('G' if r==0 else 'D')]=dict(primes=pts,d=d,
                 central=str(abs(poly[d])),recovered_mass=str(m[0].real))
    assert set(out)==set(info)
    return {p:out[p]/norm[p] for p in out},groups
def verify_gram(info,blocks,angles,ks,margin):
    # Positive LDL pivots certify the inequality for EVERY real vector.
    # Dividing by len(ks) gives average energy over the selected frequencies.
    low=arb(margin)
    pivots={}
    for e,b in blocks.items():
        def entry(p,q):
            coefficient=sum(legs(info,p,k)*legs(info,q,k) for k in (0,1))
            return coefficient*sum((k*(angles[p]-angles[q])).cos() for k in ks)/len(ks)-low*(p==q)
        g=[[entry(p,q) for p in b] for q in b]
        d=[]
        for j in range(len(b)):
            pivot=g[j][j]
            assert pivot>0,(e,b,j,pivot,margin)
            d.append(str(pivot))
            for k in range(j+1,len(b)):
                for l in range(j+1,len(b)):
                    g[k][l]-=g[k][j]*g[j][l]/pivot
        pivots[str(e)]=d
    return dict(frequencies=ks,lower=margin,blocks=len(blocks),pivots=pivots)
def approximation(info,c,theta):
    M=sum(c.values())
    pi=arb.pi()
    D=(arb(500)/24).log()/6
    slope=2*pi/(3*(arb(500)/24).log())
    moments=[sum(c[p]*(k*theta[p]).cos() for p in info)-(k*pi/3).sin()/(3*k*slope) for k in range(1,9)]
    b=coefs(8)
    assert b[0]==128772609
    u=[-2*arb(v)/(b[0]-1) for v in b[1:]]
    S=sum(a*x for a,x in zip(u,moments))
    eps=arb(2)/(b[0]-1)
    for p in info:
        h=sum(a*((j+1)*theta[p]).cos() for j,a in enumerate(u))
        assert 1<h<1+eps
    assert S-eps*M < M-D < S+eps*D
    assert (S-eps*D)/(1+eps)< M-D
    return dict(M=str(M),D=str(D),excess=str(M-D),moments=list(map(str,moments)),
        Laurent=b,cosine_weights=list(map(str,u)),S=str(S),eps=str(eps),
        lower=str((S-eps*D)/(1+eps)),upper=str(S+eps*D),maximum_charge=str(eps*D),
        binomial_ratio=str(1/((comb(16,8)-1)*eps)))
def test(dps):
    ctx.dps=dps
    info=primes()
    X=arb(12000).sqrt()
    slope=2*arb.pi()/(3*(arb(500)/24).log())
    theta={p:slope*(p/X).log() for p in info}
    assert all(abs(t)<arb.pi()/3 for t in theta.values())
    weights={p:weight(p) for p in info}
    b=partitions(info,False)
    tests=dict(price=weights,
               signed={p:((-1)**j)*weight(p) for j,p in enumerate(info)},
               cancel={p:arb(1 if p==127 else -1 if p==139 else 0) for p in info},
               at73={p:arb(int(p==73)) for p in info},
               exceptional={p:arb(int(p==31)-int(p==41)) for p in info})
    tests.update({str(j):{p:arb(int(p==j)) for p in info} for j in info})
    for key,c in tests.items():
        data=measurements(info,b,theta,c)
        recovered,gr=decode(info,b,theta,data)
        for p in info:
            assert recovered[p].overlaps(c[p])
            assert abs(recovered[p]-c[p])<arb(10)**(22-dps)
        if key=='price':
            groups=gr
            measured={str(k):str(v) for k,v in data.items()}
            recovered_price=str(sum(recovered.values()))
    assert len(groups['k/G']['primes'])==5 and len(groups['a/G']['primes'])==5
    assert all(grp['d']<=3 for grp in groups.values())
    levels=[]
    for ks,margin in (((1,2,3),'6.25e-10'),((1,6,8),'2.72e-6'),((16,49,100),'0.23')):
        levels.append(verify_gram(info,b,theta,ks,margin))
    # The block calculation uses DIFFERENT angles and extra labels.
    beta=arb.pi()/(3*arb(2).log())
    beta_phase={p:beta*(p/X).log() for p in info}
    blocks=partitions(info,True)
    levels.append(verify_gram(info,blocks,beta_phase,(8,),'0.3975'))
    levels.append(verify_gram(info,blocks,beta_phase,(9,),'0.4466'))
    return dict(dps=dps,info=info,groups=groups,passed=list(tests),
        max_reconstruction_error='1e-'+str(dps-22),recovered_price=recovered_price,
        measured=measured,conditioning=levels,polynomial=approximation(info,weights,theta))
def main():
    a,b=test(62),test(107)
    for k in ('M','D','excess','S','lower','upper','maximum_charge','eps','binomial_ratio'):
        assert arb(a['polynomial'][k]).overlaps(arb(b['polynomial'][k]))
        print(k,b['polynomial'][k][:29])
    print(len(b['info']),'primes,',len(b['passed']),'full decoder tests at each precision',len(b['groups']),'nonempty channels')
    print([(v['blocks'],v['frequencies'],v['lower']) for v in b['conditioning']])
    p=Path(__file__).with_suffix('.json')
    data=(json.dumps([a,b],indent=2)+'\n').encode()
    if '--write' in sys.argv:
        if p.exists() and p.stat().st_nlink!=1: raise ValueError(p)
        p.write_bytes(data)
    assert p.read_bytes()==data
    print('PASS',hashlib.sha256(data).hexdigest())
if __name__=='__main__':main()
