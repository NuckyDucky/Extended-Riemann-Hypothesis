"""Finite verification for the signed winding relation theorem. Standard library only."""
from math import gcd, isqrt, factorial, log
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json, hashlib


def require(p, context):
    if not p:
        raise ArithmeticError(context)


def shell(d):
    # (4u+3v)^2+23v^2=16d. Take one representative from each antipodal pair.
    out = []
    for v in range(isqrt(16*d//23)+1):
        rem = 16*d-23*v*v
        r = isqrt(rem)
        if r*r != rem:
            continue
        for t in {r,-r}:
            if (t-3*v)%4:
                continue
            u=(t-3*v)//4
            if v or u>0:
                out.append((u,v))
    return sorted(out,key=lambda p:(p[1]%2,p))


def turns(n):
    for p in range(24,n+1):
        if any(p%i == 0 for i in range(2,isqrt(p)+1)):
            continue
        reps=[]
        for b in range(isqrt(8*p//23)+1):
            h=8*p-23*b*b
            r=isqrt(h)
            if r*r==h:
                reps.extend(((t-b)//4,b) for t in {-r,r} if (t-b)%4==0)
        if reps:
            require(len(reps)==1 and shell(p)==[canonical((-2*reps[0][1],sum(reps[0])))],p)
            yield p,reps[0]


def canonical(v):
    return v if v[1]>0 or (not v[1] and v[0]>0) else (-v[0],-v[1])


def mul(x,y):
    a,b=x
    c,d=y
    return (a*c-6*b*d, a*d+b*c+b*d)


def bar(x):
    return x[0]+x[1],-x[1]


def invF(x):
    require((x[0]-x[1])%2==0,x)
    return canonical(((x[0]-x[1])//2,x[1]))


def det(x,y):
    return x[0]*y[1]-x[1]*y[0]


def relation(t):
    x,y,z=t
    lam=(det(y,z),det(z,x),det(x,y))
    g=gcd(*lam)
    v=[(x[0]*(1 if l>0 else -1), x[1]*(1 if l>0 else -1)) for l,x in zip(lam,t)]
    l=[abs(m)//g for m in lam]
    D=sum(l)//2
    require(sum(l)==2*D and min(l)>0 and max(l)<D,(t,l))
    require(total(v,l)==(0,0),(t,l))
    N=D*D+D+1-sum(x*x for x in l)//2
    require(N>=3*D-2,(t,N,D))
    return v,l,D,N


def total(v,b):
    return tuple(sum(x[i]*a for x,a in zip(v,b)) for i in (0,1))


def disconnected(d):
    v,l,D,N=relation(shell(d))
    # All reduced signed multiplicity vectors through D. This enumeration
    # does not use the relation to generate the candidates.
    seen={}
    doubles={}
    scanned=0
    for i in range(-D,D+1):
        R=D-abs(i)
        for j in range(-R,R+1):
            S=R-abs(j)
            for k in range(-S,S+1):
                h=(i,j,k)
                t=total(v,h)
                scanned+=1
                if t in seen:
                    a=seen[t]
                    require(t not in doubles,(t,a,h))
                    require(sum(map(abs,a))==sum(map(abs,h))==D,(a,h))
                    require(all(x*y<=0 for x,y in zip(a,h)),(a,h))
                    doubles[t]=(a,h)
                else:
                    seen[t]=h
    predicted=set()
    entropy=0.
    fac=[factorial(n) for n in range(D+1)]
    for i,j in product(range(l[0]+1),range(l[1]+1)):
        k=D-i-j
        if not 0<=k<=l[2]:
            continue
        a=(i,j,k)
        b=tuple(x-y for x,y in zip(a,l))
        t=total(v,a)
        require(set(doubles[t])=={a,b},(t,a,b))
        predicted.add(t)
        def prob(h):
            return fac[D]/(fac[abs(h[0])]*fac[abs(h[1])]*fac[abs(h[2])]*6**D)
        P,Q=prob(a),prob(b)
        entropy+=P*log((P+Q)/P)+Q*log((P+Q)/Q)
    require(predicted==set(doubles) and len(doubles)==N,(d,N))
    require(entropy<=2**(1-D)*log(2),d)
    labelled=sum(abs(x[2])==abs(y[2]) for x,y in doubles.values())
    require(labelled==min(l[:2])+1,(d,labelled))
    # With all direction counts retained, a disjoint pair consists of
    # opposite words at total zero. Search all such words through 2D.
    zero=[]
    for i in range(-2*D,2*D+1):
        R=2*D-abs(i)
        for j in range(-R,R+1):
            S=R-abs(j)
            for k in range(-S,S+1):
                if not (i or j or k):
                    continue
                if i*v[0][0]+j*v[1][0]+k*v[2][0]:
                    continue
                if i*v[0][1]+j*v[1][1]+k*v[2][1]==0:
                    zero.append([i,j,k])
    require(zero==[[-m for m in l],l],zero)
    return dict(energy=d,oriented=v,relation=l,degree=D,indispensable=N,
                signed_label_disconnected_at_D=labelled,
                all_direction_disjoint_deg=2*D,all_direction_replacements=len(zero)//2,
                reduced_scanned=scanned,uniform_entropy_nats=entropy,
                binary_cut_upper_nats=2**(1-D)*log(2))


def check_pairs(bound):
    ps=list(turns(bound))
    counter=Counter()
    minimum=None
    maximum=None
    for (p,(a,b)),(q,(c,e)) in combinations(ps,2):
        x,y=(2*a,b),(2*c,e)
        t=shell(p*q)
        w=mul(x,bar(y))
        require(len(t)==3 and set(t)=={invF(w),invF(bar(w)),invF(bar(mul(x,y)))},(p,q,t))
        require([v%2 for _,v in t]==[0,0,1],t)
        v,l,D,N=relation(t)
        require((l[0]%p==l[1]%q==0 or l[0]%q==l[1]%p==0) and l[2]%4==0,(p,q,t,l))
        require(D>q,(p,q,D))
        counter["pairs"]+=1
        minimum=min(minimum or (D,p,q),(D,p,q))
        maximum=max(maximum or (D,p,q),(D,p,q))
    return dict(bound=bound,turn_count=len(ps),pair_count=counter['pairs'],
                minimum_D_p_q=minimum,maximum_D_p_q=maximum)


if __name__ == "__main__":
    print(json.dumps(dict(sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
           pairs=check_pairs(1000), exact_reduced_fibers=[disconnected(d) for d in (27,29*31)]),
           indent=2))
