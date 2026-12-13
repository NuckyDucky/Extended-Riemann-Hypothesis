"""Integer comparison at common rounded inputs, not an enclosure.
Order controls keep the prime positions and weights. Only the tags move.
"""
from radius_sweep import F,Q,ell,delta,length,wt,exp_bounds,enclosure,primes,home,json,residues
from band_sweep import small,L,cubic
from math import gcd,isqrt
from collections import defaultdict
def loglo(n):
    k=n.bit_length()-1
    return k*L+small(n-2**k,n+2**k)
def power(p,n):
    # x^n modulo the cubic. Trace of (i+j*x+k*x^2) is 3*i+2*k.
    def mul(a,b):
        i,j,k=a;x,y,z=b
        return ((i*x+j*z+k*y)%p,(i*y+j*x+j*z+k*y+k*z)%p,(i*z+j*y+k*x+k*z)%p)
    a=(0,1,0);b=(1,0,0)
    while n:
        if n%2:b=mul(b,a)
        a=mul(a,a);n//=2
    return (3*b[0]+2*b[2])%p
def move(p):
    k=cubic(p)
    if k!=2:return k
    mark=(power(p,2*p+1)-power(p,p+2))%p
    assert (mark*mark+23)%p==0
    return 2 if mark<p-mark else 3
assert [move(p) for p in (127,131,151,179)]==[3,3,2,2]
def labels(p,k):
    return residues.index(p%12),k
def analyze(data,a,b):
    # a,b are exp(y) in Q units. Every event has an exact integer width.
    m=exp_bounds(length,length)[0]
    events=defaultdict(list)
    diag=0
    for n,r,k,w in data:
        start=max(a,(n*Q)//m);end=min(b,n*Q)
        if end<=start:continue
        events[start].append((r,k,w));events[end].append((r,k,-w))
        diag+=(end-start)*w*w//(1,3,2,2)[k]
    W=[[0]*4 for _ in range(4)]
    old=a;E=[0]*5
    events[b]
    for x,changes in sorted(events.items()):
        if x>old:
            for i,s,u,v in W:
                t=i+s+u+v-6*ell
                d=i-s+u+v
                z=u+v-2*i
                h=u-v
                # size-normalized integrand at input units 24Q.
                n=(i-ell)**2+3*(s//3-ell)**2+2*((u+v)//2-ell)**2
                assert t*t+d*d+z*z==6*n
                rotor=2*((u-i)**2+(v-u)**2+(i-v)**2)
                assert rotor-3*h*h==z*z
                for j,val in enumerate((t*t,d*d,z*z,3*h*h,rotor)):
                    E[j]+=(x-old)*val
        for r,k,dw in changes: W[r][k]+=dw
        old=x
    assert not any(any(row) for row in W)
    D=6*Q*(24*Q)**2
    e=sum(E[:3])
    return dict(energy=e/D,off=(e-6*diag)/D,diagonal=6*diag/D,
            total=E[0]/D,parity=E[1]/D,trace=E[2]/D,correction=E[3]/D,turnCost=E[4]/D)
def run(X):
    T=F(loglo(X),Q)
    R=delta/1000*(F(1,2)-delta)*T
    assert length<=2*R
    r=exp_bounds(2*R,2*R)[0]
    a=X*Q//r;b=X*Q*r//1
    end=b*exp_bounds(length,length)[0]//1
    data=[(p,*labels(p,move(p)),24*wt(p)[0]) for p in primes(a//Q+1,end//Q)]
    orig=analyze(data,a,b)
    reverse=analyze(list(reversed(data)),a,b)
    assert orig==reverse
    flip=analyze([(p,i,2 if k==3 else k,w) for p,i,k,w in data],a,b)
    assert all(orig[x]==flip[x] for x in ['energy','off','parity','trace','total'])
    kinds=[iter(sorted(k for _,i,k,_ in data if i==j)) for j in range(4)]
    clustered=analyze([(p,i,next(kinds[i]),w) for p,i,k,w in data],a,b)
    extra=[]
    for p in range(5,1+int(X**.2)+2):
        if p==23 or any(p%d==0 for d in range(2,isqrt(p)+1)):continue
        for k in range(5,X.bit_length()+1):
            n=p**k
            if n*Q>end:break
            if n*Q<a or gcd(k,6)!=1:continue
            tag=move(p)
            if tag>=2 and k%6==5:tag=5-tag
            extra.append((n,residues.index(p%12),tag,24*(loglo(p)*(n-1)//(n*n))))
    sift=analyze(data+extra,a,b)
    print(X,len(data),orig['off'],orig['correction'],clustered['off'],[x[0] for x in extra])
    return dict(X=X,primeCount=len(data),raw=orig,alignedTurns=flip,clustered=clustered,sifted=sift,
                extra=extra,energyRatio=clustered['energy']/orig['energy'])
if __name__=='__main__':
    test=[run(x) for x in (13**7,2**28,2**31,2**34,127**5)]
    (home/'order-probe.json').write_text(json.dumps(dict(delta=str(delta),length=str(length),
        convention='Rounded log and event coordinates. Reordered marks are controls only.',windows=test),indent=2))
