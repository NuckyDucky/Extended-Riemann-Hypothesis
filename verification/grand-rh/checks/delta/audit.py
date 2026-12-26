"""Independent cubic decoder, local arithmetic audit and forward data."""
import math, csv, hashlib, json
from coefficients import ROOT, N, check


def cubic(p):
    # Return trace,determinant of the standard representation of S3.
    # At 23 use the degree-one local factor, padded by a zero eigenvalue.
    if p==23: return 1,0
    # Quadratic reciprocity (-23/p)=(p/23), also valid at 2.
    residues={i*i%23 for i in range(1,12)}
    if p%23 not in residues: return 0,-1
    # Squarefree and even. Split completely iff X^p=X mod X^3-X-1.
    a,b,c=1,0,0
    for bit in bin(p)[2:]:
        d,e=2*b*c,c*c
        a,b,c=(a*a+d)%p,(2*a*b+d+e)%p,(b*b+2*a*c+e)%p
        if bit=='1': a,b,c=c,(a+c)%p,b
    return (2,1) if (a,b,c)==(0,1,0) else (-1,1)

def C(k,x,M):
    # Consecutive Chebyshev traces by doubling.
    a,b=2,x
    for bit in bin(k)[2:]:
        mid=(a*b-x)%M
        a,b=((a*a-2)%M,mid) if bit=='0' else (mid,(b*b-2)%M)
    return a

def audit():
    path=ROOT/f'tau-{N}.txt'
    tau=list(map(int,path.open()))
    assert len(tau)==N+1
    check(tau)
    spf=list(range(N+1))
    for i in range(2,1+math.isqrt(N)):
        if spf[i]==i:
            for j in range(i*i,N+1,i):
                if spf[j]==j: spf[j]=i
    hist={-1:0,0:0,1:0,2:0}
    powers=composites=brute=0
    lift=[0]*5
    rows=[]
    records=[]
    for p in range(2,N+1):
        f=spf[p]
        if p!=f:
            j=p//f
            assert tau[p]==tau[f]*tau[j]-(0 if j%f else f**11*tau[j//f])
            composites+=1
            continue
        t,d=cubic(p)
        if p<=5000:
            assert t==sum((x**3-x-1)%p==0 for x in range(p))-1
            brute+=1
        a,b=tau[p],p**11
        assert a*a<=4*b and (a-t)%23==0 and (b-d)%23==0
        hist[t]+=1
        if t==2: assert (a-1-b)%529==0
        if p!=23:
            mod=23**5
            q=(a*a*pow(b,-1,mod)-2)%mod
            assert q%23=={2:2,0:-2,-1:-1}[t]%23
            assert (C(3,q,mod)-2*d)%529==0 # P6
            v=(2*C(3,q,mod)-C(2,q,mod)-2*q+2)
            assert (v-9*int(t==-1))%529==0
            x=(q*q-2)%mod
            for r in range(5):
                assert (x-(2-3*int(t==-1)))%23**(r+1)==0
                lift[r]+=1
                if r<4: x=C(23,x,mod)
        rows.append((p,str(a),t,d))
        u,v=2,a
        n,m=p,1
        while n<=N:
            # Direct permutation cycle counts, no recurrence for the control.
            w=1 if p==23 else (2 if t==2 or (t==0 and m%2==0) or (t==-1 and m%3==0) else t)
            assert (v-w)%23==0
            assert v==tau[n]-(b*tau[n//p**2] if m>=2 else 0)
            assert v*v<=4*n**11
            records.append((n,p,m,v,w))
            powers+=1
            u,v,n,m=v,a*v-b*u,n*p,m+1
    with (ROOT/'primes.csv').open('w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['p','tau','sexticTrace','sexticDet'])
        out.writerows(rows)
    records.sort()
    with (ROOT/'powers.csv').open('w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['n','p','m','integerDeltaTrace','sexticTrace'])
        out.writerows(records)
    evidence=dict(N=N,primes=len(rows),composites=composites,prime_powers=powers,higher=powers-len(rows),
        brute=brute,classes=hist,levels=lift,sha256=hashlib.sha256(path.read_bytes()).hexdigest())
    assert len(rows)+composites==N-1
    print(evidence)
    (ROOT/'audit.json').write_text(json.dumps(evidence,indent=2))
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    audit()
