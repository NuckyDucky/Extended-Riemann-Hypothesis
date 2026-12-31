"""Read-only, standard-library verification for the 31 December ellipse review.

Run with Python 3.11 or newer. The program uses neither Lean nor a catalogue.
The small cases close the written periodic proof. The extended range is a
cross-check of the formulas, not an extrapolation. Output is JSON on stdout.
"""
from fractions import Fraction as Fr
from math import isqrt, gcd
from time import perf_counter
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json

N = 100_000


def require(ok, where):
    if not ok:
        raise ArithmeticError(where)


def forms():
    # Both forms dominate (x*x+y*y)/2. Count every ordered, signed pair.
    A, B = [0]*(N+1), [0]*(N+1)
    r = isqrt(2*N)
    for x in range(-r,r+1):
        for y in range(-r,r+1):
            t = x*x+x*y+6*y*y
            if 0 < t <= N:
                A[t] += 1
            t = 2*x*x+x*y+3*y*y
            if 0 < t <= N:
                B[t] += 1
    require(all(x%2 == 0 for x in A+B), 'pair symmetry')
    return [(x-y)//2 for x,y in zip(A,B)], [(x+2*y)//2 for x,y in zip(A,B)]


def prefix(a, c, end, unsigned=False):
    # The default is the exact maximum for periodic weights bounded by 1.
    # unsigned=True instead takes the larger unrestricted absolute sum.
    v, total, best_n, best_l1 = [0]*c, 0, 1, 0
    for n in range(1,end+1):
        r = n%c
        if unsigned:
            total += abs(a[n])
        else:
            old = v[r]
            v[r] += a[n]
            total += abs(v[r])-abs(old)
        if total*total > c*c*n:
            raise AssertionError((c,n,total))
        if total*total*best_n > best_l1*best_l1*n:
            best_n, best_l1 = n, total
    return dict(last=end,c=c,first_maximum_n=best_n,l1=best_l1,
                max_squared_ratio=str(Fr(best_l1**2,c**2*best_n)))


def row_cases(a):
    # Exact comparison for the written large-X argument.
    # 4/sqrt(23) < 9/10 - 1/16, and at N_rows=24
    # 24 + 1/2 + 7 sqrt(23)/8 < 24 sqrt(23)/4.
    require(Fr(16,23)<(Fr(9,10)-Fr(1,16))**2, 'large periodic')
    require(196**2 < 41**2*23, 'large unweighted')
    small=[prefix(a,1,827),prefix(a,2,63),prefix(a,3,63),prefix(a,4,63,True)]
    # Fresh counting by the two disjoint progressions inside the common ellipse.
    b = [0]*(N+1)
    ns = isqrt(16*N//23)
    for s in range(-ns,ns+1):
        plus = (s%2 == 0)
        offset = s+2 if plus else s
        for k in range(-isqrt(N)-abs(s)-2,isqrt(N)+abs(s)+3):
            r = offset+4*k
            v = r*r+r*s+6*s*s
            require(v%4 == 0, 'integrality')
            if 0 < v <= 4*N:
                b[v//4] += 1 if plus else -1
    require(b == [2*x for x in a], 'row counts')
    for c in range(1,65):
        hist = [0]*c
        for s in range(2*c):
            for k in range(c):
                r=s+(0 if s%2 else 2)+4*k
                hist[((r*r+r*s+6*s*s)//4)%c] += -1 if s%2 else 1
        require(not any(hist), ('zero signed means',c))
    return small


def conv(x,y):
    out=[0]*(N+1)
    for i in range(1,N+1):
        if x[i]:
            for j in range(1,N//i+1):
                out[i*j] += x[i]*y[j]
    return out


def inv(a):
    require(a[1]==1, 'unit')
    b=[0]*(N+1)
    b[1]=1
    for i in range(1,N+1):
        if b[i]:
            for j in range(2,N//i+1):
                b[i*j]-=b[i]*a[j]
    require(conv(b,a)==[0,1]+[0]*(N-1), 'inverse')
    return b


def number_checks(a,m):
    legendre = [0 if not j%23 else (1 if pow(j,11,23)==1 else -1) for j in range(N+1)]
    require(m==conv([0]+[1]*N,legendre),'mass character')
    sums=[sum(legendre[:j+1]) for j in range(1,24)]
    require(sums[8]==max(sums)==5 and sums[-1]==0,'character period')
    def harmonics(x,k):
        h=[Fr()]
        for j in range(1,k+1):
            h.append(h[-1]+Fr(x[j],j))
        return h
    ha,he=harmonics(a,23),harmonics(legendre,9)
    require(sum(a[1:24])==0 and max(ha)==1 and ha[-1]==Fr(5201,14352),'signed harmonic')
    require((1-ha[-1])**2>Fr(4,23),'Abel remainder')
    require(he[9]==max(he)==Fr(5401,2520),'mass harmonic')
    b=inv(a)
    u=list(map(abs,b))
    require(all(x<=y for x,y in zip(u,m)),'inverse majorant')
    left=conv(conv(u,u),u)
    right=conv(conv(m,m),a)
    require(all(x<=y for x,y in zip(left,right)),'coefficientwise cube')
    q=[0]*(N+1)
    for d in range(1,isqrt(N)+1):
        for k in range(1,N//(d*d)+1):
            q[d*d*k]+=b[d]*a[k]
    # Independent Euler construction for all coefficients.
    f=[0]*(N+1)
    f[1]=1
    spf=list(range(N+1))
    for i in range(2,isqrt(N)+1):
        if spf[i]==i:
            for j in range(i*i,N+1,i):
                if spf[j]==j:
                    spf[j]=i
    kinds=Counter()
    for n in range(2,N+1):
        p=spf[n]
        j,d=0,n
        while d%p==0:
            j+=1
            d//=p
        if n==p:
            t=a[n]
            require((t,m[n]) in {(2,2),(0,0),(-1,2),(1,1)}, ('type',n))
            require((t==1)==(p==23),('ramified',n))
            kinds[{2:'identity',0:'inert',-1:'turn',1:'ramified'}[t]]+=1
        f[n]=f[d]*(a[p] if j==1 else int(j==2 and p!=23))
    require(f==q and list(map(abs,q))==u,'squarefree ideal product')
    require(q[37**2]==q[31**2]==1 and b[37**2]==-1 and b[31**2]==1, 'parity witness')
    require(all((x+y)%2==0 for x,y in zip(q,b)), 'even halves')
    selections=[(),(2,),(23,),(2,3,23,31,37,59),tuple(p for p in range(2,101) if spf[p]==p)]
    period_tests=0
    for pp in selections:
        mask=[0]*(N+1)
        mask[1]=1
        for n in range(2,N+1):
            p=spf[n]
            mask[n]=mask[n//p] if p in pp else 0
        product=1
        for p in pp:
            product*=p
        erased=conv([x*t for x,t in zip(b,mask)],a)
        require(all(erased[j]==(a[j] if gcd(j,product)==1 else 0) for j in range(1,N+1)),('erasure',pp))
        # The shorter periodic cost factors prime-by-prime, even with shared primes.
        for d in range(1,N+1):
            if not (mask[d] and b[d]):
                continue
            parts=[]
            t=d
            while t>1:
                p=spf[t]
                power=1
                while t%p==0:
                    power*=p
                    t//=p
                parts.append(power)
            for c in (1,2,3,4,6,9,23,46,64,69,529,1147,6006):
                shared=1
                for v in parts:
                    shared*=gcd(c,v)
                require(shared==gcd(c,d) and (d*(c//shared))%c==0, ('period',c,d))
                period_tests+=1
    return dict(period_tests=period_tests,primes_by_kind=dict(kinds),prime_total=sum(kinds.values()),
                cube_indices=N,cube_strict=sum(x<y for x,y in zip(left,right)),
                squarefree_indices=N,erasure_sets=selections,erasure_indices=N*len(selections),
                character_prefix=sums,character_harmonic_max=str(he[9]),
                harmonic_at_23=str(ha[-1]),signed_prefix_nonzero=[[j,a[j]] for j in range(1,24) if a[j]],
                parity_witness=[[p,p*p,q[p*p],b[p*p],(q[p*p]+b[p*p])//2] for p in (31,37)])


if __name__=='__main__':
    start=perf_counter()
    a,m=forms()
    small=row_cases(a)
    stress=[prefix(a,c,N) for c in range(1,65)]
    out=dict(result='PASS',limit=N,script_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
             small_cases=small,stress_pairs=len(stress)*N,
             row_crosscheck=N,arithmetic=number_checks(a,m))
    out['seconds']=round(perf_counter()-start,4)
    print(json.dumps(out,indent=2))
