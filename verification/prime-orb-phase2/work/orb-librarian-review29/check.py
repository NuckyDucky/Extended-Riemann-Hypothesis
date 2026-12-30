"""Read-only fourth-batch checks. Run with Python 3.11+ and assertions enabled.
Exhaustive over feasible widths through 4 and every internal basis assignment
for one minimal-residual routing per orientation. Not exhaustive over tables.
A concrete bit packing models the bijections, not Lean's choice of equivalence.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent.parent
assert __debug__
stats = Counter()
L = lambda n: range(1 << n)
def labels(*widths):
    return product(*(L(n) for n in widths))

def routes(w, x,y,z,t,d):
    return [(d-p-q,p,q) for p in range(d+1) for q in range(d-p+1)
            if max(x+p,z+q)+max(y+p,t+q) <= w]

def faces(i,j,m,l,r,s):
    return ((i,l,r),(i,j,s),(m,j,r),(m,l,s))

def direct(widths):
    return {faces(*a) for a in labels(*widths)}

def routed(w, widths, rotate):
    x,y,z,t,d,e = widths
    if rotate:
        x,y,z,t,d,e = y,z,t,x,e,d
    h,p,q = min(routes(w,x,y,z,t,d))
    u,v = max(x+p,z+q),max(y+p,t+q)
    assert h <= 1 and u+v <= w
    seen = set()
    for s,rem in labels(e,h):
        for ii,mm,jj,ll in labels(u,u,v,v):
            stats['padded indices'] += 1
            i,pi = divmod(ii,1<<p)
            m,qm = divmod(mm,1<<q)
            j,pj = divmod(jj,1<<p)
            l,ql = divmod(ll,1<<q)
            if i>=1<<x or m>=1<<z or j>=1<<y or l>=1<<t:
                continue
            if pi!=pj or ql!=qm:
                continue
            r0=((pi<<q | ql)<<h) | rem
            r2=((pj<<q | qm)<<h) | rem
            a=((i,l,r0),(i,j,s),(m,j,r2),(m,l,s))
            if rotate:
                a=tuple((b,a0,c) for a0,b,c in (a[3],a[0],a[1],a[2]))
            assert a not in seen
            seen.add(a)
    return seen,e+h

def signed(basis,w):
    # An asymmetric table with negative weights and zeros at each site.
    M=1 if w==0 else 3
    return sum(prod((site*2+i+3*j+5*r+w)%(2*M+1)-M
                    for site,(i,j,r) in enumerate(a)) for a in basis)

def extras():
    # Evaluate the two signed branches independently on every bit input.
    for w in range(5):
        for a,b,c,d in labels(w,w,w,w):
            value=1
            for n in range(w):
                i,j,k,l=((x>>n)&1 for x in (a,b,c,d))
                value*=((j-i)*(l-k)+int(i==l and j==k))
            assert value==int(a==c and b==d)
            stats['bitwise wedge values']+=1
    for i,j,loopA,loopB in labels(1,1,1,1):
        for weight in range(-2,3):
            masked=sum(weight for r in L(1) if i==r==j and loopA==loopB)
            assert masked==(weight if i==j and loopA==loopB else 0)
    # All signed bit tables of height one. The wedge branch has one nonzero
    # signed position per row. The other branch uses the identity permutation.
    for A,B,C,D in product(tuple(product((-1,0,1),repeat=2)),repeat=4):
        target=sum(A[i]*B[j]*C[i]*D[j] for i,j in labels(1,1))
        wedge=sum(A[i]*(1-2*i)*B[1-i]*C[j]*(1-2*j)*D[1-j] for i,j in labels(1,1))
        swap=sum(A[i]*D[i]*B[j]*C[j] for i,j in labels(1,1))
        assert target==wedge+swap
        stats['signed bit tables']+=1
    for J in range(1,65):
        for w in range(J*J,J*J+3*J):
            k=w//J
            assert k>0 and w%k==w%J
            r=w%k
            assert r+r%2<=J-J%2
            stats['scale cases']+=1
    for D in range(1,6):
        T=2*D*(D+1)
        for w in range(T*T,T*T+100):
            for J in range(1,w+2):
                k=w//J
                assert k<=w//T or w%k+1<=w//T
                stats['threshold cases']+=1
        w=T*T
        H=1<<(w//(8*T))
        overhead=(2*H*w+1)**4
        print('digit budget at T^2',D,w,'H',H,
              'bits needed', (overhead-1).bit_length(),
              'available', w//D-w//(D+1)-w//T)
    # Test both orientations, including the threshold with unequal diagonals.
    for w in range(10):
        for x,y,z,t in product(range(w+1),repeat=4):
            for d in range(1,w-max(x+t,y+z)+1):
                for e in range(1,w-max(x+y,z+t)+1):
                    if d<e:
                        X,Y,Z,T,R,S=y,z,t,x,e,d
                    else:
                        X,Y,Z,T,R,S=x,y,z,t,d,e
                    zero=lambda W,N: any(max(X+p,Z+N-p)+max(Y+p,T+N-p)<=W
                                         for p in range(N+1))
                    if not zero(w,R):
                        assert zero(w-1,R-1)
                        assert 2*(1<<(S-1))==1<<S
                        stats['residual bit, '+('rotated' if d<e else 'direct')]+=1
                        stats['residual bit, unequal']+=int(d!=e)

def check():
    extras()
    for w in range(5):
        assert len({(a<<w)|b for a,b in labels(w,w)})==1<<(2*w)
        assert 2*w<=32*w
        for J in range(1,5):
            if J*J<=w:
                k=w//J
                assert k>=J and w%k==w%J
                assert w%k+(w%k)%2<=J-J%2
        for r in range(w+1):
            for x,y in product(range(w+1),repeat=2):
                if x+y+r>w: continue
                R=routes(w,x,y,x,y,r)
                low=int(x+y+r==w and r%2==1)
                assert {a for a,_,_ in R}==set(range(low,r+1))
                assert min(routes(w,y,x,y,x,r))[0]==low
                stats['tight odd']+=low
                stats['odd with spare']+=int(r%2==1 and low==0)
        for widths in product(range(w+1),repeat=6):
            x,y,z,t,d,e=widths
            if max(x+t+d,x+y+e,z+y+d,z+t+e)>w: continue
            stats['profiles']+=1
            expected=direct(widths)
            assert len(expected)==1<<sum(widths)
            values=[]
            costs=[]
            for turn in (False,True):
                actual,cost=routed(w,widths,turn)
                assert actual==expected,(widths,turn)
                stats['basis assignments']+=len(actual)
                values.append(signed(actual,w))
                costs.append(cost)
            assert costs[int(d<e)]==min(costs)
            assert costs[int(d<e)]<=min(d,e)+1
            assert values[0]==values[1]==signed(expected,w)
            for exponent in range(-2*w,2*w+1):
                # Negative exponents are real dyadic factors, never integer division.
                lhs=Fraction(2)**exponent*values[0]
                rhs=Fraction(values[1]*(1<<max(0,exponent)),1<<max(0,-exponent))
                assert lhs==rhs
                stats['dyadic cases']+=1
    # Independently enumerate the actual Term.restore index change.
    for w in range(5):
        for u in range(w+1):
            for v in range(w-u+1):
                orig={((i,b),(i,a),(j,a),(j,b)) for i,j,a,b in labels(u,u,v,v)}
                restored={((a,i),(a,j),(b,j),(b,i)) for i,j,a,b in labels(v,v,u,u)}
                assert orig==restored
                stats['restore indices']+=len(orig)
    print(dict(stats))

def digest(p):
    return sha256(Path(p).read_bytes()).hexdigest()

def evidence():
    seen=set()
    for name in ('Faces','FourTerms','Parity'):
        blob=json.loads((ROOT/'orb-librarian-join29'/f'{name}Inputs.json').read_text(encoding='utf-8-sig'))
        for row in [blob,*blob['inputs']]:
            key=(row['module'],row['source'])
            if key in seen: continue
            seen.add(key)
            assert digest(row['source_path'])==row['source'],key
            receipt=Path(row['receipt'])
            assert digest(receipt)==row['receipt_sha256'],key
            for part,hashval in row['parts'].items():
                checked=receipt.parent/part
                assert digest(checked)==hashval,key
                pooled=ROOT/'lean-research-engine'/'.data'/'projects'/'objects437'/hashval[:2]/hashval
                assert digest(pooled)==hashval,key
                if part in row['catalogue_hardlinks']:
                    assert pooled.samefile(row['catalogue_hardlinks'][part]),key
    print('manifest source/receipt/artifact entries',len(seen))
    for name in 'Trace Local Faces Broad SixTurn PolygonTerms FourTerms Consumer Parity Scale Sum Weight'.split():
        src,=ROOT.glob(f'orb-librarian-*/Orb{name}29.lean')
        log=src.with_suffix('.log')
        text=log.read_text(encoding='utf-8-sig') if log.exists() else ''
        reports=text.count('depends on axioms:')
        for line in text.splitlines():
            if 'depends on axioms:' in line:
                assert set(line.split('[')[-1].rstrip(']').split(', ')) <= {'propext','Classical.choice','Quot.sound'},line
        expected=src.read_text(encoding='utf-8-sig').count('#print axioms')
        print(name, reports, '/', expected, 'error' if 'error:' in text or 'sorryAx' in text
              else 'complete' if reports==expected else 'pending',
              'manifest match' if (src.stem,digest(src)) in seen else 'outside these manifests')

if __name__=='__main__':
    check()
    evidence()
