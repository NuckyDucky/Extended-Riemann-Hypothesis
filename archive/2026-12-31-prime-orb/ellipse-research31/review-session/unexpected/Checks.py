"""Exact small regressions for Review.md. Python 3.10+, standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import factorial, isqrt, prod
import json

# Tuple entries are denominator coefficients of 1 / A(T).
D = {'I': ((1,-2,1), (1,-2,1)), 'T': ((1,-2,1), (1,1,1)),
     'S': ((1,0,-1), (1,0,-1)), 'R': ((1,-1), (1,-1))}
def inverse(poly, size):
    a = [1]
    for j in range(1,size+1):
        a.append(-sum(t*a[j-h] for h,t in enumerate(poly) if 0<h<=j))
    return a

A = {g: tuple(inverse(row,60) for row in D[g]) for g in D}
def moment(g,i,j,k):
    return sum(t*A[g][i][j-h]*(j-h)**k for h,t in enumerate(D[g][i]) if h<=j)

def powered(g,j):
    return 'I' if (g=='T' and j%3==0) or (g=='S' and j%2==0) else g

def primes_and_forms(N):
    # Each form >= (x^2+y^2)/2.
    bound = isqrt(2*N)
    U,V = Counter(), Counter()
    for x,y in product(range(-bound,bound+1),repeat=2):
        U[x*x+x*y+6*y*y] += 1
        V[2*x*x+x*y+3*y*y] += 1
    counts=Counter()
    for p in range(2,N+1):
        if any(p%d==0 for d in range(2,isqrt(p)+1)): continue
        roots=sum((x*x*x-x-1)%p==0 for x in range(p))
        g={0:'T',1:'S',2:'R',3:'I'}[roots]
        assert (g=='R')==(p==23)
        assert (U[p],V[p])=={'I':(4,0),'T':(0,2),'S':(0,0),'R':(2,0)}[g]
        # Coefficients of c^0,c^1,c^2, then (c−1)^0,(c−1)^1,(c−1)^2 over F_3.
        a,b=U[p]//2,V[p]//2
        observed=((a+2*b)%3,(b+2*b)%3,b%3)
        assert observed=={'I':(2,0,0),'T':(2,0,1),'S':(0,0,0),'R':(1,0,0)}[g]
        assert (U[p]+V[p])//2=={'I':2,'T':1,'S':0,'R':1}[g]
        counts[g]+=1
    return counts

def local_checks():
    counts=Counter()
    for g,j in product(D,range(1,61)):
        h=powered(g,j)
        m,a=[moment(g,i,j,1) for i in range(2)]
        X={'S':0,'T':1,'I':2,'R':1}[h]
        assert 2*m+a==3*X
        U=X*X+(g=='R')
        assert (3*X-U,2*U-3*X)==(m,a)
        assert (m+2*a)*(m-a)==0
        if g=='R':
            assert moment(g,0,j,2)==moment(g,1,j,2)==2*j-1
        counts['prime_power_rows']+=1
        if h!='I': continue
        trit={'S':0,'T':1,'I':2}[g]
        assert sum(moment(g,i,j,2) for i in range(2))==8*j-8+2*j*trit
        for i,k in product(range(2),range(1,13)):
            scalar=(g=='I' or (i==0 and g=='T'))
            calc=j**k-(j-2)**k+j*scalar*(j**k-2*(j-1)**k+(j-2)**k)
            assert moment(g,i,j,k)==calc
            counts['reset_higher_moments']+=1
        # Regular S3 representation, by multiplying the three denominator polynomials.
        factors=[D[g][0],D[g][1],D[g][1]]
        d=[1]
        for row in factors:
            tmp=[0]*(len(row)+len(d)-1)
            for u,v in product(range(len(row)),range(len(d))):tmp[u+v]+=row[u]*d[v]
            d=tmp
        b=inverse(d,j)
        m2=sum(t*b[j-u]*(j-u)**2 for u,t in enumerate(d) if u<=j)
        f={'I':1,'T':3,'S':2}[g]
        assert m2==6*j-36+(36*j)//f
        counts['regular_resets']+=1
    return counts

def bvalues(g,j):
    if g=='R': return Q(2*j-1,2),Q(2*j-1,2)
    if g=='S': return j-1,j-1
    b=Q(3*j,2)-1
    return b,b if g=='I' else j-1+(0,Q(1,2),Q(-1,2))[j%3]

def raw_rows(gs,js,ls):
    # Evaluate the actual factorization sum in integer specializations of log p.
    # Every nonzero denominator coefficient is present. No product rule is used.
    d=len(gs)
    rows=[[0]*(d+3) for _ in range(2)]
    parts=[[(v,j-h) for h,v in enumerate(zip(*D[g])) if h<=j] for g,j in zip(gs,js)]
    for term in product(*parts):
        lr=sum(l*e for l,(_,e) in zip(ls,term))
        for i in (0,1):
            w=prod(v[i]*A[g][i][e] for g,(v,e) in zip(gs,term))
            for k in range(d+3):rows[i][k]+=w*lr**k
    return rows

def product_checks():
    counts=Counter()
    groups=defaultdict(set)
    # All ordered triples of unramified classes with valuations 1,...,6.
    # Periodically insert a fourth prime, 23, to exercise the ramification correction.
    for gs0,js0 in product(product('ITS',repeat=3),product(range(1,7),repeat=3)):
        gs,js=gs0,js0
        if sum(js)%4==0:gs,js=gs+('R',),js+(4,)
        d=len(gs)
        logs=(2,3,5,7)[:d]
        u,v=raw_rows(gs,js,logs)
        counts['ordered_profiles']+=1
        counts['with_23']+=('R' in gs)
        if any(g=='S' and j%2 for g,j in zip(gs,js)):
            assert not any(u+v)
            counts['invisible_odd_swap']+=1
            continue
        assert not any(u[:d]+v[:d])
        t=sum(g=='T' and j%3!=0 for g,j in zip(gs,js))
        r=Q(-1,2)**t
        B=2**(d-gs.count('R'))*prod(logs)
        for theta in (-1,1):
            a=u[d]-theta*v[d]
            b=u[d+1]-theta*v[d+1]
            assert a==factorial(d)*B*(1-theta*r)
            c=tuple(x-theta*r*y for x,y in map(lambda z:bvalues(*z),zip(gs,js)))
            assert b==factorial(d+1)*B*sum(x*l for x,l in zip(c,logs))
            if theta==-1 or t:
                for g,j,z in zip(gs,js,c):
                    if g=='R':continue
                    possible=[h for h in 'ITS' if h!='S' or not j%2]
                    matches={h for h in possible if bvalues(h,j)[0]-theta*r*bvalues(h,j)[1]==z}
                    assert matches==({'I','T'} if j==1 else {g})
                groups[js,theta,r,c].add(tuple(g if j>1 else '*' for g,j in zip(gs,js)))
            elif 'T' not in gs:
                assert u==v
                counts['identical_rows']+=1
            else:
                assert a==0 and b!=0
                T=[(g,j,l) for g,j,l in zip(gs,js,logs) if g=='T']
                assert 2*b==factorial(d+1)*B*sum(j*l for _,j,l in T)
                x,y=raw_rows(*zip(*T))
                q=len(T)
                y0=Q(x[q+2]-y[q+2],(q+2)*(x[q+1]-y[q+1]))
                observed=Q(u[d+2]-v[d+2],(d+2)*b)
                expect=sum(bvalues(g,j)[0]*l for g,j,l in zip(gs,js,logs) if g!='T')
                assert observed-y0==expect
                counts['theta1_next_moment']+=1
        if all(powered(g,j) in ('I','R') for g,j in zip(gs,js)):
            y=Q(4*(u[d+1]+v[d+1]),(d+1)*(u[d]+v[d]))
            y-=sum((4*(j-1)+2*(g=='R'))*l for g,j,l in zip(gs,js,logs))
            assert y==sum(j*{'S':0,'T':1,'I':2,'R':0}[g]*l for g,j,l in zip(gs,js,logs))
            counts['whole_product_resets']+=1
    assert all(len(v)==1 for v in groups.values())
    assert raw_rows('ITI',(1,1,6),(2,3,5))==raw_rows('TII',(1,1,6),(2,3,5))
    return counts

def c3_check():
    # Integers in Z[zeta_3] as pairs (a,b) representing a+b*zeta_3.
    add=lambda x,y:(x[0]+y[0],x[1]+y[1])
    mul=lambda x,y:(x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]-x[1]*y[1])
    scale=lambda n,x:(n*x[0],n*x[1])
    one=(1,0)
    zeta=(0,1)
    result={}
    for j in range(3,61,3):
        orientations=[]
        for z in (zeta,mul(zeta,zeta)):
            # Denominator (1-t)^2(1-zt). Direct inversion.
            d=[one,add((-2,0),scale(-1,z)),add(one,scale(2,z)),scale(-1,z)]
            a=[one]
            for h in range(1,j+1):
                y=(0,0)
                for e in range(1,min(h,3)+1):y=add(y,mul(d[e],a[h-e]))
                a.append(scale(-1,y))
            M=[]
            for k in range(4):
                w=(0,0)
                for e,c in enumerate(d):w=add(w,scale((j-e)**k,mul(c,a[j-e])))
                M.append(w)
            assert M[:3]==[(0,0),(3,0),(8*j-9,0)]
            six=add(add(M[3],scale(-3*(j-2),M[2])),scale(3*j*j-12*j+11,M[1]))
            assert six==scale(6,a[j])
            assert mul(add(a[j],(-1,0)),add(one,scale(-1,z)))==(j,0)
            orientations.append(M[3])
        assert orientations[0]!=orientations[1]
        if j==3:result['M3_at_j3']=orientations
    result['ordered_pairs_of_orientations']=20
    return result

def cube_checks():
    counts=Counter()
    for e in range(1,13):
        u,v=raw_rows(('T','I'),(e,e),(2,3))
        assert u[2]-v[2]==(0 if e%3==0 else 12*2*3)
        if e%3:
            counts['nonmultiple_counterexamples']+=1
            continue
        for d in (1,2,3):
            for gs,js in product(product(D,repeat=d), product(range(1,5),repeat=d)):
                if gs.count('R')>1:continue
                ls=(2,3,5)[:d]
                u,v=raw_rows(gs,tuple(e*j for j in js),ls)
                expected=2*e*js[0]*ls[0]**2 if gs==('T',) else 0
                assert u[2]-v[2]==expected
                counts['multiple_of_three_profiles']+=1
    return counts

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python without -O')
    print(json.dumps({'forms_and_cubic_through_2000':primes_and_forms(2000),
                      'local':local_checks(),'products':product_checks(),
                      'cube':cube_checks(),
                      'cyclic_orientation':c3_check()},indent=2,sort_keys=True))
