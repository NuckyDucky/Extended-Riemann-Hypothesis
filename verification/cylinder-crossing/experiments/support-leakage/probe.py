#!/usr/bin/env python3
"""Exact nonnegative support/rectangle leakage tests. NumPy 2.3.5.
All arithmetic integer; no solver and no floating-point rank claims.
"""
import argparse
import itertools
import json
from pathlib import Path
import numpy as np


def cut(a,b,c,d):
    n,u,v=a.shape
    if v<=u:
        left=np.einsum('aiy,bix->abyx',a,b,optimize=True).reshape(n*n,v*v)
        right=np.einsum('cjx,djy->cdyx',c,d,optimize=True).reshape(n*n,v*v)
    else:
        left=np.einsum('aiy,djy->adij',a,d,optimize=True).reshape(n*n,u*u)
        right=np.einsum('bix,cjx->cbij',b,c,optimize=True).reshape(n*n,u*u)
    return left,right


def ledger(left,right):
    diag=left*right
    choose=np.argmax(diag,axis=0)
    live=np.max(diag,axis=0)>0
    marks=np.unique(choose[live])
    total_diag=int(diag.sum())
    off=int((left.sum(axis=0)*right.sum(axis=0)).sum())-total_diag
    outside=total_diag-int(diag[marks,:].sum())
    assert len(marks)<=left.shape[1]
    assert 2*outside<=off
    if off==0: assert np.count_nonzero(diag.sum(axis=1))<=left.shape[1]
    return total_diag,off,outside,len(marks)


def exhaustive_one_bit():
    masks=np.array([[int((m>>k)&1) for k in range(4)] for m in range(16)],dtype=np.int64)
    ix=np.array(list(itertools.product(range(16),repeat=4)),dtype=np.int64)
    out=[]
    for u,v in ((1,2),(2,1)):
        A,B,C,D=[masks[ix[:,i]].reshape(-1,2,u,v) for i in range(4)]
        if v<=u:
            L=np.einsum('naiy,nbix->nabyx',A,B,optimize=True).reshape(-1,4,1)
            R=np.einsum('ncjx,ndjy->ncdyx',C,D,optimize=True).reshape(-1,4,1)
        else:
            L=np.einsum('naiy,ndjy->nadij',A,D,optimize=True).reshape(-1,4,1)
            R=np.einsum('nbix,ncjx->ncbij',B,C,optimize=True).reshape(-1,4,1)
        ds=(L*R).reshape(-1,4)
        off=L.sum(axis=1).ravel()*R.sum(axis=1).ravel()-ds.sum(axis=1)
        outside=ds.sum(axis=1)-ds.max(axis=1)
        assert np.all(2*outside<=off)
        clean=off==0
        support=np.count_nonzero(ds,axis=1)
        assert np.all(support[clean]<=1)
        out.append({'internal_dimensions':[u,v],'cases':len(ix),'nonzero_clean_terms':int(np.count_nonzero(clean & (support>0))),'max_clean_support':int(support[clean].max())})
    return out


def positive_term(w,anchor,h):
    n=1<<w;m=1<<(w//2);v=1<<(w-w//2);B=m*m
    a=np.zeros((n,m,v),dtype=np.int64);b=np.zeros_like(a);c=np.zeros_like(a);d=np.zeros_like(a)
    for i in range(m):a[anchor,i,i]=c[anchor,i,i]=1
    for z in range(h*B,(h+1)*B):
        i,x=divmod(z%B,m);b[z,i,x]=1;d[z,x,i]=1
    return a,b,c,d


def positive_construction(w):
    n=1<<w;m=1<<(w//2);R=m*m
    r=n*(n//R)
    if w<=4:
        target=np.eye(n*n,dtype=np.int64)
        accum=np.zeros_like(target)
        for a in range(n):
            for h in range(n//R):
                faces=positive_term(w,a,h)
                L,U=cut(*faces)
                d,off,rem,_=ledger(L,U)
                assert (d,off,rem)==(R,0,0)
                raw=L@U.T
                assert np.count_nonzero(raw)==R and np.max(raw)==1
                accum+=raw
        assert np.array_equal(accum,target)
    else:
        assert r*R==n*n and R<=n and n%R==0
        assert len({(i,x) for i in range(m) for x in range(m)})==R
        if w<=10:
            for b in range(n):
                h,z=divmod(b,R);i,x=divmod(z,m)
                assert h<n//R and h*R+i*m+x==b
    return {'w':w,'N':n,'rank_or_rectangle_cap':R,'optimal_positive_terms':r,'full_dense_replay':w<=4}


def random_checks(seed):
    rng=np.random.default_rng(seed);out=[]
    for w in range(2,7):
        n=1<<w;cases=0;tight=0;largest=0
        for v in range(w+1):
            u=w-v
            for density in (0.05,0.15,0.5,0.95):
                for repeat in range(5):
                    faces=tuple((rng.random((n,1<<u,1<<v))<density).astype(np.int64) for _ in range(4))
                    L,R=cut(*faces);d,off,rem,m=ledger(L,R)
                    cases+=1;tight+=int(2*rem==off);largest=max(largest,m)
        out.append({'w':w,'cases':cases,'equalities':tight,'max_representatives':largest})
    return out


def signed_control(w):
    n=1<<w
    total_mass=8**w;diag_mass=4**w
    off=total_mass-diag_mass
    P=[];Q=[];Y=[]
    for a,b,c,d in itertools.product((0,1),repeat=4):
        P.append(int(a==d and b==c));Q.append((b-a)*(d-c));Y.append(int(a==c and b==d))
    P=np.array(P);Q=np.array(Q);Y=np.array(Y)
    assert np.array_equal(P+Q,Y)
    assert (abs(P)+abs(Q)).sum()==8 and ((abs(P)+abs(Q))*Y).sum()==4
    if w<=4:
        total=np.array([1]);absolute=np.array([1]);target=np.array([1])
        for _ in range(w):
            total=np.kron(total,P+Q);absolute=np.kron(absolute,abs(P)+abs(Q));target=np.kron(target,Y)
        assert np.array_equal(total,target)
        assert int(absolute[target==0].sum())==off
    return {'w':w,'N':n,'signed_terms':n,'uncancelled_target_mass':diag_mass,'off_diagonal_absolute_mass':off,'full_dense_replay':w<=4}


def main():
    p=argparse.ArgumentParser();p.add_argument('--output',type=Path,default=Path(__file__).with_name('results.json'));a=p.parse_args()
    result={'exhaustive_one_bit':exhaustive_one_bit(),'positive_construction':[positive_construction(w) for w in range(1,16)],'random_rectangle_ledgers':random_checks(20261214),'signed_control':[signed_control(w) for w in range(1,16)]}
    a.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
    print('SUPPORT_LEAKAGE_PASS')

if __name__=='__main__':main()
