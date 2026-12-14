#!/usr/bin/env python3
"""Replay the Dec 14 adversarial witnesses without LLL or a solver.
The full hash arrays are regenerated with NumPy 2.3.5 and checked by digest.
"""
import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path
import numpy as np


def sample_blocks(n,count,rng):
    m=n//2
    chosen={(int(i)//m,int(i)%m,int(i)//m,int(i)%m) for i in rng.choice(m*m,size=min(m*m,max(1,count//4)),replace=False)}
    count=min(count,m**4)
    while len(chosen)<count:chosen.add(tuple(int(x) for x in rng.integers(m,size=4)))
    return sorted(chosen)


def color_sample(m,blocks,rng,palette):
    adj=[set() for _ in range(m)]
    for a,b,c,d in blocks:
        options=[(x,y) for x,y in [(a,c),(b,d)] if x!=y]
        if not options:continue
        x,y=options[int(rng.integers(len(options)))]
        adj[x].add(y);adj[y].add(x)
    colors=[-1]*m
    priority=rng.permutation(m)
    active={i for i in range(m) if adj[i]}
    while active:
        a=max(active,key=lambda i:(len({colors[j] for j in adj[i] if colors[j]>=0}),len(adj[i]),int(priority[i])))
        used={colors[j] for j in adj[a]};allowed=[c for c in range(palette) if c not in used]
        assert allowed
        colors[a]=allowed[int(rng.integers(len(allowed)))];active.remove(a)
    for i,c in enumerate(colors):
        if c<0:colors[i]=int(rng.integers(palette))
    return colors


def target(x):
    a,b,c,d=x
    return int(a==c and b==d)


def check_local(h,w,x):
    # Four ordinary faces: A(a,i,y) fixes i=a,y=0; B(b,i,x)
    # fixes x=iH+b; C(c,j,x) fixes x=cH+j; D(d,j,y) fixes j=d,y=0.
    # Here a,b,c,d are hash values; an odd external label has a zero face.
    hb=max(1,max(h).bit_length());assert 3*hb<=w
    if any(v%2 for v in x):return 0
    a,b,c,d=[h[v//2] for v in x];H=1<<hb
    i,y=a,0;j=d;wire=i*H+b
    assert i<H and j<H and wire<1<<(w-hb) and y==0
    return int(wire==c*H+j)


def dense_terms(w,r,rng):
    n=1<<w
    out=[]
    for v in range(w+1):
        u=w-v
        a=np.zeros((n,1<<u,1<<v),dtype=np.int64)
        for x in range(n):a[x,x>>v,x&((1<<v)-1)]=1
        out.append((a,a,a,a))
    if w%2==0:
        d=1<<(w//2)
        eye=np.repeat(np.eye(d,dtype=np.int64)[None],n,axis=0)
        a=np.zeros((n,d,d),dtype=np.int64);b=np.zeros_like(a)
        for x in range(n):a[x,x//d,x%d]=1;b[x,x%d,x//d]=1
        out.extend([(eye,a,eye,b),(a,eye,b,eye)])
    while len(out)<r:
        v=int(rng.integers(w+1));u=w-v
        out.append(tuple(rng.integers(0,2,(n,1<<u,1<<v),dtype=np.int64) for _ in range(4)))
    assert len(out)==r
    return out


def replay(case):
    w=case['w'];m=1<<(w-1);rng=np.random.default_rng(case['seed'])
    old=sample_blocks(2*m,128,rng)
    hashes=[color_sample(m,old,rng,1<<(w//3)) for _ in range(case['hash_count'])]
    assert hashlib.sha256(json.dumps(hashes,separators=(',',':')).encode()).hexdigest()==case['digest']
    assert len(set(zip(*hashes)))==case['distinct']
    assert all(all(target(tuple(h[a] for a in block))==target(block) for block in old) for h in hashes)
    f={}
    for z,*block in case['blocks']:
        assert z in (-1,1) and len(block)==4 and all(0<=a<m for a in block)
        for bits in itertools.product((0,1),repeat=4):
            x=tuple(2*a+b for a,b in zip(block,bits));assert x not in f
            f[x]=z*(-1)**sum(bits)
    for j in range(4):
        margins=Counter()
        for x,z in f.items():margins[x[:j]+x[j+1:]]+=z
        assert all(v==0 for v in margins.values())
    assert sum(z*target(x) for x,z in f.items())==4
    assert sum(z>0 for z in f.values())==sum(z<0 for z in f.values())==case['count']
    for h in hashes:assert sum(z*check_local(h,w,x) for x,z in f.items())==0
    if case['dense_count']:
        assert w==8  # individual contractions count at most 2^(2w) <= 65536
        ix=np.array(list(f),dtype=np.int64);coef=list(f.values())
        for faces in dense_terms(w,case['dense_count'],np.random.default_rng(case['seed']+100000)):
            a,b,c,d=[face[ix[:,i]] for i,face in enumerate(faces)]
            if a.shape[-1]<=a.shape[-2]:
                raw=np.sum((a@d.swapaxes(-1,-2))*(c@b.swapaxes(-1,-2)).swapaxes(-1,-2),axis=(-1,-2),dtype=np.int64)
            else:
                raw=np.sum((b.swapaxes(-1,-2)@a)*(d.swapaxes(-1,-2)@c).swapaxes(-1,-2),axis=(-1,-2),dtype=np.int64)
            assert sum(int(x)*int(y) for x,y in zip(raw,coef))==0
    print(f'ADVERSARIAL_PASS w={w} counters={case["hash_count"]+case["dense_count"]} support={len(f)} target=4')


if __name__=='__main__':
    cases=json.loads(Path(__file__).with_name('adversarial_certificates.json').read_text())
    assert len(cases)==5
    for case in cases:replay(case)
    print('ADVERSARIAL_PASS 5/5')
