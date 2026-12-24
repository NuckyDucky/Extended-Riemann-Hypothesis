"""Competitor lists for the dense-projection computation.

Family `dec14`: regenerated the same way as
  push-20261224/verification/cylinder-crossing/experiments/2026-12-14/replay_adversarial.py
(sample_blocks, color_sample and dense_terms are copied verbatim below; that file
was not imported, so nothing is written into the repository).  Hash counters use
the exact face layout of `check_local`: u = hb, v = w - hb, odd labels give a zero face.

Family `rand`: r binary terms with u+v = w, shapes v = 0..w each present once
(so that `Full` can hold) plus extra random shapes; faces are Bernoulli(p) 0/1.
"""
import hashlib
from pathlib import Path
import numpy as np
from dp_core import make_term

REPLAY = Path(r'~\ERH-Link\push-20261224\verification\cylinder-crossing'
              r'\experiments\2026-12-14\replay_adversarial.py')


def replay_sha256():
    return hashlib.sha256(REPLAY.read_bytes()).hexdigest()

# ----- verbatim from replay_adversarial.py (Dec 14) -----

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


def check_local(h,w,x):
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

# ----- end of verbatim copy -----


def _log2(n):
    k = n.bit_length() - 1
    assert 1 << k == n
    return k


def faces_to_term(w, faces, kind):
    A, B, C, D = faces
    u, v = _log2(A.shape[1]), _log2(A.shape[2])
    return make_term(w, u, v, A, B, C, D, kind)


def hash_term(w, h):
    """The Dec 14 hash counter as a four-face term (u = hb, v = w - hb)."""
    n = 1 << w
    hb = max(1, max(h).bit_length())
    assert 3 * hb <= w
    H = 1 << hb
    u, v = hb, w - hb
    A = np.zeros((n, 1 << u, 1 << v), np.int64)
    B = np.zeros_like(A); C = np.zeros_like(A); D = np.zeros_like(A)
    for x in range(0, n, 2):
        hx = h[x // 2]
        A[x, hx, 0] = 1
        D[x, hx, 0] = 1
        for i in range(H):
            B[x, i, i * H + hx] = 1
            C[x, i, hx * H + i] = 1
    return make_term(w, u, v, A, B, C, D, 'hash')


def dec14_list(w, seed, hash_count, dense_count):
    """Same generator calls as replay(case): hashes from rng(seed), dense terms from rng(seed+100000)."""
    terms = []
    meta = dict(family='dec14', w=w, seed=seed, hash_count=hash_count, dense_count=dense_count)
    if hash_count:
        m = 1 << (w - 1)
        # Dec 14 used 128 initial blocks.  At small w the palette 2^(w//3) cannot colour the
        # resulting conflict graph, so halve the block count until colouring succeeds.
        count = 128
        while True:
            rng = np.random.default_rng(seed)
            old = sample_blocks(2 * m, count, rng)
            try:
                hashes = [color_sample(m, old, rng, 1 << (w // 3)) for _ in range(hash_count)]
                break
            except AssertionError:
                if count == 1:
                    raise
                count //= 2
        meta['block_count'] = count
        assert all(all(int(h[a] == h[c] and h[b] == h[d]) == int(a == c and b == d) for a, b, c, d in old)
                   for h in hashes)
        meta['hash_digest'] = hashlib.sha256(str(hashes).encode()).hexdigest()[:16]
        terms += [hash_term(w, h) for h in hashes]
        meta['_hashes'] = hashes
    if dense_count:
        for k, faces in enumerate(dense_terms(w, dense_count, np.random.default_rng(seed + 100000))):
            base = w + 1 + (2 if w % 2 == 0 else 0)
            kind = 'digitcut' if k <= w else ('transpose' if k < base else 'random')
            terms.append(faces_to_term(w, faces, kind))
    return terms, meta


def rand_list(w, r, seed, p=0.5):
    rng = np.random.default_rng(seed)
    n = 1 << w
    shapes = list(range(w + 1)) + [int(rng.integers(w + 1)) for _ in range(max(0, r - w - 1))]
    shapes = shapes[:r]
    terms = []
    for v in shapes:
        u = w - v
        faces = [(rng.random((n, 1 << u, 1 << v)) < p).astype(np.int64) for _ in range(4)]
        terms.append(make_term(w, u, v, *faces, kind='random'))
    return terms, dict(family='rand', w=w, r=r, seed=seed, p=p, shapes=shapes)
