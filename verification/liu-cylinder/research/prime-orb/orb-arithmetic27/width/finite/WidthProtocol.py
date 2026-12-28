"""Query exactly the chosen coordinates of the Prime Orb signed display.

Run with Python 3.10+ and assertions enabled. The decoder gets the first
54 ordinary ternary coordinates and the method read139(i). That method gives
one ternary entry of the signed total on request. The decoder never gets
a hidden word or a full signed array. See WidthBatches.cpp for the universal
14+2+2 verification. This program is the live decoder and its regression test.
"""
import argparse
from collections import defaultdict, Counter
from itertools import product, combinations
from pathlib import Path
from random import Random
from subprocess import check_output

from WidthDictionary import totals
from WidthSplice import matrices, reduce, rank, mul, times, H, N, as_triples

PREFIX = (29,53,28,7,71,33,49,48,35,12,57,42,50,34)
ROWS = Path(__file__).with_name("WidthResponses.txt")
U, V = matrices()
B = [r[:H] for r in U]
C = [r[H:] for r in U]
# D-I = +1 on the first components and zero on the rest.
assert all(tuple((z-y)%3 for z,y in zip(v,u)) == b+(0,)*54 for u,v,b in zip(U,V,B))
MASKS = [tuple(sum(1 << i for i,v in enumerate(r) if s==v) for s in (1,2)) for r in B]


def inverse(a):
    n, det, x = reduce(a)
    eye = [tuple(int(i==j) for i in range(n)) for j in range(n)]
    assert det and times(a,x)==times(x,a)==eye
    return x


L = inverse(C[:54])
EXTEND = times(C,L)
assert times(EXTEND,U[:54]) == U
SEED = [B[i] for i in PREFIX]
PIV = rank(list(zip(*SEED)),indices=True)
FREE = sorted(set(range(H))-set(PIV))
assert len(PIV)==14 and len(FREE)==13
INV = inverse([tuple(r[i] for i in PIV) for r in SEED])
LINK = times(INV,[tuple(r[i] for i in FREE) for r in SEED])


def vector(w):
    return tuple(1 if (w >> i)&1 else -1 for i in range(H))


def response(i,w):
    p,m = MASKS[i]
    return ((2*((w&p).bit_count()-(w&m).bit_count()))-p.bit_count()+m.bit_count())%3


def restrictions():
    # Each bit represents a possible choice of the 13 free signs of the prefix.
    bad = [[0]*3 for _ in PIV]
    entries = []
    for j,a in enumerate(product((-1,1),repeat=len(FREE))):
        v = mul(LINK,a)
        for k,t in enumerate(v):
            bad[k][t] |= 1<<j
        free = sum(1<<i for i,t in zip(FREE,a) if t>0)
        entries.append((free,v))
    return bad,entries


BAD, ENTRIES = restrictions()


def candidates(answers):
    u = mul(INV,answers)
    s = (1<<len(ENTRIES))-1
    for k,t in enumerate(u):
        s &= ~BAD[k][t]
    result = []
    while s:
        one = s & -s
        free,v = ENTRIES[one.bit_length()-1]
        word = free | sum(1<<i for i,x,y in zip(PIV,u,v) if (x-y)%3==1)
        assert mul(SEED,vector(word))==answers
        result.append(word)
        s ^= one
    assert 7 <= len(result) <= 58
    return result


def pairs(excluded):
    return combinations((i for i in reversed(range(N)) if i not in excluded),2)


def see(indices,w):
    return tuple(response(i,w) for i in indices)


def last(group,used):
    if len(group)==1:
        return ()
    for pair in pairs(used):
        if len({response(pair[0],w) for w in group})==1:
            continue
        if len({see(pair,w) for w in group})==len(group):
            return pair
    return None


def choose(group):
    for pair in pairs(PREFIX):
        parts=defaultdict(list)
        for w in group:
            parts[see(pair,w)].append(w)
        if max(map(len,parts.values()))>9:
            continue
        finish = {k:last(v,PREFIX+pair) for k,v in parts.items()}
        if None not in finish.values():
            return pair,parts,finish
    raise RuntimeError("no second pair")


def recover(y54,read139):
    assert len(y54)==54
    y=mul(EXTEND,y54)
    seen=set()
    trace=[]
    def ask(indices):
        assert not seen.intersection(indices) and len(indices)==len(set(indices))
        seen.update(indices)
        return tuple((read139(i)-y[i])%3 for i in indices)
    a=ask(PREFIX)
    group=candidates(a)
    trace.append((PREFIX,a,len(group)))
    second,parts,finish=choose(group)
    d=ask(second)
    group=parts[d]
    trace.append((second,d,len(group)))
    final=finish[d]
    if final:
        e=ask(final)
        group=[w for w in group if see(final,w)==e]
        trace.append((final,e,len(group)))
    assert len(group)==1 and len(seen)<=18
    x=vector(group[0])
    rhs=tuple((y[i]-b)%3 for i,b in enumerate(mul(B[:54],x)))
    tail=mul(L,rhs)
    assert 0 not in tail
    word=x+tuple(1 if t==1 else -1 for t in tail)
    assert mul(U,word)==y
    return word,trace

def hard(x,z=-1):
    # For any choice of first signs these 27 triples have the same 277 total.
    return x+(-x[0],)+x[1:]+(z,)+x[1:]


def run(word):
    y,z=totals(as_triples(word))
    visits=[]
    def get(i):
        assert 0 <= i < N and i not in visits and len(visits)<18
        visits.append(i)
        return z[i]
    got,trace=recover(y[:54],get)
    assert got==word
    assert visits==[i for indices,_,_ in trace for i in indices]
    return trace


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rows",action="store_true",help="emit the response table for WidthBatches")
    ap.add_argument("--compare",type=Path,help="compare with the locally built WidthAdaptive executable")
    args=ap.parse_args()
    table="".join("".join(".+-"[i] for i in r)+"\n" for r in B)
    if args.rows:
        ROWS.write_text(table,encoding="ascii")
    assert ROWS.read_text(encoding="ascii")==table
    print("matrix rows",len(B),"columns",len(B[0]),"prefix rank",len(PIV))
    if args.compare:
        rows=check_output([str(args.compare.resolve()),"--rows"],text=True)
        assert [tuple(map(int,s.split())) for s in rows.splitlines()]==MASKS
        print("C++ and Python impulses agree on 81 x 27 coefficients")
    assert 3**17<2**27<=3**18
    print("ternary lower bound",3**17,2**27,3**18)
    same=mul(U,hard(vector(0)))
    rng=Random(277139)
    stats=Counter()
    for w in [0,1,2**27-1,2**27-2]+[rng.randrange(2**27) for _ in range(100)]:
        x=vector(w)
        assert mul(B,x)==tuple(response(i,w) for i in range(N))
        assert mul(U,hard(x))==same
        for t in (-1,1):
            trace=run(hard(x,t))
            stats[sum(len(i) for i,_,_ in trace)]+=1
    for _ in range(200):
        word=tuple(rng.choice((-1,1)) for _ in range(N))
        trace=run(word)
        stats[sum(len(i) for i,_,_ in trace)]+=1
    print("complete sign blocks recovered (trials only)",sorted(stats.items()))
    # Hold Y and the first fourteen signed responses fixed. Different answers
    # to the next pair yield different decisions for the final pair.
    q=mul(SEED,vector(0))
    same_prefix=candidates(q)
    print("shared Y","".join(map(str,same)))
    print("shared prefix differences","".join(map(str,q)),"leaves",len(same_prefix))
    out=set()
    for w in sorted(same_prefix):
        trace=run(hard(vector(w)))
        key=trace[2][0] if len(trace)==3 else ()
        if key not in out:
            print("first signs","".join("+" if a==1 else "-" for a in vector(w)),
                  "integer",w,"after prefix",trace[1:])
            out.add(key)
    assert len(out)>=2
    print("PASS")


if __name__=="__main__":
    main()
