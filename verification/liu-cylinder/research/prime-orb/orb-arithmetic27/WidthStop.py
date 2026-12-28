"""Use the whole ordinary answer when choosing which signed coordinates to read.

The three-variable test enumerates all 2925 choices and all 8 inputs.
For larger sets the decoder chooses independent rows, or uses the worst-case
protocol checked separately in WidthBatches.cpp. The filters only remove
incompatible words. They never require an unrequested signed answer.
"""
import random
from itertools import combinations,product
from collections import Counter
from fractions import Fraction
from WidthProtocol import (B,U,L,H,N,EXTEND,PREFIX,candidates,choose,see,
    mul,times,rank,inverse,vector,as_triples,totals,hard)
from WidthDictionary import histogram,TABLES

# coefficient of the first signs in C[:54]^{-1} Y[:54]
EFFECT=times(L,B[:54])
assert EFFECT==[tuple((int(j==i%H)*(1 if i==0 else 0 if i==27 else 2)) for j in range(H))
                for i in range(2*H)]
DENSE=(0,1,3,7,9,19,21,25)


def triple_plan(S):
    # The first row must see all three signs. Under the sign change t_i=r_i*x_i
    # the first answer becomes the sum of the t_i. For its nonzero answers
    # we need three different coefficient ratios. The two all-equal choices
    # at zero need a second row with a nonzero sum of coefficient ratios.
    for i,r in enumerate(B):
        if any(r[k]==0 for k in S):
            continue
        separate=None
        end=None
        for j,w in enumerate(B):
            ratio=[(w[k]*r[k])%3 for k in S]
            if len(set(ratio))==3:
                separate=j
            if sum(ratio)%3:
                end=j
            if separate is not None and end is not None:
                return i,(end,separate,separate)
    return None


def check_three():
    dense=tuple(i for i in range(H) if all(r[i] for r in B))
    assert dense==DENSE
    bad=[]
    counts=Counter()
    for s in combinations(range(H),3):
        plan=triple_plan(s)
        table=[tuple(r[k] for k in s) for r in B]
        xs=list(product((-1,1),repeat=3))
        if plan is None:
            bad.append(s)
            # For each possible first question, exhibit an answer that
            # every second question fails to separate on this class.
            opts=[mul(table,x) for x in xs]
            for i in range(81):
                group=[a for a in opts if a[i]==1]
                assert len(group)==3
                assert all(len({a[j] for a in group})<3 for j in range(81))
            assert rank(table)==3
            counts[3]+=1
        else:
            i,last=plan
            found=set()
            for x in xs:
                a=mul(table,x)
                assert last[a[i]]!=i
                found.add((a[i],a[last[a[i]]]))
            assert len(found)==8
            counts[2]+=1
    assert bad==list(combinations(dense,3)) and counts=={2:2869,3:56}
    print("full support columns",dense)
    print("exact optimum with three unresolved triples",sorted(counts.items()))
    print("example",triple_plan((0,1,2)),"versus",triple_plan((0,1,3)))


def constraints(q):
    signs=[]
    for j in range(H):
        allowed=[x for x in (-1,1)
                 if all((q[i]-EFFECT[i][j]*x)%3 for i in (j,j+H))]
        assert allowed
        signs.append(allowed[0] if len(allowed)==1 else 0)
    return signs


def recover(y54,read139,method="short"):
    assert method in ("short","filter")
    assert len(y54)==54
    y=mul(EXTEND,y54)
    q=mul(L,y54)
    signs=constraints(q)
    unresolved=tuple(j for j,a in enumerate(signs) if a==0)
    j=len(unresolved)
    known=mul(B,signs)
    seen=set()
    def ask(rows,adjust=False):
        assert not seen.intersection(rows) and len(set(rows))==len(rows)
        seen.update(rows)
        return tuple((read139(i)-y[i]-(known[i] if adjust else 0))%3 for i in rows)
    def finish(x):
        x=tuple(x)
        a=mul(EFFECT,x)
        rest=tuple((u-v)%3 for u,v in zip(q,a))
        assert all(rest)
        word=x+tuple(1 if t==1 else -1 for t in rest)
        assert len(seen)<=18 and mul(U,word)==y
        if method=="short":
            assert len(seen)<=min(j,18)
        return word
    if not unresolved:
        return finish(signs)
    if method=="short" and j<=17:
        table=[tuple(r[i] for i in unresolved) for r in B]
        plan=triple_plan(unresolved) if j==3 else None
        if plan:
            first,second=plan
            a=ask([first],True)[0]
            last=second[a]
            b=ask([last],True)[0]
            answers=[x for x in product((-1,1),repeat=3)
                     if mul([table[first],table[last]],x)==(a,b)]
            assert len(answers)==1
            result=answers[0]
        else:
            rows=rank(table,indices=True)
            assert len(rows)==j
            result=mul(inverse([table[i] for i in rows]),ask(rows,True))
            assert 0 not in result
        for k,t in zip(unresolved,result):
            signs[k]=1 if t==1 else -1
        return finish(signs)
    group=candidates(ask(PREFIX))
    def valid(v):
        return all(a==0 or a==b for a,b in zip(signs,vector(v)))
    ok=[v for v in group if valid(v)]
    assert ok
    if len(ok)==1:
        return finish(vector(ok[0]))
    rows,parts,final=choose(group)
    a=ask(rows)
    ok=[v for v in parts[a] if valid(v)]
    if len(ok)>1:
        b=ask(final[a])
        ok=[v for v in ok if see(final[a],v)==b]
    assert len(ok)==1
    return finish(vector(ok[0]))


def mean_bound():
    hist,_=histogram()
    basic=Fraction(sum(c*2**j*min(j,18) for j,c in enumerate(hist)),2**81)
    win=0
    for s in combinations(range(H),3):
        if not set(s)<=set(DENSE):
            k=3-int(0 in s)
            win+=Fraction(3**(26-k),2*4**26)
    bound=basic-win
    assert bound<basic<7
    print("mean ceiling min(j,18)",basic,"improvement for j=3",win)
    print("short method uniform mean at most",bound,format(float(bound),".10f"))


def tests():
    rng=random.Random(277139)
    usage=Counter()
    def run(word,method):
        y,z=totals(as_triples(word))
        calls=[]
        def read(i):
            assert i not in calls and i in range(N)
            calls.append(i)
            return z[i]
        assert recover(y[:54],read,method)==word
        usage[method,len(calls)]+=1
    for k in range(28):
        S=set(rng.sample(range(H),k))
        for _ in range(3):
            triples=[rng.choice(rng.choice([c for c in t if len(c)==1+(j in S)]))[1]
                     for j,(t,_) in enumerate(TABLES)]
            word=sum(zip(*triples),())
            run(word,"short")
            run(word,"filter")
    for _ in range(250):
        word=tuple(rng.choice((-1,1)) for j in range(81))
        run(word,"short")
        run(word,"filter")
    for w in [0,1,15268714,2**27-1]:
        for method in ("short","filter"):
            run(hard(vector(w)),method)
    for method in ("short","filter"):
        print(method,"regression trials by number of signed coordinates",
              sorted((k,v) for (m,k),v in usage.items() if m==method))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_three()
    mean_bound()
    tests()
    print("PASS")
