"""Exact ordered collision counts for the ordinary report plus fixed signed entries.

In each of the 27 triples, an ordered pair of inputs giving identical ordinary
readings has 8 local choices for first-sign difference 0 and either 2 (triple 0)
or 1 (the other 26 triples) for each nonzero difference. Both formulas below
count the same pairs, including equality. The zero frequency accounts for
equality only in the kernel formula. All calculations are over integers.
"""
from itertools import product
from fractions import Fraction
from collections import Counter
from WidthProtocol import B, PREFIX, rank, inverse, times, mul
from WidthDictionary import tag

def words(rows):
 piv=rank(list(zip(*rows)),indices=True)
 free=sorted(set(range(27))-set(piv))
 inv=inverse([tuple(r[i] for i in piv) for r in rows])
 link=times(inv,[tuple(r[i] for i in free) for r in rows])
 return [tuple((int(k==j) if k in free else -link[piv.index(k)][free.index(j)])%3 for k in range(27)) for j in free]
def masks(r):
 return tuple(sum(1<<j for j,x in enumerate(r) if x==i) for i in (1,2))
def rec(rows):
 bits=[masks(r) for r in rows]
 def f(i,a,b):
  if i==len(bits):
   yield a|b
   return
  c,d=bits[i]
  e,g=~(a|b),~(c|d)
  yield from f(i+1,a,b)
  yield from f(i+1,(a&g)|(e&c)|(b&d),(b&g)|(e&d)|(a&c))
  yield from f(i+1,(a&g)|(e&d)|(b&c),(b&g)|(e&c)|(a&d))
 return f(0,0,0)


def kernel_count(rows):
    basis=words(rows)
    assert all(not any(mul(rows,v)) for v in basis) and rank(basis)==27-len(rows)
    weights=Counter((x.bit_count(),x&1) for x in rec(basis))
    assert sum(weights.values())==3**len(basis)
    count=sum(n*2**(81-3*t+s) for (t,s),n in weights.items())
    return count,min(t for t,s in weights if t)


def dual_count(rows):
    # Character orthogonality over F_3. On an active frequency the two
    # nontrivial cubic roots sum to -1, with no floating-point evaluation.
    weights=Counter((x.bit_count(),x&1) for x in rec(rows))
    assert sum(weights.values())==3**len(rows)
    total=sum(n*(6 if s else 12)*7**(t-s)*10**(26-t+s) for (t,s),n in weights.items())
    result,rem=divmod(total,3**len(rows))
    assert not rem
    return result


def local():
    for z in (True,False):
        a=list(product((-1,1),repeat=3))
        c=Counter((x[0]-y[0])%3 for x,y in product(a,repeat=2) if tag(z,x)==tag(z,y))
        assert c=={0:8,1:2 if z else 1,2:2 if z else 1}
        print("zero path" if z else "ordinary path",dict(c))


def report(rows,both=False):
    assert rank(rows)==len(rows)
    if len(rows)<=13 or both:
        pairs=dual_count(rows)
    if len(rows)>=14 or both:
        n,d=kernel_count(rows)
        if both: assert n==pairs
        pairs=n
    extra=pairs-2**81
    fraction=Fraction(extra,2**81)
    print("rows",len(rows),"unequal ordered pairs",extra,"mean extra candidates",
          f"{float(fraction):.14f}",("minimum support "+str(d)) if both else "")
    return extra


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    local()
    six=[29,53,42,7,71,33]
    order=six+[i for i in PREFIX if i not in six]
    assert set(PREFIX)==set(order) and len(order)==14
    for i in range(0,14):
        extra=report([B[j] for j in order[:i]])
        if i==6: assert 1000*extra<718*2**81
    extra=report([B[j] for j in PREFIX],True)
    assert extra==409293273108997838992
    assert 1000000*extra<170*2**81
    print("Pr[another compatible word] <= ",Fraction(extra,2**81))
    print("PASS")
