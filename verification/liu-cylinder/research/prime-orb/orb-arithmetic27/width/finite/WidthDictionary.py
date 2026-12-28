"""The actual 81 coordinates of the two displays, after normalization to F_3.

This finite check implements inter, mask, join and display in OrbCyclic.lean.
The arithmetic bridge from characteristics 277 and 139 is Cylinders.formula.
Run with the standard library Python interpreter and assertions enabled.
"""
from itertools import product
from collections import defaultdict, Counter
from fractions import Fraction
from math import log2
from random import Random


def join(twisted, children):
    n = len(children[0]) * 3
    total = [0]*n
    for axis, k in enumerate((0, 2, 1) if twisted else (0, 1, 2)):
        x = [0]*n
        x[axis::3] = children[axis]
        even, odd = (4 if k == 0 else 2), (1 if k == 2 else 5)
        for i in range(n):
            total[i] += x[i] - x[(i+even)%n] + x[(i+odd)%n]
    return tuple(a % 3 for a in total)


def display(triples, twisted=True):
    if len(triples) == 1:
        return join(twisted, [(t,) for t in triples[0]])
    return join(twisted, [display(triples[j::3], twisted and j == 0) for j in range(3)])


def totals(x):
    return display(x), display([(-a,b,c) for a,b,c in x])


def columns():
    def col(j, a):
        triple = tuple(int(i == a) for i in range(3))
        t = [(0,0,0)]*27
        t[j] = triple
        return display(t)
    return [[col(j,a) for a in range(3)] for j in range(27)]


def certify():
    # A 54-vector basis for the first reading. Verify all 27 relations
    # on the original 81-vector coordinates before performing elimination.
    basis = []
    for j, (a,b,c) in enumerate(columns()):
        if j == 0:
            assert a == b
            basis += [a,c]
        else:
            assert all((u+v+w)%3 == 0 for u,v,w in zip(a,b,c))
            basis += [a,b]
    n = len(basis)
    rows = [list(r) + [int(i == j) for j in range(81)] for i,r in enumerate(zip(*basis))]
    for k in range(n):
        pivot = next(i for i in range(k, len(rows)) if rows[i][k])
        rows[k], rows[pivot] = rows[pivot], rows[k]
        rows[k] = [(v*rows[k][k])%3 for v in rows[k]]
        for i, row in enumerate(rows):
            if i != k and row[k]:
                rows[i] = [(v-row[k]*w)%3 for v,w in zip(row,rows[k])]
    assert all(row[:n] == [int(i == j) for j in range(n)] for i,row in enumerate(rows))
    dual = [r[n:] for r in rows[:n]]
    assert all([(sum(x*y for x,y in zip(r,b))%3) for r in dual] ==
               [int(j == i) for i in range(n)] for j,b in enumerate(basis))
    return dual


def read(dual, report):
    x = [sum(a*b for a,b in zip(r,report))%3 for r in dual]
    return list(zip(x[::2],x[1::2]))


def tag(twisted, triple):
    x,y,z = triple
    return ((x+y)%3,z%3) if twisted else ((x-z)%3,(y-z)%3)


def table(twisted):
    t = defaultdict(list)
    for a,b,c in product((-1,1),repeat=3):
        t[tag(twisted, (a,b,c))].append((tag(twisted,(-a,b,c)), (a,b,c)))
    assert all(len({u for u,_ in group}) == len(group) for group in t.values())
    return [t[s] for s in sorted(t)], sorted(t)


TABLES = [table(j==0) for j in range(27)]
RADICES = [len(t) for t,_ in TABLES]
C = 6 * 7**26


def encode(index):
    assert 0 <= index < C
    block = []
    for (table,_), r in zip(TABLES,RADICES):
        index, digit = divmod(index,r)
        block.append(table[digit][0][1])
    assert index == 0
    return tuple(block)


def decode(first):
    index = 0
    for x,(_,letters) in reversed(list(zip(first,TABLES))):
        index = len(letters)*index + letters.index(x)
    return index


def supplement(first, second):
    # For each ambiguous triple send just the index selected by the 139 total.
    answer = []
    for x,y,(table,labels) in zip(first,second,TABLES):
        group = table[labels.index(x)]
        pos = [t for t,_ in group].index(y)
        if len(group) == 2:
            answer.append(pos)
    return tuple(answer)


def restore(first, answer):
    out = []
    it = iter(answer)
    for x,(table,labels) in zip(first,TABLES):
        group = table[labels.index(x)]
        out.append(group[next(it) if len(group)==2 else 0][1])
    assert next(it,None) is None
    return tuple(out)


def histogram():
    poly = [1]
    for j,(table,_) in enumerate(TABLES):
        counts = Counter(map(len,table))
        assert counts == ({1:4,2:2} if j==0 else {1:6,2:1})
        poly = [a*counts[1]+b*counts[2] for a,b in zip(poly+[0],[0]+poly)]
    assert len(poly) == 28 and sum(poly) == C
    assert sum(v*2**j for j,v in enumerate(poly)) == 2**81
    mean = Fraction(sum(j*v*2**j for j,v in enumerate(poly)),2**81)
    assert mean == 7 and poly[0] == 4*6**26 and poly[-1] == 2
    return poly, mean


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert RADICES == [6]+[7]*26 and 2**75 <= C < 2**76
    assert C*2**5 < 2**81 <= C*2**6 and 2**151 <= C*C < 2**152
    dual = certify()
    print("81 coordinates, first image over F_3 has rank",len(dual))
    poly, mean = histogram()
    print("first reports",C,"log2",format(log2(C),".10f"))
    print("ambiguous triples, reports, compatible inputs in total")
    for j,v in enumerate(poly):
        print(j,v,v*2**j)
    print("uniform expected supplement in bits",mean,"retained",81-mean)
    print("dictionary bits: padded single, two blocks, single plus 6 literal",
          C.bit_length()-1,(C*C).bit_length()-1,(C*64).bit_length()-1)
    rng = Random(277139)
    indices = [0,1,5,6,2**75-1,C-1] + [rng.randrange(C) for _ in range(128)]
    for x in indices:
        assert decode(read(dual,display(encode(x)))) == x
    examples = [((1,-1,-1),)+((-1,-1,-1),)*26, ((-1,1,-1),)+((-1,-1,-1),)*26]
    a,b = map(totals,examples)
    assert a[0] == b[0] and a[1] != b[1]
    print("two triples in the note, changed 139 coordinates",sum(x!=y for x,y in zip(a[1],b[1])))
    trials = examples + [tuple(tuple(rng.choice((-1,1)) for _ in range(3)) for _ in range(27)) for _ in range(256)]
    for x in trials:
        first,second = (read(dual,t) for t in totals(x))
        assert first == [tag(i==0,triple) for i,triple in enumerate(x)]
        assert second == [tag(i==0,(-a,b,c)) for i,(a,b,c) in enumerate(x)]
        answer = supplement(first,second)
        assert restore(first,answer) == x
        assert len(answer) <= 27
        if x in examples:
            assert len(answer) == 27
    print("dictionary checks",len(indices),"paired checks",len(trials))
    print("PASS")


if __name__ == "__main__":
    main()
