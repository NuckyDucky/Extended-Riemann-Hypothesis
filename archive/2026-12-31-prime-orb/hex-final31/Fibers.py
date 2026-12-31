"""Exact finite checks for Fibers.md. Python 3, standard library only."""
from collections import defaultdict
from itertools import combinations_with_replacement
from math import isqrt, prod

letters = "abcozk"
P = [(0, 1, -1), (-1, 0, 1), (1, -1, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
tags = [1, 4, 7, -1, -4, -7]
slopes = [8, 2, 14, 6, 12, 0]
points = [(127,4,5), (31,4,-1), (151,4,-7), (41,2,3), (29,2,-3), (233,2,-9)]
for j, (p, a, d) in enumerate(points):
    assert p > 23 and all(p % i for i in range(2, isqrt(p)+1))
    assert p == 2*a*a+a*d+3*d*d and a % 2 == 0
    assert [i for i,r in enumerate(slopes) if (r*a-d)%9 == 0] == [j]
    def value(w):
        return (-4*d+(1+w)*(a+d)) % 9
    assert value(4)*pow(value(6), -1, 9) % 9 == tags[j] % 9

def disconnected(words):
    component = set(words[0])
    while True:
        old = len(component)
        for word in words:
            if component.intersection(word):
                component.update(word)
        if len(component) == old:
            return any(not component.intersection(w) for w in words)

observed = defaultdict(list)
for length in range(2, 13):
    fibers = defaultdict(list)
    for indices in combinations_with_replacement(range(6), length):
        word = ''.join(letters[i] for i in indices)
        def vector(offset):
            return tuple(sum(P[(i+offset)%6][j] for i in indices) for j in range(3))
        R, opposite = vector(0), vector(3)
        tag = prod(tags[i] for i in indices) % 9
        fibers['physical', R].append(word)
        fibers['joint', (R,tag)].append(word)
        fibers['paired', (R,opposite)].append(word)
        fibers['tag', tag].append(word)
    for (name, total), words in fibers.items():
        if name == 'paired':
            assert len(words) == 1
        elif len(words)>1 and disconnected(words):
            observed[name].append(tuple(words))
            print(name, length, total, words)
assert set(observed['physical']) == {('aoz','bkk'), ('azz','cok'), ('bzk','coo')}
assert set(observed['joint']) == {('aazzz','bckkk'), ('abzzz','ccooo'), ('acooo','bbkkk')}
assert len(observed['tag']) == 6 and all(len(words[0]) == 2 for words in observed['tag'])
print("PASS: prime witnesses and all multiset fibers through length 12")
