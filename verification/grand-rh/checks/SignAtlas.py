"""Exact finite specialization checks for notes/SignClasses.md. Requires NumPy >= 2.
Run with assertions enabled. Prints one JSON receipt and writes no files.
"""
import json
if not __debug__:
    raise RuntimeError("Enable assertions")
import numpy as np

totals = [0, 0, 0]
losses = []
bounds = []
for n in range(1, 21):
    size = 1 << n
    assert 4*n*size < 2**31
    x = np.arange(size, dtype=np.uint32)
    rot = ((x << 1) & (size-1)) | (x >> (n-1))
    switches = np.bitwise_count(x ^ rot).astype(np.int32) // 2
    delta = n - 2*np.bitwise_count(x).astype(np.int32)
    B = [(1 - 2*(switches % 2))*np.array([-2,-1,1,2,1,-1], dtype=np.int32)[delta % 6]]
    for r in range(n//2):
        a = np.zeros_like(x, dtype=np.int32)
        for bit in range(n):
            a += B[r][x ^ (1 << bit)]
        if r:
            a -= (n-r+1)*B[r-1]
        assert (a % (r+1) == 0).all()
        B.append(a // (r+1))
    reverse = np.zeros_like(x)
    for bit in range(n):
        reverse = (reverse << 1) | ((x >> bit) & 1)
    for b in B:
        assert np.array_equal(b, b[rot])
        assert np.array_equal(b, b[reverse])
        assert np.array_equal(b, b[::-1])
    seen = bytearray(size)
    rows = set()
    orbits = 0
    for i in range(size):
        if seen[i]:
            continue
        orbits += 1
        for j in (i, int(f"{i:0{n}b}"[::-1], 2)):
            for _ in range(n):
                seen[j] = seen[size-1-j] = 1
                j = ((j << 1) & (size-1)) | (j >> (n-1))
        rows.add(tuple(int(b[i]) for b in B))
    if len(rows) < orbits:
        losses.append(n)
    for j, count in enumerate((size, orbits, len(rows))):
        totals[j] += count
    groups = {}
    for row in rows:
        for i, a in enumerate(row):
            groups.setdefault(row[:i], []).append(a)
    bounds.append(max(max(v)-min(v) for v in groups.values()))
    for num, den in ((9,32), (3025,1024)):
        values = set()
        for row in rows:
            e = n % 2
            a, b = 1, num-(1+e)*den
            value = 0
            for i in range(len(row)-1, -1, -1):
                value = value*den + (row[i]-(row[i-1] if i else 0))*a
                a,b = b,(num-2*den)*b-den**2*a
            values.add(value)
        assert len(values) == len(rows)
assert totals == [2097150,29399,29314] and min(losses) == 15
assert max(bounds) == 1088
from math import gcd
tau = [0, 1] + [0]*1087
for i in range(1,1088):
    for _ in range(24):
        for j in range(1088,i,-1):
            tau[j] -= tau[j-i]
small = {}
for p in range(2,1089):
    if all(p % q for q in range(2,p)):
        b = p**11 // gcd(p**11, tau[p]**2)
        if b <= max(bounds):
            small[p] = b
assert small == {2:32}
print(json.dumps(dict(strings=totals[0], orbits=totals[1], polynomials=totals[2],
    aliasLengths=losses, maxFirstDifferences=bounds, smallDenominators=small,
    extraCollisionsAtTwo=[0,0]),indent=2))
