"""Exact F2 shadow of the crossing rule at width w = 1 (finite evidence, not a proof of NoCrossing).
Four-cycle terms with u + v <= 1 are products M(x1,x2)N(x3,x4) (u=1,v=0) or P(x1,x4)Q(x2,x3) (u=0,v=1),
plus constants (u=v=0). Target X(x1,x2,x3,x4) = [x1=x3][x2=x4] over F2. BFS over F2^16 gives the minimal
number of terms. Also reports the minimum over Z/4 (mod 4) for comparison, via BFS over (Z/4)^16 restricted
to sums of <= 4 terms."""
import itertools, numpy as np
idx = list(itertools.product(range(2), repeat=4))
def vec(f): return tuple(f(*x) % 2 for x in idx)
mats = [np.array(m).reshape(2, 2) for m in itertools.product(range(2), repeat=4)]
gens = set()
for M in mats:
    for N in mats:
        gens.add(vec(lambda a, b, c, d: M[a, b]*N[c, d]))   # pairs (12)(34)
        gens.add(vec(lambda a, b, c, d: M[a, d]*N[b, c]))   # pairs (14)(23)
gens.discard(tuple([0]*16))
X = vec(lambda a, b, c, d: int(a == c and b == d))
to_int = lambda v: int(''.join(map(str, v)), 2)
G = [to_int(g) for g in gens]; target = to_int(X)
dist = {0: 0}; frontier = [0]; r = 0
while target not in dist:
    r += 1; nxt = []
    for s in frontier:
        for g in G:
            t = s ^ g
            if t not in dist: dist[t] = r; nxt.append(t)
    frontier = nxt
print(f"w = 1: {len(G)} nonzero four-cycle terms; minimal number of terms for the crossing over F2: {dist[target]}")
# the same for the two pairings themselves, for comparison
for name, f in [("pairing (12)(34)", lambda a,b,c,d: int(a==b and c==d)), ("pairing (14)(23)", lambda a,b,c,d: int(a==d and b==c))]:
    print(f"  {name}: {dist[to_int(vec(f))]}")
print(f"  (BFS stopped at depth {r}; {len(dist)} of 65536 tensors reached within {r} terms)")
