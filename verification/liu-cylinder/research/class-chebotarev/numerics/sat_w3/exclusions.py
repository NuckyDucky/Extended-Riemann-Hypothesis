"""Combined hand/computer-algebra exclusions of 7-term type mixes for X_3 (any field for the substitution
lemma; the H-kernel bound kappa_8 = 36 was computed over F2 -- see hterm_kernel_all.py).  NOT solver results.
 (i)  substitution lemma (subst_lemma.py)
 (ii) H-kernel bound: for ANY H term, rank_{14|23}(X - H) = 64 - dim K_r(M'_11) >= 64 - kappa_8 = 28 (F2).
      So a mix with exactly one H term needs 16b + 4c + d >= 28; by the u<->v mirror (rotation of the
      cycle), a mix with exactly one V term needs 16c + 4b + a >= 28.
Also: numerical sanity check of (ii) on random H terms (dim K computed directly on the 64-dim space)."""
import json, os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from subst_lemma import enumerate_7, excluded as subst_excluded
from hterm_kernel import rank2

def dimK_direct(M, Mp):
    # kernel of V -> V^T - M V M' on 8x8 matrices over F2
    rows = []
    n = 8
    for a in range(n):
        for d in range(n):
            row = np.zeros(n * n, dtype=np.uint8)
            row[d * n + a] ^= 1
            for b in range(n):
                if M[a, b]:
                    for c in range(n):
                        if Mp[c, d]: row[b * n + c] ^= 1
            rows.append(row)
    return n * n - rank2(np.array(rows))
rng = np.random.default_rng(11)
mx = 0
for t in range(300):
    r1, r2 = rng.integers(1, 9, 2)
    M = (rng.integers(0, 2, (8, r1)) @ rng.integers(0, 2, (r1, 8))) % 2
    Mp = (rng.integers(0, 2, (8, r2)) @ rng.integers(0, 2, (r2, 8))) % 2
    if t % 3 == 0:
        Mp = (rng.permutation(np.eye(8, dtype=int)) @ np.linalg.inv(np.eye(8)).astype(int)) % 2 if t % 2 else np.eye(8, dtype=int)
        M = np.eye(8, dtype=int) if t % 2 == 0 else M
    mx = max(mx, dimK_direct(M.astype(np.uint8), Mp.astype(np.uint8)))
print('random H terms: max dim K observed =', mx, '(bound 36)')
assert mx <= 36
res = {}
for mix in enumerate_7():
    a, b, c, d = mix
    why = []
    e = subst_excluded(mix)
    if e: why.append(dict(reason='substitution lemma', **e))
    if a == 1 and 16 * b + 4 * c + d < 28:
        why.append(dict(reason='H-kernel bound', need=28, have=16 * b + 4 * c + d))
    if d == 1 and 16 * c + 4 * b + a < 28:
        why.append(dict(reason='H-kernel bound (mirror, V term)', need=28, have=16 * c + 4 * b + a))
    # (iii) pencil lemma: exactly two H terms (or two V terms, via the mirror). Q is adapted to the pencil
    # (N1^T, N2^T) over the algebraic closure, so the two H terms add <= m to z jointly. (2,1) terms add
    # <= 2 min(4, 2m); (1,2) terms add <= 4 and V terms <= 1 to W.  Excluded iff m (8 - z) > W for some m.
    for orient, (h, x21, x12, v) in (('as-is', (a, b, c, d)), ('mirror', (d, c, b, a))):
        if h < 2:
            continue
        # two of the H terms share a pencil-adapted Q (together <= m); each further H term adds <= m
        for m in range(1, 9):
            z = min(8, (h - 1) * m + x21 * 2 * min(4, 2 * m))
            W = 4 * x12 + v
            if m * (8 - z) > W:
                why.append(dict(reason='pencil lemma (two H)' if h == 2 else f'pencil lemma ({h} H)', orient=orient, m=m, lhs=m * (8 - z), W=W))
                break
    res[str(mix)] = why
excl = [k for k, v in res.items() if v]
print(len(excl), 'excluded:', excl)
print(35 - len(excl), 'open:', [k for k, v in res.items() if not v])
# consistency with known decompositions / known infeasibility at smaller w (kappa_2 = 3, kappa_4 = 10)
print('w=1 bound: rank(X1-H) >= 4-3 = 1 ; (1,1) has V rank 1: consistent')
print('w=2 bound: rank(X2-H) >= 16-10 = 6 ; (1,1,1) has 4+1 = 5 < 6 -> excluded (SAT also UNSAT); (1,2,1) has 9 >= 6')
print('w=3 cube (1,3,3,1): 48+12+1 = 61 >= 28')
json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'exclusions.json'), 'w'), indent=1)
