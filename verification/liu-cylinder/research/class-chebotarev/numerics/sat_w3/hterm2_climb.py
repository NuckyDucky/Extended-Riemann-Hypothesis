"""HEURISTIC (lower bounds only): hill-climb for large dim K2 = dim {V : V^T = M1 V N1 + M2 V N2} over F2.
A value >= 44 would show that extending the H-kernel bound to two H terms cannot close (2,1,0,4), (0,5,0,2), ...
A failure to find large values proves nothing.  usage: python hterm2_climb.py SEED SECONDS"""
import numpy as np, sys, time, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
n = 8
def rank_bits(rows):
    basis = []
    for x in rows:
        for b in basis:
            x = min(x, x ^ b)
        if x:
            basis.append(x)
    return len(basis)
def dimK2(Ms):
    M1, N1, M2, N2 = Ms
    rows = []
    for a in range(n):
        for d in range(n):
            r = 1 << (d * n + a)
            for (M, N) in ((M1, N1), (M2, N2)):
                for b in range(n):
                    if M[a, b]:
                        for c in range(n):
                            if N[c, d]:
                                r ^= 1 << (b * n + c)
            rows.append(r)
    return n * n - rank_bits(rows)
seed, secs = int(sys.argv[1]), float(sys.argv[2])
rng = np.random.default_rng(seed)
I = np.eye(n, dtype=np.uint8)
best_all = (0, None); t0 = time.time(); restarts = 0
while time.time() - t0 < secs:
    restarts += 1
    if restarts % 2:
        Ms = [I.copy(), I.copy(), rng.integers(0, 2, (n, n)).astype(np.uint8), rng.integers(0, 2, (n, n)).astype(np.uint8)]
    else:
        Ms = [rng.integers(0, 2, (n, n)).astype(np.uint8) for _ in range(4)]
    cur = dimK2(Ms)
    for step in range(1500):
        k = rng.integers(0, 4); i, j = rng.integers(0, n, 2)
        Ms[k][i, j] ^= 1
        v = dimK2(Ms)
        if v >= cur:
            cur = v
        else:
            Ms[k][i, j] ^= 1
    if cur > best_all[0]:
        best_all = (cur, [m.tolist() for m in Ms])
        print(f'restart {restarts}: new best dim K2 = {cur}', flush=True)
print('done', restarts, 'restarts; best dim K2 found =', best_all[0], flush=True)
json.dump(dict(best=best_all[0], restarts=restarts, matrices=best_all[1]),
          open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', f'hterm2_climb_{seed}.json'), 'w'))
