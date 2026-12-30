"""Consistency checks for dp_core / dp_lists (computation, not proof)."""
import itertools, json, sys
from pathlib import Path
import numpy as np
import dp_core as C
import dp_lists as L

OUT = Path(__file__).with_name('selftest.json')
res = {}
rng = np.random.default_rng(1)

# 1. read vs full tensor vs direct definition, several shapes
ok = True
for w in (1, 2, 3):
    terms, _ = L.rand_list(w, w + 3, seed=10 + w)
    N = 1 << w
    for t in terms:
        T = C.full_tensor(t)
        for _ in range(40):
            a, b, c, d = (int(x) for x in rng.integers(N, size=4))
            direct = sum(int(t['A'][a, i, y] * t['B'][b, i, x] * t['C'][c, k, x] * t['D'][d, k, y])
                         for i in range(1 << t['u']) for k in range(1 << t['u'])
                         for x in range(1 << t['v']) for y in range(1 << t['v']))
            ok &= direct == C.read(t, ((a, b), (c, d))) == int(T[a, b, c, d])
res['read_matches_definition'] = bool(ok)

# 2. joint via factorisation vs direct sum over the full tensors; slice_d
ok = True
for w in (1, 2, 3, 4):
    terms, _ = L.dec14_list(w, 7 + w, 0, w + 4)
    N = 1 << w
    Ts = [C.full_tensor(t) for t in terms]
    for _ in range(5):
        F = rng.integers(-N * N, N * N + 1, size=(N, N))
        ok &= np.array_equal(C.joint(terms, F), C.joint_direct(Ts, F))
        ok &= np.allclose(C.joint_float(terms, F), C.joint(terms, F))
    q = int(rng.integers(N))
    ok &= all(np.array_equal(C.slice_d(t, q), T[:, :, :, q]) for t, T in zip(terms, Ts))
res['joint_factorised_equals_direct'] = bool(ok)

# 3. hash term faces reproduce check_local exactly (w = 3..6)
ok = True
for w in (3, 4, 5, 6):
    terms, meta = L.dec14_list(w, 202618, 3, 0)
    N = 1 << w
    for t, h in zip(terms, meta['_hashes']):
        T = C.full_tensor(t) if w <= 5 else None
        for _ in range(300):
            x = tuple(int(v) for v in rng.integers(N, size=4))
            val = C.read(t, ((x[0], x[1]), (x[2], x[3])))
            ok &= val == L.check_local(h, w, x)
            if T is not None:
                ok &= val == int(T[x])
        ok &= C.binary(t)
res['hash_faces_match_check_local'] = bool(ok)

# 4. target tensor and ideal: measure F target = tr F * I
ok = True
for w in (1, 2, 3):
    N = 1 << w
    Y = C.target_tensor(N)
    F = rng.integers(-5, 6, size=(N, N))
    M = np.einsum('ac,abcd->bd', F, Y)
    ok &= np.array_equal(M, np.trace(F) * np.eye(N, dtype=np.int64))
res['ideal_trF_identity'] = bool(ok)

# 5. ranks: exact vs mod p vs batched mod p
ok = True
for _ in range(200):
    n, m = int(rng.integers(1, 7)), int(rng.integers(1, 9))
    k = int(rng.integers(0, min(n, m) + 1))
    M = rng.integers(-3, 4, size=(n, k)) @ rng.integers(-3, 4, size=(k, m))
    r = C.rank_exact(M)
    ok &= r == C.rank_modp(M) == C.rank_modp(M, C.P2) == np.linalg.matrix_rank(M)
X = rng.integers(-2, 3, size=(500, 4, 3)) @ rng.integers(-2, 3, size=(500, 3, 4))
br = C.batched_rank_modp(X % 1048573, 1048573)
ok &= all(int(br[i]) == C.rank_exact(X[i]) for i in range(500))
res['rank_routines_agree'] = bool(ok)

# 6. left kernel / lift identity <liftTest F f q, T> = sum_b f_b joint(b,(j,q))
ok = True
for w in (2, 3):
    terms, _ = L.rand_list(w, 2, seed=99)
    N = 1 << w
    Ts = [C.full_tensor(t) for t in terms]
    F = np.zeros((N, N), np.int64); F[0, 0] = 1
    J = C.joint(terms, F)
    for f in C.left_kernel_int(J):
        ok &= not np.any(np.array(f, dtype=object) @ J.astype(object))
    f = rng.integers(-3, 4, size=N); q = 1
    chk = C.lifted_witness_check(terms, F, f, q, Ts)
    ok &= chk['pairings'] == [int(np.dot(f, J[:, j * N + q])) for j in range(len(terms))]
    ok &= chk['target_pairing'] == chk['expected_target']
res['lift_pairing_identity'] = bool(ok)

res['replay_sha256'] = L.replay_sha256()
res['numpy'] = np.__version__
OUT.write_text(json.dumps(res, indent=1))
print(json.dumps(res, indent=1))
sys.exit(0 if all(v for k, v in res.items() if isinstance(v, bool)) else 1)
