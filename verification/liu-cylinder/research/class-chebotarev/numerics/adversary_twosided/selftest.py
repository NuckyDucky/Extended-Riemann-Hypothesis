"""Self-test: exact decompositions sum to Y; rotate/reflect/gauge are the claimed maps; blind products."""
import json, numpy as np
import adv_lib as A
C = A.C
out = {}
rng = np.random.default_rng(1)
for w in (1, 2, 3, 4):
    N = 1 << w
    Y = C.target_tensor(N)
    for opts in (['alpha'] * w, ['beta'] * w, [str(rng.choice(['alpha', 'beta'])) for _ in range(w)]):
        terms = A.decomposition(w, opts)
        S = sum(C.full_tensor(t) for t in terms)
        ok = bool(np.array_equal(S, Y)) and all(C.binary(t) and t['u'] + t['v'] == w for t in terms)
        out['dec_w%d_%s' % (w, ''.join(o[0] for o in opts))] = dict(ok=ok, r=len(terms), shapes=[(t['u'], t['v']) for t in terms])
    terms, info = A.gauged_decomposition(w, rng, 'test')
    out['gauged_w%d' % w] = bool(np.array_equal(sum(C.full_tensor(t) for t in terms), Y))
    t = A.random_product(w, rng, signed=True); T = C.full_tensor(t)
    out['rotate_w%d' % w] = bool(np.array_equal(C.full_tensor(A.rotate(t)), T.transpose(3, 0, 1, 2)))
    # T'(a,b,c,d) = T(b,c,d,a)  <=>  T' = T.transpose(3,0,1,2)? check directly
    Tr = C.full_tensor(A.rotate(t))
    out['rotate_direct_w%d' % w] = bool(all(Tr[a, b, c, d] == T[b, c, d, a] for a, b, c, d in rng.integers(N, size=(200, 4))))
    Tf = C.full_tensor(A.reflect(t))
    out['reflect_direct_w%d' % w] = bool(all(Tf[a, b, c, d] == T[c, b, a, d] for a, b, c, d in rng.integers(N, size=(200, 4))))
    if w % 2 == 0:
        bd, ac = A.transpose_products(w)
        Tb, Ta = C.full_tensor(bd), C.full_tensor(ac)
        I = np.eye(N, dtype=np.int64)
        out['blind_w%d' % w] = dict(bd=bool(np.array_equal(Tb, np.einsum('ac,bd->abcd', np.ones((N, N), np.int64), I))),
                                    ac=bool(np.array_equal(Ta, np.einsum('ac,bd->abcd', I, np.ones((N, N), np.int64)))))
print(json.dumps(out, indent=0))
json.dump(out, open('selftest.json', 'w'), indent=1)
