"""Soundness test of the internal-gauge normal forms (RCEF) and lex ordering: targets that are sums of
random terms of a given mix MUST be SAT for that mix with symmetry breaking on (global gauge off,
since it only preserves X).  Any UNSAT here would expose an over-strong normal form."""
import sys, os, json, time, random
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enc import build, extract, verify
import pycryptosat
def rand_term(w, u, v, rng):
    N = 2 ** w
    return {k: rng.integers(0, 2, size=(N, 2 ** u, 2 ** v)).tolist() for k in 'ABCD'} | dict(u=u, v=v)
def tensor(terms, w):
    N = 2 ** w
    tot = np.zeros((N,) * 4, dtype=np.int64)
    for F in terms:
        A, B, C, D = (np.array(F[k]) for k in 'ABCD')
        tot += np.einsum('aiy,bix,ckx,dky->abcd', A, B, C, D)
    return tot % 2
out = []
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
cases = [(2, [(1, 1)] * 3), (3, [(1, 2)] * 2), (3, [(2, 1)] * 2), (3, [(3, 0), (2, 1), (1, 2)]), (3, [(1, 2), (0, 3), (0, 3)])]
for w, types in cases:
    for rep in range(2):
        terms = [rand_term(w, u, v, rng) for (u, v) in types]
        T = tensor(terms, w)
        cnf, tv = build(w, types, sym=True, target=T.tolist())
        s = pycryptosat.Solver(threads=1, time_limit=300)
        for c in cnf.clauses: s.add_clause(c)
        for vs, rhs in cnf.xors: s.add_xor_clause(vs, rhs)
        t0 = time.time(); r, sol = s.solve(); dt = round(time.time() - t0, 1)
        ok = None
        if r:
            faces = extract({i for i in range(1, cnf.nv + 1) if sol[i]}, tv, w)
            ok = bool((tensor(faces, w) == T).all())
        rec = dict(w=w, types=types, rep=rep, result={True: 'SAT', False: 'UNSAT', None: 'UNKNOWN'}[r], s=dt, reconstructs_target=ok)
        print(rec, flush=True); out.append(rec)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'soundness_random.json'), 'w'), indent=1)
