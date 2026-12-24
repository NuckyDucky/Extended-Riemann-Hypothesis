"""Z3-symmetric ansatz search (SAT direction only; a failure excludes only the ansatz).
sigma = cyclic rotation of the w bits of every leg index; X_w(sigma a, sigma b, sigma c, sigma d) = X_w(a,b,c,d).
A decomposition is built from FIXED terms (tensor invariant under sigma) and ORBITS {T, sigma T, sigma^2 T}
(sigma T)(p) = T(sigma p).  The tensor-cube 8-term decomposition is of this form: H, V fixed; (2,1), (1,2) orbits.
usage: python ansatz.py W PATTERN TIMEOUT SOLVER
  PATTERN like 'f30,o21,o03' : f/o = fixed/orbit, then u v digits.
Internal-gauge normal forms (RCEF) on every mixed term; lex between orbit reps of equal type."""
import sys, os, json, time, threading, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enc import CNF, rcef_cols, lex_leq, verify

W = int(sys.argv[1]); PAT = sys.argv[2]; TO = float(sys.argv[3]); SOLVER = sys.argv[4]
N = 2 ** W
spec = [(p[0], (int(p[1]), int(p[2]))) for p in PAT.split(',')]
assert all(u + v == W for _, (u, v) in spec)
sig = lambda a: ((a << 1) | (a >> (W - 1))) & (N - 1)
sigp = lambda p: tuple(sig(x) for x in p)

cnf = CNF()
terms = []
for kind, (u, v) in spec:
    U, V = 2 ** u, 2 ** v
    if v == 0 or u == 0:
        M = [[cnf.new() for _ in range(N)] for _ in range(N)]
        M2 = [[cnf.new() for _ in range(N)] for _ in range(N)]
        T = dict(kind='H' if v == 0 else 'V', u=u, v=v, M=M, M2=M2, mode=kind)
        if T['kind'] == 'H':
            T['entry'] = lambda a, b, c, d, M=M, M2=M2: [cnf.AND(M[a][b], M2[c][d])]
        else:
            T['entry'] = lambda a, b, c, d, P=M, Q=M2: [cnf.AND(P[b][c], Q[d][a])]
    else:
        F = {k: [[[cnf.new() for _ in range(V)] for _ in range(U)] for _ in range(N)] for k in 'ABCD'}
        A, B, C, D = F['A'], F['B'], F['C'], F['D']
        T = dict(kind='X', u=u, v=v, mode=kind, **F)
        L, R = {}, {}
        if u >= v:
            for a, y, b, x in itertools.product(range(N), range(V), range(N), range(V)):
                L[a, y, b, x] = cnf.XORdef([cnf.AND(A[a][i][y], B[b][i][x]) for i in range(U)])
            for c, x, d, y in itertools.product(range(N), range(V), range(N), range(V)):
                R[c, x, d, y] = cnf.XORdef([cnf.AND(C[c][k][x], D[d][k][y]) for k in range(U)])
            T['entry'] = lambda a, b, c, d, L=L, R=R, V=V: [cnf.AND(L[a, y, b, x], R[c, x, d, y]) for x in range(V) for y in range(V)]
            rcef_cols(cnf, [[A[a][i][y] for i in range(U)] for a in range(N) for y in range(V)])
            rcef_cols(cnf, [[D[d][k][y] for k in range(U)] for d in range(N) for y in range(V)])
            rcef_cols(cnf, [[C[c][k][x] for x in range(V)] for c in range(N) for k in range(U)])
        else:
            for b, i, c, k in itertools.product(range(N), range(U), range(N), range(U)):
                L[b, i, c, k] = cnf.XORdef([cnf.AND(B[b][i][x], C[c][k][x]) for x in range(V)])
            for d, k, a, i in itertools.product(range(N), range(U), range(N), range(U)):
                R[d, k, a, i] = cnf.XORdef([cnf.AND(D[d][k][y], A[a][i][y]) for y in range(V)])
            T['entry'] = lambda a, b, c, d, L=L, R=R, U=U: [cnf.AND(L[b, i, c, k], R[d, k, a, i]) for i in range(U) for k in range(U)]
            rcef_cols(cnf, [[A[a][i][y] for y in range(V)] for a in range(N) for i in range(U)])
            rcef_cols(cnf, [[B[b][i][x] for x in range(V)] for b in range(N) for i in range(U)])
            rcef_cols(cnf, [[D[d][k][y] for k in range(U)] for d in range(N) for y in range(V)])
    # memoize entries (orbit images reuse them at shifted points)
    raw = T['entry']; cache = {}
    def ent(a, b, c, d, raw=raw, cache=cache):
        key = (a, b, c, d)
        if key not in cache:
            cache[key] = raw(a, b, c, d)
        return cache[key]
    T['ent'] = ent
    terms.append(T)

# invariance of fixed terms
for T in terms:
    if T['mode'] != 'f':
        continue
    if T['kind'] in 'HV':
        for key in ('M', 'M2'):
            Mx = T[key]
            for a in range(N):
                for b in range(N):
                    cnf.XOR([Mx[a][b], Mx[sig(a)][sig(b)]], False)
    else:
        ev = {}
        for p in itertools.product(range(N), repeat=4):
            ev[p] = cnf.XORdef(T['ent'](*p))
        for p in itertools.product(range(N), repeat=4):
            cnf.XOR([ev[p], ev[sigp(p)]], False)
# lex between orbit reps of equal type
reps = {}
for t, T in enumerate(terms):
    if T['mode'] == 'o':
        reps.setdefault((T['u'], T['v']), []).append(t)
for ty, ts in reps.items():
    for t1, t2 in zip(ts, ts[1:]):
        f = lambda T: [x for row in T['M'] for x in row] if T['kind'] in 'HV' else [x for a in T['A'] for r in a for x in r]
        lex_leq(cnf, f(terms[t1]), f(terms[t2]))
# entries
for p in itertools.product(range(N), repeat=4):
    lits = []
    for T in terms:
        if T['mode'] == 'f':
            lits += T['ent'](*p)
        else:
            q = p
            for j in range(W):  # sigma has order W (W >= 2)
                lits += T['ent'](*q)
                q = sigp(q)
    a, b, c, d = p
    cnf.XOR(lits, a == c and b == d)

info = dict(w=W, pattern=PAT, solver=SOLVER, timeout_s=TO, vars=cnf.nv, clauses=len(cnf.clauses), xors=len(cnf.xors))
print(info, flush=True)
t1 = time.time()
model = None
if SOLVER == 'cms':
    import pycryptosat
    s = pycryptosat.Solver(threads=1, time_limit=TO)
    for c in cnf.clauses: s.add_clause(c)
    for vs, rhs in cnf.xors: s.add_xor_clause(vs, rhs)
    r, sol = s.solve()
    if r: model = {i for i in range(1, cnf.nv + 1) if sol[i]}
else:
    from pysat.solvers import Solver
    nv = cnf.nv; cls = list(cnf.clauses)
    for vs, rhs in cnf.xors:
        vs = list(vs)
        while len(vs) > 4:
            nv += 1; z = nv; a3 = vs[:3]
            for bits in range(16):
                val = [(bits >> j) & 1 for j in range(4)]
                if sum(val) % 2 == 1:
                    cls.append([l if not vv else -l for l, vv in zip(a3 + [z], val)])
            vs = vs[3:] + [z]
        k = len(vs)
        for bits in range(1 << k):
            val = [(bits >> j) & 1 for j in range(k)]
            if (sum(val) & 1) != int(rhs):
                cls.append([l if not vv else -l for l, vv in zip(vs, val)])
    s = Solver(name='cadical195', bootstrap_with=cls)
    # wall-clock limit via conflict-budget slices (a timer thread cannot interrupt: the solve call holds the GIL)
    budget, r, tstart = 20000, None, time.time()
    while True:
        ts = time.time()
        s.conf_budget(budget)
        r = s.solve_limited()
        if r is not None or time.time() - tstart >= TO:
            break
        dt = max(time.time() - ts, 1e-3)
        rem = TO - (time.time() - tstart)
        budget = int(max(1000, min(budget * 30.0 / dt, budget * max(rem, 1.0) / dt)))
    if r: model = {l for l in s.get_model() if l > 0}
info['result'] = {True: 'SAT', False: 'UNSAT', None: 'UNKNOWN'}[r]
info['solve_s'] = round(time.time() - t1, 1)
if model is not None:
    val = lambda l: (l in model) if not isinstance(l, bool) else l
    faces = []
    for T in terms:
        u, v = T['u'], T['v']; U, V = 2 ** u, 2 ** v
        if T['kind'] == 'H':
            M = [[int(val(T['M'][a][b])) for b in range(N)] for a in range(N)]
            M2 = [[int(val(T['M2'][c][d])) for d in range(N)] for c in range(N)]
            base = dict(u=u, v=v, A=[[[M[a][i]] for i in range(N)] for a in range(N)], B=[[[int(b == i)] for i in range(N)] for b in range(N)],
                        C=[[[M2[c][k]] for k in range(N)] for c in range(N)], D=[[[int(d == k)] for k in range(N)] for d in range(N)])
        elif T['kind'] == 'V':
            P = [[int(val(T['M'][b][c])) for c in range(N)] for b in range(N)]
            Q = [[int(val(T['M2'][d][a])) for a in range(N)] for d in range(N)]
            base = dict(u=u, v=v, A=[[[int(a == y) for y in range(N)]] for a in range(N)], B=[[[P[b][x] for x in range(N)]] for b in range(N)],
                        C=[[[int(c == x) for x in range(N)]] for c in range(N)], D=[[[Q[d][y] for y in range(N)]] for d in range(N)])
        else:
            f = lambda Fc: [[[int(val(Fc[s_][i][j])) for j in range(V)] for i in range(U)] for s_ in range(N)]
            base = dict(u=u, v=v, A=f(T['A']), B=f(T['B']), C=f(T['C']), D=f(T['D']))
        imgs = [base]
        if T['mode'] == 'o':
            cur = base
            for j in range(W - 1):
                cur = dict(u=u, v=v, **{k: [cur[k][sig(a)] for a in range(N)] for k in 'ABCD'})
                imgs.append(cur)
        faces += imgs
    info['n_terms_expanded'] = len(faces)
    info['verified_by_einsum'] = verify(faces, W, 2)
    json.dump(faces, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', f'ansatz_{PAT}_{SOLVER}_faces.json'), 'w'))
print(info, flush=True)
json.dump(info, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', f'ansatz_{PAT}_{SOLVER}.json'), 'w'), indent=1)
