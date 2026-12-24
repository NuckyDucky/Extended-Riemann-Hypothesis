"""Run one type mix.  usage:
  python run.py W COUNTS TIMEOUT_S SOLVER [nosym] [tag]
  COUNTS = comma list of counts of types (W,0),(W-1,1),...,(0,W), e.g. 1,3,3,1 for W=3.
  SOLVER = cms (CryptoMiniSat, native XOR) | cadical (pysat CaDiCaL 1.9.5, XOR -> CNF chains)
Writes results/<tag>.json; on SAT also the faces and an independent einsum verification."""
import sys, os, json, time, threading
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enc import build, extract, verify

W = int(sys.argv[1])
counts = tuple(int(x) for x in sys.argv[2].split(','))
TO = float(sys.argv[3])
SOLVER = sys.argv[4]
sym = not ('nosym' in sys.argv[5:])
rho = [int(a[4:]) for a in sys.argv[5:] if a.startswith('rho=')]
rho = rho[0] if rho else None
hfix_path = [a[5:] for a in sys.argv[5:] if a.startswith('hfix=')]
hfix = json.load(open(hfix_path[0])) if hfix_path else None
kerK = None
if 'kerK' in sys.argv[5:]:
    # basis of K = {V : V^T = M V M'} for the pinned H term (requires fully pinned M, M')
    import numpy as _np
    _M = _np.array(hfix['M']); _Mp = _np.array(hfix['M2']); _n = _M.shape[0]
    _rows = []
    for _a in range(_n):
        for _d in range(_n):
            _row = _np.zeros(_n * _n, dtype=_np.uint8); _row[_d * _n + _a] ^= 1
            for _b in range(_n):
                if _M[_a, _b]:
                    for _c in range(_n):
                        if _Mp[_c, _d]: _row[_b * _n + _c] ^= 1
            _rows.append(_row)
    _A = _np.array(_rows) % 2; _piv = []; _r = 0
    for _c in range(_n * _n):
        _p = next((_i for _i in range(_r, _A.shape[0]) if _A[_i, _c]), None)
        if _p is None: continue
        _A[[_r, _p]] = _A[[_p, _r]]
        for _i in range(_A.shape[0]):
            if _i != _r and _A[_i, _c]: _A[_i] ^= _A[_r]
        _piv.append(_c); _r += 1
    _free = [_c for _c in range(_n * _n) if _c not in _piv]
    kerK = []
    for _f in _free:
        _v = _np.zeros(_n * _n, dtype=_np.uint8); _v[_f] = 1
        for _i, _c in enumerate(_piv):
            if _A[_i, _f]: _v[_c] = 1
        kerK.append(_v.reshape(_n, _n).tolist())
tag = [a for a in sys.argv[5:] if a not in ('nosym', 'kerK') and not a.startswith('rho=') and not a.startswith('hfix=')]
tag = tag[0] if tag else f"w{W}_{'-'.join(map(str, counts))}_{SOLVER}{'' if sym else '_nosym'}{'' if rho is None else '_rho' + str(rho)}{'' if not hfix_path else '_hfix-' + os.path.basename(hfix_path[0])[:-5]}{'_kerK' if kerK is not None else ''}"
types = [(W - j, j) for j, c in enumerate(counts) for _ in range(c)]

outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results')
os.makedirs(outdir, exist_ok=True)
t0 = time.time()
cnf, terms = build(W, types, sym=sym, rho=rho, hfix=hfix, kerK=kerK)
tb = time.time() - t0
info = dict(w=W, counts=counts, types=types, solver=SOLVER, sym=sym, rho=rho, hfix=(hfix_path[0] if hfix_path else None), kerK_dim=(len(kerK) if kerK is not None else None), timeout_s=TO,
            vars=cnf.nv, clauses=len(cnf.clauses), xors=len(cnf.xors),
            xor_total_len=sum(len(v) for v, _ in cnf.xors), build_s=round(tb, 1))
print(info, flush=True)

res = None
model = None
t1 = time.time()
if SOLVER == 'cms':
    import pycryptosat
    s = pycryptosat.Solver(threads=1, time_limit=TO)
    for c in cnf.clauses:
        s.add_clause(c)
    for vs, rhs in cnf.xors:
        s.add_xor_clause(vs, rhs)
    r, sol = s.solve()
    if r is True:
        res = 'SAT'
        model = {i for i in range(1, cnf.nv + 1) if sol[i]}
    elif r is False:
        res = 'UNSAT'
    else:
        res = 'UNKNOWN'
elif SOLVER == 'cadical':
    from pysat.solvers import Solver
    nv = cnf.nv
    cls = list(cnf.clauses)
    def xor_cnf(vs, rhs):
        # chain into pieces of <= 4 literals: XOR(vs) = rhs
        global nv
        vs = list(vs)
        while len(vs) > 4:
            z = nv + 1; nv += 1
            a, b, c = vs[:3]
            # z = a ^ b ^ c
            for bits in range(16):
                lits = [a, b, c, z]
                val = [(bits >> j) & 1 for j in range(4)]
                if (val[0] ^ val[1] ^ val[2] ^ val[3]) == 1:
                    cls.append([l if not vv else -l for l, vv in zip(lits, val)])
            vs = vs[3:] + [z]
        k = len(vs)
        for bits in range(1 << k):
            val = [(bits >> j) & 1 for j in range(k)]
            if (sum(val) & 1) != int(rhs):
                cls.append([l if not vv else -l for l, vv in zip(vs, val)])
    for vs, rhs in cnf.xors:
        xor_cnf(vs, rhs)
    info['cnf_vars'] = nv
    info['cnf_clauses'] = len(cls)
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
    if r is True:
        res = 'SAT'
        m = s.get_model()
        model = {l for l in m if l > 0}
    elif r is False:
        res = 'UNSAT'
    else:
        res = 'UNKNOWN'
else:
    raise SystemExit('unknown solver')
info['result'] = res
info['solve_s'] = round(time.time() - t1, 1)
if res == 'SAT':
    faces = extract(model, terms, W)
    info['verified_by_einsum'] = verify(faces, W, 2)
    json.dump(faces, open(os.path.join(outdir, tag + '_faces.json'), 'w'))
print(info, flush=True)
json.dump(info, open(os.path.join(outdir, tag + '.json'), 'w'), indent=1)
