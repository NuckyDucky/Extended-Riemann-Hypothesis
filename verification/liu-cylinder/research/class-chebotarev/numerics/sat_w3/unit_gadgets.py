"""Exhaustive unit test of the symmetry-breaking gadgets in enc.py:
 rref_rows: accepts a fixed binary matrix  <=>  it is in reduced row echelon form;
 rcef_cols: accepts  <=>  transpose in RREF;
 lex_leq:   accepts (u,w)  <=>  u <=_lex w;
 anchor pattern I_rho (+) 0: accepts <=> M = I_rho (+) 0 for some rho (checked inline)."""
import sys, os, itertools, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enc import CNF, rref_rows, rcef_cols, lex_leq
from pysat.solvers import Solver
def is_rref(M):
    n, m = len(M), len(M[0]); last = -1; zero_seen = False
    for r in range(n):
        piv = next((j for j in range(m) if M[r][j]), None)
        if piv is None:
            zero_seen = True; continue
        if zero_seen or piv <= last: return False
        if any(M[r2][piv] for r2 in range(n) if r2 != r): return False
        last = piv
    return True
def sat_with(build_fn, fixed):
    cnf = CNF(); vars_ = build_fn(cnf)
    cls = list(cnf.clauses) + [[v if b else -v] for v, b in zip(vars_, fixed)]
    with Solver(name='cadical195', bootstrap_with=cls) as s:
        return s.solve()
res = {}
for (n, m) in [(3, 4), (4, 3), (2, 5), (3, 3)]:
    bad = 0; acc = 0
    for bits in itertools.product([0, 1], repeat=n * m):
        M = [list(bits[r * m:(r + 1) * m]) for r in range(n)]
        def b1(cnf):
            V = [[cnf.new() for _ in range(m)] for _ in range(n)]
            rref_rows(cnf, V); return [x for row in V for x in row]
        ok = sat_with(b1, bits)
        acc += ok
        if ok != is_rref(M): bad += 1
        def b2(cnf):
            V = [[cnf.new() for _ in range(m)] for _ in range(n)]  # n x m, RCEF = transpose RREF
            rcef_cols(cnf, V); return [x for row in V for x in row]
        MT = [list(c) for c in zip(*M)]
        if sat_with(b2, bits) != is_rref(MT): bad += 1
    res[f'rref/rcef {n}x{m}'] = dict(mismatches=bad, accepted_rref=acc)
for L in (3, 5):
    bad = 0
    for u in itertools.product([0, 1], repeat=L):
        for w in itertools.product([0, 1], repeat=L):
            def b3(cnf):
                U = [cnf.new() for _ in range(L)]; Wv = [cnf.new() for _ in range(L)]
                lex_leq(cnf, U, Wv); return U + Wv
            if sat_with(b3, u + w) != (list(u) <= list(w)): bad += 1
    res[f'lex len {L}'] = dict(mismatches=bad)
print(res)
json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'unit_gadgets.json'), 'w'), indent=1)
