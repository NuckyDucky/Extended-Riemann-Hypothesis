"""Partial positive control at w = 3, r = 8, mix (1,3,3,1): pin some terms of the tensor-cube
decomposition, let the solver (with the same symmetry breaking as the r = 7 runs) find the rest.
usage: python pin_control.py PINSET TIMEOUT   PINSET in {HV21, HV, H}"""
import sys, os, json, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enc import build, extract, verify
import pycryptosat
here = os.path.dirname(os.path.abspath(__file__))
pinset, TO = sys.argv[1], float(sys.argv[2])
cube = json.load(open(os.path.join(here, 'results', 'tensor_power_w3_faces.json')))
types = [(3, 0)] + [(2, 1)] * 3 + [(1, 2)] * 3 + [(0, 3)]
bytype = {}
for t in cube:
    bytype.setdefault((t['u'], t['v']), []).append(t)
order = [bytype[(3, 0)][0]] + bytype[(2, 1)] + bytype[(1, 2)] + [bytype[(0, 3)][0]]
def hv_num(t):
    A, B, C, D = (np.array(t[k]) for k in 'ABCD')
    if t['v'] == 0:
        M = np.einsum('ai,bi->ab', A[:, :, 0], B[:, :, 0]) % 2
        M2 = np.einsum('ck,dk->cd', C[:, :, 0], D[:, :, 0]) % 2
    else:
        M = np.einsum('bx,cx->bc', B[:, 0, :], C[:, 0, :]) % 2
        M2 = np.einsum('dy,ay->da', D[:, 0, :], A[:, 0, :]) % 2
    return dict(M=M.tolist(), M2=M2.tolist())
pins = {'HV21': [0, 1, 2, 3, 7], 'HV': [0, 7], 'H': [0]}[pinset]
fixed = {t: (hv_num(order[t]) if t in (0, 7) else order[t]) for t in pins}
cnf, terms = build(3, types, sym=True, fixed=fixed)
s = pycryptosat.Solver(threads=1, time_limit=TO)
for c in cnf.clauses: s.add_clause(c)
for vs, rhs in cnf.xors: s.add_xor_clause(vs, rhs)
t0 = time.time(); r, sol = s.solve(); dt = round(time.time() - t0, 1)
res = {True: 'SAT', False: 'UNSAT', None: 'UNKNOWN'}[r]
info = dict(pinset=pinset, pinned_terms=pins, vars=cnf.nv, clauses=len(cnf.clauses), xors=len(cnf.xors), result=res, solve_s=dt)
if r:
    faces = extract({i for i in range(1, cnf.nv + 1) if sol[i]}, terms, 3)
    info['verified_by_einsum'] = verify(faces, 3, 2)
print(info, flush=True)
json.dump(info, open(os.path.join(here, 'results', f'pin_control_{pinset}.json'), 'w'), indent=1)
