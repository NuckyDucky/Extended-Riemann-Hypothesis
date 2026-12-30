"""Explicit positive control: the 8-term tensor-cube of the 2-term F2 decomposition of X_1,
checked by direct einsum expansion (independent of the SAT encoding)."""
import json, itertools, os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enc import verify
here = os.path.dirname(os.path.abspath(__file__))
w1 = json.load(open(os.path.join(here, 'results', 'w1_1-1_cms_faces.json')))
assert verify(w1, 1, 2)
H = [t for t in w1 if t['v'] == 0][0]
V = [t for t in w1 if t['u'] == 0][0]
def kron_faces(fs):
    out = np.ones((1, 1, 1), dtype=np.int64)
    for f in fs:
        f = np.array(f, dtype=np.int64)
        n0, u0, v0 = out.shape
        n1, u1, v1 = f.shape
        out = np.einsum('aiy,bjz->abijyz', out, f).reshape(n0 * n1, u0 * u1, v0 * v1)
    return out
terms = []
for choice in itertools.product([H, V], repeat=3):
    t = {k: kron_faces([c[k] for c in choice]).tolist() for k in 'ABCD'}
    t['u'] = sum(c['u'] for c in choice); t['v'] = sum(c['v'] for c in choice)
    terms.append(t)
types = sorted((t['u'], t['v']) for t in terms)
ok = verify(terms, 3, 2)
print('w=1 H faces', H, '\nw=1 V faces', V)
print('types', types, 'verified X_3 by einsum mod 2:', ok)
json.dump(dict(types=types, verified=ok), open(os.path.join(here, 'results', 'tensor_power_control.json'), 'w'), indent=1)
json.dump(terms, open(os.path.join(here, 'results', 'tensor_power_w3_faces.json'), 'w'))
