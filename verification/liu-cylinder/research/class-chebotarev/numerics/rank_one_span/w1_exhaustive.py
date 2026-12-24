import sys, json, itertools
import numpy as np
sys.path.insert(0, r'~\ERH-Link\class-chebotarev-20261223\numerics\dense_projection')
import dp_lists
from rank_one_span import tensors, mat_rank, kernel_basis, P
N = 2
Y = np.zeros((N,)*4, np.int64)
for a in range(N):
    for b in range(N): Y[a, b, a, b] = 1
R = json.load(open(r'~\ERH-Link\class-chebotarev-20261223\numerics\dense_projection\results_w1.json'))
for x in R['lists'][:12]:
    m = x['meta']
    terms = dp_lists.dec14_list(1, m['seed'], m['hash_count'], m['dense_count'])[0] if m['family']=='dec14' else dp_lists.rand_list(1, m['r'], m['seed'], m.get('p',0.5))[0]
    Ts = tensors(terms)
    rankV = mat_rank([T.reshape(-1).tolist() for T in Ts], 16); dimL = 16 - rankV
    coll = []
    for vals in itertools.product(range(-2, 3), repeat=4):
        F = np.array(vals, np.int64).reshape(2, 2)
        if not F.any(): continue
        rows = [np.einsum('ac,abcd->bd', F, T).reshape(-1).tolist() for T in Ts]
        for h in kernel_basis(rows, 4):
            H = np.array(h, dtype=object).reshape(2, 2)
            coll.append([int(v) % P for v in np.einsum('ac,bd->abcd', F.astype(object), H).reshape(-1)])
    span = mat_rank(coll, 16)
    # does any collected two-sided test pair nonzero with Y?  (exact over F_P)
    Yv = [int(v) for v in Y.reshape(-1)]
    sep2 = any(sum(c*y for c, y in zip(v, Yv)) % P for v in coll)
    YinV = mat_rank([T.reshape(-1).tolist() for T in Ts] + [Yv], 16) == rankV
    print(dict(r=len(terms), seed=m.get('seed'), dimL=dimL, span=span, gap=dimL-span, two_sided_separates=sep2, Y_in_V=YinV))
