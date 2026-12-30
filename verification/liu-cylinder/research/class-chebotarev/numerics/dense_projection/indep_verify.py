# Independent re-check of two-sided witnesses: own contraction (explicit loops over hidden
# indices, pure Python ints) and own pairing. Only the list generator is the agent's.
import json, sys, itertools, random
sys.path.insert(0, r'~\ERH-Link\class-chebotarev-20261223\numerics\dense_projection')
import dp_lists

def contract(t, a, b, c, d):
    A, B, C, D = t['A'], t['B'], t['C'], t['D']
    nu, nv = A.shape[1], A.shape[2]
    s = 0
    for i in range(nu):
        for k in range(nu):
            for x in range(nv):
                bc = int(B[b][i][x]) * int(C[c][k][x])
                if bc == 0: continue
                for y in range(nv):
                    s += int(A[a][i][y]) * bc * int(D[d][k][y])
    return s

def rebuild(meta):
    w = meta['w']
    if meta['family'] == 'dec14':
        return dp_lists.dec14_list(w, meta['seed'], meta['hash_count'], meta['dense_count'])[0]
    return dp_lists.rand_list(w, meta["r"], meta["seed"], meta.get("p", 0.5))[0]

out = []
for w in (4, 5):
    R = json.load(open(f'results_w{w}.json'))
    N = 1 << w
    dense = [x for x in R['lists'] if x['dense'].get('dense', x['dense'].get('is_dense', x['dense'].get('full', {}).get('ok')))]
    checked = 0
    for x in R['lists']:
        dz = x['dense']
        if not all(isinstance(v, dict) and v.get('ok') for v in dz.values() if isinstance(v, dict)): continue
        ts = x.get('two_sided') or {}
        wit = [(k, v) for k, v in ts.items() if isinstance(v, dict) and v.get('found')]
        if not wit: continue
        try:
            terms = rebuild(x['meta'])
        except Exception as e:
            out.append(('rebuild-fail', w, str(e)[:80])); continue
        name, v = wit[0]
        F, H = v['F'], v['H']
        trF = sum(F[a][a] for a in range(N)); trH = sum(H[b][b] for b in range(N))
        ok = True
        for t in terms:
            tot = 0
            for a, c in itertools.product(range(N), repeat=2):
                if F[a][c] == 0: continue
                for b, d in itertools.product(range(N), repeat=2):
                    if H[b][d] == 0: continue
                    tot += F[a][c] * H[b][d] * contract(t, a, b, c, d)
            if tot != 0: ok = False
        out.append((w, x['meta']['family'], x['meta'].get('seed'), name, len(terms), ok, trF * trH,
                    max(abs(e) for row in F for e in row) * max(abs(e) for row in H for e in row)))
        checked += 1
        if checked >= 4: break
for o in out: print(o)
