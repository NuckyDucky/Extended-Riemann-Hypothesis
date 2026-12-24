"""Driver: build competitor lists at width w, filter by the unit-bounded Dense tests,
then search each dense list for
  * `project` witnesses: integer F, |F| <= N^B (B = 1, 2), tr F != 0, 2 rank(joint t F) <= N,
    lifted to f~(a,b,c,d) = [d=q] f_b F(a,c) and verified;
  * two-sided witnesses f = F(a,c) H(b,d)  (S6, coordinator request);
  * fully general witnesses on all N^4 words (S7) where feasible.
Usage:  python -B run_dense_projection.py W
Writes results_w{W}.json next to this file.  Computation, not proof.
"""
import json, sys, time
from pathlib import Path
import numpy as np
import dp_core as C
import dp_lists as L
import dp_dense as D
import dp_search as S
import dp_twosided as T2

HERE = Path(__file__).parent


def candidates(w):
    out = []
    base = w + 1 + (2 if w % 2 == 0 else 0)
    if w == 1:
        for dc in (2, 3, 4, 5, 6, 8):
            for seed in (500, 501, 502):
                out.append(('dec14', dict(seed=seed, hash_count=0, dense_count=dc)))
    elif w == 2:
        for dc in (5, 6, 7, 9, 11):
            for seed in (500, 501, 502):
                out.append(('dec14', dict(seed=seed, hash_count=0, dense_count=dc)))
    else:
        for dc in (base, base + 1, base + 2, base + 4, base + 6):
            for seed in (500, 501):
                out.append(('dec14', dict(seed=seed, hash_count=0, dense_count=dc)))
        for hc in (2, 4):
            for dc in (base, base + 2, base + 4):
                out.append(('dec14', dict(seed=700 + w, hash_count=hc, dense_count=dc)))
    for r in (w + 1, w + 2, w + 3, w + 5, w + 7):
        for seed in (600, 601, 602):
            out.append(('rand', dict(r=r, seed=seed, p=0.5)))
    for r in (w + 3, w + 5):
        for seed in (650, 651):
            out.append(('rand', dict(r=r, seed=seed, p=0.25)))
    return out


def build(w, fam, kw):
    if fam == 'dec14':
        terms, meta = L.dec14_list(w, kw['seed'], kw['hash_count'], kw['dense_count'])
    else:
        terms, meta = L.rand_list(w, kw['r'], kw['seed'], kw['p'])
    meta = {k: v for k, v in meta.items() if not k.startswith('_')}
    meta['r'] = len(terms)
    meta['terms'] = [dict(kind=t['kind'], u=t['u'], v=t['v']) for t in terms]
    assert all(C.binary(t) for t in terms)
    return terms, meta


CAP = {1: 8, 2: 8, 3: 8, 4: 5, 5: 3, 6: 2}


def search_at_height(terms, w, tensors, rng, budget, H, seedF=(), label=None):
    N = 1 << w
    tr_ = S.Tracker(terms, w, H)
    for F0 in seedF:
        tr_.consider(np.array(F0, np.int64), label or 'seed', exact=True)
    if N == 2:
        S.exhaustive_small(tr_, H)
    S.structured(tr_, rng, n_kron=budget['kron'])
    S.rank_one_siegel(tr_, rng, trials=budget['siegel'])
    kinfo = S.kill_cheap(tr_, tensors, rng) if tensors is not None else None
    seeds = [v[1] for v in tr_.best.values()]
    S.local_search(tr_, rng, restarts=budget['ls_restarts'], steps=budget['ls_steps'], seeds=seeds)
    return tr_, kinfo


def project_search(terms, w, tensors, rng, budget, seedF=()):
    N = 1 << w
    out = {}
    # S3 and S4 do not depend on B: run once
    trackers = {}
    big = S.Tracker(terms, w, H=2 ** 20)   # any-height probe; capped so joint() stays in int64
    sub = S.subspace_solve(big, tensors, rng, n_random=budget['s3_random']) if tensors is not None else None
    als = S.als(terms, w, rng, restarts=budget['als_restarts'], iters=budget['als_iters']) if w <= 5 else None
    out['S3_subspace_any_height'] = dict(sub or {}, best=(None if 'S3_subspace' not in big.best else
                                         dict(rank=big.best['S3_subspace'][0], height=S.height(big.best['S3_subspace'][1]))))
    out['S4_als_real'] = als
    prev = list(seedF)
    for B in (1, 2):
        H = N ** B
        t0 = time.time()
        tr_, kinfo = search_at_height(terms, w, tensors, rng, budget, H, prev, 'seed_lower_height')
        if 'S3_subspace' in big.best and S.height(big.best['S3_subspace'][1]) <= H:
            tr_.consider(big.best['S3_subspace'][1], 'S3_subspace', exact=True)
        meth, rk, F = tr_.overall()
        res = dict(B=B, height_bound=H, threshold_rank=N // 2, best_rank=int(rk), best_method=meth,
                   best_F_height=S.height(F), best_F=F.tolist() if N <= 8 else None,
                   per_method={k: dict(rank=int(v[0]), height=S.height(v[1]), evals=tr_.evals.get(k, 0))
                               for k, v in tr_.best.items()},
                   separating=bool(2 * rk <= N), seconds=round(time.time() - t0, 1),
                   S8_info=kinfo)
        prev = [F]
        if res['separating']:
            res['lifted_witness'] = lift(terms, F, tensors)
        out['B%d' % B] = res
    return out


def lift(terms, F, tensors):
    J = C.joint(terms, F)
    ker = C.left_kernel_int(J)
    best = None
    for f in ker:
        q = int(np.argmax(np.abs(f)))
        if f[q] != 0:
            chk = C.lifted_witness_check(terms, F, f, q, tensors)
            if best is None or chk['max_entry'] < best['max_entry']:
                best = dict(chk, q=q, f=f)
    return best


def main(w):
    t_start = time.time()
    rng = np.random.default_rng(20261224 + w)
    N = 1 << w
    budget = dict(s3_random=12 if w <= 4 else 6, als_restarts=6 if w <= 4 else 3,
                  als_iters=80 if w <= 4 else 40, kron=1500 if w <= 4 else 600,
                  siegel=200 if w <= 4 else 100, ls_restarts=8, ls_steps=300 if w <= 4 else 200)
    sample_kw = dict(products=dict(n_random=4000), columns=dict(n_random=3000))
    lists = []
    searched = {'dec14': 0, 'rand': 0}
    for fam, kw in candidates(w):
        terms, meta = build(w, fam, kw)
        t0 = time.time()
        rep = D.dense_report(terms, w, rng, sample_kw)
        unit_best = None
        if rep['dense'] and N >= 8:
            # strengthen the sampled columns test: run the whole search at height 1
            tensors0 = [C.full_tensor(t) for t in terms] if w <= 5 else None
            tr1, _ = search_at_height(terms, w, tensors0, rng, budget, 1, [rep['columns']['argmin_F']], 'unit_sample_argmin')
            meth, rk1, F1 = tr1.overall()
            rep['columns']['unit_search'] = dict(best_rank=int(rk1), method=meth, F=F1.tolist() if N <= 16 else None,
                                                 per_method={k: int(v[0]) for k, v in tr1.best.items()})
            unit_best = F1
            if 2 * rk1 <= N:
                rep['columns']['ok'] = False
                rep['dense'] = False
                rep['columns']['unit_search']['counterexample'] = True
                rep['columns']['unit_search']['lifted_witness'] = lift(terms, F1, tensors0)
        entry = dict(meta=meta, dense=rep, dense_seconds=round(time.time() - t0, 1))
        print(w, fam, kw, 'dense' if rep['dense'] else 'not dense', entry['dense_seconds'], flush=True)
        if rep['dense'] and searched[fam] < CAP.get(w, 2):
            searched[fam] += 1
            tensors = [C.full_tensor(t) for t in terms] if w <= 5 else None
            t1 = time.time()
            seedF = [rep['columns'][k] for k in ('argmin_F',) if k in rep.get('columns', {})]
            if unit_best is not None:
                seedF.append(unit_best)
            entry['project'] = project_search(terms, w, tensors, rng, budget, seedF)
            print('   project B1 rank', entry['project']['B1']['best_rank'], 'B2 rank',
                  entry['project']['B2']['best_rank'], 'thr', N // 2, round(time.time() - t1, 1), flush=True)
            ts = {}
            for name, F in T2.default_Fs(N, rng).items():
                ts[name] = T2.two_sided(terms, F, rng, tensors)
            entry['two_sided'] = ts
            ok = [v for v in ts.values() if v.get('found') and v['verify']['ok']]
            entry['two_sided_best_max_f'] = min((v['max_f'] for v in ok), default=None)
            print('   two-sided best max|f|', entry['two_sided_best_max_f'], flush=True)
            if tensors is not None:
                entry['general'] = T2.general_test(terms, tensors, N, lll_max_n=256)
                print('   general', entry['general'].get('height'), flush=True)
        lists.append(entry)
    out = dict(w=w, N=N, numpy=np.__version__, replay_sha256=L.replay_sha256(),
               n_candidates=len(lists), n_dense=sum(e['dense']['dense'] for e in lists),
               dense_check_mode=('columns exhaustive over {-1,0,1}^(NxN), products exhaustive' if N <= 4 else
                                 'products exhaustive, columns sampled' if N <= 8 else
                                 'products and columns sampled (structured + random + local search)'),
               lists=lists, seconds=round(time.time() - t_start, 1))
    (HERE / ('results_w%d.json' % w)).write_text(json.dumps(out, indent=1, default=lambda o: o.tolist() if hasattr(o, 'tolist') else int(o)))
    print('done', w, out['n_dense'], '/', out['n_candidates'], out['seconds'], flush=True)


if __name__ == '__main__':
    main(int(sys.argv[1]))
